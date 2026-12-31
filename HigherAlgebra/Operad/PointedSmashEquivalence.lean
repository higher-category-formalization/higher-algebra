module

public import HigherAlgebra.Operad.PreoperadSmash
public import HigherAlgebra.Operad.NaturalPreoperad
public import HigherAlgebra.Operad.Examples
import HigherAlgebra.MarkedSimplicialSet.LiftAdjunction
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.Operad.DirectSum
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Operad.PointedOperadAlgebras
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.NerveSectionRestriction
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import HigherToposTheory.Chapter3.MarkedInternalHom
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.NerveProductComparison
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.SpacesSliceBoundaryTest
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# Smash product with the pointed arrow and `𝔼₀`

Let `F : Fin∗ × Fin∗ ⥤ Fin∗` be a lexicographic smash functor. For every ∞-preoperad `A`,
the inclusion `(Δ¹)♭ ⟶ 𝔼₀♮` of the unique arrow `⟨0⟩ ⟶ ⟨1⟩` induces a weak equivalence of
∞-preoperads `A ⊗ (Δ¹)♭ ⟶ A ⊗ 𝔼₀♮`
(`simplicialGeometricWeakEquivalences_precomp_smashPointedArrow`).

We first verify this on flat simplices `(Δⁿ)♭` by applying
`Quasicategory.categoricalEquivalences_restriction_nerveMap` to the category `Fin (n + 1) × 𝔼₀`,
then deduce it for `(Δ¹)♯` by a strict pullback square of mapping spaces, and finally pass to all
∞-preoperads via weak saturation of the generating cofibrations and the adjunction between
pushout-corner and pullback-corner maps.

We also construct the canonical inclusion `A ⟶ A ⊗ (Δ¹)♭` at vertex `1` and the canonical
retraction `(A ⊗ 𝔼₀♮) ⊗ (Δ¹)♭ ⟶ A ⊗ 𝔼₀♮`, together with the correspondence between retractions
of `O♮ ⟶ O♮ ⊗ (Δ¹)♭` and cylinders `O ⊗ Δ¹ ⟶ O` with final source.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
open MorphismProperty Opposite SSet
open HigherToposTheory (IsCocartesianEdge MarkedSSet MarkedSSetOver nerveEdge nerveProdComparison
  nerveVertex overMappingSpace overMappingSpaceVertexEquiv simplicialLeftCone
  simplicialLeftConePoint simplicialGeometricWeakEquivalences trivialKanFibrations)
open HigherToposTheory.MarkedSSet (cofibrationGenerators edgeMarkingGenerator flat flatAdjunction
  flatBoundaryGenerators flatToSharp sharp)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert atMostOnePreimage comp_ρ_toFun_eq_some_iff ρ)

/-! ### Lexicographic smash arithmetic -/

section SmashArithmetic

variable (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
  (h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity))

abbrev smashPair {m n : ℕ} (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)) :
    ULift.{u} (Fin (m * n)) :=
  ⟨finProdFinEquiv (i.down, j.down)⟩

include h in
/-- The smash product with `⟨0⟩` on the right is `⟨0⟩`. -/
theorem smash_obj_zero (M : FinitePointed.{u}) :
    F.obj (M, FinitePointed.obj 0) = FinitePointed.obj 0 := by
  rw [h M (FinitePointed.obj 0)]
  exact congrArg FinitePointed.obj (Nat.mul_zero M.arity)

include h in
/-- The smash product with `⟨1⟩` on the right is the left argument. -/
theorem smash_obj_one (M : FinitePointed.{u}) :
    F.obj (M, FinitePointed.obj 1) = M := by
  rw [h M (FinitePointed.obj 1)]
  cases M
  exact congrArg FinitePointed.obj (Nat.mul_one _)

private theorem eqToHom_toFun_some {M N : FinitePointed.{u}} (e : M = N)
    (x : ULift.{u} (Fin M.arity)) :
    (eqToHom e).toFun (some x) = some ⟨x.down.cast (congrArg FinitePointed.arity e)⟩ := by
  subst e
  rfl

private theorem finProdFinEquiv_zero_right {m : ℕ} (i : Fin m) :
    (finProdFinEquiv (i, (0 : Fin 1))).val = i.val := by
  simp [finProdFinEquiv]

/-- Smash with the identity of `⟨1⟩` on the right is the original morphism. -/
theorem smash_map_id_one
    (action : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
      (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity)),
      let k := eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom (h M' N')
      k.toFun (some (smashPair i j)) =
        ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map (smashPair a)))
    {M M' : FinitePointed.{u}} (f : M ⟶ M') :
    eqToHom (smash_obj_one F h M).symm ≫
      F.map (CategoryTheory.Prod.mkHom f (𝟙 (FinitePointed.obj 1))) ≫
      eqToHom (smash_obj_one F h M') = f := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none =>
    exact (eqToHom (smash_obj_one F h M).symm ≫
      F.map (CategoryTheory.Prod.mkHom f (𝟙 (FinitePointed.obj 1))) ≫
      eqToHom (smash_obj_one F h M')).map_point.trans f.map_point.symm
  | some i =>
    let e₁ : M ⟶ FinitePointed.obj (M.arity * 1) :=
      eqToHom (show M = FinitePointed.obj (M.arity * 1) by
        cases M; exact congrArg FinitePointed.obj (Nat.mul_one _).symm)
    let e₂ : FinitePointed.obj (M'.arity * 1) ⟶ M' :=
      eqToHom (show FinitePointed.obj (M'.arity * 1) = M' by
        cases M'; exact congrArg FinitePointed.obj (Nat.mul_one _))
    have h12 : eqToHom (smash_obj_one F h M).symm ≫
        F.map (CategoryTheory.Prod.mkHom f (𝟙 (FinitePointed.obj 1))) ≫
        eqToHom (smash_obj_one F h M') =
        e₁ ≫ (eqToHom (h M (FinitePointed.obj 1)).symm ≫
          F.map (CategoryTheory.Prod.mkHom f (𝟙 (FinitePointed.obj 1))) ≫
          eqToHom (h M' (FinitePointed.obj 1))) ≫ e₂ := by
      simp only [e₁, e₂, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rw [h12]
    change e₂.toFun ((eqToHom (h M _).symm ≫
      F.map (CategoryTheory.Prod.mkHom f (𝟙 (FinitePointed.obj 1))) ≫
      eqToHom (h M' _)).toFun (e₁.toFun (some i))) = f.toFun (some i)
    rw [show e₁.toFun (some i) = some (smashPair i ⟨(0 : Fin 1)⟩) from by
      rw [eqToHom_toFun_some]
      exact congrArg some (ULift.down_injective (Fin.ext (finProdFinEquiv_zero_right i.down).symm))]
    rw [action f (𝟙 (FinitePointed.obj 1)) i ⟨(0 : Fin 1)⟩]
    change e₂.toFun ((f.toFun (some i)).bind fun a ↦ some (smashPair a ⟨(0 : Fin 1)⟩)) = _
    cases hf : f.toFun (some i) with
    | none => exact e₂.map_point
    | some a =>
      simp only [Option.bind_some]
      rw [eqToHom_toFun_some]
      exact congrArg some (ULift.down_injective (Fin.ext (finProdFinEquiv_zero_right a.down)))

private theorem hom_ext_from_zero {N : FinitePointed.{u}} (f g : FinitePointed.obj 0 ⟶ N) :
    f = g := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact f.map_point.trans g.map_point.symm
  | some i => exact i.down.elim0

end SmashArithmetic

/-! ### The pointed arrow, smash functor, inclusion, and retraction -/

/-- The category of finite pointed sets and morphisms with at most one preimage per ordinary
element. -/
private abbrev PointedArity : Type u := WideSubcategory atMostOnePreimage.{u}

/-- The structure map of `𝔼₀`. -/
abbrev pointedOperadMap : nerve (WideSubcategory atMostOnePreimage.{u}) ⟶ FinitePointed.nerve.{u} :=
  nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})

/-- The underlying simplicial set of `𝔼₀♮`. -/
private abbrev E₀_obj : SSet.{u} := nerve PointedArity.{u}

/-- The unique morphism `⟨0⟩ ⟶ ⟨1⟩` in `Fin∗`. -/
def pointedArrowHom : FinitePointed.obj.{u} 0 ⟶ FinitePointed.obj.{u} 1 :=
  ⟨fun _ ↦ none, rfl⟩

/-- The unique morphism `⟨0⟩ ⟶ ⟨1⟩` in `𝔼₀`. -/
def pointedArrow :
    (⟨FinitePointed.obj 0⟩ : WideSubcategory atMostOnePreimage.{u}) ⟶ ⟨FinitePointed.obj 1⟩ :=
  ⟨pointedArrowHom, fun _ _ _ h ↦ (Option.some_ne_none _ h.symm).elim⟩

/-- The arrow `⟨0⟩ ⟶ ⟨1⟩` with only degenerate edges marked, viewed as an ∞-preoperad. -/
noncomputable def pointedArrowPreoperad : MarkedOver inertEdges.{u} :=
  ⟨MarkedSSetOver.mk (flat.obj Δ[1]) (nerveEdge pointedArrowHom), by
    rintro _ ⟨x, rfl⟩
    rw [SSet.const_comp]
    exact const_mem_inertEdges _⟩

/-- The inclusion of the arrow `⟨0⟩ ⟶ ⟨1⟩` into the naturally marked ∞-operad `𝔼₀♮`. -/
noncomputable def pointedArrowInclusion :
    pointedArrowPreoperad.{u} ⟶ naturalPreoperad pointedOperadMap.{u} :=
  ObjectProperty.homMk (Over.homMk
    { hom := nerveEdge pointedArrow
      map_mem := by
        rintro _ ⟨x, rfl⟩
        change SSet.const x ≫ nerveEdge pointedArrow ∈ _
        rw [SSet.const_comp]
        exact MarkedSSet.const_mem _ _ }
    (MarkedSSet.hom_ext (nerveEdge_comp_nerveMap _ _)))

section SmashFunctor

variable (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
  (h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity))
  (action : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
    (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity)),
    let pair {m n : ℕ} (x : ULift.{u} (Fin m)) (y : ULift.{u} (Fin n)) :
        ULift.{u} (Fin (m * n)) := ⟨finProdFinEquiv (x.down, y.down)⟩
    let k := eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom (h M' N')
    k.toFun (some (pair i j)) =
      ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map (pair a)))

include h action

private theorem isInert_smash {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
    (hf : IsInert f) (hg : IsInert g) : IsInert (F.map (CategoryTheory.Prod.mkHom f g)) :=
  isInert_map_of_smash F h action f g hf hg

/-- Right smash product with a fixed ∞-preoperad `B` as an endofunctor on ∞-preoperads. -/
noncomputable def smashRight (B : MarkedOver inertEdges.{u}) :
    MarkedOver inertEdges.{u} ⥤ MarkedOver inertEdges.{u} where
  obj A := preoperadProductOver F (isInert_smash F h action) A B
  map {A A'} f := ObjectProperty.homMk (Over.homMk (f.hom.left ▷ B.obj.left) (MarkedSSet.hom_ext <| by
    change (f.hom.left.hom ▷ B.obj.left.obj) ≫ (A'.obj.hom.hom ⊗ₘ B.obj.hom.hom) ≫ _ =
      (A.obj.hom.hom ⊗ₘ B.obj.hom.hom) ≫ _
    rw [← Category.assoc, whiskerRight_comp_tensorHom]
    have hw : f.hom.left.hom ≫ A'.obj.hom.hom = A.obj.hom.hom := congrArg (·.hom) (Over.w f.hom)
    rw [hw]))
  map_id A := MarkedOver.hom_ext (MonoidalCategory.id_whiskerRight A.obj.left.obj B.obj.left.obj)
  map_comp f g := MarkedOver.hom_ext
    (MonoidalCategory.comp_whiskerRight f.hom.left.hom g.hom.left.hom B.obj.left.obj)

/-- The functor `smashRight` is a left adjoint. -/
theorem isLeftAdjoint_smashRight (B : MarkedOver inertEdges.{u}) :
    (smashRight F h action B).IsLeftAdjoint :=
  MarkedOver.isLeftAdjoint_of_forgetBase_iso const_mem_inertEdges const_mem_inertEdges
    (smashRight F h action B) (MonoidalCategory.tensorRight B.obj.left) (Iso.refl _)

/-- The natural transformation `A ⊗ (Δ¹)♭ ⟶ A ⊗ 𝔼₀♮` induced by the inclusion of `⟨0⟩ ⟶ ⟨1⟩`. -/
noncomputable def smashPointedArrow :
    smashRight F h action pointedArrowPreoperad.{u} ⟶
      smashRight F h action (naturalPreoperad pointedOperadMap.{u}) where
  app A := ObjectProperty.homMk (Over.homMk (A.obj.left ◁ pointedArrowInclusion.hom.left)
    (MarkedSSet.hom_ext <| by
      change (A.obj.left.obj ◁ pointedArrowInclusion.hom.left.hom) ≫
        (A.obj.hom.hom ⊗ₘ (naturalPreoperad pointedOperadMap.{u}).obj.hom.hom) ≫ _ =
          (A.obj.hom.hom ⊗ₘ pointedArrowPreoperad.obj.hom.hom) ≫ _
      rw [← Category.assoc, whiskerLeft_comp_tensorHom]
      have hw : pointedArrowInclusion.hom.left.hom ≫
          (naturalPreoperad pointedOperadMap.{u}).obj.hom.hom =
          pointedArrowPreoperad.obj.hom.hom := congrArg (·.hom) (Over.w pointedArrowInclusion.hom)
      rw [hw]))
  naturality _ _ f :=
    MarkedOver.hom_ext (whisker_exchange f.hom.left.hom pointedArrowInclusion.hom.left.hom).symm

omit F h action in
private theorem nerve_hom_ext_edges {K : SSet.{u}} {a b : K ⟶ FinitePointed.nerve.{u}}
    (he : ∀ e : (Δ[1] : SSet.{u}) ⟶ K, e ≫ a = e ≫ b) : a = b := by
  refine nerve_hom_ext_of_edges fun s ↦ ?_
  have := congrArg SSet.yonedaEquiv (he (SSet.yonedaEquiv.symm s))
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using this

omit h action in
private theorem smash_comp_nerveEdge {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N') :
    lift (nerveEdge f) (nerveEdge g) ≫ nerveProdComparison FinitePointed.{u} FinitePointed.{u} ≫
      nerveMap F = nerveEdge (F.map (CategoryTheory.Prod.mkHom f g)) := by
  rw [← Category.assoc, ← nerveEdge_comp_nerveMap]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, HigherToposTheory.nerveProdComparison_app]
  exact ComposableArrows.ext₁ rfl rfl (by
    change CategoryTheory.Prod.mkHom f g = 𝟙 _ ≫ CategoryTheory.Prod.mkHom f g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])

omit F h action in
private theorem stdSimplex_one_edge_cases (e : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    e = SSet.const (stdSimplex.obj₀Equiv.symm 0) ∨ e = 𝟙 Δ[1] ∨
      e = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  let f : Fin 2 →o Fin 2 := (SSet.yonedaEquiv e).down.toOrderHom
  have hle : f 0 ≤ f 1 := f.monotone (by decide)
  have hf (g : (Δ[1] : SSet.{u}) ⟶ Δ[1])
      (h₀ : (SSet.yonedaEquiv e).down.toOrderHom 0 = (SSet.yonedaEquiv g).down.toOrderHom 0)
      (h₁ : (SSet.yonedaEquiv e).down.toOrderHom 1 = (SSet.yonedaEquiv g).down.toOrderHom 1) :
      e = g := by
    apply SSet.yonedaEquiv.injective
    apply ULift.down_injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  cases h0 : f 0 using Fin.cases with
  | zero =>
    cases h1 : f 1 using Fin.cases with
    | zero => left; exact hf _ h0 h1
    | succ i => fin_cases i; right; left; exact hf _ h0 h1
  | succ i =>
    fin_cases i
    cases h1 : f 1 using Fin.cases with
    | zero => rw [h0, h1] at hle; exact absurd hle (by decide)
    | succ j => fin_cases j; right; right; exact hf _ h0 h1

omit F h action in
private theorem nerveEdge_id_eq {C : Type u} [Category.{u} C] (c : C) :
    nerveEdge (𝟙 c) = SSet.const (ComposableArrows.mk₀ c) :=
  SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq c).symm

omit F h action in
private theorem nerve_edge_eq_of_src_zero {a b : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    (ha₀ : stdSimplex.δ 1 ≫ a =
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0) : FinitePointed.nerve.{u} _⦋0⦌))
    (hb₀ : stdSimplex.δ 1 ≫ b =
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0) : FinitePointed.nerve.{u} _⦋0⦌))
    (ht : stdSimplex.δ 0 ≫ a = stdSimplex.δ 0 ≫ b) : a = b := by
  apply SSet.yonedaEquiv.injective
  let sa : ComposableArrows FinitePointed.{u} 1 := SSet.yonedaEquiv a
  let sb : ComposableArrows FinitePointed.{u} 1 := SSet.yonedaEquiv b
  have h0a : sa.obj 0 = FinitePointed.obj 0 := by
    have h1 : FinitePointed.nerve.δ 1 sa =
        (ComposableArrows.mk₀ (FinitePointed.obj 0) : FinitePointed.nerve.{u} _⦋0⦌) :=
      (stdSimplex.yonedaEquiv_δ_comp a 1).symm.trans
        ((congrArg SSet.yonedaEquiv ha₀).trans (SSet.yonedaEquiv_const _))
    exact congrArg (fun c : ComposableArrows FinitePointed.{u} 0 ↦ c.obj 0) h1
  have h0b : sb.obj 0 = FinitePointed.obj 0 := by
    have h1 : FinitePointed.nerve.δ 1 sb =
        (ComposableArrows.mk₀ (FinitePointed.obj 0) : FinitePointed.nerve.{u} _⦋0⦌) :=
      (stdSimplex.yonedaEquiv_δ_comp b 1).symm.trans
        ((congrArg SSet.yonedaEquiv hb₀).trans (SSet.yonedaEquiv_const _))
    exact congrArg (fun c : ComposableArrows FinitePointed.{u} 0 ↦ c.obj 0) h1
  have h1ab : sa.obj 1 = sb.obj 1 := by
    have h1 : FinitePointed.nerve.δ 0 sa = FinitePointed.nerve.δ 0 sb :=
      (stdSimplex.yonedaEquiv_δ_comp a 0).symm.trans
        ((congrArg SSet.yonedaEquiv ht).trans (stdSimplex.yonedaEquiv_δ_comp b 0))
    exact congrArg (fun c : ComposableArrows FinitePointed.{u} 0 ↦ c.obj 0) h1
  exact ComposableArrows.ext₁ (h0a.trans h0b.symm) h1ab (by
    have hcomp : eqToHom h0a.symm ≫ sa.hom =
        eqToHom h0a.symm ≫ (eqToHom (h0a.trans h0b.symm) ≫ sb.hom ≫ eqToHom h1ab.symm) :=
      hom_ext_from_zero _ _
    have := congrArg (eqToHom h0a ≫ ·) hcomp
    simpa [Category.assoc] using this)

omit F h action in
private theorem eq_nerveEdge_of_edge {C : Type u} [Category.{u} C]
    (e : (Δ[1] : SSet.{u}) ⟶ nerve C) :
    e = nerveEdge (SSet.yonedaEquiv e).hom := by
  refine (Equiv.symm_apply_apply SSet.yonedaEquiv e).symm.trans (congrArg SSet.yonedaEquiv.symm ?_)
  exact ComposableArrows.ext₁ rfl rfl (by simp)

/-- Restricting `(p ⊗ₘ nerveEdge α) ≫ smash` to vertex `1` of `Δ[1]` recovers `p`. -/
theorem ι₁_comp_smash_pointedArrow {K : SSet.{u}} (p : K ⟶ FinitePointed.nerve.{u}) :
    ι₁ ≫ (p ⊗ₘ nerveEdge pointedArrowHom) ≫
      nerveProdComparison FinitePointed.{u} FinitePointed.{u} ≫ nerveMap F = p := by
  refine nerve_hom_ext_edges fun e ↦ ?_
  let s : ComposableArrows FinitePointed.{u} 1 := SSet.yonedaEquiv (e ≫ p)
  have he : e ≫ p = nerveEdge s.hom := eq_nerveEdge_of_edge (e ≫ p)
  have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫
      nerveEdge pointedArrowHom =
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1) : FinitePointed.nerve.{u} _⦋0⦌) := by
    rw [SSet.const_comp]
    refine congrArg SSet.const (const_vertex_injective ?_)
    rw [← SSet.const_comp, ← stdSimplex.δ_zero_eq_const, δ_zero_nerveEdge]; rfl
  have hι : (e ≫ ι₁) ≫ (p ⊗ₘ nerveEdge pointedArrowHom) =
      lift (nerveEdge s.hom) (nerveEdge (𝟙 (FinitePointed.obj 1))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ι₁, he]
    · simp only [Category.assoc, ι₁, lift_snd_assoc, tensorHom_snd, lift_snd, nerveEdge_id_eq]
      rw [← Category.assoc e, SSet.comp_const]
      exact h1
  rw [← Category.assoc e, ← Category.assoc (e ≫ ι₁), hι, smash_comp_nerveEdge, he]
  exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₁ (smash_obj_one F h _)
    (smash_obj_one F h _) (by
      have h1 := smash_map_id_one F h action s.hom
      change F.map (CategoryTheory.Prod.mkHom s.hom (𝟙 _)) =
        eqToHom (smash_obj_one F h s.left) ≫ s.hom ≫ eqToHom (smash_obj_one F h s.right).symm
      conv_rhs => rw [← h1]
      simp))

omit action in
/-- Restricting `(p ⊗ₘ nerveEdge α) ≫ smash` to vertex `0` of `Δ[1]` is constant at `⟨0⟩`. -/
theorem ι₀_comp_smash_pointedArrow {K : SSet.{u}} (p : K ⟶ FinitePointed.nerve.{u}) :
    ι₀ ≫ (p ⊗ₘ nerveEdge pointedArrowHom) ≫
      nerveProdComparison FinitePointed.{u} FinitePointed.{u} ≫ nerveMap F =
        SSet.const (nerveVertex (FinitePointed.obj 0)) := by
  refine nerve_hom_ext_edges fun e ↦ ?_
  let s : ComposableArrows FinitePointed.{u} 1 := SSet.yonedaEquiv (e ≫ p)
  have he : e ≫ p = nerveEdge s.hom := eq_nerveEdge_of_edge (e ≫ p)
  have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫
      nerveEdge pointedArrowHom =
      SSet.const (nerveVertex (FinitePointed.obj 0)) := by
    rw [SSet.const_comp]
    refine congrArg SSet.const (const_vertex_injective ?_)
    rw [← SSet.const_comp, ← stdSimplex.δ_one_eq_const, δ_one_nerveEdge]
  have hι : (e ≫ ι₀) ≫ (p ⊗ₘ nerveEdge pointedArrowHom) =
      lift (nerveEdge s.hom) (nerveEdge (𝟙 (FinitePointed.obj 0))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ι₀, he]
    · simp only [Category.assoc, ι₀, lift_snd_assoc, tensorHom_snd, lift_snd, nerveEdge_id_eq]
      rw [← Category.assoc e, SSet.comp_const]
      exact h0
  rw [← Category.assoc e, ← Category.assoc (e ≫ ι₀), hι, smash_comp_nerveEdge, SSet.comp_const]
  change nerveEdge (F.map (CategoryTheory.Prod.mkHom s.hom (𝟙 (FinitePointed.obj 0)))) =
    SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))
  rw [← nerveEdge_id_eq]
  exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₁ (smash_obj_zero F h _)
    (smash_obj_zero F h _) (by
      change F.map (CategoryTheory.Prod.mkHom s.hom (𝟙 _)) =
        eqToHom (smash_obj_zero F h s.left) ≫ 𝟙 _ ≫ eqToHom (smash_obj_zero F h s.right).symm
      rw [← cancel_epi (eqToHom (smash_obj_zero F h s.left).symm)]
      exact hom_ext_from_zero _ _))

/-- The canonical inclusion `A ⟶ A ⊗ (Δ¹)♭` at vertex `1`. -/
noncomputable def smashPointedOneInclusion :
    𝟭 (MarkedOver inertEdges.{u}) ⟶ smashRight F h action pointedArrowPreoperad.{u} where
  app A := ObjectProperty.homMk (Over.homMk
    { hom := ι₁
      map_mem := by
        intro e he
        refine ⟨?_, ?_⟩
        · change (e ≫ ι₁) ≫ fst _ _ ∈ A.obj.left.marked
          simpa [ι₁] using he
        · change (e ≫ ι₁) ≫ snd _ _ ∈ (flat.obj Δ[1]).marked
          refine ⟨stdSimplex.obj₀Equiv.symm 1, ?_⟩
          simp [ι₁, SSet.comp_const] }
    (MarkedSSet.hom_ext (ι₁_comp_smash_pointedArrow F h action A.obj.hom.hom)))
  naturality _ _ f := MarkedOver.hom_ext (by
    change f.hom.left.hom ≫ ι₁ = ι₁ ≫ f.hom.left.hom ▷ Δ[1]
    simp [ι₁])

omit F h action in
private def pointedCollapseFunctor :
    (PointedArity.{u} × ULift.{u} (Fin 2)) ⥤ PointedArity.{u} where
  obj p := match p.2.down with
    | 0 => ⟨FinitePointed.obj 0⟩
    | 1 => p.1
  map {p q} f := match p, q, f with
    | (_, ⟨0⟩), (_, ⟨0⟩), _ => 𝟙 _
    | (_, ⟨0⟩), (_, ⟨1⟩), _ =>
        ⟨⟨fun _ ↦ none, rfl⟩, fun _ _ _ h ↦ (Option.some_ne_none _ h.symm).elim⟩
    | (_, ⟨1⟩), (_, ⟨0⟩), (_, u) => absurd (show (1 : Fin 2) ≤ 0 from u.down.down) (by decide)
    | (_, ⟨1⟩), (_, ⟨1⟩), (g, _) => g
  map_id := by
    rintro ⟨N, ⟨i⟩⟩
    fin_cases i <;> rfl
  map_comp := by
    rintro ⟨N₁, ⟨i⟩⟩ ⟨N₂, ⟨j⟩⟩ ⟨N₃, ⟨k⟩⟩ ⟨g₁, u₁⟩ ⟨g₂, u₂⟩
    fin_cases i <;> fin_cases j <;> fin_cases k
    · rfl
    · exact WideSubcategory.hom_ext _ (hom_ext_from_zero _ _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from u₂.down.down) (by decide)
    · exact WideSubcategory.hom_ext _ (hom_ext_from_zero _ _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from u₁.down.down) (by decide)
    · exact absurd (show (1 : Fin 2) ≤ 0 from u₁.down.down) (by decide)
    · exact absurd (show (1 : Fin 2) ≤ 0 from u₂.down.down) (by decide)
    · rfl

omit F h action in
private noncomputable def pointedCollapseMap :
    E₀_obj.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ E₀_obj.{u} :=
  (𝟙 (nerve PointedArity.{u}) ⊗ₘ (stdSimplex.isoNerve 1).hom) ≫ nerveProdComparison _ _ ≫
    nerveMap pointedCollapseFunctor.{u}

omit F h action in
private theorem nerveMap_comp' {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    (G : C ⥤ D) (H : D ⥤ E) : nerveMap (G ⋙ H) = nerveMap G ≫ nerveMap H := by
  apply SSet.hom_ext; intro m; ext x; rfl

omit F h action in
private theorem nerveMap_id' (C : Type u) [Category.{u} C] : nerveMap (𝟭 C) = 𝟙 (nerve C) := by
  apply SSet.hom_ext; intro m; ext x; rfl

omit F h action in
private theorem nerveProdComparison_naturality {C C' D D' : Type u}
    [Category.{u} C] [Category.{u} C'] [Category.{u} D] [Category.{u} D']
    (G : C ⥤ C') (H : D ⥤ D') :
    nerveProdComparison C D ≫ nerveMap (Functor.prod G H) =
      (nerveMap G ⊗ₘ nerveMap H) ≫ nerveProdComparison C' D' := by
  apply SSet.hom_ext; intro m; ext x
  change (nerveProdComparison C D).app m x ⋙ Functor.prod G H =
    (nerveProdComparison C' D').app m ((nerveMap G ⊗ₘ nerveMap H).app m x)
  rw [HigherToposTheory.nerveProdComparison_app, HigherToposTheory.nerveProdComparison_app]
  rfl

omit F h action in
private theorem nerveProdComparison_comp_nerveMap_fst (C D : Type u)
    [Category.{u} C] [Category.{u} D] :
    nerveProdComparison C D ≫ nerveMap (CategoryTheory.Prod.fst C D) =
      fst (nerve C) (nerve D) := by
  apply SSet.hom_ext; intro m; ext x
  change (nerveProdComparison C D).app m x ⋙ CategoryTheory.Prod.fst C D = x.1
  rw [HigherToposTheory.nerveProdComparison_app]
  rfl

omit F h action in
private theorem nerveProdComparison_comp_nerveMap_snd (C D : Type u)
    [Category.{u} C] [Category.{u} D] :
    nerveProdComparison C D ≫ nerveMap (CategoryTheory.Prod.snd C D) =
      snd (nerve C) (nerve D) := by
  apply SSet.hom_ext; intro m; ext x
  change (nerveProdComparison C D).app m x ⋙ CategoryTheory.Prod.snd C D = x.2
  rw [HigherToposTheory.nerveProdComparison_app]
  rfl

omit F h action in
private theorem nerve_prod_hom_ext {C D : Type u} [Category.{u} C] [Category.{u} D]
    {K : SSet.{u}} {f g : K ⟶ nerve (C × D)}
    (h₁ : f ≫ nerveMap (CategoryTheory.Prod.fst C D) = g ≫ nerveMap (CategoryTheory.Prod.fst C D))
    (h₂ : f ≫ nerveMap (CategoryTheory.Prod.snd C D) = g ≫ nerveMap (CategoryTheory.Prod.snd C D)) :
    f = g := by
  have : IsIso (nerveProdComparison C D) := HigherToposTheory.isIso_nerveProdComparison C D
  rw [← cancel_mono (inv (nerveProdComparison C D))]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, ← nerveProdComparison_comp_nerveMap_fst,
      IsIso.inv_hom_id_assoc, h₁]
  · rw [Category.assoc, Category.assoc, ← nerveProdComparison_comp_nerveMap_snd,
      IsIso.inv_hom_id_assoc, h₂]

omit F h action in
private theorem ι₁_comp_pointedCollapseMap :
    ι₁ ≫ pointedCollapseMap.{u} = 𝟙 E₀_obj.{u} := by
  let s₁ : PointedArity.{u} ⥤ PointedArity.{u} × ULift.{u} (Fin 2) :=
    { obj := fun N ↦ (N, ⟨1⟩)
      map := fun u ↦ (u, 𝟙 _) }
  have hs₁ : ι₁ ≫ (𝟙 (nerve PointedArity.{u}) ⊗ₘ (stdSimplex.isoNerve 1).hom) ≫
      nerveProdComparison _ _ = nerveMap s₁ := by
    apply nerve_prod_hom_ext
    · rw [Category.assoc, Category.assoc, nerveProdComparison_comp_nerveMap_fst,
        tensorHom_fst, Category.comp_id, ι₁, lift_fst, ← nerveMap_comp']
      exact (nerveMap_id' _).symm
    · rw [Category.assoc, Category.assoc, nerveProdComparison_comp_nerveMap_snd,
        tensorHom_snd, ← Category.assoc, ι₁, lift_snd, SSet.const_comp, ← nerveMap_comp']
      apply SSet.hom_ext; intro m; ext a; rfl
  have hcomp : s₁ ⋙ pointedCollapseFunctor.{u} = 𝟭 PointedArity.{u} :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ rfl
  calc ι₁ ≫ pointedCollapseMap.{u}
    _ = (ι₁ ≫ (𝟙 (nerve PointedArity.{u}) ⊗ₘ (stdSimplex.isoNerve 1).hom) ≫
          nerveProdComparison _ _) ≫ nerveMap pointedCollapseFunctor.{u} := by
          simp only [pointedCollapseMap, Category.assoc]
    _ = nerveMap (s₁ ⋙ pointedCollapseFunctor.{u}) := by rw [hs₁, ← nerveMap_comp']
    _ = 𝟙 E₀_obj.{u} := by rw [hcomp, nerveMap_id']

omit F h action in
private theorem ι₀_comp_pointedCollapseMap :
    ι₀ ≫ pointedCollapseMap.{u} =
      SSet.const (nerveVertex (⟨FinitePointed.obj 0⟩ : PointedArity.{u})) := by
  let s₀ : PointedArity.{u} ⥤ PointedArity.{u} × ULift.{u} (Fin 2) :=
    { obj := fun N ↦ (N, ⟨0⟩)
      map := fun u ↦ (u, 𝟙 _) }
  have hs₀ : ι₀ ≫ (𝟙 (nerve PointedArity.{u}) ⊗ₘ (stdSimplex.isoNerve 1).hom) ≫
      nerveProdComparison _ _ = nerveMap s₀ := by
    apply nerve_prod_hom_ext
    · rw [Category.assoc, Category.assoc, nerveProdComparison_comp_nerveMap_fst,
        tensorHom_fst, Category.comp_id, ι₀, lift_fst, ← nerveMap_comp']
      exact (nerveMap_id' _).symm
    · rw [Category.assoc, Category.assoc, nerveProdComparison_comp_nerveMap_snd,
        tensorHom_snd, ← Category.assoc, ι₀, lift_snd, SSet.const_comp, ← nerveMap_comp']
      apply SSet.hom_ext; intro m; ext a; rfl
  have hcomp : s₀ ⋙ pointedCollapseFunctor.{u} =
      (Functor.const PointedArity.{u}).obj ⟨FinitePointed.obj 0⟩ :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      WideSubcategory.hom_ext _ (hom_ext_from_zero _ _)
  have hstep : ι₀ ≫ pointedCollapseMap.{u} =
      nerveMap ((Functor.const PointedArity.{u}).obj ⟨FinitePointed.obj 0⟩) := by
    calc ι₀ ≫ pointedCollapseMap.{u}
      _ = (ι₀ ≫ (𝟙 (nerve PointedArity.{u}) ⊗ₘ (stdSimplex.isoNerve 1).hom) ≫
            nerveProdComparison _ _) ≫ nerveMap pointedCollapseFunctor.{u} := by
            simp only [pointedCollapseMap, Category.assoc]
      _ = nerveMap (s₀ ⋙ pointedCollapseFunctor.{u}) := by rw [hs₀, ← nerveMap_comp']
      _ = _ := by rw [hcomp]
  rw [hstep]
  apply SSet.hom_ext; intro m; ext a
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    WideSubcategory.hom_ext _ (hom_ext_from_zero _ _)

/-- The canonical retraction `(A ⊗ 𝔼₀♮) ⊗ (Δ¹)♭ ⟶ A ⊗ 𝔼₀♮` of `smashPointedOneInclusion`. -/
noncomputable def smashPointedRetraction (A : MarkedOver inertEdges.{u}) :
    (smashRight F h action pointedArrowPreoperad.{u}).obj
      ((smashRight F h action (naturalPreoperad pointedOperadMap.{u})).obj A) ⟶
    (smashRight F h action (naturalPreoperad pointedOperadMap.{u})).obj A :=
  ObjectProperty.homMk (Over.homMk
    { hom := (α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom ≫
        (A.obj.left.obj ◁ pointedCollapseMap.{u})
      map_mem := by
        intro e ⟨⟨heA, heE⟩, ⟨v, hv⟩⟩
        let e' : (Δ[1] : SSet.{u}) ⟶ (A.obj.left.obj ⊗ E₀_obj.{u}) ⊗ Δ[1] := e
        refine ⟨?_, ?_⟩
        · have heq : (e' ≫ (α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom ≫
              (A.obj.left.obj ◁ pointedCollapseMap.{u})) ≫ fst A.obj.left.obj E₀_obj.{u} =
              (e' ≫ fst (A.obj.left.obj ⊗ E₀_obj.{u}) Δ[1]) ≫ fst A.obj.left.obj E₀_obj.{u} := by
            simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, associator_hom_fst]
          exact heq.symm ▸ heA
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        have hassoc_snd : (α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom ≫
            snd A.obj.left.obj (E₀_obj.{u} ⊗ Δ[1]) =
            lift (fst (A.obj.left.obj ⊗ E₀_obj.{u}) Δ[1] ≫ snd A.obj.left.obj E₀_obj.{u})
              (snd (A.obj.left.obj ⊗ E₀_obj.{u}) Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        have hsec : (e' ≫ (α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom ≫
            (A.obj.left.obj ◁ pointedCollapseMap.{u})) ≫ snd A.obj.left.obj E₀_obj.{u} =
            lift (e' ≫ fst (A.obj.left.obj ⊗ E₀_obj.{u}) Δ[1] ≫ snd A.obj.left.obj E₀_obj.{u})
              (e' ≫ snd (A.obj.left.obj ⊗ E₀_obj.{u}) Δ[1]) ≫ pointedCollapseMap.{u} := by
          simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
          rw [← Category.assoc _ (snd _ _), hassoc_snd, ← Category.assoc e', comp_lift]
        change (e' ≫ (α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom ≫
          (A.obj.left.obj ◁ pointedCollapseMap.{u})) ≫ snd A.obj.left.obj E₀_obj.{u} ∈ _
        rw [hsec]
        have hv' : e' ≫ snd (A.obj.left.obj ⊗ E₀_obj.{u}) Δ[1] =
            SSet.const (stdSimplex.obj₀Equiv.symm i) := hv.symm
        rw [hv']
        fin_cases i
        · have h₀ : lift (e' ≫ fst _ _ ≫ snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
              (e' ≫ fst _ _ ≫ snd _ _) ≫ ι₀ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀, SSet.comp_const]
          change lift (e' ≫ fst _ _ ≫ snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
            pointedCollapseMap.{u} ∈ _
          rw [h₀, Category.assoc, ι₀_comp_pointedCollapseMap, SSet.comp_const]
          exact MarkedSSet.const_mem _ _
        · have h₁ : lift (e' ≫ fst _ _ ≫ snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
              (e' ≫ fst _ _ ≫ snd _ _) ≫ ι₁ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁, SSet.comp_const]
          change lift (e' ≫ fst _ _ ≫ snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
            pointedCollapseMap.{u} ∈ _
          rw [h₁, Category.assoc, ι₁_comp_pointedCollapseMap, Category.comp_id, ← Category.assoc]
          exact heE }
    (MarkedSSet.hom_ext <| by
      change ((α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom ≫ (A.obj.left.obj ◁ pointedCollapseMap.{u})) ≫
          (A.obj.hom.hom ⊗ₘ pointedOperadMap) ≫ nerveProdComparison _ _ ≫ nerveMap F =
        (((A.obj.hom.hom ⊗ₘ pointedOperadMap) ≫ nerveProdComparison _ _ ≫ nerveMap F) ⊗ₘ
          nerveEdge pointedArrowHom) ≫ nerveProdComparison _ _ ≫ nerveMap F
      have hι1 : ι₁ ≫ (α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom ≫
          (A.obj.left.obj ◁ pointedCollapseMap.{u}) = 𝟙 _ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [ι₁]
        · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.id_comp]
          have h' : (ι₁ ≫ (α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom) ≫ snd _ _ =
              snd A.obj.left.obj E₀_obj.{u} ≫ ι₁ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁, SSet.comp_const]
          rw [← Category.assoc ι₁, ← Category.assoc _ (snd _ _), h', Category.assoc,
            ι₁_comp_pointedCollapseMap, Category.comp_id]
      have hι0 : ι₀ ≫ ((α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom ≫
          (A.obj.left.obj ◁ pointedCollapseMap.{u})) ≫
          (A.obj.hom.hom ⊗ₘ pointedOperadMap) ≫ nerveProdComparison _ _ ≫ nerveMap F =
          SSet.const (nerveVertex (FinitePointed.obj 0)) := by
        refine nerve_hom_ext_edges fun g ↦ ?_
        have h' : (ι₀ ≫ (α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom) ≫ snd _ _ =
            snd A.obj.left.obj E₀_obj.{u} ≫ ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀, SSet.comp_const]
        have hg : g ≫ ι₀ ≫ (α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom ≫
            (A.obj.left.obj ◁ pointedCollapseMap.{u}) =
            lift (g ≫ fst _ _)
              (SSet.const (nerveVertex (⟨FinitePointed.obj 0⟩ : PointedArity.{u}))) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [ι₀]
          · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, lift_snd]
            rw [← Category.assoc ι₀, ← Category.assoc (ι₀ ≫ _), h', Category.assoc,
              ι₀_comp_pointedCollapseMap, SSet.comp_const, SSet.comp_const]
        have hstep : g ≫ ι₀ ≫ ((α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom ≫
            (A.obj.left.obj ◁ pointedCollapseMap.{u})) ≫
            (A.obj.hom.hom ⊗ₘ pointedOperadMap) ≫ nerveProdComparison _ _ ≫ nerveMap F =
            (g ≫ ι₀ ≫ (α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom ≫
              (A.obj.left.obj ◁ pointedCollapseMap.{u})) ≫
              (A.obj.hom.hom ⊗ₘ pointedOperadMap) ≫ nerveProdComparison _ _ ≫ nerveMap F := by
          simp only [Category.assoc]
        rw [hstep, hg, SSet.comp_const]
        let s : ComposableArrows FinitePointed.{u} 1 :=
          SSet.yonedaEquiv (g ≫ fst _ _ ≫ A.obj.hom.hom)
        have hse : g ≫ fst _ _ ≫ A.obj.hom.hom = nerveEdge s.hom :=
          eq_nerveEdge_of_edge (g ≫ fst _ _ ≫ A.obj.hom.hom)
        have hlift : lift (g ≫ fst _ _)
            (SSet.const (nerveVertex (⟨FinitePointed.obj 0⟩ : PointedArity.{u}))) ≫
            (A.obj.hom.hom ⊗ₘ pointedOperadMap) =
            lift (nerveEdge s.hom) (nerveEdge (𝟙 (FinitePointed.obj 0))) := by
          apply CartesianMonoidalCategory.hom_ext
          · simpa [Category.assoc] using hse
          · simp [SSet.const_comp, nerveEdge_id_eq]; rfl
        rw [← Category.assoc _ (A.obj.hom.hom ⊗ₘ _), hlift, smash_comp_nerveEdge]
        change nerveEdge _ = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))
        rw [← nerveEdge_id_eq]
        exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₁ (smash_obj_zero F h _)
          (smash_obj_zero F h _) (by
            change F.map (CategoryTheory.Prod.mkHom s.hom (𝟙 _)) =
              eqToHom (smash_obj_zero F h s.left) ≫ 𝟙 _ ≫ eqToHom (smash_obj_zero F h s.right).symm
            rw [← cancel_epi (eqToHom (smash_obj_zero F h s.left).symm)]
            exact hom_ext_from_zero _ _))
      refine nerve_hom_ext_edges fun e ↦ ?_
      rcases stdSimplex_one_edge_cases (e ≫ snd _ _) with h0 | h01 | h1
      · have h' : e = (e ≫ fst _ _) ≫ ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [ι₀]
          · rw [Category.assoc, ι₀, lift_snd, SSet.comp_const]; exact h0
        rw [h']
        simp only [Category.assoc] at hι0 ⊢
        rw [hι0, ι₀_comp_smash_pointedArrow F h, SSet.comp_const]
      · have hd1 : stdSimplex.δ 1 ≫ e = (stdSimplex.δ 1 ≫ e ≫ fst _ _) ≫ ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [ι₀]
          · rw [Category.assoc, h01, Category.comp_id, Category.assoc, ι₀, lift_snd,
              SSet.comp_const, stdSimplex.δ_one_eq_const]
        have hd0 : stdSimplex.δ 0 ≫ e = (stdSimplex.δ 0 ≫ e ≫ fst _ _) ≫ ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [ι₁]
          · rw [Category.assoc, h01, Category.comp_id, Category.assoc, ι₁, lift_snd,
              SSet.comp_const, stdSimplex.δ_zero_eq_const]
        refine nerve_edge_eq_of_src_zero ?_ ?_ ?_
        · rw [← Category.assoc, ← Category.assoc, hd1]
          simp only [Category.assoc] at hι0 ⊢
          rw [hι0, SSet.comp_const, SSet.comp_const, SSet.comp_const]
          rfl
        · rw [← Category.assoc, ← Category.assoc, hd1]
          simp only [Category.assoc]
          rw [ι₀_comp_smash_pointedArrow F h, SSet.comp_const, SSet.comp_const,
            SSet.comp_const]
          rfl
        · conv_lhs =>
            rw [← Category.assoc (stdSimplex.δ 0), hd0]
            simp only [Category.assoc]
            rw [reassoc_of% hι1]
          conv_rhs =>
            rw [← Category.assoc (stdSimplex.δ 0), hd0]
            simp only [Category.assoc]
            rw [ι₁_comp_smash_pointedArrow F h action]
      · have h' : e = (e ≫ fst _ _) ≫ ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [ι₁]
          · rw [Category.assoc, ι₁, lift_snd, SSet.comp_const]; exact h1
        rw [h']
        simp only [Category.assoc]
        rw [reassoc_of% hι1, ι₁_comp_smash_pointedArrow F h action]))

/-- `smashPointedRetraction` is a strict retraction of `smashPointedOneInclusion`. -/
theorem smashPointedOneInclusion_comp_retraction (A : MarkedOver inertEdges.{u}) :
    (smashPointedOneInclusion F h action).app
      ((smashRight F h action (naturalPreoperad pointedOperadMap.{u})).obj A) ≫
      smashPointedRetraction F h action A = 𝟙 _ := by
  apply MarkedOver.hom_ext
  have h1 : (ι₁ ≫ (α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom ≫
      (A.obj.left.obj ◁ pointedCollapseMap.{u})) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ι₁]
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.id_comp]
      have h' : (ι₁ ≫ (α_ A.obj.left.obj E₀_obj.{u} Δ[1]).hom) ≫ snd _ _ =
          snd A.obj.left.obj E₀_obj.{u} ≫ ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁, SSet.comp_const]
      rw [← Category.assoc ι₁, ← Category.assoc _ (snd _ _), h', Category.assoc,
        ι₁_comp_pointedCollapseMap, Category.comp_id]
  exact h1

/-! ### Cylinders with final source and retractions of `smashPointedOneInclusion` -/

/-- A cylinder `cyl : X ⊗ Δ¹ ⟶ X` from a constant zero object to the identity gives a strict
retraction of `smashPointedOneInclusion` in `MarkedOver inertEdges`. -/
theorem exists_retraction_smashPointedOneInclusion_of_constCylinder {X : SSet.{u}}
    (p : X ⟶ FinitePointed.nerve.{u}) {z : X _⦋0⦌}
    (hz : p.app (op ⦋0⦌) z = ComposableArrows.mk₀ (FinitePointed.obj 0))
    (cyl : X ⊗ (Δ[1] : SSet.{u}) ⟶ X) (h₀ : ι₀ ≫ cyl = SSet.const z) (h₁ : ι₁ ≫ cyl = 𝟙 X) :
    ∃ H : (smashRight F h action pointedArrowPreoperad.{u}).obj (naturalPreoperad p) ⟶
        naturalPreoperad p,
      (smashPointedOneInclusion F h action).app (naturalPreoperad p) ≫ H = 𝟙 _ := by
  have hw : cyl ≫ p = (p ⊗ₘ nerveEdge pointedArrowHom) ≫
      nerveProdComparison FinitePointed.{u} FinitePointed.{u} ≫ nerveMap F := by
    refine nerve_hom_ext_edges fun e ↦ ?_
    rcases stdSimplex_one_edge_cases (e ≫ snd _ _) with he0 | he01 | he1
    · have h' : e = (e ≫ fst _ _) ≫ ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [ι₀]
        · rw [Category.assoc, ι₀, lift_snd, SSet.comp_const]; exact he0
      rw [h']
      simp only [Category.assoc]
      rw [ι₀_comp_smash_pointedArrow F h, reassoc_of% h₀, SSet.const_comp]
      exact congrArg (fun x : FinitePointed.nerve.{u} _⦋0⦌ ↦ (e ≫ fst X Δ[1]) ≫ SSet.const x) hz
    · have hd1 : stdSimplex.δ 1 ≫ e = (stdSimplex.δ 1 ≫ e ≫ fst _ _) ≫ ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [ι₀]
        · rw [Category.assoc, he01, Category.comp_id, Category.assoc, ι₀, lift_snd,
            SSet.comp_const, stdSimplex.δ_one_eq_const]
      have hd0 : stdSimplex.δ 0 ≫ e = (stdSimplex.δ 0 ≫ e ≫ fst _ _) ≫ ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [ι₁]
        · rw [Category.assoc, he01, Category.comp_id, Category.assoc, ι₁, lift_snd,
            SSet.comp_const, stdSimplex.δ_zero_eq_const]
      refine nerve_edge_eq_of_src_zero ?_ ?_ ?_
      · rw [← Category.assoc, hd1, Category.assoc, reassoc_of% h₀, SSet.const_comp, hz]
        change (stdSimplex.δ 1 ≫ e ≫ fst X Δ[1]) ≫ SSet.const (nerveVertex (FinitePointed.obj 0)) =
          SSet.const (nerveVertex (FinitePointed.obj 0))
        exact SSet.comp_const _ _
      · rw [← Category.assoc, ← Category.assoc, hd1, Category.assoc, Category.assoc,
          ι₀_comp_smash_pointedArrow F h, SSet.comp_const]; rfl
      · conv_lhs => rw [← Category.assoc, hd0, Category.assoc, reassoc_of% h₁]
        conv_rhs => rw [← Category.assoc (stdSimplex.δ 0), hd0,
          Category.assoc, Category.assoc, ι₁_comp_smash_pointedArrow F h action]
        simp only [Category.assoc]
    · have h' : e = (e ≫ fst _ _) ≫ ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [ι₁]
        · rw [Category.assoc, ι₁, lift_snd, SSet.comp_const]; exact he1
      rw [h']
      simp only [Category.assoc]
      rw [ι₁_comp_smash_pointedArrow F h action, reassoc_of% h₁]
  refine ⟨ObjectProperty.homMk (Over.homMk
    { hom := cyl
      map_mem := by
        intro e ⟨heX, ⟨v, hv⟩⟩
        let e' : (Δ[1] : SSet.{u}) ⟶ X ⊗ Δ[1] := e
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        have hv' : e' ≫ snd X Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm i) := hv.symm
        fin_cases i
        · have h' : e' = (e' ≫ fst X Δ[1]) ≫ ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [ι₀]
            · rw [Category.assoc, ι₀, lift_snd, SSet.comp_const]; exact hv'
          change e' ≫ cyl ∈ _
          rw [h', Category.assoc, h₀, SSet.comp_const]
          exact MarkedSSet.const_mem _ _
        · have h' : e' = (e' ≫ fst X Δ[1]) ≫ ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [ι₁]
            · rw [Category.assoc, ι₁, lift_snd, SSet.comp_const]; exact hv'
          change e' ≫ cyl ∈ _
          rw [h', Category.assoc, h₁, Category.comp_id]
          exact heX }
    (MarkedSSet.hom_ext hw)), MarkedOver.hom_ext h₁⟩

/-- A strict retraction of `smashPointedOneInclusion` yields a cylinder `X ⊗ Δ¹ ⟶ X`
restricting to `𝟙 X` at `1` and landing over `⟨0⟩` at `0`. -/
theorem exists_zeroCylinder_of_retraction_smashPointedOneInclusion {X : SSet.{u}}
    (p : X ⟶ FinitePointed.nerve.{u})
    (H : (smashRight F h action pointedArrowPreoperad.{u}).obj (naturalPreoperad p) ⟶
      naturalPreoperad p)
    (hH : (smashPointedOneInclusion F h action).app (naturalPreoperad p) ≫ H = 𝟙 _) :
    ∃ cyl : X ⊗ (Δ[1] : SSet.{u}) ⟶ X, ι₁ ≫ cyl = 𝟙 X ∧
      ∀ y : X _⦋0⦌, p.app (op ⦋0⦌) ((ι₀ ≫ cyl).app (op ⦋0⦌) y) =
        ComposableArrows.mk₀ (FinitePointed.obj 0) := by
  refine ⟨H.hom.left.hom, congrArg (fun f ↦ f.hom.left.hom) hH, fun y ↦ ?_⟩
  have hw : H.hom.left.hom ≫ p = (p ⊗ₘ nerveEdge pointedArrowHom) ≫
      nerveProdComparison FinitePointed.{u} FinitePointed.{u} ≫ nerveMap F :=
    congrArg (·.hom) (Over.w H.hom)
  have h0 : (ι₀ ≫ H.hom.left.hom) ≫ p =
      SSet.const (nerveVertex (FinitePointed.obj 0)) :=
    (Category.assoc ι₀ H.hom.left.hom p).trans
      ((congrArg (ι₀ ≫ ·) hw).trans (ι₀_comp_smash_pointedArrow F h p))
  exact ConcreteCategory.congr_hom (congr_app h0 (op ⦋0⦌)) y

/-! ### Case 1: Flat standard simplices `(Δⁿ)♭` -/

section FlatSimplex

omit F h action in
private abbrev pointedArrowFunctor : ULift.{u} (Fin 2) ⥤ PointedArity.{u} :=
  ULift.orderIso.monotone.functor ⋙ ComposableArrows.mk₁ pointedArrow.{u}

omit F h action in
private abbrev smashLegTarget (N : PointedArity.{u}) (j : Option (ULift.{u} (Fin N.obj.arity))) :
    ULift.{u} (Fin 2) :=
  match j with
  | none => ⟨0⟩
  | some _ => ⟨1⟩

omit F h action in
private def smashLeg (N : PointedArity.{u}) (j : Option (ULift.{u} (Fin N.obj.arity))) :
    N ⟶ pointedArrowFunctor.obj (smashLegTarget N j) :=
  match j with
  | none => ⟨⟨fun _ ↦ none, rfl⟩, fun _ _ _ h ↦ (Option.some_ne_none _ h.symm).elim⟩
  | some i => ⟨ρ N.obj i, fun k _ _ hx hy ↦ (FinitePointed.isInert_ρ N.obj i k).unique hx hy⟩

omit F h action in
private theorem isInert_smashLeg (N : PointedArity.{u}) (j) : IsInert (smashLeg N j).hom := by
  rcases j with _ | i
  · exact fun i ↦ i.down.elim0
  · exact FinitePointed.isInert_ρ N.obj i

omit F h action in
private theorem pointedArity_hom_ext {M N : PointedArity.{u}} {f g : M ⟶ N}
    (h : ∀ x, f.hom.toFun x = g.hom.toFun x) : f = g :=
  WideSubcategory.hom_ext _ (Pointed.Hom.ext (funext h))

omit F h action in
private theorem eq_none_of_arity_zero
    (x : Option (ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity))) : x = none :=
  x.casesOn rfl fun i ↦ i.down.elim0

omit F h action in
private theorem hom_ext_zero {N : PointedArity.{u}}
    (f g : N ⟶ (⟨FinitePointed.obj 0⟩ : PointedArity.{u})) : f = g :=
  pointedArity_hom_ext fun _ ↦ (eq_none_of_arity_zero _).trans (eq_none_of_arity_zero _).symm

omit F h action in
private theorem existsUnique_smashLeg_comp (N : PointedArity.{u}) (d : ULift.{u} (Fin 2))
    (g : N ⟶ pointedArrowFunctor.obj d) :
    ∃! y : Σ j, (smashLegTarget N j ⟶ d), smashLeg N y.1 ≫ pointedArrowFunctor.map y.2 = g := by
  obtain ⟨d⟩ := d
  fin_cases d
  · refine ⟨⟨none, 𝟙 _⟩, hom_ext_zero _ _, ?_⟩
    rintro ⟨_ | i, h⟩ -
    · rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from h.down.down) (by decide)
  · have hsome (i) (h : smashLegTarget N (some i) ⟶ ⟨1⟩) :
        smashLeg N (some i) ≫ pointedArrowFunctor.map h = smashLeg N (some i) := by
      rw [Subsingleton.elim h (𝟙 _)]
      exact (congrArg (_ ≫ ·) (pointedArrowFunctor.map_id _)).trans (Category.comp_id _)
    by_cases hg : ∃ i, g.hom.toFun (some i) = some ⟨(0 : Fin 1)⟩
    · obtain ⟨i, hi⟩ := hg
      have hg' : smashLeg N (some i) = g := pointedArity_hom_ext fun x ↦ Option.ext fun a ↦ by
        obtain rfl : a = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
        refine (comp_ρ_toFun_eq_some_iff (𝟙 N.obj) i _ x).trans ⟨?_, fun hx ↦ ?_⟩
        · rintro rfl; exact hi
        · exact g.property _ _ _ hx hi
      refine ⟨⟨some i, 𝟙 _⟩, (hsome i _).trans hg', ?_⟩
      rintro ⟨_ | j, h⟩ hj
      · have hnone : (smashLeg N none ≫ pointedArrowFunctor.map h).hom.toFun (some i) = none :=
          (pointedArrowFunctor.map h).hom.map_point
        exact absurd (hnone.symm.trans ((congrArg (fun k ↦ k.hom.toFun (some i)) hj).trans hi))
          (Option.some_ne_none _).symm
      · have h₁ : smashLeg N (some j) = smashLeg N (some i) :=
          (hsome j h).symm.trans (hj.trans hg'.symm)
        have h₂ : (ρ N.obj i).toFun (some j) = some ⟨0⟩ :=
          (congrArg (fun k ↦ k.hom.toFun (some j)) h₁).symm.trans
            ((comp_ρ_toFun_eq_some_iff (𝟙 N.obj) j _ _).2 rfl)
        obtain rfl : j = i :=
          Option.some.inj ((comp_ρ_toFun_eq_some_iff (𝟙 N.obj) i _ _).1 h₂)
        exact congrArg (Sigma.mk _) (Subsingleton.elim _ _)
    · refine ⟨⟨none, ⟨⟨show (0 : Fin 2) ≤ 1 by decide⟩⟩⟩, pointedArity_hom_ext fun x ↦ ?_, ?_⟩
      · have hnone : (smashLeg N none ≫
            pointedArrowFunctor.map (⟨⟨show (0 : Fin 2) ≤ 1 by decide⟩⟩ :
              smashLegTarget N none ⟶ ⟨1⟩)).hom.toFun x = none :=
          (pointedArrowFunctor.map (⟨⟨show (0 : Fin 2) ≤ 1 by decide⟩⟩ :
            smashLegTarget N none ⟶ ⟨1⟩)).hom.map_point
        rw [hnone]
        symm
        rcases x with _ | i
        · exact g.hom.map_point
        · refine Option.eq_none_iff_forall_ne_some.2 fun a ha ↦ hg ⟨i, ha.trans ?_⟩
          exact congrArg some (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _))
      · rintro ⟨_ | j, h⟩ hj
        · exact congrArg (Sigma.mk _) (Subsingleton.elim _ _)
        · exact absurd ⟨j, (congrArg (fun k ↦ k.hom.toFun (some j))
            ((hsome j h).symm.trans hj)).symm.trans
              ((comp_ρ_toFun_eq_some_iff (𝟙 N.obj) j _ _).2 rfl)⟩ hg

omit F h action in
private theorem exists_smashLeg_comp_eq_id (d : ULift.{u} (Fin 2)) :
    ∃ (j : _) (g : smashLegTarget (pointedArrowFunctor.obj d) j ⟶ d), IsIso g ∧
      smashLeg _ j ≫ pointedArrowFunctor.map g = 𝟙 _ := by
  obtain ⟨d⟩ := d
  fin_cases d
  · exact ⟨none, 𝟙 _, inferInstance, pointedArity_hom_ext fun x ↦ by
      cases x with
      | none => rfl
      | some i => exact i.down.elim0⟩
  · refine ⟨some ⟨(0 : Fin 1)⟩, 𝟙 _, inferInstance, ?_⟩
    refine (congrArg (_ ≫ ·) (pointedArrowFunctor.map_id _)).trans ((Category.comp_id _).trans ?_)
    refine pointedArity_hom_ext fun x ↦ Option.ext fun a ↦ ?_
    obtain rfl : a = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
    exact comp_ρ_toFun_eq_some_iff (𝟙 (FinitePointed.obj 1)) ⟨0⟩ _ x

omit action in
private noncomputable def smashLegEquiv (M : FinitePointed.{u}) (N : PointedArity.{u}) :
    (Σ j : Option (ULift.{u} (Fin N.obj.arity)),
      ULift.{u} (Fin (F.obj (M, (pointedArrowFunctor.obj (smashLegTarget N j)).obj)).arity)) ≃
      ULift.{u} (Fin (F.obj (M, N.obj)).arity) where
  toFun
    | ⟨none, i⟩ =>
      (show Fin 0 from i.down.cast (congrArg FinitePointed.arity (smash_obj_zero F h M))).elim0
    | ⟨some r, i⟩ =>
      let i' : ULift.{u} (Fin M.arity) :=
        ⟨i.down.cast (congrArg FinitePointed.arity (smash_obj_one F h M))⟩
      ⟨(finProdFinEquiv (i'.down, r.down)).cast
        (congrArg FinitePointed.arity (h M N.obj)).symm⟩
  invFun x :=
    let p := finProdFinEquiv.symm (x.down.cast (congrArg FinitePointed.arity (h M N.obj)))
    ⟨some ⟨p.2⟩, ⟨p.1.cast (congrArg FinitePointed.arity (smash_obj_one F h M)).symm⟩⟩
  left_inv := by
    rintro ⟨_ | r, i⟩
    · exact (show Fin 0 from i.down.cast
        (congrArg FinitePointed.arity (smash_obj_zero F h M))).elim0
    · dsimp only
      have hcast :
          ((finProdFinEquiv (i.down.cast (congrArg FinitePointed.arity (smash_obj_one F h M)),
            r.down)).cast (congrArg FinitePointed.arity (h M N.obj)).symm).cast
            (congrArg FinitePointed.arity (h M N.obj)) =
          finProdFinEquiv (i.down.cast (congrArg FinitePointed.arity (smash_obj_one F h M)),
            r.down) := by
        ext; simp
      rw [hcast, Equiv.symm_apply_apply]
      refine congrArg (Sigma.mk (some r)) (ULift.down_injective (Fin.ext rfl))
  right_inv x := by
    dsimp only
    apply ULift.down_injective
    apply Fin.ext
    change (finProdFinEquiv (finProdFinEquiv.symm
      (x.down.cast (congrArg FinitePointed.arity (h M N.obj))))).val = x.down.val
    rw [Equiv.apply_symm_apply]
    rfl

private theorem smashLeg_toFun_smashLegEquiv (M : FinitePointed.{u}) (N : PointedArity.{u})
    (s : Σ j : Option (ULift.{u} (Fin N.obj.arity)),
      ULift.{u} (Fin (F.obj (M, (pointedArrowFunctor.obj (smashLegTarget N j)).obj)).arity)) :
    (F.map (CategoryTheory.Prod.mkHom (𝟙 M) (smashLeg N s.1).hom)).toFun
      (some (smashLegEquiv F h M N s)) = some s.2 := by
  obtain ⟨_ | r, i⟩ := s
  · exact (show Fin 0 from i.down.cast
      (congrArg FinitePointed.arity (smash_obj_zero F h M))).elim0
  · let i' : ULift.{u} (Fin M.arity) :=
      ⟨i.down.cast (congrArg FinitePointed.arity (smash_obj_one F h M))⟩
    have hact := action (𝟙 M) (ρ N.obj r) i' r
    have hρ : (ρ N.obj r).toFun (some r) = some ⟨(0 : Fin 1)⟩ :=
      (comp_ρ_toFun_eq_some_iff (𝟙 N.obj) r ⟨(0 : Fin 1)⟩ (some r)).2 rfl
    have h1 : (eqToHom (h M N.obj).symm ≫
        F.map (CategoryTheory.Prod.mkHom (𝟙 M) (ρ N.obj r)) ≫
        eqToHom (h M (FinitePointed.obj 1))).toFun (some (smashPair i' r)) =
        some (smashPair i' ⟨(0 : Fin 1)⟩) := by
      rw [hact, hρ]; rfl
    have h2 : (F.map (CategoryTheory.Prod.mkHom (𝟙 M) (ρ N.obj r))).toFun
        ((eqToHom (h M N.obj).symm).toFun (some (smashPair i' r))) =
        (eqToHom (h M (FinitePointed.obj 1)).symm).toFun (some (smashPair i' ⟨(0 : Fin 1)⟩)) := by
      have h' : (eqToHom (h M N.obj).symm ≫
          F.map (CategoryTheory.Prod.mkHom (𝟙 M) (ρ N.obj r)) ≫
          eqToHom (h M (FinitePointed.obj 1)) ≫
          eqToHom (h M (FinitePointed.obj 1)).symm).toFun (some (smashPair i' r)) =
          (eqToHom (h M (FinitePointed.obj 1)).symm).toFun (some (smashPair i' ⟨(0 : Fin 1)⟩)) :=
        congrArg (eqToHom (h M (FinitePointed.obj 1)).symm).toFun h1
      rw [eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
      exact h'
    have h3 : (eqToHom (h M N.obj).symm).toFun (some (smashPair i' r)) =
        some (smashLegEquiv F h M N ⟨some r, i⟩) := by
      rw [eqToHom_toFun_some]
      rfl
    rw [← h3]
    refine h2.trans ?_
    rw [eqToHom_toFun_some]
    exact congrArg some (ULift.down_injective (Fin.ext (finProdFinEquiv_zero_right i'.down)))

/-- For an inert map `f : M ⟶ M'` and `g : N ⟶ N'`, precomposing with `ρ (F(M', N'))` factors
through `F(𝟙 M', ρ N' r)`. -/
private theorem smash_comp_ρ_eq {M : FinitePointed.{u}} {N : PointedArity.{u}}
    (r : ULift.{u} (Fin N.obj.arity)) (a : ULift.{u} (Fin (F.obj (M, FinitePointed.obj 1)).arity)) :
    F.map (CategoryTheory.Prod.mkHom (𝟙 M) (ρ N.obj r)) ≫ ρ (F.obj (M, FinitePointed.obj 1)) a =
      ρ (F.obj (M, N.obj)) (smashLegEquiv F h M N ⟨some r, a⟩) := by
  refine comp_ρ_eq (isInert_smash F h action (𝟙 M) (ρ N.obj r)
    (fun i ↦ ⟨some i, rfl, fun _ hx ↦ hx⟩) (FinitePointed.isInert_ρ N.obj r)) ?_
  exact smashLeg_toFun_smashLegEquiv F h action M N ⟨some r, a⟩

omit F h action in
private theorem isCocartesianEdge_id {S : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ S) :
    IsCocartesianEdge (𝟙 S) e :=
  (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
    fun _ _ c sq _ ↦ CommSq.HasLift.mk' ⟨c, by simpa using sq.w.symm, Category.comp_id _⟩

omit F h action in
/-- Every ∞-operad structure map `p : W ⟶ N(Fin∗)` is a categorical fibration. -/
theorem categoricalFibrations_of_isMarkedOperad {Z : MarkedOver inertEdges.{u}}
    (hZ : IsMarkedOperad Z) : categoricalFibrations Z.obj.hom.hom := by
  obtain ⟨M, -, -, -, -, -, hF, hFib⟩ := exists_modelCategory.{u}
  let := M
  let T : MarkedOver inertEdges.{u} := naturalPreoperad (𝟙 FinitePointed.nerve.{u})
  have hT : IsMarkedOperad T := isMarkedOperad_naturalPreoperad isInfinityOperad_id
  let f : Z ⟶ T := ObjectProperty.homMk (Over.homMk
    { hom := Z.obj.hom.hom
      map_mem := by
        intro e he
        obtain ⟨M', N', g, hg, hi⟩ := Z.property e he
        exact Or.inl ⟨⟨M', N', g, (Category.comp_id _).trans hg, hi⟩, isCocartesianEdge_id _⟩ }
    (MarkedSSet.hom_ext (Category.comp_id _)))
  have hterm : IsTerminal T := by
    refine IsTerminal.ofUniqueHom (fun A ↦ ObjectProperty.homMk (Over.homMk
      { hom := A.obj.hom.hom
        map_mem := by
          intro e he
          obtain ⟨M', N', g, hg, hi⟩ := A.property e he
          exact Or.inl ⟨⟨M', N', g, (Category.comp_id _).trans hg, hi⟩, isCocartesianEdge_id _⟩ }
      (MarkedSSet.hom_ext (Category.comp_id _)))) fun A m ↦
      MarkedOver.hom_ext ((congrArg (·.hom) (Over.w m.hom)).trans (Category.comp_id _).symm)
  have hfib : Fibration f := by
    have : IsFibrant Z := (hF Z).2 hZ
    have hZ' : Fibration (terminal.from Z) := (isFibrant_iff Z).1 this
    have heq : f = terminal.from Z ≫ (terminalIsTerminal.uniqueUpToIso hterm).hom :=
      hterm.hom_ext _ _
    rw [heq]
    infer_instance
  exact (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
    ((hFib f hT).1 hfib).2

omit F h action in
/-- In a pullback `T = W ×_{N(Fin∗)} B` of an ∞-operad `q : W ⟶ N(Fin∗)`, an edge of `T` whose
image in `N(Fin∗)` is inert is `pT`-cocartesian iff its image in `W` is `q`-cocartesian. -/
private theorem isCocartesianEdge_pullback_iff_of_isInert {W B T : SSet.{u}}
    [W.Quasicategory] [B.Quasicategory] [T.Quasicategory]
    {q : W ⟶ FinitePointed.nerve.{u}} {v : B ⟶ FinitePointed.nerve.{u}}
    {kT : T ⟶ W} {pT : T ⟶ B} (sq : IsPullback kT pT q v)
    (h₁ : HasInertLifts q) {e : (Δ[1] : SSet.{u}) ⟶ T} {M N : FinitePointed.{u}} {g : M ⟶ N}
    (hg : IsInert g) (he : e ≫ pT ≫ v = nerveEdge g) :
    IsCocartesianEdge pT e ↔ IsCocartesianEdge q (e ≫ kT) := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have ipT : InnerFibration pT :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback sq (mem_innerFibrations q))
  refine ⟨fun hcc ↦ ?_, fun hcc ↦ HigherToposTheory.isCocartesianEdge_of_isPullback sq e hcc⟩
  have hsrc : q.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e ≫ kT)) =
      ComposableArrows.mk₀ M := by
    refine const_vertex_injective ?_
    rw [← SSet.const_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
      Category.assoc, Category.assoc, sq.w, ← Category.assoc e pT v, Category.assoc e, he,
      δ_one_nerveEdge]
    rfl
  obtain ⟨y, a, ha⟩ := h₁ M N g hg _ hsrc
  have ha_eq : SSet.yonedaEquiv.symm a.edge ≫ q = (e ≫ pT) ≫ v := by
    rw [Category.assoc, he]
    exact (symm_edge_comp_eq_nerveEdge_iff a g).2 ha.1
  let l : (Δ[1] : SSet.{u}) ⟶ T := sq.lift (SSet.yonedaEquiv.symm a.edge) (e ≫ pT) ha_eq
  have hl_fst : l ≫ kT = SSet.yonedaEquiv.symm a.edge := sq.lift_fst _ _ _
  have hl_snd : l ≫ pT = e ≫ pT := sq.lift_snd _ _ _
  have hl_src : stdSimplex.δ 1 ≫ l = stdSimplex.δ 1 ≫ e := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, hl_fst, a.δ_one_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc]
    · rw [Category.assoc, hl_snd, Category.assoc]
  have hl_cc : IsCocartesianEdge pT l :=
    HigherToposTheory.isCocartesianEdge_of_isPullback sq l (hl_fst.symm ▸ ha.2)
  -- Compare `l` and `e` as `pT`-cocartesian edges with the same source and `pT`-image.
  obtain ⟨l', hl'⟩ := SSet.yonedaEquiv.symm.surjective l
  obtain ⟨e', rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  rw [← hl', stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm] at hl_src
  let lEdge : Edge (T.δ 1 e') (T.δ 0 l') :=
    Edge.mk l' (SSet.yonedaEquiv.symm.injective hl_src) rfl
  obtain ⟨u, ⟨hu⟩, ⟨τ⟩, -⟩ := exists_invStruct_of_isCocartesianEdge (p := pT) lEdge (Edge.mk' e')
    (hl'.symm ▸ hl_cc) hcc (SSet.yonedaEquiv.symm.injective (by
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
      change SSet.yonedaEquiv.symm l' ≫ pT = SSet.yonedaEquiv.symm e' ≫ pT
      rw [hl']; exact hl_snd))
  have : IsIso (SSet.HomotopyCategory.homMk (u.map kT)) :=
    (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (u.map kT)).2 ⟨hu.map kT⟩
  have h1 : IsCocartesianEdge q (SSet.yonedaEquiv.symm (lEdge.map kT).edge) := by
    change IsCocartesianEdge q (SSet.yonedaEquiv.symm (kT.app (op ⦋1⦌) l'))
    rw [← SSet.yonedaEquiv_symm_comp, hl']
    exact hl_fst.symm ▸ ha.2
  have h2 := (isCocartesianEdge_iff_of_compStruct (τ.map kT) h1).1
    (isCocartesianEdge_of_isIso_homMk q (u.map kT))
  change IsCocartesianEdge q (SSet.yonedaEquiv.symm (kT.app (op ⦋1⦌) e')) at h2
  rwa [← SSet.yonedaEquiv_symm_comp] at h2

/-- Given objects over `⟨0⟩` and `⟨1⟩` in an ∞-operad `W`, construct a cone over the smash legs
out of `(M, N)` with `q`-cocartesian edges. -/
private theorem exists_smashLeg_cone {W : SSet.{u}} [W.Quasicategory]
    {q : W ⟶ FinitePointed.nerve.{u}} (hq : IsInfinityOperad q)
    (M : FinitePointed.{u}) (N : PointedArity.{u})
    (z : Option (ULift.{u} (Fin N.obj.arity)) → W _⦋0⦌)
    (hz : ∀ j, q.app (op ⦋0⦌) (z j) =
      ComposableArrows.mk₀ (F.obj (M, (pointedArrowFunctor.obj (smashLegTarget N j)).obj))) :
    ∃ (w : W _⦋0⦌) (g : ∀ _ : Option (ULift.{u} (Fin N.obj.arity)), (Δ[1] : SSet.{u}) ⟶ W),
      q.app (op ⦋0⦌) w = ComposableArrows.mk₀ (F.obj (M, N.obj)) ∧
        ∀ j, stdSimplex.δ 1 ≫ g j = SSet.const w ∧
          stdSimplex.δ 0 ≫ g j = SSet.const (z j) ∧
          g j ≫ q = nerveEdge (F.map (CategoryTheory.Prod.mkHom (𝟙 M) (smashLeg N j).hom)) ∧
          IsCocartesianEdge q (g j) := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  -- Decompose each `z (some r)` into its colors over `F(M, ⟨1⟩)`.
  have hds (r : ULift.{u} (Fin N.obj.arity)) :=
    hq.1.exists_isDirectSum (hz (some r))
  choose c ec hc hds_c using hds
  -- Collect all colors over `F(M, N)` via `smashLegEquiv`.
  let eEquiv := smashLegEquiv F h M N
  let col (t : ULift.{u} (Fin (F.obj (M, N.obj)).arity)) : W _⦋0⦌ :=
    match h_eq : eEquiv.symm t with
    | ⟨none, i⟩ =>
      (show Fin 0 from i.down.cast (congrArg FinitePointed.arity (smash_obj_zero F h M))).elim0
    | ⟨some r, a⟩ => c r a
  have hcol (t : ULift.{u} (Fin (F.obj (M, N.obj)).arity)) :
      q.app (op ⦋0⦌) (col t) = ComposableArrows.mk₀ (FinitePointed.obj 1) := by
    dsimp only [col]
    split
    · next i _ =>
      exact (show Fin 0 from i.down.cast (congrArg FinitePointed.arity (smash_obj_zero F h M))).elim0
    · next r a _ => exact hc r a
  obtain ⟨w, ew, hw, hew⟩ := hq.2.2 (F.obj (M, N.obj)) col hcol
  -- For each `r : Fin N.arity`, build a cocartesian edge `w ⟶ z (some r)` over `F(𝟙 M, ρ N r)`.
  have hcol_eq (r : ULift.{u} (Fin N.obj.arity))
      (a : ULift.{u} (Fin (F.obj (M, FinitePointed.obj 1)).arity)) :
      col (eEquiv ⟨some r, a⟩) = c r a := by
    dsimp only [col]
    have hsymm : eEquiv.symm (eEquiv ⟨some r, a⟩) = ⟨some r, a⟩ := eEquiv.symm_apply_apply _
    rw [hsymm]
  have hsome (r : ULift.{u} (Fin N.obj.arity)) :
      ∃ e : Edge w (z (some r)),
        IsCocartesianLift q e (F.map (CategoryTheory.Prod.mkHom (𝟙 M) (ρ N.obj r))) := by
    let P := hq.2.1 (F.obj (M, N.obj)) (F.obj (M, FinitePointed.obj 1))
      (F.map (CategoryTheory.Prod.mkHom (𝟙 M) (ρ N.obj r))) w (z (some r))
      hw (hz (some r)) (c r) (ec r) (hds_c r).2
    let d (a : ULift.{u} (Fin (F.obj (M, FinitePointed.obj 1)).arity)) : Edge w (c r a) :=
      Edge.mk (ew (eEquiv ⟨some r, a⟩)).edge (ew _).src_eq ((ew _).tgt_eq.trans (hcol_eq r a))
    have hd (a) : IsCocartesianLift q (d a)
        (F.map (CategoryTheory.Prod.mkHom (𝟙 M) (ρ N.obj r)) ≫
          ρ (F.obj (M, FinitePointed.obj 1)) a) := by
      rw [smash_comp_ρ_eq F h action r a]
      exact hew (eEquiv ⟨some r, a⟩)
    obtain ⟨e, he, hcomp⟩ := P.exists_edge d fun a ↦ (hd a).1
    refine ⟨e, he, ?_⟩
    exact (isCocartesianEdge_iff_forall_ρ hq.1 hq.2.1
      (isInert_smash F h action (𝟙 M) (ρ N.obj r)
        (fun i ↦ ⟨some i, rfl, fun _ hx ↦ hx⟩) (FinitePointed.isInert_ρ N.obj r))
      he (hds_c r).2 (fun a ↦ (hcomp a).some)).2 fun a ↦ (hd a).2
  -- For `none`, take a cocartesian lift of `F(𝟙 M, N ⟶ ⟨0⟩)` and adjust its target to `z none`.
  have hnone : ∃ e : Edge w (z none),
      IsCocartesianLift q e (F.map (CategoryTheory.Prod.mkHom (𝟙 M) (smashLeg N none).hom)) := by
    let f0 := F.map (CategoryTheory.Prod.mkHom (𝟙 M) (smashLeg N none).hom)
    have hf0 : IsInert f0 :=
      isInert_smash F h action (𝟙 M) (smashLeg N none).hom
        (fun i ↦ ⟨some i, rfl, fun _ hx ↦ hx⟩) (isInert_smashLeg N none)
    obtain ⟨y, d, hd⟩ := hq.1 _ _ f0 hf0 w hw
    have h0 : F.obj (M, (pointedArrowFunctor.obj (smashLegTarget N none)).obj) =
        FinitePointed.obj 0 := smash_obj_zero F h M
    obtain ⟨k, hk, hk₁, -, -⟩ := IsDirectSum.exists_invStruct (p := q) hq.2.1
      (N := FinitePointed.obj 0) (z := fun i ↦ (show Fin 0 from i.down).elim0)
      (s := y) (s' := z none)
      (e := fun i ↦ (show Fin 0 from i.down).elim0) (e' := fun i ↦ (show Fin 0 from i.down).elim0)
      ⟨hd.1.target.trans (congrArg ComposableArrows.mk₀ h0),
        fun i ↦ (show Fin 0 from i.down).elim0⟩
      ⟨(hz none).trans (congrArg ComposableArrows.mk₀ h0),
        fun i ↦ (show Fin 0 from i.down).elim0⟩
    have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 hk
    obtain ⟨d', ⟨τ⟩⟩ := exists_compStruct d k
    have hk₁' : EdgeOver q k (𝟙 (F.obj (M, (pointedArrowFunctor.obj (smashLegTarget N none)).obj))) := by
      rw [h0]; exact hk₁
    have hd' : EdgeOver q d' (F.map (CategoryTheory.Prod.mkHom (𝟙 M) (smashLeg N none).hom)) := by
      have hcomp := hd.1.comp τ hk₁'
      rwa [Category.comp_id] at hcomp
    exact ⟨d', hd',
      (isCocartesianEdge_iff_of_compStruct τ hd.2).1 (isCocartesianEdge_of_isIso_homMk q k)⟩
  have hall (j : Option (ULift.{u} (Fin N.obj.arity))) :
      ∃ e : Edge w (z j),
        IsCocartesianLift q e (F.map (CategoryTheory.Prod.mkHom (𝟙 M) (smashLeg N j).hom)) := by
    rcases j with _ | r
    · exact hnone
    · exact hsome r
  choose g hg using hall
  refine ⟨w, fun j ↦ SSet.yonedaEquiv.symm (g j).edge, hw, fun j ↦ ⟨?_, ?_, ?_, (hg j).2⟩⟩
  · exact (g j).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  · exact (g j).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  · exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 (hg j).1

/-- A functor `E₀ ⟶ W` over `F(M, -)` sends every inert edge of `𝔼₀` to an inert edge of `W`
as soon as it sends the smash legs `(𝟙 M, smashLeg N j)` to cocartesian edges. -/
private theorem isCocartesianEdge_smash_of_legs {W : SSet.{u}} [W.Quasicategory]
    {q : W ⟶ FinitePointed.nerve.{u}} (hq : IsInfinityOperad q)
    {M : FinitePointed.{u}} (Sec : nerve PointedArity.{u} ⟶ W)
    (hSec : ∀ (N N' : PointedArity.{u}) (u : N ⟶ N'),
      nerveEdge u ≫ Sec ≫ q = nerveEdge (F.map (CategoryTheory.Prod.mkHom (𝟙 M) u.hom)))
    (hlegs : ∀ (N : PointedArity.{u}) (j : Option (ULift.{u} (Fin N.obj.arity))),
      IsCocartesianEdge q (nerveEdge (smashLeg N j) ≫ Sec))
    {N N' : PointedArity.{u}} (u : N ⟶ N') (hu : IsInert u.hom) :
    IsCocartesianEdge q (nerveEdge u ≫ Sec) := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let e : Edge (Sec.app (op ⦋0⦌) (nerveVertex N)) (Sec.app (op ⦋0⦌) (nerveVertex N')) :=
    (nerve.edgeMk u).map Sec
  have he_symm : SSet.yonedaEquiv.symm e.edge = nerveEdge u ≫ Sec :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  have he_over : EdgeOver q e (F.map (CategoryTheory.Prod.mkHom (𝟙 M) u.hom)) :=
    (symm_edge_comp_eq_nerveEdge_iff e _).1 (by rw [he_symm, Category.assoc, hSec])
  -- Decompose `Sec(N')` along the smash legs `F(𝟙 M, ρ N' r')` and then along `ρ (F(M, ⟨1⟩)) a`.
  have htgt : q.app (op ⦋0⦌) (Sec.app (op ⦋0⦌) (nerveVertex (pointedArrowFunctor.obj ⟨1⟩))) =
      ComposableArrows.mk₀ (F.obj (M, FinitePointed.obj 1)) := by
    have h0 := congrArg (stdSimplex.δ 1 ≫ ·) (hSec ⟨FinitePointed.obj 1⟩ ⟨FinitePointed.obj 1⟩ (𝟙 _))
    rw [← Category.assoc, ← Category.assoc, δ_one_nerveEdge, δ_one_nerveEdge,
      SSet.const_comp, SSet.const_comp] at h0
    exact const_vertex_injective h0
  obtain ⟨col, ec, -, hds⟩ := hq.1.exists_isDirectSum htgt
  -- For each `t = smashLegEquiv ⟨some r', a⟩`, compose `Sec (ρ N' r')` with `ec a`
  -- to get a cocartesian lift of `ρ (F(M, N')) t`.
  let eEquiv := smashLegEquiv F h M N'
  have hstep (r' : ULift.{u} (Fin N'.obj.arity))
      (a : ULift.{u} (Fin (F.obj (M, FinitePointed.obj 1)).arity)) :
      ∃ (c : Edge (Sec.app (op ⦋0⦌) (nerveVertex N')) (col a))
        (d : Edge (Sec.app (op ⦋0⦌) (nerveVertex N)) (col a)),
        IsCocartesianLift q c (ρ (F.obj (M, N'.obj)) (eEquiv ⟨some r', a⟩)) ∧
        Nonempty (Edge.CompStruct e c d) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) := by
    let leg' : Edge (Sec.app (op ⦋0⦌) (nerveVertex N'))
        (Sec.app (op ⦋0⦌) (nerveVertex (pointedArrowFunctor.obj ⟨1⟩))) :=
      (nerve.edgeMk (smashLeg N' (some r'))).map Sec
    have hleg'_symm : SSet.yonedaEquiv.symm leg'.edge = nerveEdge (smashLeg N' (some r')) ≫ Sec :=
      (SSet.yonedaEquiv_symm_comp _ _).symm
    have hleg'_over : EdgeOver q leg' (F.map (CategoryTheory.Prod.mkHom (𝟙 M) (ρ N'.obj r'))) :=
      (symm_edge_comp_eq_nerveEdge_iff leg' _).1 (by rw [hleg'_symm, Category.assoc, hSec]; rfl)
    have hleg'_cc : IsCocartesianEdge q (SSet.yonedaEquiv.symm leg'.edge) :=
      hleg'_symm.symm ▸ hlegs N' (some r')
    obtain ⟨c, ⟨τ₁⟩⟩ := exists_compStruct leg' (ec a)
    have hc_lift : IsCocartesianLift q c (ρ (F.obj (M, N'.obj)) (eEquiv ⟨some r', a⟩)) := by
      rw [← smash_comp_ρ_eq F h action r' a]
      exact ⟨hleg'_over.comp τ₁ (hds.2 a).1,
        (isCocartesianEdge_iff_of_compStruct τ₁ hleg'_cc).1 (hds.2 a).2⟩
    -- Find the unique `r` with `u (some r) = some r'`, so `u ≫ smashLeg N' (some r') = smashLeg N (some r)`.
    obtain ⟨_ | r, hr, -⟩ := hu r'
    · exact absurd (u.hom.map_point.symm.trans hr) (Option.some_ne_none r').symm
    · have hu_leg : u ≫ smashLeg N' (some r') = smashLeg N (some r) := by
        refine pointedArity_hom_ext fun x ↦ Option.ext fun k ↦ ?_
        obtain rfl : k = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
        refine (comp_ρ_toFun_eq_some_iff u.hom r' ⟨(0 : Fin 1)⟩ x).trans ?_
        refine Iff.trans ⟨fun hx ↦ (hu r').unique hx hr, fun hx ↦ hx.symm ▸ hr⟩ ?_
        exact (comp_ρ_toFun_eq_some_iff (𝟙 N.obj) r ⟨(0 : Fin 1)⟩ x).symm
      let legN : Edge (Sec.app (op ⦋0⦌) (nerveVertex N))
          (Sec.app (op ⦋0⦌) (nerveVertex (pointedArrowFunctor.obj ⟨1⟩))) :=
        (nerve.edgeMk (smashLeg N (some r))).map Sec
      have hlegN_symm : SSet.yonedaEquiv.symm legN.edge = nerveEdge (smashLeg N (some r)) ≫ Sec :=
        (SSet.yonedaEquiv_symm_comp _ _).symm
      have hlegN_cc : IsCocartesianEdge q (SSet.yonedaEquiv.symm legN.edge) :=
        hlegN_symm.symm ▸ hlegs N (some r)
      obtain ⟨τ₀⟩ := ((nerve.nonempty_compStruct_iff u (smashLeg N' (some r'))
        (smashLeg N (some r))).2 hu_leg).map fun σ ↦ σ.map Sec
      obtain ⟨d, ⟨τ₂⟩⟩ := exists_compStruct legN (ec a)
      have hd_cc : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) :=
        (isCocartesianEdge_iff_of_compStruct τ₂ hlegN_cc).1 (hds.2 a).2
      have hcomp_eq : SSet.HomotopyCategory.homMk e ≫ SSet.HomotopyCategory.homMk c =
          SSet.HomotopyCategory.homMk d := by
        rw [← SSet.HomotopyCategory.homMk_comp_homMk τ₁, ← Category.assoc]
        have hτ0 : SSet.HomotopyCategory.homMk e ≫ SSet.HomotopyCategory.homMk leg' =
            SSet.HomotopyCategory.homMk legN :=
          SSet.HomotopyCategory.homMk_comp_homMk τ₀
        rw [hτ0, SSet.HomotopyCategory.homMk_comp_homMk τ₂]
      exact ⟨c, d, hc_lift, nonempty_compStruct_iff.2 hcomp_eq, hd_cc⟩
  -- Index by `t : ULift (Fin (F.obj (M, N'.obj)).arity)` via `eEquiv.symm t`.
  have hall (t : ULift.{u} (Fin (F.obj (M, N'.obj)).arity)) :
      ∃ (z : W _⦋0⦌) (c : Edge (Sec.app (op ⦋0⦌) (nerveVertex N')) z)
        (d : Edge (Sec.app (op ⦋0⦌) (nerveVertex N)) z),
        IsCocartesianLift q c (ρ (F.obj (M, N'.obj)) t) ∧
        Nonempty (Edge.CompStruct e c d) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) := by
    obtain ⟨⟨_ | r', a⟩, rfl⟩ := eEquiv.surjective t
    · exact (show Fin 0 from a.down.cast (congrArg FinitePointed.arity (smash_obj_zero F h M))).elim0
    · obtain ⟨c, d, hc, τ, hd⟩ := hstep r' a
      exact ⟨col a, c, d, hc, τ, hd⟩
  choose z c d hc τ hd using hall
  rw [← he_symm]
  exact (isCocartesianEdge_iff_forall_ρ hq.1 hq.2.1
    (isInert_smash F h action (𝟙 M) u.hom (fun i ↦ ⟨some i, rfl, fun _ hx ↦ hx⟩) hu)
    he_over hc (fun t ↦ (τ t).some)).2 hd

/-- **Case 1**: For any flat standard simplex `(Δⁿ)♭` over `N(Fin∗)`, the map
`(Δⁿ)♭ ⊗ (Δ¹)♭ ⟶ (Δⁿ)♭ ⊗ 𝔼₀♮` induces a weak homotopy equivalence on mapping spaces into every
marked ∞-operad `Z`. -/
theorem simplicialGeometricWeakEquivalences_precomp_smashPointedArrow_flatStdSimplex (n : ℕ)
    (B : MarkedOver inertEdges.{u}) (hB : B.obj.left = flat.obj Δ[n])
    {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences
      (precomp ((smashPointedArrow F h action).app B) Z) := by
  have hW_qc : Z.obj.left.obj.Quasicategory := hZ.choose
  have hq : IsInfinityOperad Z.obj.hom.hom := hZ.choose_spec.1
  have hZm : Z.obj.left.marked = {e | IsInertEdge Z.obj.hom.hom e} := hZ.choose_spec.2
  have iq : InnerFibration Z.obj.hom.hom :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have hq_catfib : categoricalFibrations Z.obj.hom.hom :=
    categoricalFibrations_of_isMarkedOperad hZ
  -- Identify `B.obj.left.obj` with `nerve (ULift (Fin (n + 1)))`.
  let eB : B.obj.left.obj ≅ Δ[n] := eqToIso (congrArg MarkedSSet.obj hB)
  let σ : (Δ[n] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := eB.inv ≫ B.obj.hom.hom
  let S : ULift.{u} (Fin (n + 1)) ⥤ FinitePointed.{u} :=
    ULift.orderIso.monotone.functor ⋙ SSet.yonedaEquiv σ
  have hS : (stdSimplex.isoNerve n).hom ≫ nerveMap S = σ := by
    apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ ?_
    change ((SSet.yonedaEquiv σ).map f) = 𝟙 _ ≫ ((SSet.yonedaEquiv σ).map f) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  let E_cat := ULift.{u} (Fin (n + 1)) × PointedArity.{u}
  let C_cat := ULift.{u} (Fin (n + 1)) × ULift.{u} (Fin 2)
  let G_fun : C_cat ⥤ E_cat := Functor.prod (𝟭 _) pointedArrowFunctor.{u}
  let Φ : E_cat ⥤ FinitePointed.{u} :=
    Functor.prod S (wideSubcategoryInclusion atMostOnePreimage.{u}) ⋙ F
  let v : nerve E_cat ⟶ FinitePointed.nerve.{u} := nerveMap Φ
  let F₁B := (smashRight F h action pointedArrowPreoperad.{u}).obj B
  let F₂B := (smashRight F h action (naturalPreoperad pointedOperadMap.{u})).obj B
  let ψE : F₂B.obj.left.obj ≅ nerve E_cat :=
    ((eB ≪≫ stdSimplex.isoNerve n) ⊗ᵢ Iso.refl _) ≪≫
      @asIso _ _ _ _ (nerveProdComparison (ULift.{u} (Fin (n + 1))) PointedArity.{u})
        (HigherToposTheory.isIso_nerveProdComparison _ _)
  let ψC : F₁B.obj.left.obj ≅ nerve C_cat :=
    ((eB ≪≫ stdSimplex.isoNerve n) ⊗ᵢ stdSimplex.isoNerve 1) ≪≫
      @asIso _ _ _ _ (nerveProdComparison (ULift.{u} (Fin (n + 1))) (ULift.{u} (Fin (1 + 1))))
        (HigherToposTheory.isIso_nerveProdComparison _ _)
  have hψE_hom : ψE.hom ≫ v = F₂B.obj.hom.hom := by
    have hnat : nerveProdComparison _ _ ≫
        nerveMap (Functor.prod S (wideSubcategoryInclusion atMostOnePreimage.{u})) =
        (nerveMap S ⊗ₘ pointedOperadMap) ≫ nerveProdComparison _ _ :=
      nerveProdComparison_naturality S (wideSubcategoryInclusion atMostOnePreimage.{u})
    change (((eB.hom ≫ (stdSimplex.isoNerve n).hom) ⊗ₘ 𝟙 E₀_obj.{u}) ≫ nerveProdComparison _ _) ≫
      nerveMap Φ = (B.obj.hom.hom ⊗ₘ (naturalPreoperad pointedOperadMap.{u}).obj.hom.hom) ≫
      nerveProdComparison _ _ ≫ nerveMap F
    rw [Category.assoc, show nerveMap Φ =
      nerveMap (Functor.prod S (wideSubcategoryInclusion atMostOnePreimage.{u})) ≫ nerveMap F from
      nerveMap_comp' _ _, ← Category.assoc (nerveProdComparison _ _), hnat]
    simp only [Category.assoc]
    rw [← Category.assoc _ (nerveMap S ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp,
      Category.assoc eB.hom, hS, Iso.hom_inv_id_assoc]
    rfl
  have hψC_comm : ψC.hom ≫ nerveMap G_fun =
      ((smashPointedArrow F h action).app B).hom.left.hom ≫ ψE.hom := by
    have hk : (stdSimplex.isoNerve 1).hom ≫ nerveMap pointedArrowFunctor.{u} =
        nerveEdge pointedArrow.{u} := by
      apply SSet.yonedaEquiv.injective
      refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    have hnat : nerveProdComparison _ _ ≫ nerveMap G_fun =
        (𝟙 _ ⊗ₘ nerveMap pointedArrowFunctor.{u}) ≫ nerveProdComparison _ _ := by
      simpa only [nerveMap_id'] using
        nerveProdComparison_naturality (𝟭 (ULift.{u} (Fin (n + 1)))) pointedArrowFunctor.{u}
    change (((eB.hom ≫ (stdSimplex.isoNerve n).hom) ⊗ₘ (stdSimplex.isoNerve 1).hom) ≫
      nerveProdComparison _ _) ≫ nerveMap G_fun =
      (B.obj.left.obj ◁ nerveEdge pointedArrow.{u}) ≫
      ((eB.hom ≫ (stdSimplex.isoNerve n).hom) ⊗ₘ 𝟙 E₀_obj.{u}) ≫ nerveProdComparison _ _
    rw [Category.assoc, hnat, ← Category.assoc _ (𝟙 _ ⊗ₘ _), tensorHom_comp_tensorHom,
      Category.comp_id, hk, ← Category.assoc (B.obj.left.obj ◁ _),
      whiskerLeft_comp_tensorHom, Category.comp_id]
  have hG_mono : Mono (nerveMap G_fun) := by
    have : G_fun.Faithful := ⟨fun {a b} {f g} hfg ↦
      Prod.ext (Prod.mk.inj hfg).1 (Subsingleton.elim _ _)⟩
    refine HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ ?_
    rintro ⟨k₁, ⟨i₁⟩⟩ ⟨k₂, ⟨i₂⟩⟩ h12
    obtain ⟨rfl, h12'⟩ := Prod.mk.inj h12
    have hn : (⟨FinitePointed.obj 0⟩ : PointedArity.{u}) ≠ ⟨FinitePointed.obj 1⟩ := fun heq ↦
      absurd (congrArg (fun N : PointedArity.{u} ↦ N.obj.arity) heq) (by decide)
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · exact absurd h12' hn
    · exact absurd h12'.symm hn
    · rfl
  -- Pull back `Z.obj.hom.hom` along `v : nerve E_cat ⟶ N(Fin∗)`.
  let sq := IsPullback.of_hasPullback Z.obj.hom.hom v
  let T := pullback Z.obj.hom.hom v
  let kT : T ⟶ Z.obj.left.obj := pullback.fst Z.obj.hom.hom v
  let pT : T ⟶ nerve E_cat := pullback.snd Z.obj.hom.hom v
  have hpT_catfib : categoricalFibrations pT :=
    MorphismProperty.of_isPullback sq hq_catfib
  have ipT : InnerFibration pT :=
    ((quasicategoryIsofibrations_iff pT).1
      (categoricalFibrations_le_quasicategoryIsofibrations pT hpT_catfib)).1
  have hT_qc : T.Quasicategory := quasicategory_of_innerFibration pT
  have ipTid : InnerFibration (pT ≫ 𝟙 (nerve E_cat)) := by
    rw [Category.comp_id]; exact ipT
  -- Define the leg family on `E_cat`.
  let J_fam (x : E_cat) : Type u := Option (ULift.{u} (Fin x.2.obj.arity))
  let c_fam (x : E_cat) (j : J_fam x) : C_cat := (x.1, smashLegTarget x.2 j)
  let f_fam (x : E_cat) (j : J_fam x) : x ⟶ G_fun.obj (c_fam x j) :=
    CategoryTheory.Prod.mkHom (𝟙 x.1) (smashLeg x.2 j)
  have hf_fam (x : E_cat) (d : C_cat) (g : x ⟶ G_fun.obj d) :
      ∃! y : Σ j, (c_fam x j ⟶ d), f_fam x y.1 ≫ G_fun.map y.2 = g := by
    obtain ⟨⟨j, w⟩, hw, hu⟩ := existsUnique_smashLeg_comp x.2 d.2 g.2
    refine ⟨⟨j, CategoryTheory.Prod.mkHom g.1 w⟩, Prod.ext (Category.id_comp _) hw, ?_⟩
    rintro ⟨j', ⟨u₁, u₂⟩⟩ hju
    have hu₁ : u₁ = g.1 := (Category.id_comp u₁).symm.trans (congrArg Prod.fst hju)
    have hju₂ := hu ⟨j', u₂⟩ (congrArg Prod.snd hju)
    cases hju₂
    subst hu₁
    rfl
  have hG_fam (d : C_cat) :
      ∃ (j : J_fam (G_fun.obj d)) (g : c_fam _ j ⟶ d), IsIso g ∧ f_fam _ j ≫ G_fun.map g = 𝟙 _ := by
    obtain ⟨j, g, hg, hfg⟩ := exists_smashLeg_comp_eq_id d.2
    have : IsIso (CategoryTheory.Prod.mkHom (𝟙 d.1) g : c_fam (G_fun.obj d) j ⟶ d) := by
      let gi : d ⟶ c_fam (G_fun.obj d) j := CategoryTheory.Prod.mkHom (𝟙 d.1) (inv g)
      exact ⟨⟨gi, Prod.ext (Category.id_comp _) (IsIso.hom_inv_id g),
        Prod.ext (Category.id_comp _) (IsIso.inv_hom_id g)⟩⟩
    exact ⟨j, CategoryTheory.Prod.mkHom (𝟙 d.1) g, this, Prod.ext (Category.id_comp _) hfg⟩
  have hΦ_f (x : E_cat) (j : J_fam x) :
      Φ.map (f_fam x j) = F.map (CategoryTheory.Prod.mkHom (𝟙 (S.obj x.1)) (smashLeg x.2 j).hom) := by
    change F.map (CategoryTheory.Prod.mkHom (S.map (𝟙 x.1)) (smashLeg x.2 j).hom) = _
    rw [S.map_id]
  -- Relative limit property on `T`.
  have hlim_fam (x : E_cat) (c : simplicialLeftCone (nerve (Discrete (J_fam x))) ⟶ T)
      (hc : ∀ j, (discreteConeLeg j ≫ c) ≫ pT = nerveEdge (f_fam x j))
      (hcc : ∀ j, IsCocartesianEdge (pT ≫ 𝟙 _) (discreteConeLeg j ≫ c)) :
      IsRelativeLimitDiagram pT c := by
    refine isRelativeLimitDiagram_of_isPullback sq ?_
    let sx := SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c ≫ kT)
    have hsx : simplicialLeftConePoint.app _ ≫ c ≫ kT = SSet.const sx :=
      (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
    have hleg_q (j : J_fam x) :
        (discreteConeLeg j ≫ c ≫ kT) ≫ Z.obj.hom.hom =
          nerveEdge (F.map (CategoryTheory.Prod.mkHom (𝟙 (S.obj x.1)) (smashLeg x.2 j).hom)) := by
      rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc c pT v,
        ← Category.assoc (discreteConeLeg j) (c ≫ pT) v, ← Category.assoc (discreteConeLeg j) c pT,
        hc j, nerveEdge_comp_nerveMap, hΦ_f]; rfl
    have hleg_inert (j : J_fam x) : IsInertEdge Z.obj.hom.hom (discreteConeLeg j ≫ c ≫ kT) := by
      have hi : IsInert (F.map (CategoryTheory.Prod.mkHom (𝟙 (S.obj x.1)) (smashLeg x.2 j).hom)) :=
        isInert_smash F h action (𝟙 (S.obj x.1)) (smashLeg x.2 j).hom
          (fun i ↦ ⟨some i, rfl, fun _ hx ↦ hx⟩) (isInert_smashLeg x.2 j)
      refine ⟨⟨_, _, _, hleg_q j, hi⟩, ?_⟩
      rw [← Category.assoc]
      refine (isCocartesianEdge_pullback_iff_of_isInert sq hq.1 hi ?_).1 ?_
      · rw [← Category.assoc, hc j, nerveEdge_comp_nerveMap, hΦ_f]; rfl
      · simpa only [Category.comp_id] using hcc j
    have hsx_over : Z.obj.hom.hom.app (op ⦋0⦌) sx = ComposableArrows.mk₀ (F.obj (S.obj x.1, x.2.obj)) := by
      have h0 : stdSimplex.δ 1 ≫ discreteConeLeg none ≫ c ≫ kT = SSet.const sx :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ c ≫ kT) (δ_one_discreteConeLeg _)).trans hsx)
      have h1 := congrArg (stdSimplex.δ 1 ≫ ·) (hleg_q none)
      rw [δ_one_nerveEdge, ← Category.assoc, h0, SSet.const_comp] at h1
      exact const_vertex_injective h1
    exact Operad.isRelativeLimitDiagram_of_isInertEdge hq.1 hq.2.1
      (smashLegEquiv F h (S.obj x.1) x.2) (smashLeg_toFun_smashLegEquiv F h action (S.obj x.1) x.2)
      hsx_over hsx hleg_inert hleg_q
  -- Existence of cones in `T`.
  have hex_fam (x : E_cat) (z : J_fam x → T _⦋0⦌)
      (hz : ∀ j, pT.app (op ⦋0⦌) (z j) = nerveVertex (G_fun.obj (c_fam x j))) :
      ∃ (w : T _⦋0⦌) (g : J_fam x → ((Δ[1] : SSet.{u}) ⟶ T)),
        pT.app (op ⦋0⦌) w = nerveVertex x ∧
          ∀ j, stdSimplex.δ 1 ≫ g j = SSet.const w ∧
            stdSimplex.δ 0 ≫ g j = SSet.const (z j) ∧
            g j ≫ pT = nerveEdge (f_fam x j) ∧
            IsCocartesianEdge (pT ≫ 𝟙 _) (g j) := by
    have hzW (j : J_fam x) : Z.obj.hom.hom.app (op ⦋0⦌) (kT.app (op ⦋0⦌) (z j)) =
        ComposableArrows.mk₀ (F.obj (S.obj x.1, (pointedArrowFunctor.obj (smashLegTarget x.2 j)).obj)) := by
      have hwj := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) (z j)
      change Z.obj.hom.hom.app (op ⦋0⦌) (kT.app (op ⦋0⦌) (z j)) =
        v.app (op ⦋0⦌) (pT.app (op ⦋0⦌) (z j)) at hwj
      rw [hwj, hz j]
      exact ComposableArrows.ext₀ rfl
    obtain ⟨wW, gW, hwW, hgW⟩ := exists_smashLeg_cone F h action hq (S.obj x.1) x.2
      (fun j ↦ kT.app (op ⦋0⦌) (z j)) hzW
    have hw_compat : (SSet.const wW : (Δ[0] : SSet.{u}) ⟶ Z.obj.left.obj) ≫ Z.obj.hom.hom =
        SSet.const (nerveVertex x) ≫ v := by
      rw [SSet.const_comp, SSet.const_comp, hwW]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    let w : T _⦋0⦌ := SSet.yonedaEquiv (sq.lift (SSet.const wW) (SSet.const (nerveVertex x)) hw_compat)
    have hw_const : SSet.const w = sq.lift (SSet.const wW) (SSet.const (nerveVertex x)) hw_compat :=
      (SSet.yonedaEquiv_symm_zero w).symm.trans (Equiv.symm_apply_apply _ _)
    have hg_compat (j : J_fam x) : gW j ≫ Z.obj.hom.hom = nerveEdge (f_fam x j) ≫ v := by
      rw [(hgW j).2.2.1, ← hΦ_f, nerveEdge_comp_nerveMap]; rfl
    let g (j : J_fam x) : (Δ[1] : SSet.{u}) ⟶ T := sq.lift (gW j) (nerveEdge (f_fam x j)) (hg_compat j)
    refine ⟨w, g, ?_, fun j ↦ ⟨?_, ?_, sq.lift_snd _ _ _, ?_⟩⟩
    · have := congrArg (· ≫ pT) hw_const
      rw [SSet.const_comp, sq.lift_snd] at this
      exact const_vertex_injective this
    · refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, sq.lift_fst, (hgW j).1, hw_const, sq.lift_fst]
      · rw [Category.assoc, sq.lift_snd, δ_one_nerveEdge, hw_const, sq.lift_snd]
    · refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, sq.lift_fst, (hgW j).2.1, SSet.const_comp]
      · rw [Category.assoc, sq.lift_snd, δ_zero_nerveEdge, SSet.const_comp, hz j]
    · rw [Category.comp_id]
      exact HigherToposTheory.isCocartesianEdge_of_isPullback sq (g j)
        ((sq.lift_fst _ _ _).symm ▸ (hgW j).2.2.2)
  -- Define the vertex property `Q_E` on sections `nerve E_cat ⟶ T`.
  let Q_E (Sec : nerve E_cat ⟶ T) : Prop :=
    ∀ x j, IsCocartesianEdge (pT ≫ 𝟙 _) (nerveEdge (f_fam x j) ≫ Sec)
  let Q_B (G : F₂B.obj.left.obj ⟶ Z.obj.left.obj) : Prop :=
    ∀ a ∈ F₂B.obj.left.marked, a ≫ G ∈ Z.obj.left.marked
  -- Show `Q_E` corresponds to `Q_B` under `ψE` and `sq`.
  have hQ_equiv (Sec : nerve E_cat ⟶ T) (hSec : Sec ≫ pT = 𝟙 _) :
      Q_E Sec ↔ Q_B (ψE.hom ≫ Sec ≫ kT) := by
    have hSec_v : Sec ≫ kT ≫ Z.obj.hom.hom = v := by
      rw [sq.w, ← Category.assoc, hSec, Category.id_comp]
    constructor
    · intro hE a ha
      rw [hZm]
      let a' : (Δ[1] : SSet.{u}) ⟶ B.obj.left.obj ⊗ E₀_obj.{u} := a
      obtain ⟨haB, haE⟩ := ha
      -- `a' ≫ fst` is degenerate in `B` (since `B` is flat), so `a ≫ ψE.hom` has constant first coord!
      have haB_deg : ∃ b : B.obj.left.obj _⦋0⦌, a' ≫ fst _ _ = SSet.const b := by
        have heq_m : ∀ e ∈ B.obj.left.marked, ∃ x : B.obj.left.obj _⦋0⦌, SSet.const x = e := by
          rw [hB]; exact fun _ h ↦ h
        obtain ⟨b, hb⟩ := heq_m _ haB
        exact ⟨b, hb.symm⟩
      obtain ⟨b, hb⟩ := haB_deg
      -- `a' ≫ snd` is an inert edge of `𝔼₀`, hence `nerveEdge u` for an inert `u` in `PointedArity`.
      have haE_inert : IsInertEdge pointedOperadMap (a' ≫ snd _ _) :=
        (Set.ext_iff.1 (marked_naturalPreoperad pointedOperadMap) _).1 haE
      obtain ⟨M₁, M₂, g, hg, hgi⟩ := haE_inert.1
      let sE : ComposableArrows PointedArity.{u} 1 := SSet.yonedaEquiv (a' ≫ snd _ _)
      have hsE : a' ≫ snd _ _ = nerveEdge sE.hom := eq_nerveEdge_of_edge (a' ≫ snd _ _)
      have hu_inert : IsInert sE.hom.hom := by
        have h1 : nerveEdge sE.hom.hom = nerveEdge g := by
          change nerveEdge ((wideSubcategoryInclusion atMostOnePreimage.{u}).map sE.hom) = nerveEdge g
          rw [← nerveEdge_comp_nerveMap (wideSubcategoryInclusion atMostOnePreimage.{u}) sE.hom,
            ← hsE]
          exact hg
        have h2 : CategoryTheory.Arrow.mk sE.hom.hom = CategoryTheory.Arrow.mk g :=
          ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective h1)
        have key (arr : CategoryTheory.Arrow FinitePointed.{u})
            (harr : CategoryTheory.Arrow.mk g = arr) : IsInert arr.hom :=
          harr ▸ hgi
        exact key _ h2.symm
      -- Identify `a ≫ ψE.hom` as `nerveEdge (𝟙 m, sE.hom)` for `m : ULift (Fin (n + 1))`.
      let m : ULift.{u} (Fin (n + 1)) :=
        nerveEquiv (((eB.hom ≫ (stdSimplex.isoNerve n).hom).app (op ⦋0⦌)) b)
      have hbm : SSet.const b ≫ eB.hom ≫ (stdSimplex.isoNerve n).hom =
          nerveEdge (𝟙 m) := by
        rw [SSet.const_comp, nerveEdge_id_eq]
        exact congrArg SSet.const (nerveEquiv.symm_apply_apply _).symm
      have ha_ψ : a ≫ ψE.hom = nerveEdge ((𝟙 m, sE.hom) : (m, sE.obj 0) ⟶ (m, sE.obj 1)) := by
        have h1 : a' ≫ ((eB.hom ≫ (stdSimplex.isoNerve n).hom) ⊗ₘ 𝟙 E₀_obj.{u}) =
            lift (nerveEdge (𝟙 m)) (nerveEdge sE.hom) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, tensorHom_fst, ← Category.assoc, hb, hbm, lift_fst]
          · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd]; exact hsE
        change a' ≫ (((eB.hom ≫ (stdSimplex.isoNerve n).hom) ⊗ₘ 𝟙 E₀_obj.{u}) ≫ nerveProdComparison _ _) = _
        rw [← Category.assoc, h1]
        apply nerve_prod_hom_ext
        · rw [Category.assoc, nerveProdComparison_comp_nerveMap_fst, lift_fst,
            nerveEdge_comp_nerveMap]; rfl
        · rw [Category.assoc, nerveProdComparison_comp_nerveMap_snd, lift_snd,
            nerveEdge_comp_nerveMap]; rfl
      rw [← Category.assoc a ψE.hom (Sec ≫ kT), ha_ψ]
      -- Restrict `Sec ≫ kT` to `{m} × PointedArity` and apply `isCocartesianEdge_smash_of_legs`.
      let incl_m : PointedArity.{u} ⥤ E_cat :=
        { obj := fun N ↦ (m, N)
          map := fun u ↦ (𝟙 m, u) }
      have hne : nerveEdge ((𝟙 m, sE.hom) : (m, sE.obj 0) ⟶ (m, sE.obj 1)) =
          nerveEdge sE.hom ≫ nerveMap incl_m := (nerveEdge_comp_nerveMap incl_m sE.hom).symm
      rw [hne, Category.assoc]
      have hcomp_q (N₁ N₂ : PointedArity.{u}) (u : N₁ ⟶ N₂) :
          nerveEdge u ≫ (nerveMap incl_m ≫ Sec ≫ kT) ≫ Z.obj.hom.hom =
            nerveEdge (F.map (CategoryTheory.Prod.mkHom (𝟙 (S.obj m)) u.hom)) := by
        rw [Category.assoc, Category.assoc, hSec_v, ← Category.assoc, nerveEdge_comp_nerveMap,
          nerveEdge_comp_nerveMap]
        change nerveEdge (F.map (CategoryTheory.Prod.mkHom (S.map (𝟙 m)) u.hom)) = _
        rw [S.map_id]
      refine ⟨⟨_, _, _, hcomp_q _ _ sE.hom,
        isInert_smash F h action (𝟙 (S.obj m)) sE.hom.hom
          (fun i ↦ ⟨some i, rfl, fun _ hx ↦ hx⟩) hu_inert⟩, ?_⟩
      refine isCocartesianEdge_smash_of_legs F h action hq (nerveMap incl_m ≫ Sec ≫ kT)
        hcomp_q (fun N j ↦ ?_) sE.hom hu_inert
      rw [← Category.assoc, nerveEdge_comp_nerveMap, ← Category.assoc]
      refine (isCocartesianEdge_pullback_iff_of_isInert sq hq.1
        (isInert_smash F h action (𝟙 (S.obj m)) (smashLeg N j).hom
          (fun i ↦ ⟨some i, rfl, fun _ hx ↦ hx⟩) (isInert_smashLeg N j)) ?_).1 ?_
      · rw [Category.assoc, ← Category.assoc Sec, hSec, Category.id_comp, nerveEdge_comp_nerveMap]
        exact congrArg nerveEdge (hΦ_f (m, N) j)
      · simpa only [Category.comp_id] using hE (m, N) j
    · intro hB_prop x j
      rw [Category.comp_id]
      refine HigherToposTheory.isCocartesianEdge_of_isPullback sq _ ?_
      let a : (Δ[1] : SSet.{u}) ⟶ F₂B.obj.left.obj :=
        nerveEdge (f_fam x j) ≫ ψE.inv
      let a' : (Δ[1] : SSet.{u}) ⟶ B.obj.left.obj ⊗ E₀_obj.{u} := a
      have ha_marked : a ∈ F₂B.obj.left.marked := by
        refine ⟨?_, ?_⟩
        · -- First projection of `a'` is constant at `x.1` in `B`.
          have hfst : a' ≫ fst _ _ = SSet.const ((eB.inv.app (op ⦋0⦌))
              ((stdSimplex.isoNerve n).inv.app (op ⦋0⦌) (nerveVertex x.1))) := by
            have h1 : a' ≫ fst _ _ ≫ eB.hom ≫ (stdSimplex.isoNerve n).hom =
                nerveEdge (𝟙 x.1) := by
              let fstE : F₂B.obj.left.obj ⟶ nerve (ULift.{u} (Fin (n + 1))) :=
                fst B.obj.left.obj E₀_obj.{u} ≫ eB.hom ≫ (stdSimplex.isoNerve n).hom
              have hcomp : ψE.inv ≫ fstE = nerveMap (CategoryTheory.Prod.fst _ _) := by
                rw [Iso.inv_comp_eq]
                change fst B.obj.left.obj E₀_obj.{u} ≫ eB.hom ≫ (stdSimplex.isoNerve n).hom =
                  (((eB.hom ≫ (stdSimplex.isoNerve n).hom) ⊗ₘ 𝟙 E₀_obj.{u}) ≫
                    nerveProdComparison _ _) ≫ nerveMap (CategoryTheory.Prod.fst _ _)
                rw [Category.assoc, nerveProdComparison_comp_nerveMap_fst, tensorHom_fst]
              have h2 : nerveEdge (f_fam x j) ≫ nerveMap (CategoryTheory.Prod.fst _ _) =
                  nerveEdge (𝟙 x.1) :=
                nerveEdge_comp_nerveMap (CategoryTheory.Prod.fst _ _) (f_fam x j)
              exact (Category.assoc _ _ _).trans ((congrArg (nerveEdge (f_fam x j) ≫ ·) hcomp).trans h2)
            rw [nerveEdge_id_eq] at h1
            have h2 := congrArg (· ≫ (stdSimplex.isoNerve n).inv ≫ eB.inv) h1
            simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h2
            change _ = SSet.const ((eB.inv.app (op ⦋0⦌))
              ((stdSimplex.isoNerve n).inv.app (op ⦋0⦌) (nerveVertex x.1)))
            rw [h2]
            change (SSet.const (nerveVertex x.1) : (Δ[1] : SSet.{u}) ⟶ _) ≫
              (stdSimplex.isoNerve n).inv ≫ eB.inv = _
            rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
          change a' ≫ fst _ _ ∈ B.obj.left.marked
          rw [hfst]
          exact MarkedSSet.const_mem _ _
        · -- Second projection of `a'` is `nerveEdge (smashLeg x.2 j)`, which is inert in `𝔼₀`.
          have hsnd : a' ≫ snd _ _ = nerveEdge (smashLeg x.2 j) := by
            let sndE : F₂B.obj.left.obj ⟶ E₀_obj.{u} := snd B.obj.left.obj E₀_obj.{u}
            have hcomp : ψE.inv ≫ sndE = nerveMap (CategoryTheory.Prod.snd _ _) := by
              rw [Iso.inv_comp_eq]
              change snd B.obj.left.obj E₀_obj.{u} =
                (((eB.hom ≫ (stdSimplex.isoNerve n).hom) ⊗ₘ 𝟙 E₀_obj.{u}) ≫
                  nerveProdComparison _ _) ≫ nerveMap (CategoryTheory.Prod.snd _ _)
              rw [Category.assoc, nerveProdComparison_comp_nerveMap_snd, tensorHom_snd,
                Category.comp_id]
            have h2 : nerveEdge (f_fam x j) ≫ nerveMap (CategoryTheory.Prod.snd _ _) =
                nerveEdge (smashLeg x.2 j) :=
              nerveEdge_comp_nerveMap (CategoryTheory.Prod.snd _ _) (f_fam x j)
            exact (Category.assoc _ _ _).trans ((congrArg (nerveEdge (f_fam x j) ≫ ·) hcomp).trans h2)
          change a' ≫ snd _ _ ∈ (naturalPreoperad pointedOperadMap.{u}).obj.left.marked
          rw [hsnd, marked_naturalPreoperad]
          have hE := isInfinityOperad_atMostOnePreimage.{u}
          obtain ⟨M', e', he'⟩ := hE.1 _ _ (smashLeg x.2 j).hom (isInert_smashLeg x.2 j)
            (nerveVertex x.2) (ComposableArrows.ext₀ rfl)
          have hmono : Mono pointedOperadMap.{u} :=
            HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ fun M₁ M₂ heq ↦ by
              cases M₁; cases M₂; exact congrArg _ heq
          have heq' : SSet.yonedaEquiv.symm e'.edge = nerveEdge (smashLeg x.2 j) := by
            rw [← cancel_mono pointedOperadMap, nerveEdge_comp_nerveMap]
            exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 he'.1
          exact ⟨⟨_, _, _, nerveEdge_comp_nerveMap _ _, isInert_smashLeg x.2 j⟩, heq' ▸ he'.2⟩
      have hres := hB_prop a ha_marked
      rw [hZm] at hres
      have hsimp : a ≫ ψE.hom ≫ Sec ≫ kT = (nerveEdge (f_fam x j) ≫ Sec) ≫ kT := by
        simp [a, Category.assoc]
      rw [← hsimp]
      exact hres.2
  -- Build the restriction map `R` on sections of `pT` and show it is a trivial Kan fibration.
  obtain ⟨d_pre, hd_pre, hd_catfib⟩ :=
    exists_overMappingSpace_precomp (p := pT) (nerveMap G_fun) (Category.comp_id _)
  let R := (mapsOverSubcomplex (𝟙 _) pT Q_E).ι ≫ d_pre
  have hR : R ≫ pullback.fst ((ihom _).map pT) (functionSpaceDiagramPoint (nerveMap G_fun)) =
      mapsOverInclusion (𝟙 _) pT Q_E ≫ (pre (nerveMap G_fun)).app T :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hd_pre).trans (Category.assoc _ _ _).symm)
  have hR_cateq : categoricalEquivalences R :=
    categoricalEquivalences_restriction_nerveMap hpT_catfib (v := 𝟙 _) G_fun
      f_fam hf_fam hG_fam hlim_fam hex_fam (fun _ _ ↦ Iff.rfl) hR
  have : InnerFibration (Over.mk pT).hom := ipT
  have : (Over.mk pT).left.Quasicategory := hT_qc
  have : InnerFibration (Over.mk Z.obj.hom.hom).hom := iq
  have hQ_closed : ObjectProperty.IsClosedUnderIsomorphisms
      (fun F : (overMappingSpace (Over.mk (𝟙 (nerve E_cat))) (Over.mk pT)).HomotopyCategory ↦
        Q_E (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left) := by
    refine ⟨fun {A₁ A₂} iso hA₁ x j ↦ ?_⟩
    have : (overMappingSpace (Over.mk (𝟙 (nerve E_cat))) (Over.mk pT)).Quasicategory :=
      HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
    obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv A₁)
      (G := HomotopyCategory.objEquiv A₂) iso
    exact (isCocartesianEdge_comp_iff_of_homotopy (q := pT ≫ 𝟙 _) H hH (nerveEdge (f_fam x j))).1
      (hA₁ x j)
  have hR_catfib : categoricalFibrations R := by
    have : (overMappingSpace (Over.mk (𝟙 (nerve E_cat))) (Over.mk pT)).Quasicategory :=
      HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
    exact categoricalFibrations.comp_mem _ _
      (HigherToposTheory.categoricalFibrations_fullSubcategory_ι _) (hd_catfib hG_mono hpT_catfib)
  have hR_triv : trivialKanFibrations R := by
    rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms,
      ← SSet.categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨hR_catfib, hR_cateq⟩
  -- Transport `R` along `ψE`, `ψC`, and `sq` to apply `IsMarkedOperad.simplicialGeometricWeakEquivalences_precomp`.
  let a_B : F₂B.obj.left.obj ⟶ FinitePointed.nerve.{u} := F₂B.obj.hom.hom
  let Q_E' (H : nerve E_cat ⟶ Z.obj.left.obj) : Prop := Q_B (ψE.hom ≫ H)
  obtain ⟨e₁, he₁⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq (Category.id_comp v)
    (Q := Q_E) (Q' := Q_E') hQ_equiv
  obtain ⟨e₂, he₂⟩ := exists_overMappingSpace_iso_of_isPullback sq (a := nerveMap G_fun) rfl
  have hQ_B_iso : ∃ e₀ : (mapsOverSubcomplex a_B Z.obj.hom.hom Q_B : SSet.{u}) ≅
      (mapsOverSubcomplex v Z.obj.hom.hom Q_E' : SSet.{u}),
      e₀.hom ≫ mapsOverInclusion v Z.obj.hom.hom Q_E' =
        mapsOverInclusion a_B Z.obj.hom.hom Q_B ≫ (pre ψE.inv).app Z.obj.left.obj := by
    have hψinv : ψE.inv ≫ a_B = v := by
      dsimp only [a_B]
      rw [← hψE_hom, Iso.inv_hom_id_assoc]
    obtain ⟨f₁, hf₁⟩ := exists_comp_mapsOverInclusion (a := v) (p := Z.obj.hom.hom) (Q := Q_E')
      (mapsOverInclusion a_B Z.obj.hom.hom Q_B ≫ (pre ψE.inv).app Z.obj.left.obj)
      (by
        rw [Category.assoc, ← (pre ψE.inv).naturality Z.obj.hom.hom,
          mapsOverInclusion_comp_map_assoc]
        congr 1
        apply SSet.yonedaEquiv.injective
        change ((pre ψE.inv).app FinitePointed.nerve.{u}).app (op ⦋0⦌)
            (functionSpaceVertexEquiv _ _ a_B) =
          functionSpaceVertexEquiv _ _ v
        rw [functionSpaceVertexEquiv_pre, hψinv])
      (fun t ↦ by
        obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv _ _).surjective
          ((mapsOverInclusion a_B Z.obj.hom.hom Q_B).app (op ⦋0⦌) t)
        have hgt := prop_of_mapsOverSubcomplex t
        rw [← hg, Equiv.symm_apply_apply] at hgt
        have hpre : (functionSpaceVertexEquiv _ _).symm
            (((mapsOverInclusion a_B Z.obj.hom.hom Q_B ≫ (pre ψE.inv).app Z.obj.left.obj).app (op ⦋0⦌)) t) =
            ψE.inv ≫ g := by
          rw [Equiv.symm_apply_eq]
          exact (congrArg (((pre ψE.inv).app Z.obj.left.obj).app (op ⦋0⦌)) hg.symm).trans
            (functionSpaceVertexEquiv_pre ψE.inv g)
        rw [hpre]
        change Q_B (ψE.hom ≫ ψE.inv ≫ g)
        rw [Iso.hom_inv_id_assoc]
        exact hgt)
    obtain ⟨f₂, hf₂⟩ := exists_comp_mapsOverInclusion
      (a := a_B) (p := Z.obj.hom.hom) (Q := Q_B)
      (mapsOverInclusion v Z.obj.hom.hom Q_E' ≫ (pre ψE.hom).app Z.obj.left.obj)
      (by
        rw [Category.assoc, ← (pre ψE.hom).naturality Z.obj.hom.hom,
          mapsOverInclusion_comp_map_assoc]
        congr 1
        apply SSet.yonedaEquiv.injective
        change ((pre ψE.hom).app FinitePointed.nerve.{u}).app (op ⦋0⦌)
            (functionSpaceVertexEquiv _ _ v) =
          functionSpaceVertexEquiv _ _ a_B
        rw [functionSpaceVertexEquiv_pre, hψE_hom])
      (fun t ↦ by
        obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv _ _).surjective
          ((mapsOverInclusion v Z.obj.hom.hom Q_E').app (op ⦋0⦌) t)
        have hgt := prop_of_mapsOverSubcomplex t
        rw [← hg, Equiv.symm_apply_apply] at hgt
        have hpre : (functionSpaceVertexEquiv _ _).symm
            (((mapsOverInclusion v Z.obj.hom.hom Q_E' ≫ (pre ψE.hom).app Z.obj.left.obj).app (op ⦋0⦌)) t) =
            ψE.hom ≫ g := by
          rw [Equiv.symm_apply_eq]
          exact (congrArg (((pre ψE.hom).app Z.obj.left.obj).app (op ⦋0⦌)) hg.symm).trans
            (functionSpaceVertexEquiv_pre ψE.hom g)
        rw [hpre]
        exact hgt)
    refine ⟨⟨f₁, f₂, ?_, ?_⟩, hf₁⟩
    · have := mono_overMappingSpace_fst a_B Z.obj.hom.hom
      have : Mono (mapsOverInclusion a_B Z.obj.hom.hom Q_B) := by
        dsimp only [mapsOverInclusion]; exact mono_comp _ _
      rw [← cancel_mono (mapsOverInclusion a_B Z.obj.hom.hom Q_B), Category.assoc, hf₂,
        reassoc_of% hf₁, ← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, Category.id_comp]
      rfl
    · have := mono_overMappingSpace_fst v Z.obj.hom.hom
      have : Mono (mapsOverInclusion v Z.obj.hom.hom Q_E') := by
        dsimp only [mapsOverInclusion]; exact mono_comp _ _
      rw [← cancel_mono (mapsOverInclusion v Z.obj.hom.hom Q_E'), Category.assoc, hf₁,
        reassoc_of% hf₂, ← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, Category.id_comp]
      rfl
  obtain ⟨e₀, he₀⟩ := hQ_B_iso
  let E_map := e₀.hom ≫ e₁.inv ≫ R ≫ e₂.hom
  let m_map : pullback ((ihom (nerve C_cat)).map Z.obj.hom.hom)
      (functionSpaceDiagramPoint (nerveMap G_fun ≫ v)) ⟶ (ihom F₁B.obj.left.obj).obj Z.obj.left.obj :=
    pullback.fst ((ihom (nerve C_cat)).map Z.obj.hom.hom)
      (functionSpaceDiagramPoint (nerveMap G_fun ≫ v)) ≫ (pre ψC.hom).app Z.obj.left.obj
  have : Mono m_map := mono_overMappingSpace_fst_pre (a := nerveMap G_fun ≫ v)
    (p := Z.obj.hom.hom) ψC
  have hD_qc : (pullback ((ihom (nerve C_cat)).map Z.obj.hom.hom)
      (functionSpaceDiagramPoint (nerveMap G_fun ≫ v))).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration
      Z.obj.hom.hom (nerveMap G_fun ≫ v)
  have hE_eq : E_map ≫ m_map =
      mapsOverInclusion a_B Z.obj.hom.hom Q_B ≫
        (pre ((smashPointedArrow F h action).app B).hom.left.hom).app Z.obj.left.obj := by
    have he₁' : e₁.inv ≫ mapsOverInclusion (𝟙 _) pT Q_E ≫ (ihom _).map kT =
        mapsOverInclusion v Z.obj.hom.hom Q_E' := by
      rw [← he₁, Iso.inv_hom_id_assoc]
    have hstep1 : R ≫ e₂.hom ≫ pullback.fst ((ihom (nerve C_cat)).map Z.obj.hom.hom)
        (functionSpaceDiagramPoint (nerveMap G_fun ≫ v)) =
        mapsOverInclusion (𝟙 _) pT Q_E ≫ (ihom _).map kT ≫ (pre (nerveMap G_fun)).app Z.obj.left.obj := by
      rw [he₂, ← Category.assoc R, hR, Category.assoc, ← (pre (nerveMap G_fun)).naturality kT]
    calc E_map ≫ m_map
      _ = e₀.hom ≫ e₁.inv ≫ (R ≫ e₂.hom ≫ pullback.fst ((ihom (nerve C_cat)).map Z.obj.hom.hom)
            (functionSpaceDiagramPoint (nerveMap G_fun ≫ v))) ≫
            (pre ψC.hom).app Z.obj.left.obj := by
            simp only [E_map, m_map, Category.assoc]
      _ = e₀.hom ≫ (e₁.inv ≫ mapsOverInclusion (𝟙 _) pT Q_E ≫ (ihom _).map kT) ≫
            (pre (nerveMap G_fun)).app Z.obj.left.obj ≫ (pre ψC.hom).app Z.obj.left.obj := by
            rw [hstep1]; simp only [Category.assoc]
      _ = (e₀.hom ≫ mapsOverInclusion v Z.obj.hom.hom Q_E') ≫
            (pre (ψC.hom ≫ nerveMap G_fun)).app Z.obj.left.obj := by
            rw [he₁', ← NatTrans.comp_app, ← pre_map]; simp only [Category.assoc]
      _ = mapsOverInclusion a_B Z.obj.hom.hom Q_B ≫
            (pre (ψC.hom ≫ nerveMap G_fun ≫ ψE.inv)).app Z.obj.left.obj := by
            rw [he₀, Category.assoc, ← NatTrans.comp_app, ← pre_map, Category.assoc]
      _ = mapsOverInclusion a_B Z.obj.hom.hom Q_B ≫
            (pre ((smashPointedArrow F h action).app B).hom.left.hom).app Z.obj.left.obj := by
            rw [← Category.assoc ψC.hom, hψC_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hE_triv : trivialKanFibrations E_map := by
    rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hR_triv ⊢
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _)
      (MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _)
        (MorphismProperty.comp_mem _ _ _ hR_triv (MorphismProperty.rlp_of_isIso _ _)))
  refine hZ.simplicialGeometricWeakEquivalences_precomp ((smashPointedArrow F h action).app B)
    (Q := Q_B) (fun _ _ ↦ Iff.rfl) m_map (fun {K} g ↦ ?_) hE_eq hE_triv
  refine (exists_comp_overMappingSpace_fst_pre_iff ψC g).trans (Eq.congr_right (congrArg _ ?_))
  rw [← Category.assoc, hψC_comm, Category.assoc, hψE_hom]
  exact congrArg MarkedSSet.Hom.hom (Over.w ((smashPointedArrow F h action).app B).hom)

end FlatSimplex

/-! ### Case 2: Sharp 1-simplex `(Δ¹)♯` -/

section SharpArrow

omit F h action in
private theorem δ_comp_σ_const_zero :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.yonedaEquiv.injective
  apply ULift.down_injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i; fin_cases i <;> rfl

omit F h action in
private theorem δ_comp_σ_const_one :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  apply SSet.yonedaEquiv.injective
  apply ULift.down_injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i; fin_cases i <;> rfl

omit F h action in
private theorem const_δ_eq_δ_comp {A : SSet.{u}} (a : (Δ[1] : SSet.{u}) ⟶ A) (i : Fin 2) :
    (SSet.const (A.δ i (SSet.yonedaEquiv a)) : (Δ[0] : SSet.{u}) ⟶ A) = stdSimplex.δ i ≫ a := by
  rw [← SSet.yonedaEquiv_symm_zero, ← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]

omit F h action in
private theorem δ_two_comp_σ_one :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective; apply ULift.down_injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl

omit F h action in
private theorem δ_one_comp_σ_one :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective; apply ULift.down_injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl

omit F h action in
private theorem δ_zero_comp_σ_zero :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective; apply ULift.down_injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl

omit F h action in
private theorem δ_one_comp_σ_zero :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective; apply ULift.down_injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl

omit F h action in
private theorem mono_whiskerLeft_sset (X : SSet.{u}) {Y Z : SSet.{u}} (f : Y ⟶ Z) [Mono f] :
    Mono (X ◁ f) := by
  have (m : SimplexCategoryᵒᵖ) : Mono ((X ◁ f).app m) :=
    (CategoryTheory.mono_iff_injective _).2 fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hxy ↦
      Prod.ext (Prod.mk.inj hxy).1
        ((CategoryTheory.mono_iff_injective (f.app m)).1 inferInstance (Prod.mk.inj hxy).2)
  exact NatTrans.mono_of_mono_app (X ◁ f)

omit F h action in
/-- In `A ⊗ B`, the diagonal edge `(a, b)` is a composite of `(a, const b₀)` and `(const a₁, b)`. -/
private noncomputable def compStruct_prod_top {A B W : SSet.{u}} (G : A ⊗ B ⟶ W)
    (a : (Δ[1] : SSet.{u}) ⟶ A) (b : (Δ[1] : SSet.{u}) ⟶ B) :
    Edge.CompStruct
      (Edge.mk' (SSet.yonedaEquiv (lift a (SSet.const (B.δ 1 (SSet.yonedaEquiv b))) ≫ G)))
      (Edge.mk (SSet.yonedaEquiv (lift (SSet.const (A.δ 0 (SSet.yonedaEquiv a))) b ≫ G))
        (by
          conv_lhs => rw [← stdSimplex.yonedaEquiv_δ_comp]
          conv_rhs => rw [← stdSimplex.yonedaEquiv_δ_comp]
          rw [← Category.assoc (stdSimplex.δ 1), ← Category.assoc (stdSimplex.δ 0),
            comp_lift, comp_lift, SSet.comp_const, SSet.comp_const,
            const_δ_eq_δ_comp, const_δ_eq_δ_comp]) rfl)
      (Edge.mk (SSet.yonedaEquiv (lift a b ≫ G))
        (by
          conv_lhs => rw [← stdSimplex.yonedaEquiv_δ_comp]
          conv_rhs => rw [← stdSimplex.yonedaEquiv_δ_comp]
          rw [← Category.assoc (stdSimplex.δ 1), ← Category.assoc (stdSimplex.δ 1),
            comp_lift, comp_lift, SSet.comp_const, const_δ_eq_δ_comp])
        (by
          conv_lhs => rw [← stdSimplex.yonedaEquiv_δ_comp]
          conv_rhs => rw [← stdSimplex.yonedaEquiv_δ_comp]
          rw [← Category.assoc (stdSimplex.δ 0), ← Category.assoc (stdSimplex.δ 0),
            comp_lift, comp_lift, SSet.comp_const, const_δ_eq_δ_comp])) :=
  Edge.CompStruct.mk
    (SSet.yonedaEquiv (lift (stdSimplex.σ 1 ≫ a) (stdSimplex.σ 0 ≫ b) ≫ G))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, ← Category.assoc,
        ← Category.assoc, δ_two_comp_σ_one, Category.id_comp,
        δ_comp_σ_const_zero, SSet.const_comp]
      have : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = B.δ 1 (SSet.yonedaEquiv b) := by
        refine const_vertex_injective ?_
        rw [← SSet.const_comp, ← stdSimplex.δ_one_eq_const, const_δ_eq_δ_comp]
      rw [this]; rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, ← Category.assoc,
        ← Category.assoc, δ_zero_comp_σ_zero, Category.id_comp,
        δ_comp_σ_const_one, SSet.const_comp]
      have : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = A.δ 0 (SSet.yonedaEquiv a) := by
        refine const_vertex_injective ?_
        rw [← SSet.const_comp, ← stdSimplex.δ_zero_eq_const, const_δ_eq_δ_comp]
      rw [this]; rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, ← Category.assoc,
        ← Category.assoc, δ_one_comp_σ_one, δ_one_comp_σ_zero,
        Category.id_comp, Category.id_comp]; rfl)

omit F h action in
/-- In `A ⊗ B`, the diagonal edge `(a, b)` is also a composite of `(const a₀, b)` and `(a, const b₁)`. -/
private noncomputable def compStruct_prod_bot {A B W : SSet.{u}} (G : A ⊗ B ⟶ W)
    (a : (Δ[1] : SSet.{u}) ⟶ A) (b : (Δ[1] : SSet.{u}) ⟶ B) :
    Edge.CompStruct
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (A.δ 1 (SSet.yonedaEquiv a))) b ≫ G)))
      (Edge.mk (SSet.yonedaEquiv (lift a (SSet.const (B.δ 0 (SSet.yonedaEquiv b))) ≫ G))
        (by
          conv_lhs => rw [← stdSimplex.yonedaEquiv_δ_comp]
          conv_rhs => rw [← stdSimplex.yonedaEquiv_δ_comp]
          rw [← Category.assoc (stdSimplex.δ 1), ← Category.assoc (stdSimplex.δ 0),
            comp_lift, comp_lift, SSet.comp_const, SSet.comp_const,
            const_δ_eq_δ_comp, const_δ_eq_δ_comp]) rfl)
      (Edge.mk (SSet.yonedaEquiv (lift a b ≫ G))
        (by
          conv_lhs => rw [← stdSimplex.yonedaEquiv_δ_comp]
          conv_rhs => rw [← stdSimplex.yonedaEquiv_δ_comp]
          rw [← Category.assoc (stdSimplex.δ 1), ← Category.assoc (stdSimplex.δ 1),
            comp_lift, comp_lift, SSet.comp_const, const_δ_eq_δ_comp])
        (by
          conv_lhs => rw [← stdSimplex.yonedaEquiv_δ_comp]
          conv_rhs => rw [← stdSimplex.yonedaEquiv_δ_comp]
          rw [← Category.assoc (stdSimplex.δ 0), ← Category.assoc (stdSimplex.δ 0),
            comp_lift, comp_lift, SSet.comp_const, const_δ_eq_δ_comp])) :=
  Edge.CompStruct.mk
    (SSet.yonedaEquiv (lift (stdSimplex.σ 0 ≫ a) (stdSimplex.σ 1 ≫ b) ≫ G))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, ← Category.assoc,
        ← Category.assoc, δ_two_comp_σ_one, Category.id_comp,
        δ_comp_σ_const_zero, SSet.const_comp]
      have : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = A.δ 1 (SSet.yonedaEquiv a) := by
        refine const_vertex_injective ?_
        rw [← SSet.const_comp, ← stdSimplex.δ_one_eq_const, const_δ_eq_δ_comp]
      rw [this]; rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, ← Category.assoc,
        ← Category.assoc, δ_zero_comp_σ_zero, Category.id_comp,
        δ_comp_σ_const_one, SSet.const_comp]
      have : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = B.δ 0 (SSet.yonedaEquiv b) := by
        refine const_vertex_injective ?_
        rw [← SSet.const_comp, ← stdSimplex.δ_zero_eq_const, const_δ_eq_δ_comp]
      rw [this]; rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, ← Category.assoc,
        ← Category.assoc, δ_one_comp_σ_one, δ_one_comp_σ_zero,
        Category.id_comp, Category.id_comp]; rfl)

/-- Slice lemma for Case 2: on `Δ¹ ⊗ 𝔼₀` over an inert edge `f_inert` smashed with `𝔼₀`, if
every vertical inert edge in `𝔼₀` and the horizontal edge at `⟨1⟩` map to inert edges of an
∞-operad `W`, then the horizontal edge at every `N₀ ∈ 𝔼₀` also maps to an inert edge. -/
private theorem isInertEdge_of_sharpArrow_slice {W : SSet.{u}} [W.Quasicategory]
    {q : W ⟶ FinitePointed.nerve.{u}} (hq : IsInfinityOperad q)
    {M₀ M₁ : FinitePointed.{u}} (f_inert : M₀ ⟶ M₁) (hf_inert : IsInert f_inert)
    (G_v : (Δ[1] : SSet.{u}) ⊗ E₀_obj.{u} ⟶ W)
    (hGv_q : G_v ≫ q = (nerveEdge f_inert ⊗ₘ pointedOperadMap) ≫
      nerveProdComparison _ _ ≫ nerveMap F)
    (hGv_const_inert : ∀ (i : Fin 2) {N₁' N₂' : PointedArity.{u}} (u : N₁' ⟶ N₂'),
      IsInert u.hom →
      IsInertEdge q (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (nerveEdge u) ≫ G_v))
    (hGv_one : IsInertEdge q
      (lift (𝟙 Δ[1]) (SSet.const (nerveVertex (⟨FinitePointed.obj 1⟩ : PointedArity.{u}))) ≫ G_v))
    (N0 : PointedArity.{u}) :
    IsInertEdge q (lift (𝟙 Δ[1]) (SSet.const (nerveVertex N0)) ≫ G_v) := by
  have iq : InnerFibration q :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have hδ1_id : (Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 Δ[1])) = stdSimplex.obj₀Equiv.symm 0 :=
    const_vertex_injective (by rw [const_δ_eq_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const])
  have hδ0_id : (Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 Δ[1])) = stdSimplex.obj₀Equiv.symm 1 :=
    const_vertex_injective (by rw [const_δ_eq_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const])
  have hδ0_nerve {C : Type u} [Category.{u} C] {x y : C} (u : x ⟶ y) :
      (nerve C).δ 0 (SSet.yonedaEquiv (nerveEdge u)) = nerveVertex y :=
    const_vertex_injective (by rw [const_δ_eq_δ_comp, δ_zero_nerveEdge])
  have hδ1_nerve {C : Type u} [Category.{u} C] {x y : C} (u : x ⟶ y) :
      (nerve C).δ 1 (SSet.yonedaEquiv (nerveEdge u)) = nerveVertex x :=
    const_vertex_injective (by rw [const_δ_eq_δ_comp, δ_one_nerveEdge])
  let e0 : Edge (G_v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, nerveVertex N0))
      (G_v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, nerveVertex N0)) :=
    Edge.mk (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (nerveVertex N0)) ≫ G_v))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, Category.comp_id,
          SSet.comp_const, stdSimplex.δ_one_eq_const]
        rfl)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, Category.comp_id,
          SSet.comp_const, stdSimplex.δ_zero_eq_const]
        rfl)
  have he0_symm : SSet.yonedaEquiv.symm e0.edge =
      lift (𝟙 Δ[1]) (SSet.const (nerveVertex N0)) ≫ G_v :=
    Equiv.symm_apply_apply _ _
  have he0_over : EdgeOver q e0 (F.map (CategoryTheory.Prod.mkHom f_inert (𝟙 N0.obj))) := by
    refine (symm_edge_comp_eq_nerveEdge_iff e0 _).1 ?_
    rw [he0_symm, Category.assoc, hGv_q, ← Category.assoc]
    have hl : lift (𝟙 Δ[1]) (SSet.const (nerveVertex N0)) ≫
        (nerveEdge f_inert ⊗ₘ pointedOperadMap) =
        lift (nerveEdge f_inert) (nerveEdge (𝟙 N0.obj)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.const_comp, nerveEdge_id_eq]; rfl
    rw [hl, smash_comp_nerveEdge]
  have hfin : IsInert (F.map (CategoryTheory.Prod.mkHom f_inert (𝟙 N0.obj))) :=
    isInert_smash F h action f_inert (𝟙 N0.obj) hf_inert
      (fun i ↦ ⟨some i, rfl, fun _ hx ↦ hx⟩)
  refine ⟨⟨_, _, _, by
    rw [← he0_symm]; exact (symm_edge_comp_eq_nerveEdge_iff e0 _).2 he0_over, hfin⟩, ?_⟩
  rw [← he0_symm]
  have h1tgt : q.app (op ⦋0⦌)
      (G_v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, nerveVertex ⟨FinitePointed.obj 1⟩)) =
      ComposableArrows.mk₀ (F.obj (M₁, FinitePointed.obj 1)) := by
    have hpt := congrArg (stdSimplex.δ 0 ≫ ·)
      (show lift (𝟙 Δ[1]) (SSet.const (nerveVertex (⟨FinitePointed.obj 1⟩ : PointedArity.{u}))) ≫
          G_v ≫ q =
        nerveEdge (F.map (CategoryTheory.Prod.mkHom f_inert (𝟙 (FinitePointed.obj 1)))) by
        rw [hGv_q, ← Category.assoc]
        have hl : lift (𝟙 Δ[1])
            (SSet.const (nerveVertex (⟨FinitePointed.obj 1⟩ : PointedArity.{u}))) ≫
            (nerveEdge f_inert ⊗ₘ pointedOperadMap) =
            lift (nerveEdge f_inert) (nerveEdge (𝟙 (FinitePointed.obj 1))) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [SSet.const_comp, nerveEdge_id_eq]; rfl
        rw [hl, smash_comp_nerveEdge])
    rw [δ_zero_nerveEdge] at hpt
    let pt1 : ((Δ[1] : SSet.{u}) ⊗ E₀_obj.{u}) _⦋0⦌ :=
      (stdSimplex.obj₀Equiv.symm 1, nerveVertex ⟨FinitePointed.obj 1⟩)
    have hsrc : stdSimplex.δ 0 ≫ lift (𝟙 Δ[1])
        (SSet.const (nerveVertex (⟨FinitePointed.obj 1⟩ : PointedArity.{u}))) =
        SSet.const pt1 := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, stdSimplex.δ_zero_eq_const,
          SSet.const_comp]; rfl
      · rw [Category.assoc, lift_snd, SSet.comp_const, SSet.const_comp]; rfl
    rw [← Category.assoc, ← Category.assoc, hsrc, SSet.const_comp, SSet.const_comp] at hpt
    exact const_vertex_injective hpt
  obtain ⟨col, ec, -, hds⟩ := hq.1.exists_isDirectSum h1tgt
  let eEquiv := smashLegEquiv F h M₁ N0
  have hstep (r : ULift.{u} (Fin N0.obj.arity))
      (a : ULift.{u} (Fin (F.obj (M₁, FinitePointed.obj 1)).arity)) :
      ∃ (c : Edge (G_v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, nerveVertex N0)) (col a))
        (d : Edge (G_v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, nerveVertex N0)) (col a)),
        IsCocartesianLift q c (ρ (F.obj (M₁, N0.obj)) (eEquiv ⟨some r, a⟩)) ∧
        Nonempty (Edge.CompStruct e0 c d) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) := by
    let τ_top := compStruct_prod_top G_v (𝟙 Δ[1]) (nerveEdge (smashLeg N0 (some r)))
    let τ_bot := compStruct_prod_bot G_v (𝟙 Δ[1]) (nerveEdge (smashLeg N0 (some r)))
    have hleg1_cc : IsCocartesianEdge q
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
          (nerveEdge (smashLeg N0 (some r))) ≫ G_v) :=
      (hGv_const_inert 1 (smashLeg N0 (some r)) (isInert_smashLeg N0 (some r))).2
    have hleg0_cc : IsCocartesianEdge q
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          (nerveEdge (smashLeg N0 (some r))) ≫ G_v) :=
      (hGv_const_inert 0 (smashLeg N0 (some r)) (isInert_smashLeg N0 (some r))).2
    have hdiag_cc : IsCocartesianEdge q
        (lift (𝟙 Δ[1]) (nerveEdge (smashLeg N0 (some r))) ≫ G_v) := by
      have h := (isCocartesianEdge_iff_of_compStruct τ_bot (by
        change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))
        rw [Equiv.symm_apply_apply, hδ1_id]; exact hleg0_cc)).1 (by
        change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))
        rw [Equiv.symm_apply_apply, hδ0_nerve]; exact hGv_one.2)
      change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)) at h
      rwa [Equiv.symm_apply_apply] at h
    let leg1 : Edge (G_v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, nerveVertex N0))
        (G_v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, nerveVertex ⟨FinitePointed.obj 1⟩)) :=
      Edge.mk (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
        (nerveEdge (smashLeg N0 (some r))) ≫ G_v))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift,
              SSet.comp_const, δ_one_nerveEdge]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift,
              SSet.comp_const, δ_zero_nerveEdge]; rfl)
    let diag : Edge (G_v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, nerveVertex N0))
        (G_v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, nerveVertex ⟨FinitePointed.obj 1⟩)) :=
      Edge.mk (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (nerveEdge (smashLeg N0 (some r))) ≫ G_v))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift,
              Category.comp_id, δ_one_nerveEdge, stdSimplex.δ_one_eq_const]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift,
              Category.comp_id, δ_zero_nerveEdge, stdSimplex.δ_zero_eq_const]; rfl)
    have hσ_top : Edge.CompStruct e0 leg1 diag :=
      { simplex := τ_top.simplex
        d₂ := τ_top.d₂.trans
          (congrArg (fun v ↦ SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const v) ≫ G_v))
            (hδ1_nerve (smashLeg N0 (some r))))
        d₀ := τ_top.d₀.trans
          (congrArg (fun v ↦ SSet.yonedaEquiv (lift (SSet.const v)
            (nerveEdge (smashLeg N0 (some r))) ≫ G_v)) hδ0_id)
        d₁ := τ_top.d₁ }
    have hleg1_over : EdgeOver q leg1
        (F.map (CategoryTheory.Prod.mkHom (𝟙 M₁) (ρ N0.obj r))) := by
      refine (symm_edge_comp_eq_nerveEdge_iff leg1 _).1 ?_
      rw [show SSet.yonedaEquiv.symm leg1.edge = _ from Equiv.symm_apply_apply _ _,
        Category.assoc, hGv_q, ← Category.assoc]
      have hl : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
          (nerveEdge (smashLeg N0 (some r))) ≫
          (nerveEdge f_inert ⊗ₘ pointedOperadMap) =
          lift (nerveEdge (𝟙 M₁)) (nerveEdge (ρ N0.obj r)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, Category.assoc, tensorHom_fst, lift_fst_assoc,
            SSet.const_comp, nerveEdge_id_eq]
          have h0 : (nerveEdge f_inert).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
              ComposableArrows.mk₀ M₁ :=
            const_vertex_injective (by
              rw [← SSet.const_comp, ← stdSimplex.δ_zero_eq_const, δ_zero_nerveEdge]; rfl)
          exact congrArg SSet.const h0
        · simp [nerveEdge_comp_nerveMap]; rfl
      rw [hl, smash_comp_nerveEdge]
    obtain ⟨c, ⟨τ₁⟩⟩ := exists_compStruct leg1 (ec a)
    have hc_lift : IsCocartesianLift q c
        (ρ (F.obj (M₁, N0.obj)) (eEquiv ⟨some r, a⟩)) := by
      rw [← smash_comp_ρ_eq F h action r a]
      exact ⟨hleg1_over.comp τ₁ (hds.2 a).1,
        (isCocartesianEdge_iff_of_compStruct τ₁ (by
          change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))
          rwa [Equiv.symm_apply_apply])).1 (hds.2 a).2⟩
    obtain ⟨d, ⟨τ₂⟩⟩ := exists_compStruct diag (ec a)
    have hd_cc : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) :=
      (isCocartesianEdge_iff_of_compStruct τ₂ (by
        change IsCocartesianEdge q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))
        rwa [Equiv.symm_apply_apply])).1 (hds.2 a).2
    have hcomp_eq : SSet.HomotopyCategory.homMk e0 ≫ SSet.HomotopyCategory.homMk c =
        SSet.HomotopyCategory.homMk d := by
      rw [← SSet.HomotopyCategory.homMk_comp_homMk τ₁, ← Category.assoc,
        SSet.HomotopyCategory.homMk_comp_homMk hσ_top,
        SSet.HomotopyCategory.homMk_comp_homMk τ₂]
    exact ⟨c, d, hc_lift, nonempty_compStruct_iff.2 hcomp_eq, hd_cc⟩
  have hall (t : ULift.{u} (Fin (F.obj (M₁, N0.obj)).arity)) :
      ∃ (z : W _⦋0⦌)
        (c : Edge (G_v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, nerveVertex N0)) z)
        (d : Edge (G_v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, nerveVertex N0)) z),
        IsCocartesianLift q c (ρ (F.obj (M₁, N0.obj)) t) ∧
        Nonempty (Edge.CompStruct e0 c d) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) := by
    obtain ⟨⟨_ | r, a⟩, rfl⟩ := eEquiv.surjective t
    · exact (show Fin 0 from a.down.cast
        (congrArg FinitePointed.arity (smash_obj_zero F h M₁))).elim0
    · obtain ⟨c, d, hc, τ, hd⟩ := hstep r a
      exact ⟨col a, c, d, hc, τ, hd⟩
  choose z c d hc τ hd using hall
  exact (isCocartesianEdge_iff_forall_ρ hq.1 hq.2.1 hfin he0_over hc
    (fun t ↦ (τ t).some)).2 hd

/-- **Case 2**: For any sharp 1-simplex `(Δ¹)♯` over an inert edge of `N(Fin∗)`, the map
`(Δ¹)♯ ⊗ (Δ¹)♭ ⟶ (Δ¹)♯ ⊗ 𝔼₀♮` induces a weak homotopy equivalence on mapping spaces into every
marked ∞-operad `Z`. -/
theorem simplicialGeometricWeakEquivalences_precomp_smashPointedArrow_sharpArrow
    (B : MarkedOver inertEdges.{u}) (hB : B.obj.left = sharp.obj Δ[1])
    {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences
      (precomp ((smashPointedArrow F h action).app B) Z) := by
  have hW_qc : Z.obj.left.obj.Quasicategory := hZ.choose
  have hq : IsInfinityOperad Z.obj.hom.hom := hZ.choose_spec.1
  have hZm : Z.obj.left.marked = {e | IsInertEdge Z.obj.hom.hom e} := hZ.choose_spec.2
  have iq : InnerFibration Z.obj.hom.hom :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  let eB_iso : B.obj.left.obj ≅ Δ[1] := eqToIso (congrArg MarkedSSet.obj hB)
  -- Consider the underlying flat 1-simplex `B₀` with the same map to `N(Fin∗)`.
  let B₀ : MarkedOver inertEdges.{u} :=
    ⟨MarkedSSetOver.mk (flat.obj Δ[1]) (eB_iso.inv ≫ B.obj.hom.hom),
      by
        rintro _ ⟨x, rfl⟩
        rw [SSet.const_comp]
        exact const_mem_inertEdges _⟩
  let ιB : B₀ ⟶ B := ObjectProperty.homMk (Over.homMk
    { hom := eB_iso.inv
      map_mem := by
        rintro _ ⟨x, rfl⟩
        rw [SSet.const_comp]
        exact MarkedSSet.const_mem _ _ }
    (MarkedSSet.hom_ext rfl))
  have hιB_iso : IsIso ιB.hom.left.hom := inferInstanceAs (IsIso eB_iso.inv)
  let kB₀ := (smashPointedArrow F h action).app B₀
  let kB := (smashPointedArrow F h action).app B
  have hkB₀_weq : simplicialGeometricWeakEquivalences (precomp kB₀ Z) :=
    simplicialGeometricWeakEquivalences_precomp_smashPointedArrow_flatStdSimplex F h action 1 B₀ rfl hZ
  have hkB₀_fib : Fibration (precomp kB₀ Z) := by
    have := isLocallyPresentable const_mem_inertEdges.{u}
    have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u}
      (C := MarkedOver inertEdges.{u})
    have : HasFiniteLimits (MarkedOver inertEdges.{u}) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
    have : HasFiniteColimits (MarkedOver inertEdges.{u}) :=
      hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
    have hZ_loc : IsLocal (leftMarkedAnodyneOver inertEdges) Z :=
      isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.2 ⟨iq, hZm, hq.1⟩
    have hmono_kB₀ : MarkedOver.cofibrations inertEdges kB₀ := by
      have hmono_arr : Mono (nerveEdge pointedArrow.{u}) := by
        have h1 : (stdSimplex.isoNerve 1).hom ≫ nerveMap pointedArrowFunctor.{u} =
            nerveEdge pointedArrow.{u} := by
          apply SSet.yonedaEquiv.injective
          refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
          exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
        have : pointedArrowFunctor.{u}.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
        have : Mono (nerveMap pointedArrowFunctor.{u}) :=
          HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ fun ⟨i⟩ ⟨j⟩ hij ↦ by
            have hn : (⟨FinitePointed.obj 0⟩ : PointedArity.{u}) ≠ ⟨FinitePointed.obj 1⟩ := fun heq ↦
              absurd (congrArg (fun N : PointedArity.{u} ↦ N.obj.arity) heq) (by decide)
            fin_cases i <;> fin_cases j
            · rfl
            · exact absurd hij hn
            · exact absurd hij.symm hn
            · rfl
        rw [← h1]
        exact mono_comp _ _
      change Mono (B₀.obj.left.obj ◁ nerveEdge pointedArrow.{u})
      exact mono_whiskerLeft_sset B₀.obj.left.obj (nerveEdge pointedArrow.{u})
    exact MarkedOver.fibration_precomp const_mem_inertEdges hZ_loc kB₀ hmono_kB₀
  have hkB₀_triv : trivialKanFibrations (precomp kB₀ Z) := by
    let : ModelCategory SSet.{u} := HigherToposTheory.kanQuillenModelCategory
    have hfib : Fibration (precomp kB₀ Z) :=
      (fibration_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).1 hkB₀_fib)
    have hweq : WeakEquivalence (precomp kB₀ Z) :=
      (weakEquivalence_iff _).2 hkB₀_weq
    have htf : trivialFibrations SSet.{u} (precomp kB₀ Z) :=
      (mem_trivialFibrations_iff _).2 ⟨hfib, hweq⟩
    rw [← cofibrations_rlp] at htf
    exact HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms.ge _ htf
  let v₁ := precomp ((smashRight F h action pointedArrowPreoperad.{u}).map ιB) Z
  let v₂ := precomp ((smashRight F h action (naturalPreoperad pointedOperadMap.{u})).map ιB) Z
  have hsq_comm : precomp kB Z ≫ v₁ = v₂ ≫ precomp kB₀ Z := by
    simp only [v₁, v₂, kB, kB₀, ← precomp_comp]
    exact congrArg (precomp · Z) ((smashPointedArrow F h action).naturality ιB).symm
  have hv₁_mono : Mono v₁ := by
    let g₁ := ((smashRight F h action pointedArrowPreoperad.{u}).map ιB).hom.left.hom
    have : IsIso g₁ := inferInstanceAs (IsIso (ιB.hom.left.hom ▷ (Δ[1] : SSet.{u})))
    have : IsIso ((pre g₁).app Z.obj.left.obj) :=
      ⟨⟨(pre (inv g₁)).app Z.obj.left.obj,
        by rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id]; rfl,
        by rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id]; rfl⟩⟩
    have : Mono (v₁ ≫ homInclusion _ Z) := by
      rw [precomp_comp_homInclusion]
      exact mono_comp _ _
    exact mono_of_mono v₁ (homInclusion _ Z)
  have hv₂_mono : Mono v₂ := by
    let g₂ := ((smashRight F h action (naturalPreoperad pointedOperadMap.{u})).map ιB).hom.left.hom
    have : IsIso g₂ := inferInstanceAs (IsIso (ιB.hom.left.hom ▷ E₀_obj.{u}))
    have : IsIso ((pre g₂).app Z.obj.left.obj) :=
      ⟨⟨(pre (inv g₂)).app Z.obj.left.obj,
        by rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id]; rfl,
        by rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id]; rfl⟩⟩
    have : Mono (v₂ ≫ homInclusion _ Z) := by
      rw [precomp_comp_homInclusion]
      exact mono_comp _ _
    exact mono_of_mono v₂ (homInclusion _ Z)
  -- The inert edge of `B` in `N(Fin∗)`.
  have hB_inert_edge : eB_iso.inv ≫ B.obj.hom.hom ∈ inertEdges.{u} := by
    have hmem : eB_iso.inv ∈ B.obj.left.marked := by
      have : ∀ e : (Δ[1] : SSet.{u}) ⟶ B.obj.left.obj, e ∈ B.obj.left.marked := by
        rw [hB]; intro _; trivial
      exact this _
    exact B.property _ hmem
  obtain ⟨M₀, M₁, f_inert, hf_inert_eq, hf_inert⟩ := hB_inert_edge
  -- Hoist the factorization lemma for every pullback cone.
  let F₂B := (smashRight F h action (naturalPreoperad pointedOperadMap.{u})).obj B
  let F₂B₀ := (smashRight F h action (naturalPreoperad pointedOperadMap.{u})).obj B₀
  let φB : F₂B.obj.left.obj ⟶ F₂B₀.obj.left.obj := eB_iso.hom ▷ E₀_obj.{u}
  have hδ1_id : (Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 Δ[1])) = stdSimplex.obj₀Equiv.symm 0 :=
    const_vertex_injective (by rw [const_δ_eq_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const])
  have hδ0_id : (Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 Δ[1])) = stdSimplex.obj₀Equiv.symm 1 :=
    const_vertex_injective (by rw [const_δ_eq_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const])
  have hδ0_nerve {C : Type u} [Category.{u} C] {x y : C} (u : x ⟶ y) :
      (nerve C).δ 0 (SSet.yonedaEquiv (nerveEdge u)) = nerveVertex y :=
    const_vertex_injective (by rw [const_δ_eq_δ_comp, δ_zero_nerveEdge])
  have hδ1_nerve {C : Type u} [Category.{u} C] {x y : C} (u : x ⟶ y) :
      (nerve C).δ 1 (SSet.yonedaEquiv (nerveEdge u)) = nerveVertex x :=
    const_vertex_injective (by rw [const_δ_eq_δ_comp, δ_one_nerveEdge])
  have h_factor (cone : PullbackCone v₁ (precomp kB₀ Z)) :
      ∃ g : cone.pt ⟶ (F₂B ⟶[SSet.{u}] Z),
        uncurry (g ≫ homInclusion F₂B Z) =
          (φB ▷ cone.pt) ≫ uncurry (cone.snd ≫ homInclusion F₂B₀ Z) := by
    let h₀ : F₂B₀.obj.left.obj ⊗ cone.pt ⟶ Z.obj.left.obj :=
      uncurry (cone.snd ≫ homInclusion F₂B₀ Z)
    let h_tgt : F₂B.obj.left.obj ⊗ cone.pt ⟶ Z.obj.left.obj :=
      (φB ▷ cone.pt) ≫ h₀
    have hl_tgt (u : (Δ[1] : SSet.{u}) ⟶ B.obj.left.obj ⊗ E₀_obj.{u})
        (v : (Δ[1] : SSet.{u}) ⟶ cone.pt) :
        (lift u v : (Δ[1] : SSet.{u}) ⟶ F₂B.obj.left.obj ⊗ cone.pt) ≫ h_tgt =
          (lift (lift (u ≫ fst _ _ ≫ eB_iso.hom) (u ≫ snd _ _)) v :
            (Δ[1] : SSet.{u}) ⟶ F₂B₀.obj.left.obj ⊗ cone.pt) ≫ h₀ := by
      dsimp only [h_tgt]
      rw [← Category.assoc]
      refine congrArg (· ≫ h₀) ?_
      change lift u v ≫ (eB_iso.hom ▷ E₀_obj.{u}) ▷ cone.pt =
        lift (lift (u ≫ fst _ _ ≫ eB_iso.hom) (u ≫ snd _ _)) v
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
        apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    refine (exists_uncurry_comp_homInclusion_iff (X := F₂B) h_tgt).2 ⟨?_, ?_⟩
    · dsimp only [h_tgt, h₀]
      rw [Category.assoc, uncurry_comp_homInclusion_comp cone.snd, whiskerRight_fst_assoc]
      congr 1
      change (eB_iso.hom ▷ E₀_obj.{u}) ≫
        ((eB_iso.inv ≫ B.obj.hom.hom) ⊗ₘ pointedOperadMap) ≫ _ =
        (B.obj.hom.hom ⊗ₘ pointedOperadMap) ≫ _
      rw [← Category.assoc, whiskerRight_comp_tensorHom, Iso.hom_inv_id_assoc]
    · intro a ha edge_c
      rw [hZm]
      let a' : (Δ[1] : SSet.{u}) ⟶ B.obj.left.obj ⊗ E₀_obj.{u} := a
      obtain ⟨haB, haE⟩ := ha
      rcases stdSimplex_one_edge_cases (a' ≫ fst _ _ ≫ eB_iso.hom) with h0 | h01 | h1
      · have ha0 : (lift (a' ≫ fst _ _ ≫ eB_iso.hom) (a' ≫ snd _ _) :
            (Δ[1] : SSet.{u}) ⟶ F₂B₀.obj.left.obj) ∈ F₂B₀.obj.left.marked :=
          ⟨⟨stdSimplex.obj₀Equiv.symm 0, by rw [lift_fst]; exact h0.symm⟩, by rw [lift_snd]; exact haE⟩
        have hres := lift_comp_uncurry_mem_marked cone.snd ha0 edge_c
        rw [hZm] at hres
        rwa [hl_tgt a' edge_c]
      · have haE_inert : IsInertEdge pointedOperadMap (a' ≫ snd _ _) :=
          (Set.ext_iff.1 (marked_naturalPreoperad pointedOperadMap) _).1 haE
        let sE : ComposableArrows PointedArity.{u} 1 := SSet.yonedaEquiv (a' ≫ snd _ _)
        have hsE : a' ≫ snd _ _ = nerveEdge sE.hom := eq_nerveEdge_of_edge (a' ≫ snd _ _)
        obtain ⟨N₁, N₂, gE, hgE, hgE_i⟩ := haE_inert.1
        have hu_inert : IsInert sE.hom.hom := by
          have h1 : nerveEdge sE.hom.hom = nerveEdge gE := by
            change nerveEdge ((wideSubcategoryInclusion atMostOnePreimage.{u}).map sE.hom) = nerveEdge gE
            rw [← nerveEdge_comp_nerveMap (wideSubcategoryInclusion atMostOnePreimage.{u}) sE.hom,
              ← hsE]
            exact hgE
          have h2 : CategoryTheory.Arrow.mk sE.hom.hom = CategoryTheory.Arrow.mk gE :=
            ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective h1)
          have key (arr : CategoryTheory.Arrow FinitePointed.{u})
              (harr : CategoryTheory.Arrow.mk gE = arr) : IsInert arr.hom := harr ▸ hgE_i
          exact key _ h2.symm
        have h_edge_c : IsInertEdge Z.obj.hom.hom
            (lift (SSet.const (F₂B.obj.left.obj.δ 0 (SSet.yonedaEquiv a)))
              edge_c ≫ h_tgt) := by
          let pt0 : F₂B₀.obj.left.obj _⦋0⦌ := F₂B₀.obj.left.obj.δ 0
            (SSet.yonedaEquiv (a ≫ φB))
          have hres := lift_comp_uncurry_mem_marked cone.snd
            (MarkedSSet.const_mem F₂B₀.obj.left pt0) edge_c
          rw [hZm] at hres
          have heq : lift (SSet.const (F₂B.obj.left.obj.δ 0 (SSet.yonedaEquiv a))) edge_c ≫ h_tgt =
              lift (SSet.const pt0) edge_c ≫ h₀ := by
            dsimp only [h_tgt]
            rw [← Category.assoc]
            refine congrArg (· ≫ h₀) ?_
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
              refine congrArg SSet.const ?_
              exact ConcreteCategory.congr_hom
                (φB.naturality (SimplexCategory.δ (0 : Fin 2)).op) (SSet.yonedaEquiv a)
            · simp
          rwa [heq]
        refine isInertEdge_lift_comp h_tgt a edge_c ?_ h_edge_c
        let c₀ : cone.pt _⦋0⦌ := cone.pt.δ 1 (SSet.yonedaEquiv edge_c)
        let G_v : (Δ[1] : SSet.{u}) ⊗ E₀_obj.{u} ⟶ Z.obj.left.obj :=
          (lift (𝟙 F₂B₀.obj.left.obj) (SSet.const c₀) :
            F₂B₀.obj.left.obj ⟶ F₂B₀.obj.left.obj ⊗ cone.pt) ≫ h₀
        have hGv_q : G_v ≫ Z.obj.hom.hom =
            (nerveEdge f_inert ⊗ₘ pointedOperadMap) ≫
              nerveProdComparison _ _ ≫ nerveMap F := by
          have hw0 : (lift (𝟙 F₂B₀.obj.left.obj) (SSet.const c₀) ≫ h₀) ≫ Z.obj.hom.hom =
              F₂B₀.obj.hom.hom := by
            rw [Category.assoc, uncurry_comp_homInclusion_comp cone.snd, lift_fst_assoc,
              Category.id_comp]
          exact hw0.trans (by
            change ((eB_iso.inv ≫ B.obj.hom.hom) ⊗ₘ pointedOperadMap) ≫ _ = _
            rw [hf_inert_eq])
        have hGv_const_inert (i : Fin 2) {N₁' N₂' : PointedArity.{u}} (u : N₁' ⟶ N₂')
            (hu : IsInert u.hom) :
            IsInertEdge Z.obj.hom.hom
              (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (nerveEdge u) ≫ G_v) := by
          have hm : (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (nerveEdge u) :
              (Δ[1] : SSet.{u}) ⟶ F₂B₀.obj.left.obj) ∈ F₂B₀.obj.left.marked := by
            refine ⟨⟨stdSimplex.obj₀Equiv.symm i, (lift_fst _ _).symm⟩, ?_⟩
            change lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (nerveEdge u) ≫ snd _ _ ∈ _
            rw [lift_snd, marked_naturalPreoperad]
            have hE := isInfinityOperad_atMostOnePreimage.{u}
            obtain ⟨_, e', he'⟩ := hE.1 _ _ u.hom hu (nerveVertex N₁') (ComposableArrows.ext₀ rfl)
            have hmono : Mono pointedOperadMap.{u} :=
              HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ fun M₁ M₂ heq ↦ by
                cases M₁; cases M₂; exact congrArg _ heq
            have heq' : SSet.yonedaEquiv.symm e'.edge = nerveEdge u := by
              rw [← cancel_mono pointedOperadMap, nerveEdge_comp_nerveMap]
              exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 he'.1
            exact ⟨⟨_, _, _, nerveEdge_comp_nerveMap _ _, hu⟩, heq' ▸ he'.2⟩
          have hres := lift_comp_uncurry_mem_marked cone.snd hm (SSet.const c₀)
          rw [hZm] at hres
          let u_edge : (Δ[1] : SSet.{u}) ⟶ F₂B₀.obj.left.obj :=
            lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (nerveEdge u)
          have heq : u_edge ≫ (lift (𝟙 F₂B₀.obj.left.obj) (SSet.const c₀) ≫ h₀) =
              lift u_edge (SSet.const c₀) ≫ h₀ := by
            rw [← Category.assoc]
            refine congrArg (· ≫ h₀) ?_
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [SSet.comp_const]
          exact heq.symm ▸ hres
        have hGv_one : IsInertEdge Z.obj.hom.hom
            (lift (𝟙 Δ[1]) (SSet.const (nerveVertex (⟨FinitePointed.obj 1⟩ : PointedArity.{u}))) ≫
              G_v) := by
          let F₁B := (smashRight F h action pointedArrowPreoperad.{u}).obj B
          let F₁B₀ := (smashRight F h action pointedArrowPreoperad.{u}).obj B₀
          have hcond : uncurry (cone.fst ≫ v₁ ≫ homInclusion F₁B₀ Z) =
              uncurry (cone.snd ≫ precomp kB₀ Z ≫ homInclusion F₁B₀ Z) := by
            rw [← Category.assoc, ← Category.assoc, cone.condition]
          rw [precomp_comp_homInclusion, precomp_comp_homInclusion, ← Category.assoc,
            ← Category.assoc, uncurry_pre_app, uncurry_pre_app] at hcond
          have hm1 : (lift eB_iso.inv (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
              (Δ[1] : SSet.{u}) ⟶ F₁B.obj.left.obj) ∈ F₁B.obj.left.marked := by
            refine ⟨?_, ⟨stdSimplex.obj₀Equiv.symm 1, ?_⟩⟩
            · change lift eB_iso.inv (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ fst _ _ ∈ _
              rw [lift_fst]
              have : ∀ e : (Δ[1] : SSet.{u}) ⟶ B.obj.left.obj, e ∈ B.obj.left.marked := by
                rw [hB]; intro _; trivial
              exact this _
            · change _ = lift eB_iso.inv (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ snd _ _
              exact (lift_snd _ _).symm
          have hres := lift_comp_uncurry_mem_marked cone.fst hm1 (SSet.const c₀)
          rw [hZm] at hres
          let edge1 : (Δ[1] : SSet.{u}) ⟶ F₂B₀.obj.left.obj :=
            lift (𝟙 Δ[1]) (SSet.const (nerveVertex (⟨FinitePointed.obj 1⟩ : PointedArity.{u})))
          have hmatch : (lift (lift eB_iso.inv (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
              (SSet.const c₀) : (Δ[1] : SSet.{u}) ⟶ F₁B.obj.left.obj ⊗ cone.pt) ≫
                uncurry (cone.fst ≫ homInclusion F₁B Z) =
              edge1 ≫ (lift (𝟙 F₂B₀.obj.left.obj) (SSet.const c₀) ≫ h₀) := by
            let testPt : (Δ[1] : SSet.{u}) ⟶ F₁B₀.obj.left.obj ⊗ cone.pt :=
              lift (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) (SSet.const c₀)
            have hpt := congrArg (testPt ≫ ·) hcond
            dsimp only at hpt
            have hL : testPt ≫
                (((smashRight F h action pointedArrowPreoperad.{u}).map ιB).hom.left.hom ▷
                  cone.pt) =
                (lift (lift eB_iso.inv (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
                  (SSet.const c₀) : (Δ[1] : SSet.{u}) ⟶ F₁B.obj.left.obj ⊗ cone.pt) := by
              change lift (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) (SSet.const c₀) ≫
                  ((eB_iso.inv ▷ (Δ[1] : SSet.{u})) ▷ cone.pt) =
                lift (lift eB_iso.inv (SSet.const (stdSimplex.obj₀Equiv.symm 1))) (SSet.const c₀)
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
                apply CartesianMonoidalCategory.hom_ext <;> simp
              · simp
            have hR : testPt ≫ (kB₀.hom.left.hom ▷ cone.pt) = lift edge1 (SSet.const c₀) := by
              change lift (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) (SSet.const c₀) ≫
                  (((Δ[1] : SSet.{u}) ◁ nerveEdge pointedArrow.{u}) ▷ cone.pt) =
                lift (lift (𝟙 Δ[1])
                  (SSet.const (nerveVertex (⟨FinitePointed.obj 1⟩ : PointedArity.{u}))))
                  (SSet.const c₀)
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
                apply CartesianMonoidalCategory.hom_ext
                · simp
                · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, lift_snd_assoc,
                    lift_snd]
                  have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) :
                      (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ nerveEdge pointedArrow.{u} =
                      SSet.const (nerveVertex (⟨FinitePointed.obj 1⟩ : PointedArity.{u})) := by
                    rw [SSet.const_comp]
                    refine congrArg SSet.const (const_vertex_injective ?_)
                    rw [← SSet.const_comp, ← stdSimplex.δ_zero_eq_const, δ_zero_nerveEdge]
                  exact h1
              · simp
            rw [← Category.assoc testPt, hL, ← Category.assoc testPt, hR] at hpt
            refine hpt.trans ?_
            rw [← Category.assoc]
            refine congrArg (· ≫ h₀) ?_
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [SSet.comp_const]
          exact hmatch.symm ▸ hres
        have hGv_diag : IsInertEdge Z.obj.hom.hom
            (lift (𝟙 Δ[1]) (SSet.const (nerveVertex (sE.obj 0))) ≫ G_v) :=
          isInertEdge_of_sharpArrow_slice F h action hq f_inert hf_inert G_v hGv_q
            hGv_const_inert hGv_one (sE.obj 0)
        have hcomp_eq : lift a (SSet.const c₀) ≫ h_tgt =
            lift (𝟙 Δ[1]) (nerveEdge sE.hom) ≫ G_v := by
          have ha'_eq : (lift (a' ≫ fst _ _ ≫ eB_iso.hom) (a' ≫ snd _ _) :
              (Δ[1] : SSet.{u}) ⟶ F₂B₀.obj.left.obj) =
              lift (𝟙 Δ[1]) (nerveEdge sE.hom) := by
            change lift (a' ≫ fst _ _ ≫ eB_iso.hom) (a' ≫ snd _ _) =
              lift (𝟙 Δ[1]) (nerveEdge sE.hom)
            apply CartesianMonoidalCategory.hom_ext
            · rw [lift_fst, lift_fst]; exact h01
            · rw [lift_snd, lift_snd]; exact hsE
          let e_diag : (Δ[1] : SSet.{u}) ⟶ F₂B₀.obj.left.obj :=
            lift (𝟙 Δ[1]) (nerveEdge sE.hom)
          have h1 := hl_tgt a' (SSet.const c₀)
          rw [ha'_eq] at h1
          refine h1.trans ?_
          change lift e_diag (SSet.const c₀) ≫ h₀ =
            e_diag ≫ (lift (𝟙 F₂B₀.obj.left.obj) (SSet.const c₀) ≫ h₀)
          rw [← Category.assoc]
          refine congrArg (· ≫ h₀) ?_
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [SSet.comp_const]
        rw [hcomp_eq]
        exact isInertEdge_lift_comp G_v (𝟙 Δ[1]) (nerveEdge sE.hom)
          (by rw [hδ1_nerve]; exact hGv_diag)
          (by rw [hδ0_id]; exact hGv_const_inert 1 sE.hom hu_inert)
      · have ha1 : (lift (a' ≫ fst _ _ ≫ eB_iso.hom) (a' ≫ snd _ _) :
            (Δ[1] : SSet.{u}) ⟶ F₂B₀.obj.left.obj) ∈ F₂B₀.obj.left.marked :=
          ⟨⟨stdSimplex.obj₀Equiv.symm 1, by rw [lift_fst]; exact h1.symm⟩, by rw [lift_snd]; exact haE⟩
        have hres := lift_comp_uncurry_mem_marked cone.snd ha1 edge_c
        rw [hZm] at hres
        rwa [hl_tgt a' edge_c]
  have h_factor_snd (cone : PullbackCone v₁ (precomp kB₀ Z)) :
      (h_factor cone).choose ≫ v₂ = cone.snd := by
    rw [← cancel_mono (homInclusion F₂B₀ Z), Category.assoc, precomp_comp_homInclusion]
    apply uncurry_injective
    rw [← Category.assoc, uncurry_pre_app, (h_factor cone).choose_spec]
    have hinv : ((smashRight F h action (naturalPreoperad pointedOperadMap.{u})).map ιB).hom.left.hom ≫
        φB = 𝟙 F₂B₀.obj.left.obj := by
      change (eB_iso.inv ▷ E₀_obj.{u}) ≫ (eB_iso.hom ▷ E₀_obj.{u}) = 𝟙 _
      rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
    rw [← Category.assoc, ← comp_whiskerRight, hinv, id_whiskerRight, Category.id_comp]
  -- Prove the commutative square is a pullback square in `SSet`!
  have hpb : IsPullback (precomp kB Z) v₂ v₁ (precomp kB₀ Z) := by
    refine ⟨⟨hsq_comm⟩, ⟨PullbackCone.IsLimit.mk _ (fun cone ↦ (h_factor cone).choose) ?_
      h_factor_snd ?_⟩⟩
    · intro cone
      rw [← cancel_mono v₁, Category.assoc, hsq_comm, ← Category.assoc, h_factor_snd cone,
        ← cone.condition]
    · intro cone m _ hm₂
      exact (cancel_mono v₂).1 (hm₂.trans (h_factor_snd cone).symm)
  -- Pullback of a trivial Kan fibration is a trivial Kan fibration, hence a weak equivalence!
  have hkB_triv : trivialKanFibrations (precomp kB Z) := by
    rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hkB₀_triv ⊢
    exact MorphismProperty.of_isPullback hpb.flip hkB₀_triv
  exact HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations hkB_triv

end SharpArrow

/-! ### General case: Weak saturation via pushout-corner / pullback-corner adjunction -/

section WeakSaturation

omit F h action in
/-- The pushout-corner map of a natural transformation `k : F₁ ⟶ F₂` at a morphism `f : A ⟶ B`. -/
private noncomputable def pushoutCorner {C D : Type*} [Category* C] [Category* D]
    [HasPushouts D] {F₁ F₂ : C ⥤ D} (k : F₁ ⟶ F₂) {A B : C} (f : A ⟶ B) :
    pushout (F₁.map f) (k.app A) ⟶ F₂.obj B :=
  pushout.desc (k.app B) (F₂.map f) (k.naturality f)

omit F h action in
/-- The pullback-corner map of a natural transformation `r : R₂ ⟶ R₁` at a morphism `p : U ⟶ V`. -/
private noncomputable def pullbackCorner {C D : Type*} [Category* C] [Category* D]
    [HasPullbacks C] {R₁ R₂ : D ⥤ C} (r : R₂ ⟶ R₁) {U V : D} (p : U ⟶ V) :
    R₂.obj U ⟶ pullback (r.app V) (R₁.map p) :=
  pullback.lift (R₂.map p) (r.app U) (r.naturality p)

omit F h action in
/-- The mate `R₂ ⟶ R₁` of a natural transformation `k : F₁ ⟶ F₂` between left adjoints. -/
private def mateNatTrans {C D : Type*} [Category* C] [Category* D]
    {F₁ F₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : F₁ ⊣ R₁) (adj₂ : F₂ ⊣ R₂) (k : F₁ ⟶ F₂) :
    R₂ ⟶ R₁ where
  app Y := adj₁.homEquiv (R₂.obj Y) Y (k.app (R₂.obj Y) ≫ adj₂.counit.app Y)
  naturality X Y p := by
    apply (adj₁.homEquiv _ _).symm.injective
    rw [adj₁.homEquiv_naturality_right_symm, adj₁.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Category.assoc, k.naturality,
      Category.assoc, Category.assoc, adj₂.counit_naturality]

omit F h action in
/-- Adjunction between lifting against `pushoutCorner k f` and lifting against
`pullbackCorner (mate k) p`. -/
private theorem hasLiftingProperty_pushoutCorner_iff {C D : Type*} [Category* C] [Category* D]
    [HasPushouts D] [HasPullbacks C] {F₁ F₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : F₁ ⊣ R₁) (adj₂ : F₂ ⊣ R₂) (k : F₁ ⟶ F₂) {A B : C} (f : A ⟶ B) {U V : D} (p : U ⟶ V) :
    HasLiftingProperty (pushoutCorner k f) p ↔
      HasLiftingProperty f (pullbackCorner (mateNatTrans adj₁ adj₂ k) p) := by
  let r := mateNatTrans adj₁ adj₂ k
  have hr (X : C) (Y : D) (g : F₂.obj X ⟶ Y) :
      adj₁.homEquiv X Y (k.app X ≫ g) = adj₂.homEquiv X Y g ≫ r.app Y := by
    apply (adj₁.homEquiv X Y).symm.injective
    dsimp only [r, mateNatTrans]
    rw [Equiv.symm_apply_apply, adj₁.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
      ← Category.assoc, k.naturality, Category.assoc]
    congr 1
    rw [← adj₂.homEquiv_symm_apply, Equiv.symm_apply_apply]
  constructor
  · intro hl
    refine ⟨fun {a b} sq ↦ ?_⟩
    let u₁ : F₁.obj B ⟶ U := (adj₁.homEquiv B U).symm (b ≫ pullback.snd (r.app V) (R₁.map p))
    let u₂ : F₂.obj A ⟶ U := (adj₂.homEquiv A U).symm a
    let v : F₂.obj B ⟶ V := (adj₂.homEquiv B V).symm (b ≫ pullback.fst (r.app V) (R₁.map p))
    have hu : F₁.map f ≫ u₁ = k.app A ≫ u₂ := by
      apply (adj₁.homEquiv A U).injective
      rw [adj₁.homEquiv_naturality_left, Equiv.apply_symm_apply, hr,
        Equiv.apply_symm_apply, ← Category.assoc, ← sq.w, Category.assoc]
      unfold pullbackCorner
      rw [pullback.lift_snd]
    have hsq' : CommSq (pushout.desc u₁ u₂ hu) (pushoutCorner k f) p v := ⟨by
      apply pushout.hom_ext
      · unfold pushoutCorner
        rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc]
        apply (adj₁.homEquiv B V).injective
        rw [adj₁.homEquiv_naturality_right, Equiv.apply_symm_apply, hr, Equiv.apply_symm_apply,
          Category.assoc, Category.assoc, pullback.condition]
      · unfold pushoutCorner
        rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc]
        apply (adj₂.homEquiv A V).injective
        rw [adj₂.homEquiv_naturality_right, Equiv.apply_symm_apply,
          adj₂.homEquiv_naturality_left, Equiv.apply_symm_apply, ← Category.assoc, ← sq.w,
          Category.assoc]
        unfold pullbackCorner
        rw [pullback.lift_fst]⟩
    have : hsq'.HasLift := hl.sq_hasLift hsq'
    let l : B ⟶ R₂.obj U := adj₂.homEquiv B U hsq'.lift
    refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
    · apply (adj₂.homEquiv A U).symm.injective
      rw [adj₂.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
      have hfac := congrArg (pushout.inr (F₁.map f) (k.app A) ≫ ·) hsq'.fac_left
      dsimp only [pushoutCorner] at hfac
      rw [← Category.assoc, pushout.inr_desc, pushout.inr_desc] at hfac
      exact hfac
    · apply pullback.hom_ext
      · unfold pullbackCorner
        rw [Category.assoc, pullback.lift_fst]
        apply (adj₂.homEquiv B V).symm.injective
        rw [adj₂.homEquiv_naturality_right_symm, Equiv.symm_apply_apply, hsq'.fac_right]
      · unfold pullbackCorner
        rw [Category.assoc, pullback.lift_snd]
        apply (adj₁.homEquiv B U).symm.injective
        rw [← hr, Equiv.symm_apply_apply]
        have hfac := congrArg (pushout.inl (F₁.map f) (k.app A) ≫ ·) hsq'.fac_left
        dsimp only [pushoutCorner] at hfac
        rw [← Category.assoc, pushout.inl_desc, pushout.inl_desc] at hfac
        exact hfac
  · intro hl
    refine ⟨fun {u v} sq ↦ ?_⟩
    let u₁ : F₁.obj B ⟶ U := pushout.inl (F₁.map f) (k.app A) ≫ u
    let u₂ : F₂.obj A ⟶ U := pushout.inr (F₁.map f) (k.app A) ≫ u
    let a : A ⟶ R₂.obj U := adj₂.homEquiv A U u₂
    have hw : adj₂.homEquiv B V v ≫ r.app V = adj₁.homEquiv B U u₁ ≫ R₁.map p := by
      rw [← hr, ← adj₁.homEquiv_naturality_right]
      congr 1
      have hfac := congrArg (pushout.inl (F₁.map f) (k.app A) ≫ ·) sq.w
      dsimp only [pushoutCorner] at hfac
      rw [pushout.inl_desc_assoc, ← Category.assoc] at hfac
      exact hfac.symm
    let b : B ⟶ pullback (r.app V) (R₁.map p) :=
      pullback.lift (adj₂.homEquiv B V v) (adj₁.homEquiv B U u₁) hw
    have hsq' : CommSq a f (pullbackCorner r p) b := ⟨by
      apply pullback.hom_ext
      · unfold pullbackCorner
        rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
          ← adj₂.homEquiv_naturality_right, ← adj₂.homEquiv_naturality_left]
        congr 1
        have hfac := congrArg (pushout.inr (F₁.map f) (k.app A) ≫ ·) sq.w
        dsimp only [pushoutCorner] at hfac
        rw [pushout.inr_desc_assoc, ← Category.assoc] at hfac
        exact hfac
      · unfold pullbackCorner
        rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
          ← hr, ← adj₁.homEquiv_naturality_left]
        congr 1
        simp only [u₁, u₂, ← Category.assoc, pushout.condition]⟩
    have : hsq'.HasLift := hl.sq_hasLift hsq'
    let l : F₂.obj B ⟶ U := (adj₂.homEquiv B U).symm hsq'.lift
    refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
    · apply pushout.hom_ext
      · unfold pushoutCorner
        rw [pushout.inl_desc_assoc]
        apply (adj₁.homEquiv B U).injective
        rw [hr, Equiv.apply_symm_apply]
        have hfac := congrArg (· ≫ pullback.snd (r.app V) (R₁.map p)) hsq'.fac_right
        dsimp only [pullbackCorner, b] at hfac
        rw [Category.assoc, pullback.lift_snd, pullback.lift_snd] at hfac
        exact hfac
      · unfold pushoutCorner
        rw [pushout.inr_desc_assoc]
        apply (adj₂.homEquiv A U).injective
        rw [adj₂.homEquiv_naturality_left, Equiv.apply_symm_apply]
        exact hsq'.fac_left
    · apply (adj₂.homEquiv B V).injective
      rw [adj₂.homEquiv_naturality_right, Equiv.apply_symm_apply]
      have hfac := congrArg (· ≫ pullback.fst (r.app V) (R₁.map p)) hsq'.fac_right
      dsimp only [pullbackCorner, b] at hfac
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst] at hfac
      exact hfac

omit F h action in
/-- A map in `MarkedOver T` lifts as soon as its map of marked simplicial sets lifts. -/
private theorem hasLiftingProperty_of_left_marked {S : SSet.{u}}
    {T : Set ((Δ[1] : SSet.{u}) ⟶ S)} {A B X Y : MarkedOver T} (i : A ⟶ B) (p : X ⟶ Y)
    (h : HasLiftingProperty i.hom.left p.hom.left) : HasLiftingProperty i p := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  have sq' : CommSq f.hom.left i.hom.left p.hom.left g.hom.left :=
    ⟨congrArg (fun k ↦ k.hom.left) sq.w⟩
  have hw : sq'.lift ≫ X.obj.hom = B.obj.hom := by
    rw [← Over.w p.hom, sq'.fac_right_assoc, Over.w g.hom]
  exact ⟨⟨⟨ObjectProperty.homMk (Over.homMk sq'.lift hw),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq'.fac_left),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq'.fac_right)⟩⟩⟩

omit F h action in
private theorem hasLiftingProperty_of_isIso {C : Type*} [Category* C] {A B X Y : C}
    (i : A ⟶ B) [IsIso i] (p : X ⟶ Y) : HasLiftingProperty i p :=
  ⟨fun {f g} sq ↦ ⟨⟨⟨inv i ≫ f, by simp, by rw [Category.assoc, sq.w, IsIso.inv_hom_id_assoc]⟩⟩⟩⟩

omit F h action in
private theorem markedSSet_eqToHom_hom {X Y : MarkedSSet.{u}} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg MarkedSSet.obj h) := by
  subst h; rfl

omit F h action in
private theorem mono_eqToHom_comp_comp {C : Type*} [Category* C] {A A' B B' : C}
    (hA : A = A') (hB : B' = B) (u : A' ⟶ B') [Mono u] :
    Mono (eqToHom hA ≫ u ≫ eqToHom hB) := by
  subst hA; subst hB; simpa using ‹Mono u›

omit F h action in
private theorem isIso_eqToHom_comp {C : Type*} [Category* C] {A M B : C}
    (hA : A = M) (hB : M = B) :
    IsIso (eqToHom hA ≫ eqToHom hB) := by
  subst hA; subst hB; simp only [eqToHom_refl, Category.comp_id]; exact inferInstance

omit F h action in
private theorem isEmpty_boundary_zero (m : SimplexCategoryᵒᵖ) :
    IsEmpty ((boundary.{u} 0 : SSet.{u}).obj m) := by
  refine ⟨fun x ↦ x.property ?_⟩
  intro i
  exact ⟨0, Fin.ext ((Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp
    ((stdSimplex.asOrderHom x.val) 0).isLt)).trans
    (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm)⟩

omit F h action in
private noncomputable def isInitial_boundary_zero : IsInitial (boundary.{u} 0 : SSet.{u}) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ { app := fun m ↦ TypeCat.ofHom fun x ↦ (isEmpty_boundary_zero m).elim x
               naturality := fun _ _ _ ↦ by ext x; exact (isEmpty_boundary_zero _).elim x })
    fun Y g ↦ by apply SSet.hom_ext; intro m; ext x; exact (isEmpty_boundary_zero m).elim x

omit F h action in
private theorem eq_of_ofHoms_unit {C : Type*} [Category* C] {X Y : C} (u : X ⟶ Y)
    {A B : C} (f : A ⟶ B) (hf : (MorphismProperty.ofHoms fun _ : Unit ↦ u) f) :
    ∃ (hA : A = X) (hB : B = Y), f = (eqToIso hA).hom ≫ u ≫ (eqToIso hB).inv := by
  cases hf
  exact ⟨rfl, rfl, by simp⟩

omit F h action in
private theorem eq_of_edgeMarkingGenerator {A B : MarkedSSet.{u}} (f : A ⟶ B)
    (hf : edgeMarkingGenerator f) :
    ∃ (hA : A = flat.obj Δ[1]) (hB : B = sharp.obj Δ[1]),
      f = (eqToIso hA).hom ≫ flatToSharp.app Δ[1] ≫ (eqToIso hB).inv := by
  cases hf
  exact ⟨rfl, rfl, by simp⟩

omit F h action in
private theorem eq_of_flatBoundaryGenerators {A B : MarkedSSet.{u}} (f : A ⟶ B)
    (hf : flatBoundaryGenerators f) :
    ∃ m : ℕ, (MorphismProperty.ofHoms fun _ : Unit ↦ flat.map (boundary.{u} m).ι) f := by
  cases hf with
  | mk m => exact ⟨m, ⟨()⟩⟩

/-- **Main theorem of this file**: For every ∞-preoperad `A` and every marked ∞-operad `Z`,
precomposition with `A ⊗ (Δ¹)♭ ⟶ A ⊗ 𝔼₀♮` is a weak homotopy equivalence of mapping spaces. -/
theorem simplicialGeometricWeakEquivalences_precomp_smashPointedArrow
    (A : MarkedOver inertEdges.{u}) {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences
      (precomp ((smashPointedArrow F h action).app A) Z) := by
  obtain ⟨M, hC, hW, -, -, -, -, -⟩ := exists_modelCategory.{u}
  let := M
  suffices htriv : ∀ B : MarkedOver inertEdges.{u},
      trivialCofibrations (MarkedOver inertEdges.{u}) ((smashPointedArrow F h action).app B) by
    exact ((hW _).1 ((mem_trivialCofibrations_iff _).1 (htriv A)).2) Z hZ
  -- Set up limits, colimits, and right adjoints for `F₁` and `F₂`.
  have := isLocallyPresentable const_mem_inertEdges.{u}
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u}
    (C := MarkedOver inertEdges.{u})
  let F₁ := smashRight F h action pointedArrowPreoperad.{u}
  let F₂ := smashRight F h action (naturalPreoperad pointedOperadMap.{u})
  let k := smashPointedArrow F h action
  have : F₁.IsLeftAdjoint := isLeftAdjoint_smashRight F h action pointedArrowPreoperad.{u}
  have : F₂.IsLeftAdjoint :=
    isLeftAdjoint_smashRight F h action (naturalPreoperad pointedOperadMap.{u})
  let adj₁ := Adjunction.ofIsLeftAdjoint F₁
  let adj₂ := Adjunction.ofIsLeftAdjoint F₂
  let r := mateNatTrans adj₁ adj₂ k
  -- Helper: `pushoutCorner k (initial.to B)` has the same lifting properties as `k.app B`.
  have hinit_lift (B : MarkedOver inertEdges.{u}) {U V : MarkedOver inertEdges.{u}} (p : U ⟶ V) :
      HasLiftingProperty (k.app B) p ↔ HasLiftingProperty (pushoutCorner k (initial.to B)) p := by
    have hI₁ : IsInitial (F₁.obj (⊥_ MarkedOver inertEdges.{u})) :=
      initialIsInitial.isInitialObj F₁ _
    have hI₂ : IsInitial (F₂.obj (⊥_ MarkedOver inertEdges.{u})) :=
      initialIsInitial.isInitialObj F₂ _
    let e : pushout (F₁.map (initial.to B)) (k.app (⊥_ _)) ≅ F₁.obj B :=
      { hom := pushout.desc (𝟙 (F₁.obj B)) (hI₂.to _) (hI₁.hom_ext _ _)
        inv := pushout.inl _ _
        hom_inv_id := by
          apply pushout.hom_ext
          · simp
          · exact hI₂.hom_ext _ _
        inv_hom_id := by simp }
    have he : e.inv ≫ pushoutCorner k (initial.to B) = k.app B := by
      unfold pushoutCorner; exact pushout.inl_desc _ _ _
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : pushoutCorner k (initial.to B) = e.hom ≫ k.app B := by
        rw [← he, Iso.hom_inv_id_assoc]
      rw [this]
      have : HasLiftingProperty e.hom p := @hasLiftingProperty_of_isIso _ _ _ _ _ _ e.hom e.isIso_hom p
      have : HasLiftingProperty (k.app B) p := h
      exact inferInstance
    · rw [← he]
      have : HasLiftingProperty e.inv p := @hasLiftingProperty_of_isIso _ _ _ _ _ _ e.inv e.isIso_inv p
      have : HasLiftingProperty (pushoutCorner k (initial.to B)) p := h
      exact inferInstance
  -- Helper: if `k.app A` is a trivial cofibration, `k.app B` is a weak equivalence, and
  -- `pushoutCorner k f` is a cofibration, then `pushoutCorner k f` is a trivial cofibration.
  have hstep_triv {A₀ B₀ : MarkedOver inertEdges.{u}} (f : A₀ ⟶ B₀)
      (hA : trivialCofibrations (MarkedOver inertEdges.{u}) (k.app A₀))
      (hB : WeakEquivalence (k.app B₀))
      (hcof : Cofibration (pushoutCorner k f)) :
      trivialCofibrations (MarkedOver inertEdges.{u}) (pushoutCorner k f) := by
    have hinl : trivialCofibrations (MarkedOver inertEdges.{u})
        (pushout.inl (F₁.map f) (k.app A₀)) :=
      MorphismProperty.of_isPushout (IsPushout.of_hasPushout (F₁.map f) (k.app A₀)) hA
    have hwinl : WeakEquivalence (pushout.inl (F₁.map f) (k.app A₀)) :=
      ((mem_trivialCofibrations_iff _).1 hinl).2
    have hcomp : pushout.inl (F₁.map f) (k.app A₀) ≫ pushoutCorner k f = k.app B₀ :=
      pushout.inl_desc _ _ _
    have hweq : WeakEquivalence (pushoutCorner k f) :=
      (weakEquivalence_iff _).2 <|
        (weakEquivalences (MarkedOver inertEdges.{u})).of_precomp
          (pushout.inl (F₁.map f) (k.app A₀)) (pushoutCorner k f)
          ((weakEquivalence_iff _).1 hwinl) ((weakEquivalence_iff _).1 (hcomp.symm ▸ hB))
    exact (mem_trivialCofibrations_iff _).2 ⟨hcof, hweq⟩
  -- Helper: `k.app B` is a weak equivalence when `B` is flat `Δ[n]`.
  have hweq_flat (m : ℕ) (B₀ : MarkedOver inertEdges.{u}) (hB₀ : B₀.obj.left = flat.obj Δ[m]) :
      WeakEquivalence (k.app B₀) :=
    (hW _).2 fun W hW' ↦
      simplicialGeometricWeakEquivalences_precomp_smashPointedArrow_flatStdSimplex
        F h action m B₀ hB₀ hW'
  -- Step 1: Strong induction on `n` for all `f` with `f.hom.left` matching `flat.map (boundary n).ι`.
  have hflat : ∀ n : ℕ, ∀ {A₀ B₀ : MarkedOver inertEdges.{u}} (f : A₀ ⟶ B₀),
      (MorphismProperty.ofHoms fun _ : Unit ↦ flat.map (boundary.{u} n).ι) f.hom.left →
      trivialCofibrations (MarkedOver inertEdges.{u}) (pushoutCorner k f) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A₀ B₀ f hf
      obtain ⟨hA₀_left, hB₀_left, hf_eq⟩ := eq_of_ofHoms_unit _ f.hom.left hf
      -- First prove `k.app A₀` is a trivial cofibration using `ih`.
      have hA₀_triv : trivialCofibrations (MarkedOver inertEdges.{u}) (k.app A₀) := by
        rw [← fibrations_llp]
        intro U V p hp
        rw [hinit_lift, hasLiftingProperty_pushoutCorner_iff adj₁ adj₂ k]
        cases n with
        | zero =>
          -- `boundary 0` is initial in `SSet`, so `initial.to A₀` is an isomorphism!
          have hI : IsInitial (A₀.obj.left.obj) := by
            rw [congrArg MarkedSSet.obj hA₀_left]
            exact isInitial_boundary_zero
          have hI_obj : IsInitial A₀ := by
            have := underlying_isLeftAdjoint const_mem_inertEdges.{u}
            refine IsInitial.ofUniqueHom (fun X ↦ ObjectProperty.homMk (Over.homMk
              ⟨hI.to X.obj.left.obj, fun {e} _ ↦ by
                have hnone : IsEmpty (A₀.obj.left.obj _⦋0⦌) := ⟨fun x ↦
                  (isEmpty_boundary_zero (op ⦋0⦌)).elim
                    ((eqToHom (congrArg MarkedSSet.obj hA₀_left)).app (op ⦋0⦌) x)⟩
                exact (hnone.false (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e))).elim⟩
              (MarkedSSet.hom_ext (hI.hom_ext _ _)))) fun X g ↦
              MarkedOver.hom_ext (hI.hom_ext _ _)
          have : IsIso (initial.to A₀) := by
            have : initial.to A₀ = (initialIsInitial.uniqueUpToIso hI_obj).hom :=
              initialIsInitial.hom_ext _ _
            rw [this]; infer_instance
          exact hasLiftingProperty_of_isIso (initial.to A₀) (pullbackCorner r p)
        | succ m =>
          -- Use `hasLiftingProperty_of_boundary_of_dimension` on `pullbackCorner r p`!
          have hlow : ∀ j, j ≤ m →
              HasLiftingProperty (boundary.{u} j).ι (pullbackCorner r p).hom.left.hom := by
            intro j hj
            have h1 : HasLiftingProperty (flat.map (boundary.{u} j).ι)
                (pullbackCorner r p).hom.left := by
              have hG : ((MorphismProperty.ofHoms fun _ : Unit ↦
                  flat.map (boundary.{u} j).ι).inverseImage
                  (forgetBase inertEdges.{u})).rlp (pullbackCorner r p) := by
                intro X' Y' g hg
                rw [← hasLiftingProperty_pushoutCorner_iff adj₁ adj₂ k]
                exact ((fibrations_llp (C := MarkedOver inertEdges.{u})).ge _
                  (ih j (Nat.lt_succ_of_le hj) g hg)) p hp
              exact ((rlp_inverseImage_forgetBase_iff _ (pullbackCorner r p)).1 hG)
                (flat.map (boundary.{u} j).ι) ⟨()⟩
            refine ⟨fun {a b} sq ↦ ?_⟩
            have sq' : CommSq (flatAdjunction.homEquiv _ _ |>.symm a)
                (flat.map (boundary.{u} j).ι) (pullbackCorner r p).hom.left
                (flatAdjunction.homEquiv _ _ |>.symm b) :=
              ⟨MarkedSSet.hom_ext sq.w⟩
            have : sq'.HasLift := h1.sq_hasLift sq'
            exact CommSq.HasLift.mk' ⟨sq'.lift.hom,
              congrArg MarkedSSet.Hom.hom sq'.fac_left,
              congrArg MarkedSSet.Hom.hom sq'.fac_right⟩
          have hdim : HasLiftingProperty (initial.to (boundary.{u} (m + 1) : SSet.{u}))
              (pullbackCorner r p).hom.left.hom :=
            HigherToposTheory.SpacesSliceMapping.hasLiftingProperty_of_boundary_of_dimension
              (pullbackCorner r p).hom.left.hom m (initial.to (boundary.{u} (m + 1) : SSet.{u}))
              (m + 1) le_rfl hlow
          refine hasLiftingProperty_of_left_marked (initial.to A₀) (pullbackCorner r p) ?_
          have := underlying_isLeftAdjoint const_mem_inertEdges.{u}
          have hI_sset : IsInitial ((⊥_ MarkedOver inertEdges.{u}).obj.left.obj) :=
            initialIsInitial.isInitialObj (underlying inertEdges.{u}) _
          let e₀ : (⊥_ SSet.{u}) ≅ (⊥_ MarkedOver inertEdges.{u}).obj.left.obj :=
            initialIsInitial.uniqueUpToIso hI_sset
          let e₁ : (boundary.{u} (m + 1) : SSet.{u}) ≅ A₀.obj.left.obj :=
            (eqToIso (congrArg MarkedSSet.obj hA₀_left)).symm
          refine ⟨fun {a b} sq ↦ ?_⟩
          have hsq : CommSq (e₀.hom ≫ a.hom) (initial.to (boundary.{u} (m + 1) : SSet.{u}))
              (pullbackCorner r p).hom.left.hom (e₁.hom ≫ b.hom) :=
            ⟨initialIsInitial.hom_ext _ _⟩
          have : hsq.HasLift := hdim.sq_hasLift hsq
          let l_hom : A₀.obj.left ⟶ _ :=
            { hom := e₁.inv ≫ hsq.lift
              map_mem := by
                intro e he
                have hflat_m (M : MarkedSSet.{u}) (hM : M = flat.obj (boundary.{u} (m + 1))) :
                    ∀ u ∈ M.marked, ∃ x : M.obj _⦋0⦌, SSet.const x = u := by
                  subst hM; exact fun _ h ↦ h
                obtain ⟨x, rfl⟩ := hflat_m A₀.obj.left hA₀_left e he
                rw [SSet.const_comp]
                exact MarkedSSet.const_mem _ _ }
          refine CommSq.HasLift.mk' ⟨l_hom, MarkedSSet.hom_ext (hI_sset.hom_ext _ _),
            MarkedSSet.hom_ext ?_⟩
          change e₁.inv ≫ hsq.lift ≫ (pullbackCorner r p).hom.left.hom = b.hom
          rw [hsq.fac_right, Iso.inv_hom_id_assoc]
      -- Now apply `hstep_triv`!
      have hcof : Cofibration (pushoutCorner k f) := by
        rw [cofibration_iff, hC]
        change Mono ((underlying inertEdges.{u}).map (pushoutCorner k f))
        have := underlying_isLeftAdjoint const_mem_inertEdges.{u}
        have hmono_i : Mono (nerveEdge pointedArrow.{u}) := by
          have h1 : (stdSimplex.isoNerve 1).hom ≫ nerveMap pointedArrowFunctor.{u} =
              nerveEdge pointedArrow.{u} := by
            apply SSet.yonedaEquiv.injective
            refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
            exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
          have : pointedArrowFunctor.{u}.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
          have : Mono (nerveMap pointedArrowFunctor.{u}) :=
            HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ fun ⟨i⟩ ⟨j⟩ hij ↦ by
              have hn : (⟨FinitePointed.obj 0⟩ : PointedArity.{u}) ≠ ⟨FinitePointed.obj 1⟩ :=
                fun heq ↦ absurd (congrArg (fun N : PointedArity.{u} ↦ N.obj.arity) heq) (by decide)
              fin_cases i <;> fin_cases j
              · rfl
              · exact absurd hij hn
              · exact absurd hij.symm hn
              · rfl
          rw [← h1]; exact mono_comp _ _
        have hmono_f : Mono ((underlying inertEdges.{u}).map f) := by
          have hf_sset : (underlying inertEdges.{u}).map f =
              eqToHom (congrArg MarkedSSet.obj hA₀_left) ≫ (boundary.{u} n).ι ≫
                eqToHom (congrArg MarkedSSet.obj hB₀_left).symm := by
            have h1 := congrArg MarkedSSet.Hom.hom hf_eq
            change f.hom.left.hom = _
            rw [h1]
            change (eqToHom hA₀_left).hom ≫ (boundary.{u} n).ι ≫ (eqToHom hB₀_left.symm).hom = _
            rw [markedSSet_eqToHom_hom, markedSSet_eqToHom_hom]
          rw [hf_sset]
          exact mono_eqToHom_comp_comp (congrArg MarkedSSet.obj hA₀_left)
            (congrArg MarkedSSet.obj hB₀_left).symm (boundary.{u} n).ι
        let Q : (curriedTensor SSet.{u}).PushoutObjObj
            ((underlying inertEdges.{u}).map f) (nerveEdge pointedArrow.{u}) :=
          { pt := (underlying inertEdges.{u}).obj (pushout (F₁.map f) (k.app A₀))
            inl := (underlying inertEdges.{u}).map (pushout.inl (F₁.map f) (k.app A₀))
            inr := (underlying inertEdges.{u}).map (pushout.inr (F₁.map f) (k.app A₀))
            isPushout := (IsPushout.of_hasPushout (F₁.map f) (k.app A₀)).map
              (underlying inertEdges.{u})
            ι := (underlying inertEdges.{u}).map (pushoutCorner k f)
            inl_ι := ((underlying inertEdges.{u}).map_comp _ _).symm.trans
              (congrArg (underlying inertEdges.{u}).map (pushout.inl_desc _ _ _))
            inr_ι := ((underlying inertEdges.{u}).map_comp _ _).symm.trans
              (congrArg (underlying inertEdges.{u}).map (pushout.inr_desc _ _ _)) }
        exact SSet.mono_pushoutProduct Q
      exact hstep_triv f hA₀_triv (hweq_flat n B₀ hB₀_left) hcof
  -- Step 2: `edgeMarkingGenerator` (`flatToSharp.app Δ[1]`).
  have hsharp : ∀ {A₀ B₀ : MarkedOver inertEdges.{u}} (f : A₀ ⟶ B₀),
      edgeMarkingGenerator f.hom.left →
      trivialCofibrations (MarkedOver inertEdges.{u}) (pushoutCorner k f) := by
    intro A₀ B₀ f hf
    obtain ⟨hA₀_left, hB₀_left, hf_eq⟩ := eq_of_edgeMarkingGenerator f.hom.left hf
    have hA₀_triv : trivialCofibrations (MarkedOver inertEdges.{u}) (k.app A₀) := by
      have hmono_i : Mono (nerveEdge pointedArrow.{u}) := by
        have h1 : (stdSimplex.isoNerve 1).hom ≫ nerveMap pointedArrowFunctor.{u} =
            nerveEdge pointedArrow.{u} := by
          apply SSet.yonedaEquiv.injective
          refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
          exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
        have : pointedArrowFunctor.{u}.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
        have : Mono (nerveMap pointedArrowFunctor.{u}) :=
          HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ fun ⟨i⟩ ⟨j⟩ hij ↦ by
            have hn : (⟨FinitePointed.obj 0⟩ : PointedArity.{u}) ≠ ⟨FinitePointed.obj 1⟩ :=
              fun heq ↦ absurd (congrArg (fun N : PointedArity.{u} ↦ N.obj.arity) heq) (by decide)
            fin_cases i <;> fin_cases j
            · rfl
            · exact absurd hij hn
            · exact absurd hij.symm hn
            · rfl
        rw [← h1]; exact mono_comp _ _
      exact (mem_trivialCofibrations_iff _).2
        ⟨(cofibration_iff _).2 (by
          rw [hC]
          change Mono (A₀.obj.left.obj ◁ nerveEdge pointedArrow.{u})
          exact mono_whiskerLeft_sset A₀.obj.left.obj (nerveEdge pointedArrow.{u})),
          hweq_flat 1 A₀ hA₀_left⟩
    have hB₀_weq : WeakEquivalence (k.app B₀) :=
      (hW _).2 fun W hW' ↦
        simplicialGeometricWeakEquivalences_precomp_smashPointedArrow_sharpArrow
          F h action B₀ hB₀_left hW'
    have hcof : Cofibration (pushoutCorner k f) := by
      rw [cofibration_iff, hC]
      change Mono ((underlying inertEdges.{u}).map (pushoutCorner k f))
      have := underlying_isLeftAdjoint const_mem_inertEdges.{u}
      have hf_iso : IsIso ((underlying inertEdges.{u}).map f) := by
        have hf_sset : (underlying inertEdges.{u}).map f =
            eqToHom (congrArg MarkedSSet.obj hA₀_left) ≫
              eqToHom (congrArg MarkedSSet.obj hB₀_left).symm := by
          have h1 := congrArg MarkedSSet.Hom.hom hf_eq
          change f.hom.left.hom = _
          rw [h1]
          change (eqToHom hA₀_left).hom ≫ (flatToSharp.app Δ[1]).hom ≫ (eqToHom hB₀_left.symm).hom = _
          rw [markedSSet_eqToHom_hom, markedSSet_eqToHom_hom]
          exact congrArg (_ ≫ ·) (Category.id_comp _)
        rw [hf_sset]
        exact isIso_eqToHom_comp (congrArg MarkedSSet.obj hA₀_left)
          (congrArg MarkedSSet.obj hB₀_left).symm
      have hF₁_iso : IsIso ((underlying inertEdges.{u}).map (F₁.map f)) := by
        change IsIso ((underlying inertEdges.{u}).map f ▷ (Δ[1] : SSet.{u}))
        infer_instance
      have hF₂_iso : IsIso ((underlying inertEdges.{u}).map (F₂.map f)) := by
        change IsIso ((underlying inertEdges.{u}).map f ▷ E₀_obj.{u})
        infer_instance
      have hpo := (IsPushout.of_hasPushout (F₁.map f) (k.app A₀)).map (underlying inertEdges.{u})
      have hinr_iso : IsIso ((underlying inertEdges.{u}).map (pushout.inr (F₁.map f) (k.app A₀))) := by
        let inv_inr := hpo.desc
          (inv ((underlying inertEdges.{u}).map (F₁.map f)) ≫
            (underlying inertEdges.{u}).map (k.app A₀))
          (𝟙 _) (by rw [IsIso.hom_inv_id_assoc, Category.comp_id])
        refine ⟨⟨inv_inr, ?_, ?_⟩⟩
        · exact hpo.inr_desc _ _ _
        · apply hpo.hom_ext
          · rw [← Category.assoc, hpo.inl_desc, Category.assoc, ← hpo.w,
              IsIso.inv_hom_id_assoc, Category.comp_id]
          · rw [← Category.assoc, hpo.inr_desc, Category.id_comp, Category.comp_id]
      have hcomp : (underlying inertEdges.{u}).map (pushout.inr (F₁.map f) (k.app A₀)) ≫
          (underlying inertEdges.{u}).map (pushoutCorner k f) =
          (underlying inertEdges.{u}).map (F₂.map f) := by
        rw [← (underlying inertEdges.{u}).map_comp]
        unfold pushoutCorner
        rw [pushout.inr_desc]
      have : IsIso ((underlying inertEdges.{u}).map (pushout.inr (F₁.map f) (k.app A₀)) ≫
          (underlying inertEdges.{u}).map (pushoutCorner k f)) := hcomp.symm ▸ hF₂_iso
      have : IsIso ((underlying inertEdges.{u}).map (pushoutCorner k f)) :=
        IsIso.of_isIso_comp_left
          ((underlying inertEdges.{u}).map (pushout.inr (F₁.map f) (k.app A₀)))
          ((underlying inertEdges.{u}).map (pushoutCorner k f))
      infer_instance
    exact hstep_triv f hA₀_triv hB₀_weq hcof
  -- Step 3: Conclude for all `B` via `rlp_inverseImage_forgetBase_iff` + `weakSaturation_cofibrationGenerators`.
  intro B
  rw [← fibrations_llp]
  intro U V p hp
  rw [hinit_lift, hasLiftingProperty_pushoutCorner_iff adj₁ adj₂ k]
  have hgen : (cofibrationGenerators.inverseImage (forgetBase inertEdges.{u})).rlp
      (pullbackCorner r p) := by
    intro A₀ B₀ f hf
    rw [← hasLiftingProperty_pushoutCorner_iff adj₁ adj₂ k]
    rcases hf with h1 | h2
    · obtain ⟨m, hm⟩ := eq_of_flatBoundaryGenerators f.hom.left h1
      exact ((fibrations_llp (C := MarkedOver inertEdges.{u})).ge _ (hflat m f hm)) p hp
    · exact ((fibrations_llp (C := MarkedOver inertEdges.{u})).ge _ (hsharp f h2)) p hp
  have hsat : (MarkedOver.cofibrations inertEdges.{u}).rlp (pullbackCorner r p) := by
    have h1 : cofibrationGenerators.rlp (pullbackCorner r p).hom.left :=
      (rlp_inverseImage_forgetBase_iff _ _).1 hgen
    have h2 : MarkedSSet.cofibrations.rlp (pullbackCorner r p).hom.left := by
      rw [← HigherToposTheory.MarkedSSet.weakSaturation_cofibrationGenerators,
        HigherToposTheory.rlp_weakSaturation]
      exact h1
    intro X' Y' g hg
    have hg' : MarkedSSet.cofibrations g.hom.left := (MarkedSSet.cofibrations_iff _).2 hg
    exact hasLiftingProperty_of_left_marked g (pullbackCorner r p) (h2 g.hom.left hg')
  exact hsat (initial.to B) (cofibrations_initial const_mem_inertEdges.{u} B)

end WeakSaturation

/-- Package an objectwise isomorphism `L X ≅ X ⊗ B` natural on underlying marked simplicial sets
as a natural isomorphism `L ≅ smashRight F h action B`. -/
noncomputable def natIso_smashRight_of_obj_iso (B : MarkedOver inertEdges.{u})
    (L : MarkedOver inertEdges.{u} ⥤ MarkedOver inertEdges.{u})
    (e : ∀ X, (L.obj X).obj ≅ MarkedSSetOver.mk (X.obj.left ⊗ B.obj.left)
      ((X.obj.hom.hom ⊗ₘ B.obj.hom.hom) ≫ nerveProdComparison _ _ ≫ nerveMap F))
    (he : ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y),
      (L.map f).hom.left ≫ (e Y).hom.left = (e X).hom.left ≫ (f.hom.left ⊗ₘ 𝟙 B.obj.left)) :
    L ≅ smashRight F h action B :=
  NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk (P := markedEdgesIn inertEdges.{u})
      (X := L.obj X) (Y := (smashRight F h action B).obj X) (e X))
    (fun {_ _} f ↦ MarkedOver.hom_ext (congrArg MarkedSSet.Hom.hom (he f)))

/-- Each component of `smashPointedArrow` is a monomorphism on underlying simplicial sets. -/
theorem mono_smashPointedArrow_left (A : MarkedOver inertEdges.{u}) :
    Mono ((smashPointedArrow F h action).app A).hom.left.hom := by
  change Mono (A.obj.left.obj ◁ nerveEdge pointedArrow.{u})
  have hmono : Mono (nerveEdge pointedArrow.{u}) := by
    have h1 : (stdSimplex.isoNerve 1).hom ≫
        nerveMap (ULift.orderIso.monotone.functor ⋙ ComposableArrows.mk₁ pointedArrow.{u}) =
        nerveEdge pointedArrow.{u} := by
      apply SSet.yonedaEquiv.injective
      refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    have : (ULift.orderIso.monotone.functor ⋙ ComposableArrows.mk₁ pointedArrow.{u}).Faithful :=
      ⟨fun _ ↦ Subsingleton.elim _ _⟩
    have : Mono (nerveMap (ULift.orderIso.monotone.functor ⋙
        ComposableArrows.mk₁ pointedArrow.{u})) :=
      HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ fun ⟨i⟩ ⟨j⟩ hij ↦ by
        have hn : (⟨FinitePointed.obj 0⟩ : PointedArity.{u}) ≠ ⟨FinitePointed.obj 1⟩ := fun heq ↦
          absurd (congrArg (fun N : PointedArity.{u} ↦ N.obj.arity) heq) (by decide)
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hn
        · exact absurd hij.symm hn
        · rfl
    rw [← h1]
    exact mono_comp _ _
  exact mono_whiskerLeft_sset A.obj.left.obj (nerveEdge pointedArrow.{u})

/-- Each component of `smashPointedOneInclusion` is a monomorphism on underlying simplicial sets. -/
theorem mono_smashPointedOneInclusion_left (A : MarkedOver inertEdges.{u}) :
    Mono ((smashPointedOneInclusion F h action).app A).hom.left.hom := by
  change Mono (ι₁ : A.obj.left.obj ⟶ A.obj.left.obj ⊗ Δ[1])
  exact ⟨fun g₁ g₂ hg ↦ by simpa [ι₁] using congrArg (· ≫ fst _ _) hg⟩

end SmashFunctor

end HigherAlgebra.Operad
