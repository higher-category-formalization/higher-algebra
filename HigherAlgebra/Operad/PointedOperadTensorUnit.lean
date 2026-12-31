module

public import HigherAlgebra.FinitePointed.SmashLaws
public import HigherAlgebra.MarkedSimplicialSet.FlatObject
public import HigherAlgebra.Operad.Examples
public import HigherAlgebra.Operad.NaturalPreoperad
public import HigherAlgebra.Operad.PreoperadSmash
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.Operad.DirectSum
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Operad.PointedOperadAlgebras
import HigherAlgebra.Operad.PointedOperadArrow
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.NerveSectionRestriction
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Appendix.TerminalExtension
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Unit inclusions into the tensor square of the ∞-operad `𝔼₀`

Let `𝔼₀♮` be the naturally marked ∞-operad of finite pointed sets with morphisms having at most
one preimage per ordinary element, and let `𝔼₀♮ ⊗ 𝔼₀♮` be its marked smash product over the
lexicographic smash functor.

* For the point `{⟨1⟩}♭`, the projections identify `{⟨1⟩}♭ ⊗ 𝔼₀♮` and `𝔼₀♮ ⊗ {⟨1⟩}♭` with `𝔼₀♮`,
  and the unit inclusions into `𝔼₀♮ ⊗ 𝔼₀♮` are weak equivalences of ∞-preoperads.
* For the point `{⟨0⟩}♭`, the constant map `Δ[0] ⟶ N(Fin∗)` at `⟨0⟩` is an ∞-operad. Both
  `{⟨0⟩}♭ ⊗ 𝔼₀♮` and `𝔼₀♮ ⊗ {⟨0⟩}♭` map to `{⟨0⟩}♭`, while neither `𝔼₀♮` nor `𝔼₀♮ ⊗ 𝔼₀♮` does.
  Hence both inclusions of `{⟨0⟩}♭` fail to be weak equivalences of ∞-preoperads.

To prove the weak equivalence for `{⟨1⟩}♭`, we use the smash multiplication `μ : 𝔼₀♮ ⊗ 𝔼₀♮ ⟶ 𝔼₀♮`,
whose composites with the two unit inclusions are the projection isomorphisms. Factoring the
inclusion of the arrow `α : ⟨0⟩ ⟶ ⟨1⟩` as `Δ[1]♭ ⟶ Δ[1]♭ ⊗ Δ[1]♭ ⟶ 𝔼₀♮ ⊗ 𝔼₀♮ ⟶ 𝔼₀♮`, we show
that the first map is a weak equivalence via left marked anodyne extensions (after marking the
edges over `𝟙 ⟨0⟩`), and the second via relative right Kan extension from `Δ[1] × Δ[1]` to
`𝔼₀ × 𝔼₀`. Two-out-of-three then yields that `μ`, and hence both unit inclusions, are weak
equivalences.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open HigherToposTheory (IsCocartesianEdge MarkedSSet MarkedSSetOver nerveEdge nerveProdComparison
  nerveVertex overMappingSpace overMappingSpaceVertexEquiv simplicialGeometricWeakEquivalences
  simplicialLeftCone simplicialLeftConePoint trivialKanFibrations)
open HigherToposTheory.MarkedSSet (sharp sharpMapOverPrecomp sharpMapOverUnitEquiv)
open HigherToposTheory.TerminalExtension (hasLiftingProperty_iff_of_isTerminal)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert atMostOnePreimage comp_ρ_toFun_eq_some_iff ρ smashFunctor smashPair)

/-! ### Basic objects and maps -/

/-- The category of finite pointed sets and morphisms with at most one preimage per ordinary
element. -/
abbrev PointedArity : Type u := WideSubcategory atMostOnePreimage.{u}

/-- The object `⟨n⟩` in `PointedArity`. -/
abbrev pointedArityObj (n : ℕ) : PointedArity.{u} := ⟨FinitePointed.obj n⟩

/-- The structure map of `𝔼₀`. -/
noncomputable abbrev pointedIncl :
    nerve PointedArity.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})

private instance : Mono pointedIncl.{u} :=
  HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ fun M N h ↦ by
    cases M; cases N; exact congrArg _ h

/-- The smash functor preserves pairs of inert morphisms. -/
theorem isInert_smashFunctor_map {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
    (hf : IsInert f) (hg : IsInert g) :
    IsInert (smashFunctor.map (CategoryTheory.Prod.mkHom f g)) :=
  isInert_map_of_smash smashFunctor (fun _ _ ↦ rfl)
    (fun f' g' i j ↦ by
      change (𝟙 _ ≫ smashFunctor.map (CategoryTheory.Prod.mkHom f' g') ≫ 𝟙 _).toFun
        (some (smashPair (i, j))) = _
      rw [Category.id_comp, Category.comp_id]
      exact FinitePointed.smashFunctor_map_pair f' g' i j) f g hf hg

/-- The smash functor preserves morphisms with at most one preimage per ordinary element. -/
private theorem atMostOnePreimage_smashFunctor_map {M M' N N' : FinitePointed.{u}}
    (f : M ⟶ M') (g : N ⟶ N') (hf : atMostOnePreimage f) (hg : atMostOnePreimage g) :
    atMostOnePreimage (smashFunctor.map (CategoryTheory.Prod.mkHom f g)) := by
  intro t x y hx hy
  obtain ⟨⟨a, b⟩, rfl⟩ := smashPair.surjective t
  cases x with
  | none => exact absurd (Pointed.Hom.map_point _ |>.symm.trans hx) (Option.some_ne_none _).symm
  | some k =>
    cases y with
    | none => exact absurd (Pointed.Hom.map_point _ |>.symm.trans hy) (Option.some_ne_none _).symm
    | some l =>
      obtain ⟨⟨i, j⟩, rfl⟩ := smashPair.surjective k
      obtain ⟨⟨i', j'⟩, rfl⟩ := smashPair.surjective l
      replace hx := (FinitePointed.smashFunctor_map_pair f g i j).symm.trans hx
      replace hy := (FinitePointed.smashFunctor_map_pair f g i' j').symm.trans hy
      obtain ⟨a₁, ha₁, h₁⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨b₁, hb₁, e₁⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨a₂, ha₂, h₂⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨b₂, hb₂, e₂⟩ := Option.map_eq_some_iff.mp h₂
      have ⟨ea₁, eb₁⟩ := Prod.mk.inj (smashPair.injective e₁)
      have ⟨ea₂, eb₂⟩ := Prod.mk.inj (smashPair.injective e₂)
      rw [ea₁] at ha₁
      rw [ea₂] at ha₂
      rw [eb₁] at hb₁
      rw [eb₂] at hb₂
      rw [Option.some.inj (hf a _ _ ha₁ ha₂), Option.some.inj (hg b _ _ hb₁ hb₂)]

/-- The restriction of the smash functor to `PointedArity × PointedArity`. -/
private def smashPointed : PointedArity.{u} × PointedArity.{u} ⥤ PointedArity.{u} where
  obj X := ⟨smashFunctor.obj (X.1.obj, X.2.obj)⟩
  map f := ⟨smashFunctor.map (CategoryTheory.Prod.mkHom f.1.hom f.2.hom),
    atMostOnePreimage_smashFunctor_map f.1.hom f.2.hom f.1.property f.2.property⟩
  map_id X := WideSubcategory.hom_ext _ (smashFunctor.map_id (X.1.obj, X.2.obj))
  map_comp f g := WideSubcategory.hom_ext _
    (smashFunctor.map_comp (CategoryTheory.Prod.mkHom f.1.hom f.2.hom)
      (CategoryTheory.Prod.mkHom g.1.hom g.2.hom))

private theorem smashPointed_comp_inclusion :
    smashPointed.{u} ⋙ wideSubcategoryInclusion atMostOnePreimage.{u} =
      (wideSubcategoryInclusion atMostOnePreimage.{u}).prod
        (wideSubcategoryInclusion atMostOnePreimage.{u}) ⋙ smashFunctor :=
  rfl

/-- The nerve product comparison `N(C) ⊗ N(D) ⟶ N(C × D)` is an isomorphism. -/
private noncomputable def nerveProdIso (C D : Type u) [Category.{u} C] [Category.{u} D] :
    nerve C ⊗ nerve D ≅ nerve (C × D) where
  hom := nerveProdComparison C D
  inv :=
    { app _ := ↾fun x ↦ (x ⋙ CategoryTheory.Prod.fst C D, x ⋙ CategoryTheory.Prod.snd C D)
      naturality _ _ _ := rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    ext x
    change (((nerveProdComparison C D).app n x) ⋙ CategoryTheory.Prod.fst C D,
      ((nerveProdComparison C D).app n x) ⋙ CategoryTheory.Prod.snd C D) = x
    rw [HigherToposTheory.nerveProdComparison_app]
    exact Prod.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp; rfl)
      (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp; rfl)
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    ext x
    have happ := HigherToposTheory.nerveProdComparison_app C D n
      (x ⋙ CategoryTheory.Prod.fst C D, x ⋙ CategoryTheory.Prod.snd C D)
    change (nerveProdComparison C D).app n
      (x ⋙ CategoryTheory.Prod.fst C D, x ⋙ CategoryTheory.Prod.snd C D) = x
    rw [happ]
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
      apply Prod.ext <;> (simp; rfl)

@[reassoc]
private theorem nerveProdComparison_naturality {C₁ C₂ D₁ D₂ : Type u}
    [Category.{u} C₁] [Category.{u} C₂] [Category.{u} D₁] [Category.{u} D₂]
    (F : C₁ ⥤ C₂) (G : D₁ ⥤ D₂) :
    (nerveMap F ⊗ₘ nerveMap G) ≫ nerveProdComparison C₂ D₂ =
      nerveProdComparison C₁ D₁ ≫ nerveMap (F.prod G) := by
  apply NatTrans.ext
  funext n
  ext p
  let x₁ : Fin (n.unop.len + 1) ⥤ C₁ := p.1
  let x₂ : Fin (n.unop.len + 1) ⥤ D₁ := p.2
  have h₁ := HigherToposTheory.nerveProdComparison_app C₂ D₂ n
    ((nerveMap F).app n x₁, (nerveMap G).app n x₂)
  have h₂ := HigherToposTheory.nerveProdComparison_app C₁ D₁ n (x₁, x₂)
  change (nerveProdComparison C₂ D₂).app n ((nerveMap F).app n x₁, (nerveMap G).app n x₂) =
    (nerveMap (F.prod G)).app n ((nerveProdComparison C₁ D₁).app n (x₁, x₂))
  rw [h₁, h₂]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    apply Prod.ext
    · change F.map (x₁.map f) = 𝟙 _ ≫ F.map (x₁.map f) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    · change G.map (x₂.map f) = 𝟙 _ ≫ G.map (x₂.map f) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]

private theorem yonedaEquiv_nerveEdge {C : Type u} [Category.{u} C] {a b : C} (f : a ⟶ b) :
    SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f :=
  SSet.yonedaEquiv.apply_symm_apply _

/-- The naturally marked ∞-operad `𝔼₀♮`. -/
noncomputable abbrev pointedPreoperad : MarkedOver inertEdges.{u} :=
  naturalPreoperad pointedIncl.{u}

/-- The marked smash product of two ∞-preoperads. -/
noncomputable abbrev smashPreoperad (A B : MarkedOver inertEdges.{u}) :
    MarkedOver inertEdges.{u} :=
  preoperadProductOver smashFunctor isInert_smashFunctor_map A B

/-- The functorial action of `smashPreoperad` on morphisms. -/
@[expose] noncomputable def smashPreoperadMap {A A' B B' : MarkedOver inertEdges.{u}}
    (f : A ⟶ A') (g : B ⟶ B') : smashPreoperad A B ⟶ smashPreoperad A' B' :=
  ObjectProperty.homMk (Over.homMk (f.hom.left ⊗ₘ g.hom.left) (MarkedSSet.hom_ext (by
    have wf : f.hom.left.hom ≫ A'.obj.hom.hom = A.obj.hom.hom :=
      congrArg MarkedSSet.Hom.hom (Over.w f.hom)
    have wg : g.hom.left.hom ≫ B'.obj.hom.hom = B.obj.hom.hom :=
      congrArg MarkedSSet.Hom.hom (Over.w g.hom)
    change (f.hom.left.hom ⊗ₘ g.hom.left.hom) ≫ (A'.obj.hom.hom ⊗ₘ B'.obj.hom.hom) ≫
      nerveProdComparison _ _ ≫ nerveMap smashFunctor =
      (A.obj.hom.hom ⊗ₘ B.obj.hom.hom) ≫ nerveProdComparison _ _ ≫ nerveMap smashFunctor
    rw [← Category.assoc, tensorHom_comp_tensorHom, wf, wg])))

/-- The flat point over `⟨n⟩` as an ∞-preoperad. -/
noncomputable abbrev pointPreoperad (n : ℕ) : MarkedOver inertEdges.{u} :=
  MarkedOver.flat const_mem_inertEdges
    (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj n)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})

/-- The inclusion of the point `{⟨n⟩}♭` into `𝔼₀♮`. -/
@[expose] noncomputable def pointIncl (n : ℕ) : pointPreoperad.{u} n ⟶ pointedPreoperad.{u} :=
  MarkedOver.flatLift const_mem_inertEdges
    (SSet.const (ComposableArrows.mk₀ (pointedArityObj n)) :
      (Δ[0] : SSet.{u}) ⟶ nerve PointedArity.{u})
    ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))

/-- The left and right inclusions of `{⟨n⟩}♭ ⊗ 𝔼₀♮` and `𝔼₀♮ ⊗ {⟨n⟩}♭` into `𝔼₀♮ ⊗ 𝔼₀♮`. -/
@[expose] noncomputable def pointedLeftIncl (n : ℕ) :
    smashPreoperad (pointPreoperad.{u} n) pointedPreoperad ⟶
      smashPreoperad pointedPreoperad pointedPreoperad :=
  smashPreoperadMap (pointIncl n) (𝟙 _)

@[expose] noncomputable def pointedRightIncl (n : ℕ) :
    smashPreoperad pointedPreoperad (pointPreoperad.{u} n) ⟶
      smashPreoperad pointedPreoperad pointedPreoperad :=
  smashPreoperadMap (𝟙 _) (pointIncl n)

/-- Every morphism in `PointedArity` whose underlying map is inert gives an inert edge of `𝔼₀`. -/
private theorem isInertEdge_pointedIncl_of_isInert {M N : PointedArity.{u}} (f : M ⟶ N)
    (hf : IsInert f.hom) : IsInertEdge pointedIncl (nerveEdge f) := by
  have hE := isInfinityOperad_atMostOnePreimage.{u}
  obtain ⟨y, e, he⟩ := hE.1 M.obj N.obj f.hom hf (nerveVertex M) (ComposableArrows.ext₀ rfl)
  have h₁ : SSet.yonedaEquiv.symm e.edge = nerveEdge f := by
    rw [← cancel_mono pointedIncl, nerveEdge_comp_nerveMap]
    exact (symm_edge_comp_eq_nerveEdge_iff e f.hom).2 he.1
  exact ⟨⟨M.obj, N.obj, f.hom, nerveEdge_comp_nerveMap _ f, hf⟩, h₁ ▸ he.2⟩

/-- Extract an inert morphism in `PointedArity` from an edge of `𝔼₀` lying over an inert map. -/
private theorem exists_inert_pointedArity_of_edge (e : (Δ[1] : SSet.{u}) ⟶ nerve PointedArity.{u})
    {M M' : FinitePointed.{u}} {f : M ⟶ M'} (hf : e ≫ pointedIncl = nerveEdge f) (fi : IsInert f) :
    ∃ (A B : PointedArity.{u}) (u : A ⟶ B), e = nerveEdge u ∧ IsInert u.hom := by
  let s : ComposableArrows PointedArity.{u} 1 := SSet.yonedaEquiv e
  let u : s.obj 0 ⟶ s.obj 1 := s.map' 0 1
  have hsu : e = nerveEdge u := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_nerveEdge]
    exact ComposableArrows.ext₁ rfl rfl (by simp [u]; rfl)
  have hu : nerveEdge ((wideSubcategoryInclusion atMostOnePreimage).map u) = nerveEdge f := by
    rw [← nerveEdge_comp_nerveMap (wideSubcategoryInclusion atMostOnePreimage) u, ← hsu]
    exact hf
  have hA : Arrow.mk f = Arrow.mk u.hom :=
    ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective hu.symm)
  exact ⟨s.obj 0, s.obj 1, u, hsu,
    (show ∀ a : Arrow FinitePointed.{u}, Arrow.mk f = a → IsInert a.hom from
      fun a ha ↦ ha ▸ fi) _ hA⟩

/-- The smash multiplication `μ : 𝔼₀♮ ⊗ 𝔼₀♮ ⟶ 𝔼₀♮`. -/
private noncomputable def pointedMul :
    smashPreoperad pointedPreoperad.{u} pointedPreoperad ⟶ pointedPreoperad :=
  ObjectProperty.homMk (Over.homMk
    { hom := nerveProdComparison _ _ ≫ nerveMap smashPointed
      map_mem := by
        intro e he
        change (Δ[1] : SSet.{u}) ⟶ nerve PointedArity.{u} ⊗ nerve PointedArity.{u} at e
        obtain ⟨hx, hy⟩ := (MarkedSSet.mem_tensorObj_marked_iff
          pointedPreoperad.obj.left pointedPreoperad.obj.left e).1 he
        rw [marked_naturalPreoperad] at hx hy
        change e ≫ nerveProdComparison _ _ ≫ nerveMap smashPointed ∈
          pointedPreoperad.obj.left.marked
        rw [marked_naturalPreoperad]
        obtain ⟨⟨M, M', f, hf, fi⟩, -⟩ := hx
        obtain ⟨⟨N, N', g, hg, gi⟩, -⟩ := hy
        obtain ⟨A₁, B₁, u₁, hu₁, hu₁i⟩ := exists_inert_pointedArity_of_edge (e ≫ fst _ _) hf fi
        obtain ⟨A₂, B₂, u₂, hu₂, hu₂i⟩ := exists_inert_pointedArity_of_edge (e ≫ snd _ _) hg gi
        have hep : e ≫ nerveProdComparison _ _ =
            nerveEdge (CategoryTheory.Prod.mkHom u₁ u₂) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]
          have happ := HigherToposTheory.nerveProdComparison_app PointedArity.{u} PointedArity.{u}
            (op ⦋1⦌) (SSet.yonedaEquiv e)
          rw [happ]
          change Functor.prod' (SSet.yonedaEquiv (e ≫ fst _ _)) (SSet.yonedaEquiv (e ≫ snd _ _)) = _
          rw [hu₁, hu₂, yonedaEquiv_nerveEdge, yonedaEquiv_nerveEdge]
          exact ComposableArrows.ext₁ rfl rfl (by
            change CategoryTheory.Prod.mkHom u₁ u₂ =
              𝟙 _ ≫ CategoryTheory.Prod.mkHom u₁ u₂ ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id])
        rw [← Category.assoc, hep, nerveEdge_comp_nerveMap]
        exact isInertEdge_pointedIncl_of_isInert _
          (isInert_smashFunctor_map u₁.hom u₂.hom hu₁i hu₂i) }
    (MarkedSSet.hom_ext (by
      have hcomp₁ : nerveMap smashPointed.{u} ≫ pointedIncl =
          nerveMap (smashPointed ⋙ wideSubcategoryInclusion atMostOnePreimage) := by
        ext n x; rfl
      have hcomp₂ : nerveMap ((wideSubcategoryInclusion atMostOnePreimage.{u}).prod
          (wideSubcategoryInclusion atMostOnePreimage.{u}) ⋙ smashFunctor) =
          nerveMap ((wideSubcategoryInclusion atMostOnePreimage.{u}).prod
            (wideSubcategoryInclusion atMostOnePreimage.{u})) ≫ nerveMap smashFunctor := by
        ext n x; rfl
      change (nerveProdComparison _ _ ≫ nerveMap smashPointed) ≫ pointedIncl =
        (pointedIncl ⊗ₘ pointedIncl) ≫ nerveProdComparison _ _ ≫ nerveMap smashFunctor
      rw [Category.assoc, hcomp₁, smashPointed_comp_inclusion, hcomp₂,
        nerveProdComparison_naturality_assoc])))

/-- Every edge of `Δ[0]` is constant, so `flat.obj Δ[0]` is terminal in `MarkedSSet`. -/
private noncomputable def isTerminal_flatPoint :
    IsTerminal (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ ⟨stdSimplex.isTerminalObj₀.from X.obj, fun {_} _ ↦
      ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩)
    (fun _ _ ↦ MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

private theorem eqToHom_wideSubcategory_hom {M N : PointedArity.{u}} (h : M = N) :
    (eqToHom h).hom = eqToHom (congrArg WideSubcategory.obj h) := by
  subst h; rfl

/-- Strict left and right unit laws on `PointedArity`. -/
private theorem smashPointed_unit_left :
    ((Functor.const PointedArity.{u}).obj (pointedArityObj 1)).prod' (𝟭 _) ⋙ smashPointed =
      𝟭 _ := by
  have h := FinitePointed.smashFunctor_strict.{u}.2.1
  have hobj (M : PointedArity.{u}) :
      (((Functor.const PointedArity.{u}).obj (pointedArityObj 1)).prod' (𝟭 _) ⋙
        smashPointed).obj M = M := by
    cases M with | mk M =>
    exact congrArg WideSubcategory.mk (congrArg (fun F : FinitePointed.{u} ⥤ FinitePointed.{u} ↦
      F.obj M) h)
  refine CategoryTheory.Functor.ext hobj (fun M N f ↦ ?_)
  apply WideSubcategory.hom_ext
  have h' := CategoryTheory.Functor.congr_hom h f.hom
  change smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 _) f.hom) =
    (eqToHom (hobj M)).hom ≫ f.hom ≫ (eqToHom (hobj N).symm).hom
  rw [eqToHom_wideSubcategory_hom, eqToHom_wideSubcategory_hom]
  exact h'

private theorem smashPointed_unit_right :
    (𝟭 PointedArity.{u}).prod' ((Functor.const _).obj (pointedArityObj 1)) ⋙ smashPointed =
      𝟭 _ := by
  have h := FinitePointed.smashFunctor_strict.{u}.2.2
  have hobj (M : PointedArity.{u}) :
      ((𝟭 PointedArity.{u}).prod' ((Functor.const _).obj (pointedArityObj 1)) ⋙
        smashPointed).obj M = M := by
    cases M with | mk M =>
    exact congrArg WideSubcategory.mk (congrArg (fun F : FinitePointed.{u} ⥤ FinitePointed.{u} ↦
      F.obj M) h)
  refine CategoryTheory.Functor.ext hobj (fun M N f ↦ ?_)
  apply WideSubcategory.hom_ext
  have h' := CategoryTheory.Functor.congr_hom h f.hom
  change smashFunctor.map (CategoryTheory.Prod.mkHom f.hom (𝟙 _)) =
    (eqToHom (hobj M)).hom ≫ f.hom ≫ (eqToHom (hobj N).symm).hom
  rw [eqToHom_wideSubcategory_hom, eqToHom_wideSubcategory_hom]
  exact h'

/-- The composite `(pointIncl 1 ⊗ 𝟙) ≫ μ` has underlying map `snd`. -/
private theorem pointedLeftIncl_one_comp_mul_hom :
    (pointedLeftIncl.{u} 1 ≫ pointedMul).hom.left.hom =
      snd (pointPreoperad.{u} 1).obj.left.obj pointedPreoperad.obj.left.obj := by
  apply NatTrans.ext
  funext n
  ext p
  let x₁ : (Δ[0] : SSet.{u}).obj n := p.1
  let x₂ : Fin (n.unop.len + 1) ⥤ PointedArity.{u} := p.2
  let c₁ : Fin (n.unop.len + 1) ⥤ PointedArity.{u} :=
    (SSet.const (ComposableArrows.mk₀ (pointedArityObj 1)) :
      (Δ[0] : SSet.{u}) ⟶ nerve PointedArity.{u}).app n x₁
  have happ := HigherToposTheory.nerveProdComparison_app PointedArity.{u} PointedArity.{u} n (c₁, x₂)
  have hprod : Functor.prod' c₁ x₂ =
      x₂ ⋙ ((Functor.const PointedArity.{u}).obj (pointedArityObj 1)).prod' (𝟭 _) :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
      apply Prod.ext
      · change 𝟙 (pointedArityObj 1) = 𝟙 _ ≫ 𝟙 (pointedArityObj 1) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
      · change x₂.map f = 𝟙 _ ≫ x₂.map f ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
  change ((nerveProdComparison _ _).app n (c₁, x₂)) ⋙ smashPointed = x₂
  rw [happ, hprod, CategoryTheory.Functor.assoc, smashPointed_unit_left]
  rfl

/-- The composite `(𝟙 ⊗ pointIncl 1) ≫ μ` has underlying map `fst`. -/
private theorem pointedRightIncl_one_comp_mul_hom :
    (pointedRightIncl.{u} 1 ≫ pointedMul).hom.left.hom =
      fst pointedPreoperad.obj.left.obj (pointPreoperad.{u} 1).obj.left.obj := by
  apply NatTrans.ext
  funext n
  ext p
  let x₁ : Fin (n.unop.len + 1) ⥤ PointedArity.{u} := p.1
  let x₂ : (Δ[0] : SSet.{u}).obj n := p.2
  let c₂ : Fin (n.unop.len + 1) ⥤ PointedArity.{u} :=
    (SSet.const (ComposableArrows.mk₀ (pointedArityObj 1)) :
      (Δ[0] : SSet.{u}) ⟶ nerve PointedArity.{u}).app n x₂
  have happ := HigherToposTheory.nerveProdComparison_app PointedArity.{u} PointedArity.{u} n (x₁, c₂)
  have hprod : Functor.prod' x₁ c₂ =
      x₁ ⋙ (𝟭 PointedArity.{u}).prod' ((Functor.const _).obj (pointedArityObj 1)) :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
      apply Prod.ext
      · change x₁.map f = 𝟙 _ ≫ x₁.map f ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
      · change 𝟙 (pointedArityObj 1) = 𝟙 _ ≫ 𝟙 (pointedArityObj 1) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
  change ((nerveProdComparison _ _).app n (x₁, c₂)) ⋙ smashPointed = x₁
  rw [happ, hprod, CategoryTheory.Functor.assoc, smashPointed_unit_right]
  rfl

/-- Left projection isomorphism `{⟨1⟩}♭ ⊗ 𝔼₀♮ ≅ 𝔼₀♮`. -/
noncomputable def pointedLeftUnitIso :
    smashPreoperad (pointPreoperad.{u} 1) pointedPreoperad ≅ pointedPreoperad := by
  let f := pointedLeftIncl.{u} 1 ≫ pointedMul
  have hf : f.hom.left.hom = snd _ _ := pointedLeftIncl_one_comp_mul_hom
  let invLeft : pointedPreoperad.{u}.obj.left ⟶
      (smashPreoperad (pointPreoperad.{u} 1) pointedPreoperad).obj.left :=
    lift (isTerminal_flatPoint.from _) (𝟙 _)
  have hcomp : invLeft ≫ f.hom.left = 𝟙 _ :=
    MarkedSSet.hom_ext (by
      change lift _ (𝟙 _) ≫ f.hom.left.hom = 𝟙 _
      rw [hf, lift_snd])
  have hcomp' : f.hom.left ≫ invLeft = 𝟙 _ :=
    MarkedSSet.hom_ext (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
        change (f.hom.left.hom ≫ lift _ (𝟙 _)) ≫ snd _ _ = 𝟙 _ ≫ snd _ _
        rw [Category.assoc, lift_snd, Category.comp_id, hf, Category.id_comp]))
  let g : pointedPreoperad.{u} ⟶ smashPreoperad (pointPreoperad.{u} 1) pointedPreoperad :=
    ObjectProperty.homMk (Over.homMk invLeft (by
      rw [← Over.w f.hom, ← Category.assoc, hcomp, Category.id_comp]))
  exact ⟨f, g, MarkedOver.hom_ext (congrArg MarkedSSet.Hom.hom hcomp'),
    MarkedOver.hom_ext (congrArg MarkedSSet.Hom.hom hcomp)⟩

/-- Right projection isomorphism `𝔼₀♮ ⊗ {⟨1⟩}♭ ≅ 𝔼₀♮`. -/
noncomputable def pointedRightUnitIso :
    smashPreoperad pointedPreoperad (pointPreoperad.{u} 1) ≅ pointedPreoperad := by
  let f := pointedRightIncl.{u} 1 ≫ pointedMul
  have hf : f.hom.left.hom = fst _ _ := pointedRightIncl_one_comp_mul_hom
  let invLeft : pointedPreoperad.{u}.obj.left ⟶
      (smashPreoperad pointedPreoperad (pointPreoperad.{u} 1)).obj.left :=
    lift (𝟙 _) (isTerminal_flatPoint.from _)
  have hcomp : invLeft ≫ f.hom.left = 𝟙 _ :=
    MarkedSSet.hom_ext (by
      change lift (𝟙 _) _ ≫ f.hom.left.hom = 𝟙 _
      rw [hf, lift_fst])
  have hcomp' : f.hom.left ≫ invLeft = 𝟙 _ :=
    MarkedSSet.hom_ext (CartesianMonoidalCategory.hom_ext _ _
      (by
        change (f.hom.left.hom ≫ lift (𝟙 _) _) ≫ fst _ _ = 𝟙 _ ≫ fst _ _
        rw [Category.assoc, lift_fst, Category.comp_id, hf, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _))
  let g : pointedPreoperad.{u} ⟶ smashPreoperad pointedPreoperad (pointPreoperad.{u} 1) :=
    ObjectProperty.homMk (Over.homMk invLeft (by
      rw [← Over.w f.hom, ← Category.assoc, hcomp, Category.id_comp]))
  exact ⟨f, g, MarkedOver.hom_ext (congrArg MarkedSSet.Hom.hom hcomp'),
    MarkedOver.hom_ext (congrArg MarkedSSet.Hom.hom hcomp)⟩

theorem pointedLeftUnitIso_hom_left_hom :
    pointedLeftUnitIso.{u}.hom.hom.left.hom =
      snd (pointPreoperad.{u} 1).obj.left.obj pointedPreoperad.obj.left.obj := by
  dsimp only [pointedLeftUnitIso]
  exact pointedLeftIncl_one_comp_mul_hom

theorem pointedRightUnitIso_hom_left_hom :
    pointedRightUnitIso.{u}.hom.hom.left.hom =
      fst pointedPreoperad.obj.left.obj (pointPreoperad.{u} 1).obj.left.obj := by
  dsimp only [pointedRightUnitIso]
  exact pointedRightIncl_one_comp_mul_hom

private theorem pointedLeftUnitIso_hom_eq :
    pointedLeftUnitIso.{u}.hom = pointedLeftIncl 1 ≫ pointedMul := rfl

private theorem pointedRightUnitIso_hom_eq :
    pointedRightUnitIso.{u}.hom = pointedRightIncl 1 ≫ pointedMul := rfl

/-! ### The arrow `⟨0⟩ ⟶ ⟨1⟩` and its square -/

/-- The unique morphism `⟨0⟩ ⟶ ⟨1⟩` in `PointedArity`. -/
private def pointedAlpha : pointedArityObj.{u} 0 ⟶ pointedArityObj 1 :=
  ⟨⟨fun _ ↦ none, rfl⟩, fun _ _ _ h ↦ (Option.some_ne_none _ h.symm).elim⟩

private theorem eq_none_of_arity_zero
    (x : Option (ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity))) : x = none :=
  x.casesOn rfl fun i ↦ i.down.elim0

private theorem pointedHom_eq_of_arity_zero {M N : FinitePointed.{u}} (hM : M.arity = 0)
    (f g : M ⟶ N) : f = g := by
  cases M with | obj m =>
  subst hM
  apply Pointed.Hom.ext; funext a
  obtain rfl : a = none := eq_none_of_arity_zero a
  exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm

private theorem hom_ext_pointed {M N : PointedArity.{u}} {f g : M ⟶ N}
    (h : ∀ x, f.hom.toFun x = g.hom.toFun x) : f = g :=
  WideSubcategory.hom_ext _ (Pointed.Hom.ext (funext h))

private theorem hom_ext_zero {N : PointedArity.{u}} (f g : N ⟶ pointedArityObj 0) : f = g :=
  hom_ext_pointed fun _ ↦ (eq_none_of_arity_zero _).trans (eq_none_of_arity_zero _).symm

/-- The flat marked interval `Δ[1]♭` over `N(Fin∗)` via `α : ⟨0⟩ ⟶ ⟨1⟩`. -/
private noncomputable abbrev arrowPreoperad : MarkedOver inertEdges.{u} :=
  MarkedOver.flat const_mem_inertEdges (nerveEdge pointedAlpha ≫ pointedIncl)

/-- The inclusion of `Δ[1]♭` into `𝔼₀♮`. -/
private noncomputable def arrowIncl : arrowPreoperad.{u} ⟶ pointedPreoperad :=
  MarkedOver.flatLift const_mem_inertEdges (nerveEdge pointedAlpha) rfl

/-- The smash square of `Δ[1]♭`. -/
private noncomputable abbrev arrowSquare : MarkedOver inertEdges.{u} :=
  smashPreoperad arrowPreoperad.{u} arrowPreoperad

/-- The inclusion `Δ[1]♭ ⊗ Δ[1]♭ ⟶ 𝔼₀♮ ⊗ 𝔼₀♮`. -/
private noncomputable def arrowSquareIncl :
    arrowSquare.{u} ⟶ smashPreoperad pointedPreoperad pointedPreoperad :=
  smashPreoperadMap arrowIncl arrowIncl

/-- The diagonal map `Δ[1]♭ ⟶ Δ[1]♭ ⊗ Δ[1]♭`. -/
private noncomputable def arrowDiag : arrowPreoperad.{u} ⟶ arrowSquare :=
  MarkedOver.flatLift const_mem_inertEdges (lift (𝟙 _) (𝟙 _)) (by
    change lift (𝟙 _) (𝟙 _) ≫ ((nerveEdge pointedAlpha ≫ pointedIncl) ⊗ₘ
      (nerveEdge pointedAlpha ≫ pointedIncl)) ≫ nerveProdComparison _ _ ≫
        nerveMap smashFunctor = nerveEdge pointedAlpha ≫ pointedIncl
    have h₁ : lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) ≫
        ((nerveEdge pointedAlpha ≫ pointedIncl) ⊗ₘ (nerveEdge pointedAlpha ≫ pointedIncl)) =
        lift (nerveEdge pointedAlpha.hom) (nerveEdge pointedAlpha.hom) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [nerveEdge_comp_nerveMap]
      · simp [nerveEdge_comp_nerveMap]
    rw [← Category.assoc, h₁, ← Category.assoc,
      nerveEdge_comp_nerveMap (wideSubcategoryInclusion atMostOnePreimage) pointedAlpha]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]
    have happ := HigherToposTheory.nerveProdComparison_app FinitePointed.{u} FinitePointed.{u}
      (op ⦋1⦌) (SSet.yonedaEquiv (lift (nerveEdge pointedAlpha.hom) (nerveEdge pointedAlpha.hom)))
    rw [happ]
    exact ComposableArrows.ext₁ rfl rfl (pointedHom_eq_of_arity_zero rfl _ _))

private theorem arrowDiag_comp_arrowSquareIncl_comp_mul :
    arrowDiag.{u} ≫ arrowSquareIncl ≫ pointedMul = arrowIncl := by
  apply MarkedOver.hom_ext
  apply (cancel_mono pointedIncl).1
  have h₁ := congrArg MarkedSSet.Hom.hom (Over.w (arrowDiag.{u} ≫ arrowSquareIncl ≫ pointedMul).hom)
  have h₂ := congrArg MarkedSSet.Hom.hom (Over.w arrowIncl.{u}.hom)
  exact h₁.trans h₂.symm

/-! ### Step 1: The diagonal `Δ[1]♭ ⟶ Δ[1]♭ ⊗ Δ[1]♭` is a weak equivalence -/

/-- The edge `(0, 0) ⟶ (0, 1)` of `Δ[1] ⊗ Δ[1]`. -/
private noncomputable def edge01 : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)

/-- The edge `(0, 0) ⟶ (1, 0)` of `Δ[1] ⊗ Δ[1]`. -/
private noncomputable def edge10 : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

/-- The structure map of `Δ[1] ⊗ Δ[1]` over `N(Fin∗)`. -/
private noncomputable abbrev arrowSquareBase :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
  ((nerveEdge pointedAlpha ≫ pointedIncl) ⊗ₘ (nerveEdge pointedAlpha ≫ pointedIncl)) ≫
    nerveProdComparison _ _ ≫ nerveMap smashFunctor

private theorem edge01_comp_base :
    edge01.{u} ≫ arrowSquareBase = nerveEdge (𝟙 (FinitePointed.obj 0)) := by
  dsimp only [arrowSquareBase]
  rw [← Category.assoc, ← Category.assoc]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]
  have happ := HigherToposTheory.nerveProdComparison_app FinitePointed.{u} FinitePointed.{u}
    (op ⦋1⦌) (SSet.yonedaEquiv (edge01 ≫
      ((nerveEdge pointedAlpha ≫ pointedIncl) ⊗ₘ (nerveEdge pointedAlpha ≫ pointedIncl))))
  rw [happ]
  exact ComposableArrows.ext₁ rfl rfl (pointedHom_eq_of_arity_zero rfl _ _)

private theorem edge10_comp_base :
    edge10.{u} ≫ arrowSquareBase = nerveEdge (𝟙 (FinitePointed.obj 0)) := by
  dsimp only [arrowSquareBase]
  rw [← Category.assoc, ← Category.assoc]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]
  have happ := HigherToposTheory.nerveProdComparison_app FinitePointed.{u} FinitePointed.{u}
    (op ⦋1⦌) (SSet.yonedaEquiv (edge10 ≫
      ((nerveEdge pointedAlpha ≫ pointedIncl) ⊗ₘ (nerveEdge pointedAlpha ≫ pointedIncl))))
  rw [happ]
  exact ComposableArrows.ext₁ rfl rfl (pointedHom_eq_of_arity_zero rfl _ _)

private theorem mem_inertEdges_id_zero :
    nerveEdge (𝟙 (FinitePointed.obj.{u} 0)) ∈ inertEdges.{u} :=
  ⟨FinitePointed.obj 0, FinitePointed.obj 0, 𝟙 _, rfl, fun i ↦ i.down.elim0⟩

/-- `Δ[1] ⊗ Δ[1]` over `N(Fin∗)` with the two edges `(0,0)→(0,1)` and `(0,0)→(1,0)` marked. -/
private noncomputable abbrev arrowSquareMarked : MarkedOver inertEdges.{u} :=
  ⟨MarkedSSetOver.mk
    (MarkedSSet.ofEdges ((Δ[1] : SSet.{u}) ⊗ Δ[1]) {e | e = edge01 ∨ e = edge10})
    arrowSquareBase, by
    rintro e ((rfl | rfl) | ⟨x, rfl⟩)
    · change edge01 ≫ arrowSquareBase ∈ inertEdges
      rw [edge01_comp_base]; exact mem_inertEdges_id_zero
    · change edge10 ≫ arrowSquareBase ∈ inertEdges
      rw [edge10_comp_base]; exact mem_inertEdges_id_zero
    · change SSet.const x ≫ arrowSquareBase ∈ inertEdges
      rw [SSet.const_comp]; exact const_mem_inertEdges _⟩

/-- Marking the two edges `(0,0)→(0,1)` and `(0,0)→(1,0)` in `arrowSquare`. -/
private noncomputable def markTwoEdges : arrowSquare.{u} ⟶ arrowSquareMarked :=
  ObjectProperty.homMk (Over.homMk
    { hom := 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])
      map_mem := by
        intro e he
        let e' : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] := e
        obtain ⟨h₁, h₂⟩ := (MarkedSSet.mem_tensorObj_marked_iff
          arrowPreoperad.obj.left arrowPreoperad.obj.left e).1 he
        obtain ⟨x₁, hx₁⟩ := h₁
        obtain ⟨x₂, hx₂⟩ := h₂
        have hx₁' : SSet.const x₁ = e' ≫ fst (Δ[1] : SSet.{u}) Δ[1] := hx₁
        have hx₂' : SSet.const x₂ = e' ≫ snd (Δ[1] : SSet.{u}) Δ[1] := hx₂
        let x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ := (x₁, x₂)
        refine Or.inr ⟨x, ?_⟩
        change SSet.const x = e' ≫ 𝟙 _
        rw [Category.comp_id]
        apply CartesianMonoidalCategory.hom_ext
        · rw [← hx₁']; rfl
        · rw [← hx₂']; rfl }
    (MarkedSSet.hom_ext (Category.id_comp _)))

/-- In an ∞-operad, every edge over `𝟙 ⟨0⟩` is inert. -/
private theorem isInertEdge_of_over_id_zero {X : SSet.{u}} [X.Quasicategory]
    {q : X ⟶ FinitePointed.nerve.{u}} (hq : IsInfinityOperad q) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : e ≫ q = nerveEdge (𝟙 (FinitePointed.obj 0))) : IsInertEdge q e := by
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  let d := Edge.mk' s
  have hd : EdgeOver q d (𝟙 (FinitePointed.obj 0)) :=
    (symm_edge_comp_eq_nerveEdge_iff d _).1 he
  have hds₁ : IsDirectSum q (N := FinitePointed.obj 0) (fun i ↦ i.down.elim0) _
      (fun i ↦ i.down.elim0) := ⟨hd.source, fun i ↦ i.down.elim0⟩
  have hds₂ : IsDirectSum q (N := FinitePointed.obj 0) (fun i ↦ i.down.elim0) _
      (fun i ↦ i.down.elim0) := ⟨hd.target, fun i ↦ i.down.elim0⟩
  obtain ⟨g, hg, -, -, huniq⟩ := IsDirectSum.exists_invStruct hq.2.1 hds₁ hds₂
  have hgd : homMk g = homMk d := by
    have := SSet.HomotopyCategory.homMk_comp_homMk (huniq d fun i ↦ i.down.elim0).some
    rwa [SSet.HomotopyCategory.homMk_id, Category.comp_id] at this
  have : IsIso (homMk d) := hgd ▸ (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct g).2 hg
  exact isInertEdge_of_invStruct q
    ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct d).1 this)

/-- Marking `(0,0)→(0,1)` and `(0,0)→(1,0)` induces an isomorphism on mapping spaces into every
marked ∞-operad. -/
private theorem isIso_precomp_markTwoEdges {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    IsIso (precomp markTwoEdges.{u} Z) := by
  obtain ⟨_, hq, hZm⟩ := hZ
  apply isIso_of_yoneda_map_bijective
  intro K
  constructor
  · intro a b hab
    apply (tensorHomEquiv K arrowSquareMarked Z).injective
    apply MarkedOver.hom_ext
    have h := congrArg (tensorHomEquiv K arrowSquare Z) hab
    rw [tensorHomEquiv_naturality_left, tensorHomEquiv_naturality_left] at h
    let fa : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ K ⟶ Z.obj.left.obj :=
      (tensorHomEquiv K arrowSquareMarked Z a).hom.left.hom
    let fb : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ K ⟶ Z.obj.left.obj :=
      (tensorHomEquiv K arrowSquareMarked Z b).hom.left.hom
    have h₁ : (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ₘ 𝟙 K) ≫ fa =
        (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ₘ 𝟙 K) ≫ fb := congrArg (·.hom.left.hom) h
    have hid : (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ₘ 𝟙 K) = 𝟙 (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ K) :=
      id_tensorHom_id _ _
    rw [hid, Category.id_comp, Category.id_comp] at h₁
    exact h₁
  · intro a
    let f := tensorHomEquiv K arrowSquare Z a
    let fhom : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ K ⟶ Z.obj.left.obj := f.hom.left.hom
    have hfw : fhom ≫ Z.obj.hom.hom = fst ((Δ[1] : SSet.{u}) ⊗ Δ[1]) K ≫ arrowSquareBase :=
      congrArg MarkedSSet.Hom.hom (Over.w f.hom)
    let f' : ((tensor inertEdges).obj arrowSquareMarked).obj K ⟶ Z :=
      ObjectProperty.homMk (Over.homMk
        { hom := fhom
          map_mem := by
            intro e he
            let e' : (Δ[1] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ K := e
            obtain ⟨h₁, h₂⟩ := (MarkedSSet.mem_tensorObj_marked_iff
              arrowSquareMarked.obj.left (sharp.obj K) e).1 he
            rcases h₁ with (h₁ | h₁) | ⟨x, hx⟩
            · rw [hZm]
              refine isInertEdge_of_over_id_zero hq _ ?_
              have h₁' : e' ≫ fst ((Δ[1] : SSet.{u}) ⊗ Δ[1]) K = edge01 := h₁
              change (e' ≫ fhom) ≫ Z.obj.hom.hom = _
              rw [Category.assoc, hfw, ← Category.assoc, h₁', edge01_comp_base]
            · rw [hZm]
              refine isInertEdge_of_over_id_zero hq _ ?_
              have h₁' : e' ≫ fst ((Δ[1] : SSet.{u}) ⊗ Δ[1]) K = edge10 := h₁
              change (e' ≫ fhom) ≫ Z.obj.hom.hom = _
              rw [Category.assoc, hfw, ← Category.assoc, h₁', edge10_comp_base]
            · have hx' : SSet.const x = e' ≫ fst ((Δ[1] : SSet.{u}) ⊗ Δ[1]) K := hx
              refine f.hom.left.map_mem ((MarkedSSet.mem_tensorObj_marked_iff
                arrowSquare.obj.left (sharp.obj K) e).2 ⟨?_, h₂⟩)
              refine (MarkedSSet.mem_tensorObj_marked_iff
                arrowPreoperad.obj.left arrowPreoperad.obj.left (e ≫ fst _ _)).2 ⟨?_, ?_⟩
              · refine ⟨(fst (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) x, ?_⟩
                change SSet.const ((fst (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) x) =
                  (e' ≫ fst ((Δ[1] : SSet.{u}) ⊗ Δ[1]) K) ≫ fst _ _
                rw [← hx', SSet.const_comp]
              · refine ⟨(snd (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) x, ?_⟩
                change SSet.const ((snd (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋0⦌) x) =
                  (e' ≫ fst ((Δ[1] : SSet.{u}) ⊗ Δ[1]) K) ≫ snd _ _
                rw [← hx', SSet.const_comp] }
        (MarkedSSet.hom_ext hfw))
    refine ⟨(tensorHomEquiv K arrowSquareMarked Z).symm f', ?_⟩
    apply (tensorHomEquiv K arrowSquare Z).injective
    rw [tensorHomEquiv_naturality_left, Equiv.apply_symm_apply]
    apply MarkedOver.hom_ext
    exact Category.id_comp _

/-- Upper 2-simplex `(0,0) → (0,1) → (1,1)` of `Δ[1] ⊗ Δ[1]`. -/
private noncomputable def upperTri : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i.val ≤ 1 then 0 else 1, by
      intro i j hij; revert hij; fin_cases i <;> fin_cases j <;> decide⟩))
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i.val = 0 then 0 else 1, by
      intro i j hij; revert hij; fin_cases i <;> fin_cases j <;> decide⟩))

/-- Lower 2-simplex `(0,0) → (1,0) → (1,1)` of `Δ[1] ⊗ Δ[1]`. -/
private noncomputable def lowerTri : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i.val = 0 then 0 else 1, by
      intro i j hij; revert hij; fin_cases i <;> fin_cases j <;> decide⟩))
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i.val ≤ 1 then 0 else 1, by
      intro i j hij; revert hij; fin_cases i <;> fin_cases j <;> decide⟩))

private theorem δ₂_upperTri : stdSimplex.δ 2 ≫ upperTri.{u} = edge01 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [upperTri, edge01, Category.assoc, lift_fst]
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
  · simp only [upperTri, edge01, Category.assoc, lift_snd]
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl

private theorem δ₁_upperTri : stdSimplex.δ 1 ≫ upperTri.{u} = lift (𝟙 _) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [upperTri, Category.assoc, lift_fst]
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
  · simp only [upperTri, Category.assoc, lift_snd]
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl

private theorem δ₂_lowerTri : stdSimplex.δ 2 ≫ lowerTri.{u} = edge10 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lowerTri, edge10, Category.assoc, lift_fst]
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
  · simp only [lowerTri, edge10, Category.assoc, lift_snd]
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl

private theorem δ₁_lowerTri : stdSimplex.δ 1 ≫ lowerTri.{u} = lift (𝟙 _) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lowerTri, Category.assoc, lift_fst]
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
  · simp only [lowerTri, Category.assoc, lift_snd]
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl

/-- Filling a `Λ^0[2]` horn in a map with coCartesian first edge. -/
private theorem exists_triangle_of_cocartesian {X Y : SSet.{u}} {p : X ⟶ Y}
    {g : (Δ[1] : SSet.{u}) ⟶ X} (hg : IsCocartesianEdge p g) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hfg : stdSimplex.δ 1 ≫ g = stdSimplex.δ 1 ≫ f) (c : (Δ[2] : SSet.{u}) ⟶ Y)
    (hc₂ : stdSimplex.δ 2 ≫ c = g ≫ p) (hc₁ : stdSimplex.δ 1 ≫ c = f ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ 2 ≫ σ = g ∧ stdSimplex.δ 1 ≫ σ = f ∧ σ ≫ p = c := by
  let H := horn₂₀.isPushout.{u}
  let d := H.desc g f hfg
  have hd₂ : horn₂₀.ι₀₁ ≫ d = g := H.inl_desc _ _ _
  have hd₁ : horn₂₀.ι₀₂ ≫ d = f := H.inr_desc _ _ _
  have h₀ : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁.{u} := by
    rw [← cancel_mono (horn 2 0).ι]
    refine (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι 0).trans ?_
    rw [horn₂₀.ι₀₁, horn.ι_ι]
    exact congrArg stdSimplex.map (by decide)
  have sq : CommSq d (horn 2 0).ι p c := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₂, ← Category.assoc, horn.ι_ι, hc₂]
    · rw [← Category.assoc, hd₁, ← Category.assoc, horn.ι_ι, hc₁]⟩
  obtain ⟨l⟩ := ((HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn p g).1 hg 0 sq
    (by rw [h₀]; exact hd₂)).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, l.fac_left]
    exact hd₂
  · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, l.fac_left]
    exact hd₁

/-- Two monotone maps `Fin (n+1) → Fin 2` are pointwise comparable. -/
private theorem monotone_fin2_dichotomy {n : SimplexCategory} (a b : n ⟶ ⦋1⦌) :
    (∀ k, a.toOrderHom k ≤ b.toOrderHom k) ∨ (∀ k, b.toOrderHom k ≤ a.toOrderHom k) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hc
  have h₁ : a.toOrderHom i = 1 ∧ b.toOrderHom i = 0 := by
    generalize a.toOrderHom i = ai, b.toOrderHom i = bi at hi
    revert hi; fin_cases ai <;> fin_cases bi <;> decide
  have h₂ : a.toOrderHom j = 0 ∧ b.toOrderHom j = 1 := by
    generalize a.toOrderHom j = aj, b.toOrderHom j = bj at hj
    revert hj; fin_cases aj <;> fin_cases bj <;> decide
  rcases le_total i j with hij | hji
  · have := a.toOrderHom.monotone hij
    rw [h₁.1, h₂.1] at this; exact absurd this (by decide)
  · have := b.toOrderHom.monotone hji
    rw [h₂.2, h₁.2] at this; exact absurd this (by decide)

private def fin2PairToTri (x y : Fin 2) : Fin 3 :=
  if y = 0 then 0 else if x = 0 then 1 else 2

private theorem fin2PairToTri_mono {x₁ x₂ y₁ y₂ : Fin 2} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) : fin2PairToTri x₁ y₁ ≤ fin2PairToTri x₂ y₂ := by
  revert hx hy h₁ h₂
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> decide

private def pairToUpper {n : SimplexCategory} (a b : n ⟶ ⦋1⦌)
    (hab : ∀ k, a.toOrderHom k ≤ b.toOrderHom k) : n ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun k ↦ fin2PairToTri (a.toOrderHom k) (b.toOrderHom k),
    fun i j hij ↦ fin2PairToTri_mono (a.toOrderHom.monotone hij) (b.toOrderHom.monotone hij)
      (hab i) (hab j)⟩

private def pairToLower {n : SimplexCategory} (a b : n ⟶ ⦋1⦌)
    (hba : ∀ k, b.toOrderHom k ≤ a.toOrderHom k) : n ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun k ↦ fin2PairToTri (b.toOrderHom k) (a.toOrderHom k),
    fun i j hij ↦ fin2PairToTri_mono (b.toOrderHom.monotone hij) (a.toOrderHom.monotone hij)
      (hba i) (hba j)⟩

private theorem pairToUpper_diag {n : SimplexCategory} (a : n ⟶ ⦋1⦌) :
    pairToUpper a a (fun _ ↦ le_rfl) = a ≫ SimplexCategory.δ 1 := by
  ext k
  change (fin2PairToTri (a.toOrderHom k) (a.toOrderHom k)).val =
    ((SimplexCategory.δ 1).toOrderHom (a.toOrderHom k)).val
  generalize a.toOrderHom k = ak
  fin_cases ak <;> decide

private theorem pairToLower_diag {n : SimplexCategory} (a : n ⟶ ⦋1⦌) :
    pairToLower a a (fun _ ↦ le_rfl) = a ≫ SimplexCategory.δ 1 :=
  pairToUpper_diag a

/-- Value of the glued square on an `n`-simplex `(p₁, p₂)` of `Δ[1] ⊗ Δ[1]`. -/
private noncomputable def glueSquareEval {X : SSet.{u}} (τU τL : (Δ[2] : SSet.{u}) ⟶ X)
    (n : SimplexCategoryᵒᵖ) (p : (Δ[1] : SSet.{u}).obj n × (Δ[1] : SSet.{u}).obj n) : X.obj n :=
  let a := stdSimplex.objEquiv p.1
  let b := stdSimplex.objEquiv p.2
  if hab : ∀ k, a.toOrderHom k ≤ b.toOrderHom k then
    τU.app n (stdSimplex.objEquiv.symm (pairToUpper a b hab))
  else
    τL.app n (stdSimplex.objEquiv.symm
      (pairToLower a b ((monotone_fin2_dichotomy a b).resolve_left hab)))

private theorem glueSquareEval_pos {X : SSet.{u}} (τU τL : (Δ[2] : SSet.{u}) ⟶ X)
    (n : SimplexCategoryᵒᵖ) (p₁ p₂ : (Δ[1] : SSet.{u}).obj n)
    (hab : ∀ k, (stdSimplex.objEquiv p₁).toOrderHom k ≤ (stdSimplex.objEquiv p₂).toOrderHom k) :
    glueSquareEval τU τL n (p₁, p₂) =
      τU.app n (stdSimplex.objEquiv.symm (pairToUpper (stdSimplex.objEquiv p₁)
        (stdSimplex.objEquiv p₂) hab)) := by
  unfold glueSquareEval; dsimp only; split_ifs with h
  · rfl
  · exact (h hab).elim

private theorem glueSquareEval_neg {X : SSet.{u}} (τU τL : (Δ[2] : SSet.{u}) ⟶ X)
    (n : SimplexCategoryᵒᵖ) (p₁ p₂ : (Δ[1] : SSet.{u}).obj n)
    (hab : ¬ ∀ k, (stdSimplex.objEquiv p₁).toOrderHom k ≤ (stdSimplex.objEquiv p₂).toOrderHom k) :
    glueSquareEval τU τL n (p₁, p₂) =
      τL.app n (stdSimplex.objEquiv.symm (pairToLower (stdSimplex.objEquiv p₁)
        (stdSimplex.objEquiv p₂) ((monotone_fin2_dichotomy _ _).resolve_left hab))) := by
  unfold glueSquareEval; dsimp only; split_ifs with h
  · exact (hab h).elim
  · rfl

/-- Gluing two 2-simplices along their `d₁` edge defines a map out of `Δ[1] ⊗ Δ[1]`. -/
private noncomputable def glueSquare {X : SSet.{u}} (τU τL : (Δ[2] : SSet.{u}) ⟶ X)
    (h : stdSimplex.δ 1 ≫ τU = stdSimplex.δ 1 ≫ τL) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := by
  have hagree {n : SimplexCategory} (a b : n ⟶ ⦋1⦌)
      (hab : ∀ k, a.toOrderHom k ≤ b.toOrderHom k) (hba : ∀ k, b.toOrderHom k ≤ a.toOrderHom k) :
      τU.app (op n) (stdSimplex.objEquiv.symm (pairToUpper a b hab)) =
      τL.app (op n) (stdSimplex.objEquiv.symm (pairToLower a b hba)) := by
    obtain rfl : a = b := by ext k; exact le_antisymm (hab k) (hba k)
    rw [pairToUpper_diag a, pairToLower_diag a]
    have key (τ : (Δ[2] : SSet.{u}) ⟶ X) :
        τ.app (op n) (stdSimplex.objEquiv.symm (a ≫ SimplexCategory.δ 1)) =
        (stdSimplex.δ 1 ≫ τ).app (op n) (stdSimplex.objEquiv.symm a) := rfl
    rw [key τU, key τL, h]
  refine
    { app n := ↾fun p ↦ glueSquareEval τU τL n p
      naturality m n f := by
        ext ⟨p₁, p₂⟩
        change glueSquareEval τU τL n ((Δ[1] : SSet.{u}).map f p₁, (Δ[1] : SSet.{u}).map f p₂) =
          X.map f (glueSquareEval τU τL m (p₁, p₂))
        set a := stdSimplex.objEquiv p₁
        set b := stdSimplex.objEquiv p₂
        have hm₁ : stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f p₁) = f.unop ≫ a := rfl
        have hm₂ : stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f p₂) = f.unop ≫ b := rfl
        by_cases hab : ∀ k, a.toOrderHom k ≤ b.toOrderHom k
        · have hab' : ∀ k, (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f p₁)).toOrderHom k ≤
              (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f p₂)).toOrderHom k :=
            fun k ↦ hab (f.unop.toOrderHom k)
          rw [glueSquareEval_pos _ _ _ _ _ hab, glueSquareEval_pos _ _ _ _ _ hab']
          exact ConcreteCategory.congr_hom (τU.naturality f)
            (stdSimplex.objEquiv.symm (pairToUpper a b hab))
        · have hba : ∀ k, b.toOrderHom k ≤ a.toOrderHom k :=
            (monotone_fin2_dichotomy a b).resolve_left hab
          have hba' : ∀ k, (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f p₂)).toOrderHom k ≤
              (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f p₁)).toOrderHom k :=
            fun k ↦ hba (f.unop.toOrderHom k)
          rw [glueSquareEval_neg _ _ _ _ _ hab]
          by_cases hab' : ∀ k, (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f p₁)).toOrderHom k ≤
              (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f p₂)).toOrderHom k
          · rw [glueSquareEval_pos _ _ _ _ _ hab', hagree _ _ hab' hba']
            exact ConcreteCategory.congr_hom (τL.naturality f)
              (stdSimplex.objEquiv.symm (pairToLower a b hba))
          · rw [glueSquareEval_neg _ _ _ _ _ hab']
            exact ConcreteCategory.congr_hom (τL.naturality f)
              (stdSimplex.objEquiv.symm (pairToLower a b hba)) }

private theorem upperTri_comp_glueSquare {X : SSet.{u}} (τU τL : (Δ[2] : SSet.{u}) ⟶ X)
    (h : stdSimplex.δ 1 ≫ τU = stdSimplex.δ 1 ≫ τL) :
    upperTri ≫ glueSquare τU τL h = τU := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  let u := upperTri.{u}.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  change glueSquareEval τU τL (op ⦋2⦌) (u.1, u.2) =
    τU.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hab : ∀ k, (stdSimplex.objEquiv u.1).toOrderHom k ≤ (stdSimplex.objEquiv u.2).toOrderHom k := by
    intro k; fin_cases k <;> decide
  rw [glueSquareEval_pos _ _ _ _ _ hab]
  congr 1
  apply stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext k
  change (fin2PairToTri (if k.val ≤ 1 then 0 else 1) (if k.val = 0 then 0 else 1)).val = k.val
  fin_cases k <;> decide

private theorem lowerTri_comp_glueSquare {X : SSet.{u}} (τU τL : (Δ[2] : SSet.{u}) ⟶ X)
    (h : stdSimplex.δ 1 ≫ τU = stdSimplex.δ 1 ≫ τL) :
    lowerTri ≫ glueSquare τU τL h = τL := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  let l := lowerTri.{u}.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  change glueSquareEval τU τL (op ⦋2⦌) (l.1, l.2) =
    τL.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hnot : ¬ ∀ k, (stdSimplex.objEquiv l.1).toOrderHom k ≤
      (stdSimplex.objEquiv l.2).toOrderHom k := by
    intro hc; exact absurd (hc 1) (by decide)
  rw [glueSquareEval_neg _ _ _ _ _ hnot]
  congr 1
  apply stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext k
  change (fin2PairToTri (if k.val ≤ 1 then 0 else 1) (if k.val = 0 then 0 else 1)).val = k.val
  fin_cases k <;> decide

private theorem glueSquare_comp {X Y : SSet.{u}} (τU τL : (Δ[2] : SSet.{u}) ⟶ X)
    (h : stdSimplex.δ 1 ≫ τU = stdSimplex.δ 1 ≫ τL) (p : X ⟶ Y) (v : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y)
    (hU : τU ≫ p = upperTri ≫ v) (hL : τL ≫ p = lowerTri ≫ v) :
    glueSquare τU τL h ≫ p = v := by
  apply NatTrans.ext
  funext n
  ext ⟨p₁, p₂⟩
  change p.app n (glueSquareEval τU τL n (p₁, p₂)) = v.app n (p₁, p₂)
  set a := stdSimplex.objEquiv p₁
  set b := stdSimplex.objEquiv p₂
  by_cases hab : ∀ k, a.toOrderHom k ≤ b.toOrderHom k
  · rw [glueSquareEval_pos _ _ _ _ _ hab]
    have h₁ : p.app n (τU.app n (stdSimplex.objEquiv.symm (pairToUpper a b hab))) =
        (τU ≫ p).app n (stdSimplex.objEquiv.symm (pairToUpper a b hab)) := rfl
    rw [h₁, hU]
    change v.app n (upperTri.app n (stdSimplex.objEquiv.symm (pairToUpper a b hab))) =
      v.app n (p₁, p₂)
    congr 1
    apply Prod.ext
    · apply stdSimplex.objEquiv.injective; ext k
      have hk := hab k
      change (if (fin2PairToTri (a.toOrderHom k) (b.toOrderHom k)).val ≤ 1 then (0 : Fin 2) else 1).val =
        (a.toOrderHom k).val
      generalize a.toOrderHom k = ak, b.toOrderHom k = bk at hk ⊢
      revert hk; fin_cases ak <;> fin_cases bk <;> decide
    · apply stdSimplex.objEquiv.injective; ext k
      have hk := hab k
      change (if (fin2PairToTri (a.toOrderHom k) (b.toOrderHom k)).val = 0 then (0 : Fin 2) else 1).val =
        (b.toOrderHom k).val
      generalize a.toOrderHom k = ak, b.toOrderHom k = bk at hk ⊢
      revert hk; fin_cases ak <;> fin_cases bk <;> decide
  · rw [glueSquareEval_neg _ _ _ _ _ hab]
    have hba := (monotone_fin2_dichotomy a b).resolve_left hab
    have h₁ : p.app n (τL.app n (stdSimplex.objEquiv.symm (pairToLower a b hba))) =
        (τL ≫ p).app n (stdSimplex.objEquiv.symm (pairToLower a b hba)) := rfl
    rw [h₁, hL]
    change v.app n (lowerTri.app n (stdSimplex.objEquiv.symm (pairToLower a b hba))) =
      v.app n (p₁, p₂)
    congr 1
    apply Prod.ext
    · apply stdSimplex.objEquiv.injective; ext k
      have hk := hba k
      change (if (fin2PairToTri (b.toOrderHom k) (a.toOrderHom k)).val = 0 then (0 : Fin 2) else 1).val =
        (a.toOrderHom k).val
      generalize a.toOrderHom k = ak, b.toOrderHom k = bk at hk ⊢
      revert hk; fin_cases ak <;> fin_cases bk <;> decide
    · apply stdSimplex.objEquiv.injective; ext k
      have hk := hba k
      change (if (fin2PairToTri (b.toOrderHom k) (a.toOrderHom k)).val ≤ 1 then (0 : Fin 2) else 1).val =
        (b.toOrderHom k).val
      generalize a.toOrderHom k = ak, b.toOrderHom k = bk at hk ⊢
      revert hk; fin_cases ak <;> fin_cases bk <;> decide

/-- A map of marked simplicial sets is left marked anodyne if it has the left lifting property
against every map having the right lifting property for left marked anodyne maps. -/
private theorem leftMarkedAnodyne_of_llp_rlp {A B : MarkedSSet.{u}} (i : A ⟶ B)
    (h : ∀ {X Y : MarkedSSet.{u}} (p : X ⟶ Y), leftMarkedAnodyne.rlp p → HasLiftingProperty i p) :
    leftMarkedAnodyne i := by
  change HigherToposTheory.MarkedSSet.markedAnodyne
    (HigherToposTheory.MarkedSSet.oppositeFunctor.map i)
  rw [HigherToposTheory.MarkedSSet.markedAnodyne_iff_llp_rlp]
  intro X Y p hp
  have hp' : leftMarkedAnodyne.rlp (HigherToposTheory.MarkedSSet.oppositeFunctor.map p) := by
    rw [leftMarkedAnodyne_rlp_iff_oppositeFunctor]
    exact (HigherToposTheory.MarkedSSet.markedAnodyne.rlp.arrow_mk_iso_iff
      (Arrow.isoMk (HigherToposTheory.MarkedSSet.oppositeFunctorCompIso.app X)
        (HigherToposTheory.MarkedSSet.oppositeFunctorCompIso.app Y)
        (HigherToposTheory.MarkedSSet.oppositeFunctorCompIso.hom.naturality p).symm)).2 hp
  have h1 := h (HigherToposTheory.MarkedSSet.oppositeFunctor.map p) hp'
  exact (HigherToposTheory.MarkedSSet.hasLiftingProperty_oppositeFunctor_map_iff i p).2 h1

/-- The diagonal `arrowDiag ≫ markTwoEdges` is left marked anodyne. -/
private theorem leftMarkedAnodyneOver_arrowDiag_markTwoEdges :
    leftMarkedAnodyneOver inertEdges (arrowDiag.{u} ≫ markTwoEdges) := by
  apply leftMarkedAnodyne_of_llp_rlp
  intro X Y p hp
  obtain ⟨-, hm, hlift⟩ := (leftMarkedAnodyne_rlp_iff p).1 hp
  refine ⟨fun {u v} sq ↦ ?_⟩
  let u0 : (Δ[1] : SSet.{u}) ⟶ X.obj := u.hom
  let v0 : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y.obj := v.hom
  have hsq : lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) ≫ v0 = u0 ≫ p.hom :=
    ((congrArg (· ≫ v0) (Category.comp_id _).symm).trans (congrArg MarkedSSet.Hom.hom sq.w.symm))
  let x₀ : (Δ[0] : SSet.{u}) ⟶ X.obj := stdSimplex.δ 1 ≫ u0
  have hsrc01 : stdSimplex.δ 1 ≫ edge01.{u} ≫ v0 = x₀ ≫ p.hom := by
    have h₁ : stdSimplex.δ 1 ≫ edge01.{u} = stdSimplex.δ 1 ≫ lift (𝟙 _) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl)
    rw [← Category.assoc, h₁, Category.assoc, hsq, ← Category.assoc]
  have hsrc10 : stdSimplex.δ 1 ≫ edge10.{u} ≫ v0 = x₀ ≫ p.hom := by
    have h₁ : stdSimplex.δ 1 ≫ edge10.{u} = stdSimplex.δ 1 ≫ lift (𝟙 _) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl)
    rw [← Category.assoc, h₁, Category.assoc, hsq, ← Category.assoc]
  obtain ⟨e₁, he₁, h₁s, h₁p⟩ := hlift x₀ (edge01 ≫ v0)
    (v.map_mem (Or.inl (Or.inl rfl))) hsrc01
  obtain ⟨e₂, he₂, h₂s, h₂p⟩ := hlift x₀ (edge10 ≫ v0)
    (v.map_mem (Or.inl (Or.inr rfl))) hsrc10
  obtain ⟨τU, hU₂, hU₁, hUp⟩ := exists_triangle_of_cocartesian ((hm e₁).1 he₁).2 u0 h₁s
    (upperTri ≫ v0)
    (by rw [← Category.assoc, δ₂_upperTri, h₁p])
    (by rw [← Category.assoc, δ₁_upperTri, hsq])
  obtain ⟨τL, hL₂, hL₁, hLp⟩ := exists_triangle_of_cocartesian ((hm e₂).1 he₂).2 u0 h₂s
    (lowerTri ≫ v0)
    (by rw [← Category.assoc, δ₂_lowerTri, h₂p])
    (by rw [← Category.assoc, δ₁_lowerTri, hsq])
  let w0 : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X.obj := glueSquare τU τL (hU₁.trans hL₁.symm)
  let w : arrowSquareMarked.{u}.obj.left ⟶ X :=
    { hom := w0
      map_mem := by
        rintro e ((rfl | rfl) | ⟨x, rfl⟩)
        · change edge01 ≫ w0 ∈ X.marked
          rw [← δ₂_upperTri, Category.assoc, upperTri_comp_glueSquare, hU₂]; exact he₁
        · change edge10 ≫ w0 ∈ X.marked
          rw [← δ₂_lowerTri, Category.assoc, lowerTri_comp_glueSquare, hL₂]; exact he₂
        · change SSet.const x ≫ w0 ∈ X.marked
          rw [SSet.const_comp]; exact X.const_mem _ }
  refine CommSq.HasLift.mk' ⟨w, MarkedSSet.hom_ext ?_, MarkedSSet.hom_ext ?_⟩
  · change (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) ≫ 𝟙 _) ≫ w0 = u0
    rw [Category.comp_id, ← δ₁_upperTri, Category.assoc, upperTri_comp_glueSquare, hU₁]
  · exact glueSquare_comp τU τL (hU₁.trans hL₁.symm) p.hom v0 hUp hLp

/-- Every left marked anodyne map in `MarkedOver inertEdges` induces a weak equivalence of mapping
spaces into every marked ∞-operad. -/
private theorem simplicialGeometricWeakEquivalences_precomp_of_leftMarkedAnodyneOver
    {A B : MarkedOver inertEdges.{u}} (i : A ⟶ B) (hi : leftMarkedAnodyneOver inertEdges i)
    {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences (precomp i Z) := by
  have := MarkedOver.isLocallyPresentable const_mem_inertEdges.{u}
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u}
    (C := MarkedOver inertEdges.{u})
  have : HasFiniteLimits (MarkedOver inertEdges.{u}) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (MarkedOver inertEdges.{u}) :=
    hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  obtain ⟨_, ⟨h₁, -, -⟩, hm⟩ := hZ
  have hrlp : (leftMarkedAnodyneOver inertEdges).rlp
      ((isTerminalBase const_mem_inertEdges).from Z) := by
    rw [leftMarkedAnodyneOver_rlp_base_iff]
    refine ⟨(HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance, hm,
      fun x e he hx ↦ ?_⟩
    obtain ⟨M, N, f, rfl, hf⟩ := he
    obtain ⟨y, d, hd⟩ := h₁ M N f hf (SSet.yonedaEquiv x) (by
      rw [δ_one_nerveEdge] at hx
      have h' := congrArg SSet.yonedaEquiv hx
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] at h'
      exact h'.symm)
    refine ⟨SSet.yonedaEquiv.symm d.edge, hm.ge (isInertEdge_iff.2 ⟨M, N, f, hf, hd⟩),
      d.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv.symm_apply_apply x),
      (symm_edge_comp_eq_nerveEdge_iff d f).2 hd.1⟩
  refine HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations ?_
  rintro _ _ _ ⟨n⟩
  rw [← pushoutTensor_hasLift_iff_precomp (tensorCotensor const_mem_inertEdges)]
  exact (hasLiftingProperty_iff_of_isTerminal _ _ _ terminalIsTerminal
    (isTerminalBase const_mem_inertEdges)).2
    (hrlp _ (leftMarkedAnodyneOver_pushoutObjObj const_mem_inertEdges hi _))

/-- The diagonal `Δ[1]♭ ⟶ Δ[1]♭ ⊗ Δ[1]♭` induces weak equivalences on mapping spaces into all
marked ∞-operads. -/
private theorem simplicialGeometricWeakEquivalences_precomp_arrowDiag
    {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences (precomp arrowDiag.{u} Z) := by
  have h₁ := simplicialGeometricWeakEquivalences_precomp_of_leftMarkedAnodyneOver
    (arrowDiag.{u} ≫ markTwoEdges) leftMarkedAnodyneOver_arrowDiag_markTwoEdges hZ
  have h₂ : IsIso (precomp markTwoEdges.{u} Z) := isIso_precomp_markTwoEdges hZ
  have heq : precomp (arrowDiag.{u} ≫ markTwoEdges) Z =
      precomp markTwoEdges Z ≫ precomp arrowDiag Z := by
    simp [precomp, eHomWhiskerRight_comp]
  rw [heq] at h₁
  have hinv := (MorphismProperty.of_isIso simplicialGeometricWeakEquivalences
    (inv (precomp markTwoEdges.{u} Z)))
  have hcomp := simplicialGeometricWeakEquivalences.comp_mem _ _ hinv h₁
  rwa [IsIso.inv_hom_id_assoc] at hcomp

/-! ### Step 2: `Δ[1]♭ ⊗ Δ[1]♭ ⟶ 𝔼₀♮ ⊗ 𝔼₀♮` is a weak equivalence -/

/-- The functor `ULift (Fin 2) ⥤ PointedArity` picking out `α : ⟨0⟩ ⟶ ⟨1⟩`. -/
private abbrev arrowFunctor : ULift.{u} (Fin 2) ⥤ PointedArity.{u} :=
  ULift.orderIso.monotone.functor ⋙ ComposableArrows.mk₁ pointedAlpha

private abbrev legTarget (N : PointedArity.{u}) (j : Option (ULift.{u} (Fin N.obj.arity))) :
    ULift.{u} (Fin 2) :=
  match j with
  | none => ⟨0⟩
  | some _ => ⟨1⟩

private def leg (N : PointedArity.{u}) (j : Option (ULift.{u} (Fin N.obj.arity))) :
    N ⟶ arrowFunctor.obj (legTarget N j) :=
  match j with
  | none => ⟨⟨fun _ ↦ none, rfl⟩, fun _ _ _ h ↦ (Option.some_ne_none _ h.symm).elim⟩
  | some i => ⟨ρ N.obj i, fun k _ _ hx hy ↦ (FinitePointed.isInert_ρ N.obj i k).unique hx hy⟩

private theorem isInert_leg (N : PointedArity.{u}) (j) : IsInert (leg N j).hom := by
  rcases j with _ | i
  · exact fun i ↦ i.down.elim0
  · exact FinitePointed.isInert_ρ N.obj i

private theorem existsUnique_leg_comp (N : PointedArity.{u}) (d : ULift.{u} (Fin 2))
    (g : N ⟶ arrowFunctor.obj d) :
    ∃! y : Σ j, (legTarget N j ⟶ d), leg N y.1 ≫ arrowFunctor.map y.2 = g := by
  obtain ⟨d⟩ := d
  fin_cases d
  · refine ⟨⟨none, 𝟙 _⟩, hom_ext_zero _ _, ?_⟩
    rintro ⟨_ | i, h⟩ -
    · rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from h.down.down) (by decide)
  · have hsome (i) (h : legTarget N (some i) ⟶ ⟨1⟩) :
        leg N (some i) ≫ arrowFunctor.map h = leg N (some i) := by
      rw [Subsingleton.elim h (𝟙 _)]
      exact (congrArg (_ ≫ ·) (arrowFunctor.map_id _)).trans (Category.comp_id _)
    by_cases hg : ∃ i, g.hom.toFun (some i) = some ⟨(0 : Fin 1)⟩
    · obtain ⟨i, hi⟩ := hg
      have hg' : leg N (some i) = g := hom_ext_pointed fun x ↦ Option.ext fun a ↦ by
        obtain rfl : a = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
        refine (comp_ρ_toFun_eq_some_iff (𝟙 N.obj) i _ x).trans ⟨?_, fun hx ↦ ?_⟩
        · rintro rfl; exact hi
        · exact g.property _ _ _ hx hi
      refine ⟨⟨some i, 𝟙 _⟩, (hsome i _).trans hg', ?_⟩
      rintro ⟨_ | j, h⟩ hj
      · have h0 : (leg N none ≫ arrowFunctor.map h).hom.toFun (some i) = none :=
          (arrowFunctor.map h).hom.map_point
        exact absurd (h0.symm.trans ((congrArg (fun k ↦ k.hom.toFun (some i)) hj).trans hi))
          (Option.some_ne_none _).symm
      · have h₁ : leg N (some j) = leg N (some i) := (hsome j h).symm.trans (hj.trans hg'.symm)
        have h₂ : (ρ N.obj i).toFun (some j) = some ⟨0⟩ :=
          (congrArg (fun k ↦ k.hom.toFun (some j)) h₁).symm.trans
            ((comp_ρ_toFun_eq_some_iff (𝟙 N.obj) j _ _).2 rfl)
        obtain rfl : j = i := Option.some.inj ((comp_ρ_toFun_eq_some_iff (𝟙 N.obj) i _ _).1 h₂)
        exact congrArg (Sigma.mk _) (Subsingleton.elim _ _)
    · refine ⟨⟨none, ⟨⟨show (0 : Fin 2) ≤ 1 by decide⟩⟩⟩, hom_ext_pointed fun x ↦ ?_, ?_⟩
      · have h0 : (leg N none ≫ arrowFunctor.map ⟨⟨show (0 : Fin 2) ≤ 1 by decide⟩⟩).hom.toFun x =
            none := (arrowFunctor.map ⟨⟨show (0 : Fin 2) ≤ 1 by decide⟩⟩).hom.map_point
        rw [h0]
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

private theorem exists_leg_comp_eq_id (d : ULift.{u} (Fin 2)) :
    ∃ (j : _) (g : legTarget (arrowFunctor.obj d) j ⟶ d), IsIso g ∧
      leg _ j ≫ arrowFunctor.map g = 𝟙 _ := by
  obtain ⟨d⟩ := d
  fin_cases d
  · exact ⟨none, 𝟙 _, inferInstance, hom_ext_zero _ _⟩
  · refine ⟨some ⟨(0 : Fin 1)⟩, 𝟙 _, inferInstance, ?_⟩
    refine (congrArg (_ ≫ ·) (arrowFunctor.map_id _)).trans ((Category.comp_id _).trans ?_)
    refine hom_ext_pointed fun x ↦ Option.ext fun a ↦ ?_
    obtain rfl : a = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
    exact comp_ρ_toFun_eq_some_iff (𝟙 (FinitePointed.obj 1)) ⟨0⟩ _ x

/-- The product functor `ULift (Fin 2) × ULift (Fin 2) ⥤ PointedArity × PointedArity`. -/
private abbrev arrowSquareFunctor :
    ULift.{u} (Fin 2) × ULift.{u} (Fin 2) ⥤ PointedArity.{u} × PointedArity.{u} :=
  arrowFunctor.prod arrowFunctor

private abbrev pairLegTarget (MN : PointedArity.{u} × PointedArity.{u})
    (j : Option (ULift.{u} (Fin MN.1.obj.arity)) × Option (ULift.{u} (Fin MN.2.obj.arity))) :
    ULift.{u} (Fin 2) × ULift.{u} (Fin 2) :=
  (legTarget MN.1 j.1, legTarget MN.2 j.2)

private def pairLeg (MN : PointedArity.{u} × PointedArity.{u})
    (j : Option (ULift.{u} (Fin MN.1.obj.arity)) × Option (ULift.{u} (Fin MN.2.obj.arity))) :
    MN ⟶ arrowSquareFunctor.obj (pairLegTarget MN j) :=
  (leg MN.1 j.1, leg MN.2 j.2)

private theorem isInert_smash_pairLeg (MN : PointedArity.{u} × PointedArity.{u}) (j) :
    IsInert ((smashPointed ⋙ wideSubcategoryInclusion atMostOnePreimage).map (pairLeg MN j)) :=
  isInert_smashFunctor_map _ _ (isInert_leg MN.1 j.1) (isInert_leg MN.2 j.2)

/-- The ordinary elements of the smash targets of `pairLeg` are the ordinary elements of
`M ∧ N`. -/
private def pairLegEquiv (MN : PointedArity.{u} × PointedArity.{u}) :
    (Σ j, ULift.{u} (Fin ((smashPointed.obj (arrowSquareFunctor.obj (pairLegTarget MN j))).obj.arity))) ≃
      ULift.{u} (Fin (smashPointed.obj MN).obj.arity) where
  toFun
    | ⟨(none, none), k⟩ => (show Fin (0 * 0) from k.down).elim0
    | ⟨(none, some _), k⟩ => (show Fin (0 * 1) from k.down).elim0
    | ⟨(some _, none), k⟩ => (show Fin (1 * 0) from k.down).elim0
    | ⟨(some i, some j), _⟩ => smashPair (i, j)
  invFun k := ⟨(some (smashPair.symm k).1, some (smashPair.symm k).2),
    ⟨⟨0, by change 0 < 1 * 1; decide⟩⟩⟩
  left_inv := by
    rintro ⟨⟨_ | i, _ | j⟩, k⟩
    · exact (show Fin (0 * 0) from k.down).elim0
    · exact (show Fin (0 * 1) from k.down).elim0
    · exact (show Fin (1 * 0) from k.down).elim0
    · refine Sigma.ext (by simp) (heq_of_eq (ULift.ext (Fin.ext ?_)))
      have hk : k.down.val < 1 := k.down.isLt
      change 0 = k.down.val
      omega
  right_inv k := by
    dsimp only
    exact smashPair.apply_symm_apply k

private theorem smash_pairLeg_equiv (MN : PointedArity.{u} × PointedArity.{u}) (s) :
    ((smashPointed ⋙ wideSubcategoryInclusion atMostOnePreimage).map (pairLeg MN s.1)).toFun
      (some (pairLegEquiv MN s)) = some s.2 := by
  obtain ⟨⟨_ | i, _ | j⟩, k⟩ := s
  · exact (show Fin (0 * 0) from k.down).elim0
  · exact (show Fin (0 * 1) from k.down).elim0
  · exact (show Fin (1 * 0) from k.down).elim0
  · change (smashFunctor.map (CategoryTheory.Prod.mkHom (ρ MN.1.obj i) (ρ MN.2.obj j))).toFun
      (some (smashPair (i, j))) = some k
    rw [FinitePointed.smashFunctor_map_pair]
    have h₁ : (ρ MN.1.obj i).toFun (some i) = some ⟨0⟩ := by simp [FinitePointed.ρ_toFun]
    have h₂ : (ρ MN.2.obj j).toFun (some j) = some ⟨0⟩ := by simp [FinitePointed.ρ_toFun]
    rw [h₁, h₂]
    refine congrArg some (ULift.ext (Fin.ext ?_))
    have hk : k.down.val < 1 := k.down.isLt
    change (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))).val = k.down.val
    simp; omega

/-- Pullback of an ∞-operad along `N(P × P) ⟶ N(Fin∗)`: `Δ[1]♭ ⊗ Δ[1]♭ ⟶ 𝔼₀♮ ⊗ 𝔼₀♮` induces
weak equivalences on mapping spaces into all marked ∞-operads. -/
private theorem simplicialGeometricWeakEquivalences_precomp_arrowSquareIncl
    {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences (precomp arrowSquareIncl.{u} Z) := by
  obtain ⟨_, hq, hZm⟩ := id hZ
  let O := Z.obj.left.obj
  let q : O ⟶ FinitePointed.nerve.{u} := Z.obj.hom.hom
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have hqfib : categoricalFibrations q :=
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1
      hq.isOperadFibration.2
  let vF : PointedArity.{u} × PointedArity.{u} ⥤ FinitePointed.{u} :=
    smashPointed ⋙ wideSubcategoryInclusion atMostOnePreimage
  let v : nerve (PointedArity.{u} × PointedArity.{u}) ⟶ FinitePointed.nerve.{u} := nerveMap vF
  let X := pullback q v
  let k : X ⟶ O := pullback.fst q v
  let p : X ⟶ nerve (PointedArity.{u} × PointedArity.{u}) := pullback.snd q v
  have sq : IsPullback k p q v := IsPullback.of_hasPullback q v
  have hp : categoricalFibrations p := categoricalFibrations.of_isPullback sq hqfib
  have ip : InnerFibration p := ((quasicategoryIsofibrations_iff p).1
    (categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  have : X.Quasicategory := quasicategory_of_innerFibration p
  -- Reflection of coCartesian edges for edges over inert morphisms
  have hcocart_iff {e : (Δ[1] : SSet.{u}) ⟶ X} {M N : FinitePointed.{u}} {f : M ⟶ N}
      (hf : IsInert f) (he : e ≫ p ≫ v = nerveEdge f) :
      IsCocartesianEdge p e ↔ IsCocartesianEdge q (e ≫ k) := by
    constructor
    · intro hpe
      obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
      let d := Edge.mk' s
      have hd_eq : SSet.yonedaEquiv.symm (d.map k).edge = SSet.yonedaEquiv.symm s ≫ k :=
        (SSet.yonedaEquiv_symm_comp s k).symm
      have hd : EdgeOver q (d.map k) f := by
        rw [← symm_edge_comp_eq_nerveEdge_iff, hd_eq, Category.assoc, sq.w, ← Category.assoc]
        exact he
      obtain ⟨y', l, hl⟩ := hq.1 M N f hf _ hd.source
      have h' := isCocartesianEdge_map_of_isPullback sq d hpe l hl.2 (by
        rw [hl.1]
        have := congrArg SSet.yonedaEquiv he
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_nerveEdge] at this
        exact this.symm)
      rwa [hd_eq] at h'
    · intro hqk
      rw [HigherToposTheory.isCocartesianEdge_iff_shared] at hqk ⊢
      exact LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback sq e hqk
  -- The property on sections of `p` corresponding to bifunctors
  let Q (F : nerve (PointedArity.{u} × PointedArity.{u}) ⟶ X) : Prop :=
    ∀ MN j, IsCocartesianEdge p (nerveEdge (pairLeg MN j) ≫ F)
  let Q' (F : nerve (PointedArity.{u} × PointedArity.{u}) ⟶ O) : Prop :=
    ∀ e ∈ (smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj.left.marked,
      (e ≫ (nerveProdIso _ _).hom) ≫ F ∈ Z.obj.left.marked
  -- Show Q F ↔ Q' (F ≫ k) for sections F of p
  have hQ_iff (F : nerve (PointedArity.{u} × PointedArity.{u}) ⟶ X) (hF : F ≫ p = 𝟙 _) :
      Q F ↔ Q' (F ≫ k) := by
    have hFk : (F ≫ k) ≫ q = v := by
      rw [Category.assoc, sq.w, ← Category.assoc, hF, Category.id_comp]
    constructor
    · intro hQF e he
      change (Δ[1] : SSet.{u}) ⟶ nerve PointedArity.{u} ⊗ nerve PointedArity.{u} at e
      rw [hZm]
      obtain ⟨hx, hy⟩ := (MarkedSSet.mem_tensorObj_marked_iff
        pointedPreoperad.obj.left pointedPreoperad.obj.left e).1 he
      rw [marked_naturalPreoperad] at hx hy
      obtain ⟨⟨M, M', f₁, hf₁, fi₁⟩, -⟩ := hx
      obtain ⟨⟨N, N', f₂, hf₂, fi₂⟩, -⟩ := hy
      obtain ⟨A₁, B₁, u₁, hu₁, hu₁i⟩ := exists_inert_pointedArity_of_edge (e ≫ fst _ _) hf₁ fi₁
      obtain ⟨A₂, B₂, u₂, hu₂, hu₂i⟩ := exists_inert_pointedArity_of_edge (e ≫ snd _ _) hf₂ fi₂
      have hep : e ≫ (nerveProdIso _ _).hom =
          nerveEdge (CategoryTheory.Prod.mkHom u₁ u₂) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]
        have happ := HigherToposTheory.nerveProdComparison_app PointedArity.{u} PointedArity.{u}
          (op ⦋1⦌) (SSet.yonedaEquiv e)
        change (nerveProdComparison _ _).app (op ⦋1⦌) (SSet.yonedaEquiv e) = _
        rw [happ]
        change Functor.prod' (SSet.yonedaEquiv (e ≫ fst _ _)) (SSet.yonedaEquiv (e ≫ snd _ _)) = _
        rw [hu₁, hu₂, yonedaEquiv_nerveEdge, yonedaEquiv_nerveEdge]
        exact ComposableArrows.ext₁ rfl rfl (by
          change CategoryTheory.Prod.mkHom u₁ u₂ =
            𝟙 _ ≫ CategoryTheory.Prod.mkHom u₁ u₂ ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id])
      change (e ≫ (nerveProdIso _ _).hom) ≫ F ≫ k ∈ {e | IsInertEdge q e}
      rw [hep]
      let u : (A₁, A₂) ⟶ (B₁, B₂) := CategoryTheory.Prod.mkHom u₁ u₂
      let sf := vF.map u
      have hsf : IsInert sf := isInert_smashFunctor_map u₁.hom u₂.hom hu₁i hu₂i
      have hbase : (nerveEdge u ≫ F ≫ k) ≫ q = nerveEdge sf := by
        rw [Category.assoc, hFk, nerveEdge_comp_nerveMap]
      refine ⟨⟨_, _, sf, hbase, hsf⟩, ?_⟩
      let eF := (nerve.edgeMk u).map (F ≫ k)
      have heF : SSet.yonedaEquiv.symm eF.edge = nerveEdge u ≫ F ≫ k :=
        SSet.yonedaEquiv.injective (by
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]; rfl)
      rw [← heF]
      have hEdgeOver : EdgeOver q eF sf :=
        (symm_edge_comp_eq_nerveEdge_iff eF sf).1 ((congrArg (· ≫ q) heF).trans hbase)
      have hρ_lift (t : ULift.{u} (Fin (vF.obj (B₁, B₂)).arity)) :
          let ij := smashPair.symm t
          let c := (nerve.edgeMk (pairLeg (B₁, B₂) (some ij.1, some ij.2))).map (F ≫ k)
          IsCocartesianLift q c (ρ _ t) := by
        intro ij c
        have hcomp_ρ : vF.map (pairLeg (B₁, B₂) (some ij.1, some ij.2)) = ρ _ t := by
          apply Pointed.Hom.ext; funext x
          cases x with
          | none => exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
          | some w =>
            obtain ⟨⟨a, b⟩, rfl⟩ := smashPair.surjective w
            change (smashFunctor.map (CategoryTheory.Prod.mkHom
              (ρ B₁.obj ij.1) (ρ B₂.obj ij.2))).toFun (some (smashPair (a, b))) =
              (ρ (vF.obj (B₁, B₂)) t).toFun (some (smashPair (a, b)))
            rw [FinitePointed.smashFunctor_map_pair, FinitePointed.ρ_toFun, FinitePointed.ρ_toFun,
              FinitePointed.ρ_toFun]
            by_cases ha : some a = some ij.1 <;> by_cases hb : some b = some ij.2
            · obtain rfl := Option.some.inj ha; obtain rfl := Option.some.inj hb
              have ht : smashPair (ij.1, ij.2) = t := Equiv.apply_symm_apply _ t
              simp [ht]; rfl
            · have ht : smashPair (a, b) ≠ t := fun h ↦
                have h' : (a, b) = ij :=
                  (Equiv.symm_apply_apply smashPair (a, b)).symm.trans (congrArg smashPair.symm h)
                hb (congrArg (fun p : _ × _ ↦ some p.2) h')
              simp only [ha, hb, ↓reduceIte, Option.bind_some, Option.map_none]
              exact (ite_eq_right fun h ↦ absurd (Option.some.inj h) ht).symm
            · have ht : smashPair (a, b) ≠ t := fun h ↦
                have h' : (a, b) = ij :=
                  (Equiv.symm_apply_apply smashPair (a, b)).symm.trans (congrArg smashPair.symm h)
                ha (congrArg (fun p : _ × _ ↦ some p.1) h')
              simp only [ha, hb, ↓reduceIte, Option.bind_none]
              exact (ite_eq_right fun h ↦ absurd (Option.some.inj h) ht).symm
            · have ht : smashPair (a, b) ≠ t := fun h ↦
                have h' : (a, b) = ij :=
                  (Equiv.symm_apply_apply smashPair (a, b)).symm.trans (congrArg smashPair.symm h)
                ha (congrArg (fun p : _ × _ ↦ some p.1) h')
              simp only [ha, hb, ↓reduceIte, Option.bind_none]
              exact (ite_eq_right fun h ↦ absurd (Option.some.inj h) ht).symm
        have hc_eq : SSet.yonedaEquiv.symm c.edge =
            nerveEdge (pairLeg (B₁, B₂) (some ij.1, some ij.2)) ≫ F ≫ k :=
          SSet.yonedaEquiv.injective (by
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]; rfl)
        refine ⟨(symm_edge_comp_eq_nerveEdge_iff c _).1 (by
          rw [hc_eq, Category.assoc, hFk, nerveEdge_comp_nerveMap, hcomp_ρ]; rfl), ?_⟩
        rw [hc_eq, ← Category.assoc]
        exact (hcocart_iff (isInert_smash_pairLeg _ _) (by
          rw [Category.assoc, ← Category.assoc F, hF, Category.id_comp,
            nerveEdge_comp_nerveMap])).1 (hQF _ _)
      have hcomp_u (t : ULift.{u} (Fin (vF.obj (B₁, B₂)).arity)) :
          ∃ (a : ULift.{u} (Fin A₁.obj.arity)) (b : ULift.{u} (Fin A₂.obj.arity)),
            u ≫ pairLeg (B₁, B₂) (some (smashPair.symm t).1, some (smashPair.symm t).2) =
              pairLeg (A₁, A₂) (some a, some b) := by
        obtain ⟨a, ha⟩ := exists_comp_ρ_eq hu₁i (smashPair.symm t).1
        obtain ⟨b, hb⟩ := exists_comp_ρ_eq hu₂i (smashPair.symm t).2
        exact ⟨a, b, Prod.ext (WideSubcategory.hom_ext _ ha) (WideSubcategory.hom_ext _ hb)⟩
      choose a b hab using hcomp_u
      let d (t : ULift.{u} (Fin (vF.obj (B₁, B₂)).arity)) :=
        (nerve.edgeMk (pairLeg (A₁, A₂) (some (a t), some (b t)))).map (F ≫ k)
      have hτ (t) : Nonempty (Edge.CompStruct eF
          ((nerve.edgeMk (pairLeg (B₁, B₂)
            (some (smashPair.symm t).1, some (smashPair.symm t).2))).map (F ≫ k)) (d t)) :=
        ((nerve.nonempty_compStruct_iff _ _ _).2 (hab t)).map fun τ ↦ τ.map (F ≫ k)
      refine (isCocartesianEdge_iff_forall_ρ hq.1 hq.2.1 hsf hEdgeOver hρ_lift
        fun t ↦ (hτ t).some).2 fun t ↦ ?_
      have hd_eq : SSet.yonedaEquiv.symm (d t).edge =
          nerveEdge (pairLeg (A₁, A₂) (some (a t), some (b t))) ≫ F ≫ k :=
        SSet.yonedaEquiv.injective (by
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]; rfl)
      rw [hd_eq, ← Category.assoc]
      exact (hcocart_iff (isInert_smash_pairLeg _ _) (by
        rw [Category.assoc, ← Category.assoc F, hF, Category.id_comp,
          nerveEdge_comp_nerveMap])).1 (hQF _ _)
    · intro hQ' MN j
      refine (hcocart_iff (isInert_smash_pairLeg MN j) (by
        rw [Category.assoc, ← Category.assoc F, hF, Category.id_comp,
          nerveEdge_comp_nerveMap])).2 ?_
      have hmem : nerveEdge (pairLeg MN j) ≫ (nerveProdIso _ _).inv ∈
          (smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj.left.marked := by
        refine (MarkedSSet.mem_tensorObj_marked_iff
          pointedPreoperad.obj.left pointedPreoperad.obj.left _).2 ⟨?_, ?_⟩
        · rw [marked_naturalPreoperad]
          have h1 : (nerveEdge (pairLeg MN j) ≫ (nerveProdIso _ _).inv) ≫ fst _ _ =
              nerveEdge (leg MN.1 j.1) := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge,
              yonedaEquiv_nerveEdge]
            exact ComposableArrows.ext₁ rfl rfl (by
              change leg MN.1 j.1 = 𝟙 _ ≫ leg MN.1 j.1 ≫ 𝟙 _
              rw [Category.id_comp, Category.comp_id])
          change (nerveEdge (pairLeg MN j) ≫ (nerveProdIso _ _).inv) ≫ fst _ _ ∈
            {e | IsInertEdge pointedIncl e}
          rw [h1]
          exact isInertEdge_pointedIncl_of_isInert _ (isInert_leg MN.1 j.1)
        · rw [marked_naturalPreoperad]
          have h2 : (nerveEdge (pairLeg MN j) ≫ (nerveProdIso _ _).inv) ≫ snd _ _ =
              nerveEdge (leg MN.2 j.2) := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge,
              yonedaEquiv_nerveEdge]
            exact ComposableArrows.ext₁ rfl rfl (by
              change leg MN.2 j.2 = 𝟙 _ ≫ leg MN.2 j.2 ≫ 𝟙 _
              rw [Category.id_comp, Category.comp_id])
          change (nerveEdge (pairLeg MN j) ≫ (nerveProdIso _ _).inv) ≫ snd _ _ ∈
            {e | IsInertEdge pointedIncl e}
          rw [h2]
          exact isInertEdge_pointedIncl_of_isInert _ (isInert_leg MN.2 j.2)
      have hres : ((nerveEdge (pairLeg MN j) ≫ (nerveProdIso _ _).inv) ≫
          (nerveProdIso _ _).hom) ≫ F ≫ k ∈ {e | IsInertEdge q e} := by
        rw [← hZm]; exact hQ' _ hmem
      rw [Category.assoc (nerveEdge _), Iso.inv_hom_id, Category.comp_id] at hres
      exact (Category.assoc _ F k) ▸ hres.2
  -- Apply `categoricalEquivalences_restriction_nerveMap`
  have hmono : Mono (nerveMap arrowSquareFunctor.{u}) := by
    have : arrowSquareFunctor.{u}.Faithful := ⟨fun _ ↦ Prod.ext (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)⟩
    refine HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ ?_
    rintro ⟨⟨i₁⟩, ⟨i₂⟩⟩ ⟨⟨j₁⟩, ⟨j₂⟩⟩ hij
    have hn : pointedArityObj.{u} 0 ≠ pointedArityObj 1 := fun h ↦
      absurd (congrArg (fun N : PointedArity.{u} ↦ N.obj.arity) h) (by decide)
    have h₁ := congrArg Prod.fst hij
    have h₂ := congrArg Prod.snd hij
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
    all_goals first
      | rfl
      | exact absurd h₁ hn
      | exact absurd h₁.symm hn
      | exact absurd h₂ hn
      | exact absurd h₂.symm hn
  obtain ⟨d, hd, hd'⟩ := exists_overMappingSpace_precomp (p := p) (nerveMap arrowSquareFunctor)
    (Category.comp_id _)
  let θ := (mapsOverSubcomplex (𝟙 _) p Q).ι ≫ d
  have hθ : θ ≫ pullback.fst ((ihom (nerve (ULift.{u} (Fin 2) × ULift.{u} (Fin 2)))).map p)
      (functionSpaceDiagramPoint (nerveMap arrowSquareFunctor)) =
      mapsOverInclusion (𝟙 _) p Q ≫ (pre (nerveMap arrowSquareFunctor)).app X :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hd).trans (Category.assoc _ _ _).symm)
  have : InnerFibration (p ≫ 𝟙 _) := by rw [Category.comp_id]; exact ip
  have hθ₁ : categoricalEquivalences θ :=
    categoricalEquivalences_restriction_nerveMap hp (v := 𝟙 _) arrowSquareFunctor pairLeg
      (fun MN d g ↦ by
        obtain ⟨⟨j₁, f₁⟩, h₁, u₁⟩ := existsUnique_leg_comp MN.1 d.1 g.1
        obtain ⟨⟨j₂, f₂⟩, h₂, u₂⟩ := existsUnique_leg_comp MN.2 d.2 g.2
        refine ⟨⟨(j₁, j₂), (f₁, f₂)⟩, Prod.ext h₁ h₂, ?_⟩
        rintro ⟨⟨k₁, k₂⟩, ⟨g₁, g₂⟩⟩ hk
        have e₁ := u₁ ⟨k₁, g₁⟩ (congrArg Prod.fst hk)
        have e₂ := u₂ ⟨k₂, g₂⟩ (congrArg Prod.snd hk)
        cases e₁; cases e₂; rfl)
      (fun d ↦ by
        obtain ⟨j₁, g₁, _, h₁⟩ := exists_leg_comp_eq_id d.1
        obtain ⟨j₂, g₂, _, h₂⟩ := exists_leg_comp_eq_id d.2
        exact ⟨(j₁, j₂), (g₁, g₂),
          ⟨(inv g₁, inv g₂), Prod.ext (IsIso.hom_inv_id g₁) (IsIso.hom_inv_id g₂),
            Prod.ext (IsIso.inv_hom_id g₁) (IsIso.inv_hom_id g₂)⟩,
          Prod.ext h₁ h₂⟩)
      (fun MN c hc hcoc ↦ by
        refine isRelativeLimitDiagram_of_isPullback sq ?_
        let x := SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c ≫ k)
        have hx : simplicialLeftConePoint.app _ ≫ c ≫ k = SSet.const x :=
          (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
        have hleg_q (j) : (discreteConeLeg j ≫ c ≫ k) ≫ q = nerveEdge (vF.map (pairLeg MN j)) := by
          rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc, ← Category.assoc, hc j,
            nerveEdge_comp_nerveMap]
        have hx0 : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (vF.obj MN) := by
          have h₀ : stdSimplex.δ 1 ≫ discreteConeLeg (none, none) ≫ c ≫ k = SSet.const x :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ c ≫ k) (δ_one_discreteConeLeg _)).trans hx)
          have h₁ := congrArg (stdSimplex.δ 1 ≫ ·) (hleg_q (none, none))
          rw [δ_one_nerveEdge, ← Category.assoc, h₀, SSet.const_comp] at h₁
          exact const_vertex_injective h₁
        exact isRelativeLimitDiagram_of_isInertEdge hq.1 hq.2.1 (pairLegEquiv MN)
          (smash_pairLeg_equiv MN) hx0 hx (fun j ↦ ⟨⟨_, _, _, hleg_q j, isInert_smash_pairLeg MN j⟩,
            (hcocart_iff (isInert_smash_pairLeg MN j) (by
              rw [← Category.assoc, hc j, nerveEdge_comp_nerveMap])).1
              ((Category.comp_id p) ▸ hcoc j)⟩) hleg_q)
      (fun MN z hz ↦ by
        have hz' (j) : q.app (op ⦋0⦌) (k.app (op ⦋0⦌) (z j)) =
            ComposableArrows.mk₀ (vF.obj (arrowSquareFunctor.obj (pairLegTarget MN j))) := by
          have h := congrArg (fun f : X ⟶ FinitePointed.nerve.{u} ↦ f.app (op ⦋0⦌) (z j)) sq.w
          change q.app (op ⦋0⦌) (k.app (op ⦋0⦌) (z j)) = v.app (op ⦋0⦌) (p.app (op ⦋0⦌) (z j)) at h
          rw [h, hz j]
          exact ComposableArrows.ext₀ rfl
        obtain ⟨wO, eO, hwO, heO⟩ := hq.2.2 (vF.obj MN)
          (fun t ↦ k.app (op ⦋0⦌) (z (some (smashPair.symm t).1, some (smashPair.symm t).2)))
          (fun t ↦ (hz' _).trans (ComposableArrows.ext₀ rfl))
        have lift_zero (j : Option (ULift.{u} (Fin MN.1.obj.arity)) ×
            Option (ULift.{u} (Fin MN.2.obj.arity)))
            (hj : vF.obj (arrowSquareFunctor.obj (pairLegTarget MN j)) = FinitePointed.obj 0) :
            ∃ e : Edge wO (k.app (op ⦋0⦌) (z j)),
              IsCocartesianLift q e (vF.map (pairLeg MN j)) := by
          obtain ⟨y, d, hd⟩ := hq.1 _ _ (vF.map (pairLeg MN j)) (isInert_smash_pairLeg MN j) wO hwO
          have hy0 : q.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 0) :=
            hd.1.target.trans (congrArg ComposableArrows.mk₀ hj)
          have hz0 : q.app (op ⦋0⦌) (k.app (op ⦋0⦌) (z j)) =
              ComposableArrows.mk₀ (FinitePointed.obj 0) :=
            (hz' j).trans (congrArg ComposableArrows.mk₀ hj)
          obtain ⟨u, hu, hu₁, -, -⟩ := IsDirectSum.exists_invStruct (p := q) hq.2.1
            (N := FinitePointed.obj 0) (z := fun i ↦ i.down.elim0) (s := y)
            (s' := k.app (op ⦋0⦌) (z j)) (e := fun i ↦ i.down.elim0) (e' := fun i ↦ i.down.elim0)
            ⟨hy0, fun i ↦ i.down.elim0⟩ ⟨hz0, fun i ↦ i.down.elim0⟩
          have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct u).2 hu
          obtain ⟨d', ⟨τ⟩⟩ := exists_compStruct d u
          have hu₁' : EdgeOver q u (𝟙 (vF.obj (arrowSquareFunctor.obj (pairLegTarget MN j)))) := by
            rw [hj]; exact hu₁
          have hd' : EdgeOver q d' (vF.map (pairLeg MN j)) := by
            simpa only [Category.comp_id] using hd.1.comp τ hu₁'
          exact ⟨d', hd',
            (isCocartesianEdge_iff_of_compStruct τ hd.2).1 (isCocartesianEdge_of_isIso_homMk q u)⟩
        have key (j) : ∃ e : Edge wO (k.app (op ⦋0⦌) (z j)),
            IsCocartesianLift q e (vF.map (pairLeg MN j)) := by
          rcases j with ⟨_ | i₁, _ | i₂⟩
          · exact lift_zero (none, none) rfl
          · exact lift_zero (none, some i₂) rfl
          · exact lift_zero (some i₁, none) rfl
          · let t : ULift.{u} (Fin (vF.obj MN).arity) := smashPair (i₁, i₂)
            have ht : smashPair.symm t = (i₁, i₂) := Equiv.symm_apply_apply _ _
            have hρ : vF.map (pairLeg MN (some i₁, some i₂)) = ρ (vF.obj MN) t := by
              apply Pointed.Hom.ext; funext x
              cases x with
              | none => exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
              | some w =>
                obtain ⟨⟨a, b⟩, rfl⟩ := smashPair.surjective w
                change (smashFunctor.map (CategoryTheory.Prod.mkHom
                  (ρ MN.1.obj i₁) (ρ MN.2.obj i₂))).toFun (some (smashPair (a, b))) =
                  (ρ (vF.obj MN) t).toFun (some (smashPair (a, b)))
                rw [FinitePointed.smashFunctor_map_pair, FinitePointed.ρ_toFun, FinitePointed.ρ_toFun,
                  FinitePointed.ρ_toFun]
                by_cases ha : some a = some i₁ <;> by_cases hb : some b = some i₂
                · obtain rfl := Option.some.inj ha; obtain rfl := Option.some.inj hb
                  simp [t]; rfl
                · have hne : smashPair (a, b) ≠ t := fun h ↦
                    hb (congrArg (fun p : _ × _ ↦ some p.2) (smashPair.injective h))
                  simp only [ha, hb, ↓reduceIte, Option.bind_some, Option.map_none]
                  exact (ite_eq_right fun h ↦ absurd (Option.some.inj h) hne).symm
                · have hne : smashPair (a, b) ≠ t := fun h ↦
                    ha (congrArg (fun p : _ × _ ↦ some p.1) (smashPair.injective h))
                  simp only [ha, hb, ↓reduceIte, Option.bind_none]
                  exact (ite_eq_right fun h ↦ absurd (Option.some.inj h) hne).symm
                · have hne : smashPair (a, b) ≠ t := fun h ↦
                    ha (congrArg (fun p : _ × _ ↦ some p.1) (smashPair.injective h))
                  simp only [ha, hb, ↓reduceIte, Option.bind_none]
                  exact (ite_eq_right fun h ↦ absurd (Option.some.inj h) hne).symm
            have hzeq : k.app (op ⦋0⦌) (z (some (smashPair.symm t).1, some (smashPair.symm t).2)) =
                k.app (op ⦋0⦌) (z (some i₁, some i₂)) := by rw [ht]
            refine ⟨Edge.mk (eO t).edge (eO t).src_eq ((eO t).tgt_eq.trans hzeq), ?_⟩
            rw [hρ]
            exact heO t
        choose gO hgO using key
        have hw_cond : (SSet.const wO : (Δ[0] : SSet.{u}) ⟶ O) ≫ q =
            SSet.const (nerveVertex MN) ≫ v := by
          rw [SSet.const_comp, SSet.const_comp, hwO]
          exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
        let wMap : (Δ[0] : SSet.{u}) ⟶ X :=
          sq.lift (SSet.const wO) (SSet.const (nerveVertex MN)) hw_cond
        let w : X _⦋0⦌ := SSet.yonedaEquiv wMap
        have hw_eq : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ X) = wMap :=
          (SSet.yonedaEquiv_symm_zero w).symm.trans (Equiv.symm_apply_apply SSet.yonedaEquiv wMap)
        have hwk : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ X) ≫ k = SSet.const wO := by
          rw [hw_eq]; exact sq.lift_fst _ _ _
        have hwp : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ X) ≫ p = SSet.const (nerveVertex MN) := by
          rw [hw_eq]; exact sq.lift_snd _ _ _
        let g (j) : (Δ[1] : SSet.{u}) ⟶ X :=
          sq.lift (SSet.yonedaEquiv.symm (gO j).edge) (nerveEdge (pairLeg MN j)) (by
            rw [nerveEdge_comp_nerveMap]
            exact (symm_edge_comp_eq_nerveEdge_iff (gO j) _).2 (hgO j).1)
        refine ⟨w, g, const_vertex_injective (by rw [← SSet.const_comp]; exact hwp),
          fun j ↦ ⟨?_, ?_, ?_, ?_⟩⟩
        · apply sq.hom_ext
          · rw [Category.assoc, sq.lift_fst, hwk, (gO j).δ_one_yonedaEquiv_symm,
              SSet.yonedaEquiv_symm_zero]
          · rw [Category.assoc, sq.lift_snd, hwp, δ_one_nerveEdge]
        · apply sq.hom_ext
          · rw [Category.assoc, sq.lift_fst, SSet.const_comp, (gO j).δ_zero_yonedaEquiv_symm,
              SSet.yonedaEquiv_symm_zero]
          · rw [Category.assoc, sq.lift_snd, SSet.const_comp, hz j, δ_zero_nerveEdge]
        · exact sq.lift_snd _ _ _
        · rw [Category.comp_id]
          refine (hcocart_iff (isInert_smash_pairLeg MN j) (by
            rw [← Category.assoc, sq.lift_snd, nerveEdge_comp_nerveMap])).2 ?_
          rw [sq.lift_fst]
          exact (hgO j).2)
      (fun F _ ↦ by simp only [Q, Category.comp_id]) hθ
  have : InnerFibration (Over.mk p).hom := ip
  have : (Over.mk p).left.Quasicategory := ‹X.Quasicategory›
  have : (overMappingSpace (Over.mk (𝟙 _)) (Over.mk p)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have hQ_closed : ObjectProperty.IsClosedUnderIsomorphisms
      (fun F : (overMappingSpace (Over.mk (𝟙 _)) (Over.mk p)).HomotopyCategory ↦
        Q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left) := by
    refine ⟨fun {A B} i hA MN j ↦ ?_⟩
    obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv A)
      (G := HomotopyCategory.objEquiv B) i
    exact (isCocartesianEdge_comp_iff_of_homotopy (q := p) H hH _).1 (hA MN j)
  have hθ₂ : categoricalFibrations θ :=
    categoricalFibrations.comp_mem _ _
      (HigherToposTheory.categoricalFibrations_fullSubcategory_ι _) (hd' hmono hp)
  have hθ₃ : trivialKanFibrations θ := by
    rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms,
      ← SSet.categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨hθ₂, hθ₁⟩
  -- Transport `θ` from `X` over `N(P × P)` to `O` over `E₀ ⊗ E₀`
  obtain ⟨e₁, he₁⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq (Category.id_comp v) hQ_iff
  let φT : (smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj.left.obj ≅
      nerve (PointedArity.{u} × PointedArity.{u}) :=
    nerveProdIso PointedArity PointedArity
  have hφT : φT.hom ≫ v = (smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj.hom.hom := by
    change nerveProdComparison _ _ ≫ nerveMap vF =
      (pointedIncl ⊗ₘ pointedIncl) ≫ nerveProdComparison _ _ ≫ nerveMap smashFunctor
    rw [nerveProdComparison_naturality_assoc]
    rfl
  let Q_T (F : (smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj.left.obj ⟶ O) : Prop :=
    ∀ e ∈ (smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj.left.marked,
      e ≫ F ∈ Z.obj.left.marked
  have hreidx : ∃ e : (mapsOverSubcomplex
        (smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj.hom.hom q Q_T : SSet.{u}) ≅
        (mapsOverSubcomplex v q Q' : SSet.{u}),
      e.hom ≫ mapsOverInclusion v q Q' ≫ (pre φT.hom).app O = mapsOverInclusion _ q Q_T := by
    have hpre_inv : (pre φT.inv).app O ≫ (pre φT.hom).app O = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← pre_map, φT.hom_inv_id, pre_id]; rfl
    have hpre_hom : (pre φT.hom).app O ≫ (pre φT.inv).app O = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← pre_map, φT.inv_hom_id, pre_id]; rfl
    have hvert {A' B' : SSet.{u}} (u : A' ⟶ B') (s : ((ihom B').obj O) _⦋0⦌) :
        (SSet.functionSpaceVertexEquiv A' O).symm (((pre u).app O).app (op ⦋0⦌) s) =
          u ≫ (SSet.functionSpaceVertexEquiv B' O).symm s := by
      obtain ⟨F, rfl⟩ := (SSet.functionSpaceVertexEquiv B' O).surjective s
      apply (SSet.functionSpaceVertexEquiv A' O).injective
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      exact (SSet.functionSpaceVertexEquiv_pre u F).symm
    obtain ⟨f₁, hf₁⟩ := exists_comp_mapsOverInclusion (a := v) (p := q) (Q := Q')
      (mapsOverInclusion (smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj.hom.hom q Q_T ≫
        (pre φT.inv).app O)
      (by
        rw [Category.assoc, ← (pre φT.inv).naturality, mapsOverInclusion_comp_map_assoc]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        change ((pre φT.inv).app FinitePointed.nerve).app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv _ FinitePointed.nerve
            (smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj.hom.hom) =
          SSet.functionSpaceVertexEquiv _ FinitePointed.nerve v
        rw [SSet.functionSpaceVertexEquiv_pre, ← hφT, Iso.inv_hom_id_assoc])
      (fun t e he ↦ by
        change (e ≫ φT.hom) ≫ (SSet.functionSpaceVertexEquiv _ O).symm
          (((pre φT.inv).app O).app (op ⦋0⦌)
            ((mapsOverInclusion _ q Q_T).app (op ⦋0⦌) t)) ∈ Z.obj.left.marked
        rw [hvert, ← Category.assoc, Category.assoc e, Iso.hom_inv_id, Category.comp_id]
        exact prop_of_mapsOverSubcomplex t e he)
    obtain ⟨f₂, hf₂⟩ := exists_comp_mapsOverInclusion
      (a := (smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj.hom.hom) (p := q) (Q := Q_T)
      (mapsOverInclusion v q Q' ≫ (pre φT.hom).app O)
      (by
        rw [Category.assoc, ← (pre φT.hom).naturality, mapsOverInclusion_comp_map_assoc]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        change ((pre φT.hom).app FinitePointed.nerve).app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv _ FinitePointed.nerve v) =
          SSet.functionSpaceVertexEquiv _ FinitePointed.nerve
            (smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj.hom.hom
        rw [SSet.functionSpaceVertexEquiv_pre, hφT])
      (fun t e he ↦ by
        change e ≫ (SSet.functionSpaceVertexEquiv _ O).symm
          (((pre φT.hom).app O).app (op ⦋0⦌)
            ((mapsOverInclusion v q Q').app (op ⦋0⦌) t)) ∈ Z.obj.left.marked
        rw [hvert, ← Category.assoc]
        exact prop_of_mapsOverSubcomplex t e he)
    refine ⟨⟨f₁, f₂, ?_, ?_⟩, ?_⟩
    · rw [← cancel_mono (mapsOverInclusion _ q Q_T), Category.assoc, hf₂, reassoc_of% hf₁,
        hpre_inv, Category.comp_id, Category.id_comp]
    · rw [← cancel_mono (mapsOverInclusion v q Q'), Category.assoc, hf₁, reassoc_of% hf₂,
        hpre_hom, Category.comp_id, Category.id_comp]
    · rw [reassoc_of% hf₁, hpre_inv, Category.comp_id]
  obtain ⟨e₃, he₃⟩ := hreidx
  let k₁ : (Δ[1] : SSet.{u}) ≅ nerve (ULift.{u} (Fin 2)) := stdSimplex.isoNerve 1
  have hk₁ : k₁.hom ≫ nerveMap arrowFunctor = nerveEdge pointedAlpha := by
    apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let φA : arrowSquare.{u}.obj.left.obj ≅ nerve (ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) :=
    (k₁ ⊗ᵢ k₁) ≪≫ nerveProdIso _ _
  have hφA : φA.hom ≫ nerveMap arrowSquareFunctor = arrowSquareIncl.hom.left.hom ≫ φT.hom := by
    change ((k₁.hom ⊗ₘ k₁.hom) ≫ nerveProdComparison _ _) ≫ nerveMap arrowSquareFunctor =
      (nerveEdge pointedAlpha ⊗ₘ nerveEdge pointedAlpha) ≫ nerveProdComparison _ _
    rw [Category.assoc, ← nerveProdComparison_naturality, ← Category.assoc,
      tensorHom_comp_tensorHom, hk₁]
  have hφA_base : φA.hom ≫ nerveMap arrowSquareFunctor ≫ v = arrowSquare.obj.hom.hom := by
    rw [← Category.assoc, hφA, Category.assoc, hφT]
    exact congrArg MarkedSSet.Hom.hom (Over.w arrowSquareIncl.hom)
  obtain ⟨c₁, hc₁⟩ := exists_overMappingSpace_iso_of_isPullback sq (a := nerveMap arrowSquareFunctor) rfl
  obtain ⟨c₂, hc₂⟩ := exists_overMappingSpace_iso (p := q) φA hφA_base
  have : InnerFibration (Over.mk q).hom := iq
  have : (overMappingSpace (Over.mk arrowSquare.{u}.obj.hom.hom) (Over.mk q)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : Mono (pullback.fst ((ihom (Over.mk arrowSquare.{u}.obj.hom.hom).left).map q)
      (functionSpaceDiagramPoint (Over.mk arrowSquare.{u}.obj.hom.hom).hom)) :=
    ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  let E := e₃.hom ≫ e₁.inv ≫ θ ≫ c₁.hom ≫ c₂.hom
  refine hZ.simplicialGeometricWeakEquivalences_precomp arrowSquareIncl (Q := Q_T)
    (fun _ _ ↦ Iff.rfl) (D := overMappingSpace (Over.mk arrowSquare.{u}.obj.hom.hom) (Over.mk q))
    (pullback.fst ((ihom (Over.mk arrowSquare.{u}.obj.hom.hom).left).map q)
      (functionSpaceDiagramPoint (Over.mk arrowSquare.{u}.obj.hom.hom).hom)) (fun {K} h ↦ by
      constructor
      · rintro ⟨g, hg⟩
        rw [← uncurry_curry h, ← hg, ← uncurry_natural_right, Category.assoc]
        change uncurry (g ≫ pullback.fst ((ihom (Over.mk arrowSquare.{u}.obj.hom.hom).left).map q)
            (functionSpaceDiagramPoint (Over.mk arrowSquare.{u}.obj.hom.hom).hom) ≫
            (ihom (Over.mk arrowSquare.{u}.obj.hom.hom).left).map q) = _
        rw [pullback.condition, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)),
          LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint]
        rfl
      · intro hh
        refine ⟨pullback.lift (curry h) (stdSimplex.isTerminalObj₀.from K) ?_, pullback.lift_fst _ _ _⟩
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry]
        change h ≫ Z.obj.hom.hom = _
        rw [hh,
          stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from K)
            (SSet.const (stdSimplex.obj₀Equiv.symm 0)),
          LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint]
        rfl)
    (E := E) ?_ ?_
  · simp only [E, Category.assoc]
    change e₃.hom ≫ e₁.inv ≫ θ ≫ c₁.hom ≫ c₂.hom ≫
        pullback.fst ((ihom arrowSquare.{u}.obj.left.obj).map q)
          (functionSpaceDiagramPoint arrowSquare.{u}.obj.hom.hom) =
      mapsOverInclusion _ q Q_T ≫ (pre arrowSquareIncl.hom.left.hom).app O
    have he₁' : ∀ {W : SSet.{u}} (f : ((ihom (nerve (PointedArity.{u} × PointedArity.{u}))).obj O) ⟶ W),
        e₁.inv ≫ mapsOverInclusion (𝟙 _) p Q ≫ (ihom _).map k ≫ f =
          mapsOverInclusion v q Q' ≫ f := fun f ↦ by
      rw [← Category.assoc (mapsOverInclusion _ _ _), ← Category.assoc e₁.inv,
        (Iso.inv_comp_eq e₁).2 he₁.symm]
    rw [hc₂, reassoc_of% hc₁, reassoc_of% hθ, ← (pre (nerveMap arrowSquareFunctor)).naturality_assoc,
      he₁', ← NatTrans.comp_app, ← pre_map, hφA, pre_map, NatTrans.comp_app,
      ← Category.assoc (mapsOverInclusion _ _ _), ← Category.assoc e₃.hom, he₃]
  · rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hθ₃ ⊢
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _)
      (MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _)
        (MorphismProperty.comp_mem _ _ _ hθ₃
          (MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _)
            (MorphismProperty.rlp_of_isIso _ _))))

/-! ### Step 3: Weak equivalences for `μ` and the `{⟨1⟩}♭` inclusions -/

/-- Both `{⟨1⟩}♭` unit inclusions into `𝔼₀♮ ⊗ 𝔼₀♮` are weak equivalences of ∞-preoperads. -/
theorem simplicialGeometricWeakEquivalences_precomp_pointedUnit :
    (∀ Z : MarkedOver inertEdges.{u}, IsMarkedOperad Z →
      simplicialGeometricWeakEquivalences (precomp (pointedLeftIncl.{u} 1) Z)) ∧
    (∀ Z : MarkedOver inertEdges.{u}, IsMarkedOperad Z →
      simplicialGeometricWeakEquivalences (precomp (pointedRightIncl.{u} 1) Z)) := by
  obtain ⟨M, -, hW, -, -, -, -, -⟩ := exists_modelCategory.{u}
  let := M
  have h1 : weakEquivalences (MarkedOver inertEdges.{u}) arrowIncl.{u} :=
    (weakEquivalence_iff _).1 ((hW _).2 fun Z hZ ↦
      simplicialGeometricWeakEquivalences_precomp_pointedArrow pointedAlpha arrowIncl (Iso.refl _)
        (Category.id_comp _) hZ)
  have h2 : weakEquivalences (MarkedOver inertEdges.{u}) arrowDiag.{u} :=
    (weakEquivalence_iff _).1 ((hW _).2 fun _ hZ ↦
      simplicialGeometricWeakEquivalences_precomp_arrowDiag hZ)
  have h3 : weakEquivalences (MarkedOver inertEdges.{u}) arrowSquareIncl.{u} :=
    (weakEquivalence_iff _).1 ((hW _).2 fun _ hZ ↦
      simplicialGeometricWeakEquivalences_precomp_arrowSquareIncl hZ)
  have h23 : weakEquivalences (MarkedOver inertEdges.{u}) (arrowDiag.{u} ≫ arrowSquareIncl) :=
    (weakEquivalences _).comp_mem _ _ h2 h3
  have hmul : weakEquivalences (MarkedOver inertEdges.{u}) pointedMul.{u} := by
    have hcomp : weakEquivalences (MarkedOver inertEdges.{u})
        ((arrowDiag.{u} ≫ arrowSquareIncl) ≫ pointedMul) := by
      rwa [Category.assoc, arrowDiag_comp_arrowSquareIncl_comp_mul]
    exact (weakEquivalences _).of_precomp _ _ h23 hcomp
  have hL : weakEquivalences (MarkedOver inertEdges.{u}) (pointedLeftIncl.{u} 1) := by
    have hcomp : weakEquivalences (MarkedOver inertEdges.{u})
        (pointedLeftIncl.{u} 1 ≫ pointedMul) := by
      rw [← pointedLeftUnitIso_hom_eq]
      exact MorphismProperty.of_isIso (weakEquivalences _) pointedLeftUnitIso.hom
    exact (weakEquivalences _).of_postcomp _ _ hmul hcomp
  have hR : weakEquivalences (MarkedOver inertEdges.{u}) (pointedRightIncl.{u} 1) := by
    have hcomp : weakEquivalences (MarkedOver inertEdges.{u})
        (pointedRightIncl.{u} 1 ≫ pointedMul) := by
      rw [← pointedRightUnitIso_hom_eq]
      exact MorphismProperty.of_isIso (weakEquivalences _) pointedRightUnitIso.hom
    exact (weakEquivalences _).of_postcomp _ _ hmul hcomp
  exact ⟨(hW _).1 ((weakEquivalence_iff _).2 hL), (hW _).1 ((weakEquivalence_iff _).2 hR)⟩

/-! ### Step 4: The `{⟨0⟩}♭` counterexample -/

private instance : Subsingleton (FinitePointed.obj.{u} 0 ⟶ FinitePointed.obj 0) :=
  ⟨fun f g ↦ Pointed.Hom.ext (funext fun x ↦ by
    rw [eq_none_of_arity_zero x, f.map_point, g.map_point])⟩

/-- The constant map `Δ[0] ⟶ N(Fin∗)` at `⟨0⟩` is an ∞-operad. -/
theorem isInfinityOperad_pointZero :
    IsInfinityOperad (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 0)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) := by
  let p : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
    SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 0))
  refine ⟨?_, ?_, ?_⟩
  · intro M N f hf x hx
    have hM : M = FinitePointed.obj 0 :=
      (congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) hx).symm
    subst hM
    have hN : N = FinitePointed.obj 0 := by
      cases N with | obj n =>
      congr 1
      by_contra hn
      obtain ⟨y, hy, -⟩ := hf ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      rw [eq_none_of_arity_zero y, f.map_point] at hy
      exact Option.some_ne_none _ hy.symm
    subst hN
    have hf' : f = 𝟙 (FinitePointed.obj 0) := Subsingleton.elim _ _
    subst hf'
    refine ⟨x, Edge.id x, ?_, ?_⟩
    · change p.app (op ⦋1⦌) _ = ComposableArrows.mk₁ (𝟙 (FinitePointed.obj 0))
      exact ComposableArrows.ext₁ rfl rfl (pointedHom_eq_of_arity_zero rfl _ _)
    · exact (isInertEdge_of_invStruct p ⟨Edge.InvStruct.invStructId x⟩).2
  · intro M N f x y hx hy z e _
    have hM : M = FinitePointed.obj 0 :=
      (congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) hx).symm
    have hN : N = FinitePointed.obj 0 :=
      (congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) hy).symm
    subst hM hN
    have hf' : f = 𝟙 (FinitePointed.obj 0) := Subsingleton.elim _ _
    subst hf'
    have hterm_prod : IsTerminal (∏ᶜ fun i : ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity) ↦
        (mappingSpaceOver p x (z i) (𝟙 _ ≫ ρ (FinitePointed.obj 0) i) : SSet.{u})) :=
      IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun i ↦ i.down.elim0)
        (fun _ _ ↦ Pi.hom_ext _ _ fun i ↦ i.down.elim0)
    have hterm_dom : IsTerminal (mappingSpaceOver p x y (𝟙 (FinitePointed.obj 0)) : SSet.{u}) := by
      have ht := (nonempty_isTerminal_rightMappingSpace_point x y).some
      refine IsTerminal.ofUniqueHom
        (fun A ↦
          { app n := ↾fun a ↦ ⟨(ht.from A).app n a, fun _ ↦
              ComposableArrows.ext₁ rfl rfl (pointedHom_eq_of_arity_zero rfl _ _)⟩
            naturality _ _ f := by
              ext a; apply Subtype.ext
              exact ConcreteCategory.congr_hom ((ht.from A).naturality f) a })
        (fun A g ↦ by
          have hg : g ≫ (mappingSpaceOver p x y (𝟙 (FinitePointed.obj 0))).ι = ht.from A :=
            ht.hom_ext _ _
          ext n a
          apply Subtype.ext
          exact ConcreteCategory.congr_hom (congr_app hg n) a)
    let i := hterm_dom.uniqueUpToIso hterm_prod
    exact ⟨i.hom, fun j ↦ j.down.elim0,
      HigherToposTheory.hasSimplicialHomotopyInverse_of_isIso i.hom⟩
  · intro N z hz
    have hN : N = FinitePointed.obj 0 := by
      cases N with | obj n =>
      congr 1
      by_contra hn
      have h := hz ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      exact zero_ne_one
        (congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ (F.obj 0).arity) h)
    subst hN
    exact ⟨stdSimplex.obj₀Equiv.symm 0, fun i ↦ i.down.elim0, rfl, fun i ↦ i.down.elim0⟩

/-- The natural marking on `(Δ[0], const ⟨0⟩)` is `pointPreoperad 0`. -/
theorem naturalPreoperad_pointZero :
    naturalPreoperad (pointPreoperad.{u} 0).obj.hom.hom = pointPreoperad 0 := by
  have hm : (naturalPreoperad (pointPreoperad.{u} 0).obj.hom.hom).obj.left.marked =
      (pointPreoperad.{u} 0).obj.left.marked := by
    ext e
    constructor
    · intro _; exact ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    · rintro ⟨x, rfl⟩; exact Or.inr ⟨x, rfl⟩
  generalize pointPreoperad.{u} 0 = Z at hm ⊢
  obtain ⟨⟨⟨X, m, hc⟩, ⟨⟨⟩⟩, ⟨p, hp⟩⟩, hZ⟩ := Z
  have key : ∀ m' hc' hp' hZ', (naturalPreoperad p).obj.left.marked = m' →
      naturalPreoperad p = ⟨⟨⟨X, m', hc'⟩, ⟨⟨⟩⟩, ⟨p, hp'⟩⟩, hZ'⟩ := by
    rintro _ _ _ _ rfl
    rfl
  exact key m hc hp hZ hm

/-- Both `{⟨0⟩}♭ ⊗ 𝔼₀♮` and `𝔼₀♮ ⊗ {⟨0⟩}♭` admit morphisms to `{⟨0⟩}♭`. -/
theorem nonempty_hom_pointedLeft_zero :
    Nonempty ((smashPreoperad (pointPreoperad.{u} 0) pointedPreoperad).obj ⟶
      (pointPreoperad.{u} 0).obj) := by
  refine ⟨Over.homMk (isTerminal_flatPoint.from _) (MarkedSSet.hom_ext ?_)⟩
  symm
  apply NatTrans.ext
  funext n
  ext ⟨x₁, x₂⟩
  have happ := HigherToposTheory.nerveProdComparison_app FinitePointed.{u} FinitePointed.{u} n
    ((SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))).app n x₁, pointedIncl.app n x₂)
  change ((nerveProdComparison _ _).app n
    ((SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))).app n x₁,
      pointedIncl.app n x₂)) ⋙ smashFunctor = _
  rw [happ]
  exact ComposableArrows.ext (fun _ ↦ congrArg FinitePointed.obj (Nat.zero_mul _)) fun _ _ ↦
    pointedHom_eq_of_arity_zero (Nat.zero_mul _) _ _

theorem nonempty_hom_pointedRight_zero :
    Nonempty ((smashPreoperad pointedPreoperad (pointPreoperad.{u} 0)).obj ⟶
      (pointPreoperad.{u} 0).obj) := by
  refine ⟨Over.homMk (isTerminal_flatPoint.from _) (MarkedSSet.hom_ext ?_)⟩
  symm
  apply NatTrans.ext
  funext n
  ext ⟨x₁, x₂⟩
  have happ := HigherToposTheory.nerveProdComparison_app FinitePointed.{u} FinitePointed.{u} n
    (pointedIncl.app n x₁, (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))).app n x₂)
  change ((nerveProdComparison _ _).app n
    (pointedIncl.app n x₁,
      (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))).app n x₂)) ⋙ smashFunctor = _
  rw [happ]
  exact ComposableArrows.ext (fun _ ↦ rfl) fun _ _ ↦ pointedHom_eq_of_arity_zero rfl _ _

/-- Neither `𝔼₀♮` nor `𝔼₀♮ ⊗ 𝔼₀♮` admits a morphism to `{⟨0⟩}♭`. -/
theorem isEmpty_hom_pointedPreoperad_zero :
    IsEmpty (pointedPreoperad.{u}.obj ⟶ (pointPreoperad.{u} 0).obj) := by
  refine ⟨fun f ↦ ?_⟩
  have h := congrArg (fun g : nerve PointedArity.{u} ⟶ FinitePointed.nerve.{u} ↦
    ((g.app (op ⦋0⦌) (ComposableArrows.mk₀ (pointedArityObj.{u} 1))).obj 0).arity)
    (congrArg MarkedSSet.Hom.hom (Over.w f))
  have h₀ : (((f.left ≫ (pointPreoperad.{u} 0).obj.hom).hom.app (op ⦋0⦌)
      (ComposableArrows.mk₀ (pointedArityObj.{u} 1))).obj 0).arity = 0 := rfl
  have h₁ : ((pointedIncl.{u}.app (op ⦋0⦌)
      (ComposableArrows.mk₀ (pointedArityObj.{u} 1))).obj 0).arity = 1 := rfl
  exact one_ne_zero (h₁.symm.trans (h.symm.trans h₀))

theorem isEmpty_hom_pointedSquare_zero :
    IsEmpty ((smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj ⟶
      (pointPreoperad.{u} 0).obj) := by
  refine ⟨fun f ↦ ?_⟩
  let v₀ : (nerve PointedArity.{u} ⊗ nerve PointedArity.{u}) _⦋0⦌ :=
    (ComposableArrows.mk₀ (pointedArityObj 1), ComposableArrows.mk₀ (pointedArityObj 1))
  have h := congrArg (fun g : (nerve PointedArity.{u} ⊗ nerve PointedArity.{u}) ⟶
      FinitePointed.nerve.{u} ↦ ((g.app (op ⦋0⦌) v₀).obj 0).arity)
    (congrArg MarkedSSet.Hom.hom (Over.w f))
  have h₀ : (((f.left ≫ (pointPreoperad.{u} 0).obj.hom).hom.app (op ⦋0⦌) v₀).obj 0).arity = 0 :=
    rfl
  have h₁ : (((smashPreoperad pointedPreoperad.{u} pointedPreoperad).obj.hom.hom.app (op ⦋0⦌)
      v₀).obj 0).arity = 1 := by
    have happ := HigherToposTheory.nerveProdComparison_app FinitePointed.{u} FinitePointed.{u}
      (op ⦋0⦌) (pointedIncl.app (op ⦋0⦌) v₀.1, pointedIncl.app (op ⦋0⦌) v₀.2)
    change ((((nerveProdComparison _ _).app (op ⦋0⦌)
      (pointedIncl.app (op ⦋0⦌) v₀.1, pointedIncl.app (op ⦋0⦌) v₀.2)) ⋙
        smashFunctor).obj 0).arity = 1
    rw [happ]
    rfl
  exact one_ne_zero (h₁.symm.trans (h.symm.trans h₀))

/-- A map from a simplicial set with no vertices to one with a vertex cannot be a geometric weak
equivalence. -/
private theorem not_simplicialGeometricWeakEquivalences_of_isEmpty_nonempty
    {A B : SSet.{u}} (f : A ⟶ B) (hA : IsEmpty (A _⦋0⦌)) (hB : Nonempty (B _⦋0⦌)) :
    ¬ simplicialGeometricWeakEquivalences f := by
  intro hf
  have hbij : Function.Bijective (SSet.mapπ₀ f) :=
    (isIso_iff_bijective (SSet.π₀Functor.map f)).1
      (HigherToposTheory.simplicialGeometricWeakEquivalences_invertedBy_components f hf)
  obtain ⟨b⟩ := hB
  obtain ⟨a, -⟩ := hbij.2 (SSet.π₀.mk b)
  induction a using SSet.π₀.rec with
  | mk x => exact hA.false x

/-- Neither `{⟨0⟩}♭` inclusion into `𝔼₀♮ ⊗ 𝔼₀♮` is a weak equivalence of ∞-preoperads. -/
theorem not_weak_pointedLeftIncl_zero :
    ¬ simplicialGeometricWeakEquivalences
      (sharpMapOverPrecomp (pointedLeftIncl.{u} 0).hom
        (naturalPreoperad (pointPreoperad.{u} 0).obj.hom.hom).obj) := by
  rw [naturalPreoperad_pointZero]
  let uIso : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  refine not_simplicialGeometricWeakEquivalences_of_isEmpty_nonempty _ ⟨fun x ↦ ?_⟩ ?_
  · exact isEmpty_hom_pointedSquare_zero.false
      ((sharpMapOverUnitEquiv _ _).symm (uIso.inv ≫ SSet.yonedaEquiv.symm x))
  · obtain ⟨g⟩ := nonempty_hom_pointedLeft_zero.{u}
    exact ⟨SSet.yonedaEquiv (uIso.hom ≫ sharpMapOverUnitEquiv _ _ g)⟩

theorem not_weak_pointedRightIncl_zero :
    ¬ simplicialGeometricWeakEquivalences
      (sharpMapOverPrecomp (pointedRightIncl.{u} 0).hom
        (naturalPreoperad (pointPreoperad.{u} 0).obj.hom.hom).obj) := by
  rw [naturalPreoperad_pointZero]
  let uIso : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  refine not_simplicialGeometricWeakEquivalences_of_isEmpty_nonempty _ ⟨fun x ↦ ?_⟩ ?_
  · exact isEmpty_hom_pointedSquare_zero.false
      ((sharpMapOverUnitEquiv _ _).symm (uIso.inv ≫ SSet.yonedaEquiv.symm x))
  · obtain ⟨g⟩ := nonempty_hom_pointedRight_zero.{u}
    exact ⟨SSet.yonedaEquiv (uIso.hom ≫ sharpMapOverUnitEquiv _ _ g)⟩

end HigherAlgebra.Operad
