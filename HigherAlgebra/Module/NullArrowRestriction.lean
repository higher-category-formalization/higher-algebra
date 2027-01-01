module

public import HigherAlgebra.Module.PushforwardRestriction
public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.PushforwardReduction
import HigherAlgebra.Module.InertFiberObjects
-- The two triangles of a square of simplicial sets and their edges.
import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.InertPullbackLimits
import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import HigherAlgebra.Operad.FinalObjects
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.FullSubcategoryCartesian
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MappingSpaceOver
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Restriction of operadic module objects to null arrows

An arrow of an ∞-operad is null if its image in finite pointed sets is the zero map. Null arrows are
semi-inert, and they are closed under precomposition. Hence evaluation at the source makes the null
arrows a Cartesian fibration over the operad. In particular this evaluation is flat.

If evaluation at the source is a flat categorical fibration on the semi-inert arrows too, then
restriction from module objects to diagrams on null arrows is a categorical fibration.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherAlgebra.Operad HigherAlgebra.Module.OperadicModuleTildeAlgebras
open HigherToposTheory (IsCartesianEdge IsCartesianFibration comp_evalAtVertex evalAtVertex
  fullSubcategory nerveEdge range_le_fullSubcategory_of_vertices)
open HigherAlgebra.Quasicategory (EdgeOver exists_edgeOver)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

/-- An edge over finite pointed sets is null if its image sends every element to the basepoint. -/
@[expose] def IsNullEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ ∀ x, f.toFun x = none

/-- The semi-inert arrows that are null, as a full subcategory. -/
@[expose] def nullArrows {O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) :
    (KO r : SSet.{u}).Subcomplex :=
  fullSubcategory (KO r : SSet.{u}) fun v ↦
    IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v).1)

private theorem arrow_eq_of_nerveEdge_eq {M N M' N' : FinitePointed.{u}} {f : M ⟶ N} {g : M' ⟶ N'}
    (h : nerveEdge f = nerveEdge g) : Arrow.mk f = Arrow.mk g :=
  ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective h)

private theorem null_of_nerveEdge_eq {M N M' N' : FinitePointed.{u}} {f : M ⟶ N} {g : M' ⟶ N'}
    (h : nerveEdge f = nerveEdge g) (hf : ∀ x, f.toFun x = none) : ∀ x, g.toFun x = none := by
  have he := arrow_eq_of_nerveEdge_eq h
  have aux (a : Arrow FinitePointed.{u}) (ha : Arrow.mk f = a) : ∀ x, a.hom.toFun x = none := by
    subst ha
    exact hf
  exact aux _ he

/-- The three edges of a 2-simplex in the nerve of finite pointed sets. -/
private theorem exists_nerveEdge_triangle (σ : (Δ[2] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :
    ∃ (M N K : FinitePointed.{u}) (f : M ⟶ N) (g : N ⟶ K),
      stdSimplex.δ 2 ≫ σ = nerveEdge f ∧ stdSimplex.δ 0 ≫ σ = nerveEdge g ∧
        stdSimplex.δ 1 ≫ σ = nerveEdge (f ≫ g) := by
  obtain ⟨s₀, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
  let s : ComposableArrows FinitePointed.{u} 2 := s₀
  refine ⟨_, _, _, ComposableArrows.map' s 0 1 (by omega) (by omega),
    ComposableArrows.map' s 1 2 (by omega) (by omega), ?_, ?_, ?_⟩
  all_goals rw [stdSimplex.δ_comp_yonedaEquiv_symm]; refine congrArg SSet.yonedaEquiv.symm ?_
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact ComposableArrows.map'_comp s 0 1 2 (by omega) (by omega) (by omega)

variable {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}

/-- An equivalence lies over an isomorphism of finite pointed sets. -/
private theorem exists_isIso_of_isEquivalenceEdge {e : (Δ[1] : SSet.{u}) ⟶ O}
    (he : HigherToposTheory.IsEquivalenceEdge e) :
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ r = nerveEdge f ∧ IsIso f := by
  obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 he
  let d := (Edge.mk' (SSet.yonedaEquiv e)).map r
  let I' : d.InvStruct := I.map r
  have hs (s : FinitePointed.nerve.{u} _⦋0⦌) : s = ComposableArrows.mk₀ (s.obj 0) :=
    ComposableArrows.ext₀ rfl
  obtain ⟨f, hf⟩ := exists_edgeOver (p := 𝟙 FinitePointed.nerve.{u}) d (hs _) (hs _)
  obtain ⟨g, hg⟩ := exists_edgeOver (p := 𝟙 FinitePointed.nerve.{u}) I'.inv (hs _) (hs _)
  refine ⟨_, _, f, ?_, ⟨g, (hf.comp I'.homInvId hg).unique (EdgeOver.id (hs _)),
    (hg.comp I'.invHomId hf).unique (EdgeOver.id (hs _))⟩⟩
  have h := congrArg SSet.yonedaEquiv.symm hf
  rw [← show SSet.yonedaEquiv.symm d.edge = e ≫ r by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact congrArg (· ≫ r) (SSet.yonedaEquiv.symm_apply_apply e)]
  exact h

/-- Every arrow with target over `⟨0⟩` is inert. -/
private theorem isInertEdge_of_target_over_zero (hr : IsInfinityOperad r) {x z : O _⦋0⦌}
    (h : Edge x z) {M : FinitePointed.{u}} {f : M ⟶ FinitePointed.obj 0} (hh : EdgeOver r h f) :
    IsInertEdge r (SSet.yonedaEquiv.symm h.edge) := by
  have hf : FinitePointed.IsInert f := fun i ↦ i.down.elim0
  obtain ⟨z', d, hd⟩ := hr.1 _ _ f hf x hh.source
  have hz : IsFinal O z := hr.2.1.isFinal_of_over_zero hh.target
  have hz' : IsFinal O z' := hr.2.1.isFinal_of_over_zero hd.1.target
  obtain ⟨t⟩ :=
    ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal _).2 hz).isTerminal_homotopyCategory
  obtain ⟨t'⟩ :=
    ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal _).2 hz').isTerminal_homotopyCategory
  obtain ⟨w, hw⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (t'.uniqueUpToIso t).hom
  obtain ⟨τ⟩ := HigherAlgebra.Quasicategory.nonempty_compStruct_iff.2
    (t.hom_ext (HomotopyCategory.homMk d ≫ HomotopyCategory.homMk w) (HomotopyCategory.homMk h))
  have hwi : IsIso (HomotopyCategory.homMk w) := by
    rw [hw]
    exact (t'.uniqueUpToIso t).isIso_hom
  let σ : (Δ[2] : SSet.{u}) ⟶ O := SSet.yonedaEquiv.symm τ.simplex
  have h₁ : stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm h.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁]
  rw [← h₁]
  refine isInertEdge_of_simplex σ ?_ ?_
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂]
    exact isInertEdge_iff.2 ⟨_, _, f, hf, hd⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀]
    exact isInertEdge_of_isEquivalenceEdge
      ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff w).2 hwi)

/-- In an ∞-operad every null arrow is semi-inert. -/
theorem semiInertEdgeMap_of_isNullEdge (hr : IsInfinityOperad r) {e : (Δ[1] : SSet.{u}) ⟶ O}
    (he : IsNullEdge r e) : SemiInertEdgeMap r e := by
  obtain ⟨M, N, f, hf, h₀⟩ := he
  refine ⟨⟨M, N, f, hf, fun i x y hx ↦ ?_⟩, fun σ hσ _ hg ↦ ?_⟩
  · simp [h₀ x] at hx
  obtain ⟨M', N', K, a, b, ha, -, hab⟩ := exists_nerveEdge_triangle (σ ≫ r)
  obtain ⟨M₁, K₁, g, hg, hgi⟩ := hg
  have hnull : ∀ x, g.toFun x = none := by
    refine null_of_nerveEdge_eq (f := a ≫ b) ?_ fun x ↦ ?_
    · rw [← hab, ← hg, Category.assoc]
    · have := null_of_nerveEdge_eq (g := a) (by rw [← ha, ← hf, ← hσ, Category.assoc]) h₀ x
      change b.toFun (a.toFun x) = none
      rw [this]
      exact b.map_point
  obtain ⟨n⟩ := K₁
  obtain rfl : n = 0 := by
    by_contra hn
    obtain ⟨x, hx, -⟩ := hgi ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    simp [hnull x] at hx
  let d := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ σ))
  have hd : SSet.yonedaEquiv.symm d.edge = stdSimplex.δ 1 ≫ σ :=
    SSet.yonedaEquiv.symm_apply_apply _
  rw [← hd]
  exact isInertEdge_of_target_over_zero hr d
    ((symm_edge_comp_eq_nerveEdge_iff d g).1 (by rw [hd]; exact hg))

/-- The null arrows as a full subcategory of all arrows. -/
private abbrev allNullArrows (r : O ⟶ FinitePointed.nerve.{u}) :
    ObjectProperty (Arr O).HomotopyCategory :=
  fun v ↦ IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v))

omit [O.Quasicategory] in
private theorem evalAtVertex_eq (i : Fin 2) :
    evalAtVertex (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) O =
      LeanFormalizations.Quasicategories.arrowEndpoint O i := by
  rw [← Category.id_comp (evalAtVertex _ O), comp_evalAtVertex]
  rfl

private theorem isClosedUnderCartesianSources_null :
    Quasicategory.IsClosedUnderCartesianSources (evalAtVertex v0 O) (allNullArrows r) := by
  intro E hE h
  have hE' : HigherToposTheory.IsEquivalenceEdge (E ≫ evalAtVertex v1 O) := by
    have hb := (HigherToposTheory.isBifibration_arrowEndpoint O).isCartesianEdge_snd_iff E
    rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst,
      ← evalAtVertex_eq, ← evalAtVertex_eq] at hb
    exact hb.1 hE
  let S := uncurry E
  have vertex (i : Fin 2) : (functionSpaceVertexEquiv Δ[1] O).symm
      (SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ E)) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ S := by
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
    exact HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app E _
  change IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm _) at h
  change IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm _)
  erw [stdSimplex.δ_zero_eq_const, vertex 1] at h
  erw [stdSimplex.δ_one_eq_const, vertex 0]
  rw [comp_evalAtVertex] at hE'
  obtain ⟨M, N, f, hf, h₀⟩ := h
  obtain ⟨_, _, _, a', b', -, hb', hd'⟩ := exists_nerveEdge_triangle (lowerSquareTriangle ≫ S ≫ r)
  rw [← Category.assoc, δ0_lowerSquareTriangle] at hb'
  rw [← Category.assoc, δ1_lowerSquareTriangle] at hd'
  obtain ⟨A, B, D, a, b, ha, hb, hd⟩ := exists_nerveEdge_triangle (squareUpperTriangle ≫ S ≫ r)
  rw [← Category.assoc, δ2_squareUpperTriangle, squareTopEdge, Category.comp_id] at ha
  rw [← Category.assoc, δ0_squareUpperTriangle, squareRightEdge, Category.comp_id] at hb
  rw [← Category.assoc, δ1_squareUpperTriangle] at hd
  have hb₀ : ∀ x, b'.toFun x = none :=
    null_of_nerveEdge_eq (by rw [← hf, ← hb', Category.assoc]) h₀
  have hab : ∀ x, (a ≫ b).toFun x = none :=
    null_of_nerveEdge_eq (f := a' ≫ b') (by rw [← hd, ← hd']) fun x ↦ hb₀ _
  obtain ⟨_, _, k, hk, _⟩ := exists_isIso_of_isEquivalenceEdge (r := r) hE'
  have hbi : IsIso b := by
    have he := arrow_eq_of_nerveEdge_eq (f := k) (g := b) (by
      rw [← hk, ← hb, Category.assoc])
    have : IsIso (Arrow.mk k).hom := ‹IsIso k›
    rw [he] at this
    exact this
  refine ⟨_, _, a, (Category.assoc _ _ _).trans ha, fun x ↦ ?_⟩
  have h : a = (a ≫ b) ≫ inv b := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [h]
  change (inv b).toFun ((a ≫ b).toFun x) = none
  rw [hab]
  exact (inv b).map_point

/-- Evaluation at the source makes the null arrows a Cartesian fibration over the operad. -/
theorem isCartesianFibration_nullArrows_source (hr : IsInfinityOperad r) :
    IsCartesianFibration ((nullArrows r).ι ≫ e₀ r) := by
  have h₀ : IsCartesianFibration (evalAtVertex v0 O) := by
    have hb := (HigherToposTheory.isBifibration_arrowEndpoint O).isCartesianFibration_snd
    rwa [CartesianMonoidalCategory.lift_snd, ← evalAtVertex_eq] at hb
  have h := Quasicategory.isCartesianFibration_fullSubcategory_ι_comp h₀
    (isClosedUnderCartesianSources_null (r := r))
  let N := fullSubcategory (Arr O) (allNullArrows r)
  have hN : Subcomplex.range N.ι ≤ KO r := by
    refine range_le_fullSubcategory_of_vertices _ N.ι fun v ↦ ?_
    exact semiInertEdgeMap_of_isNullEdge hr (Quasicategory.prop_fullSubcategory v)
  let i := Subcomplex.lift N.ι hN
  have hi : Subcomplex.range i ≤ nullArrows r :=
    range_le_fullSubcategory_of_vertices _ i fun v ↦
      HigherAlgebra.Quasicategory.prop_fullSubcategory v
  have hj : Subcomplex.range ((nullArrows r).ι ≫ (KO r).ι) ≤ N :=
    range_le_fullSubcategory_of_vertices _ _ fun v ↦
      HigherAlgebra.Quasicategory.prop_fullSubcategory v
  let φ : ((nullArrows r : (KO r : SSet.{u}).Subcomplex) : SSet.{u}) ≅ (N : SSet.{u}) :=
    { hom := Subcomplex.lift _ hj
      inv := Subcomplex.lift i hi
      hom_inv_id := by
        rw [← cancel_mono (nullArrows r).ι, ← cancel_mono (KO r).ι]
        simp only [Category.assoc, Subcomplex.lift_ι, i, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono N.ι]
        simp only [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, i,
          Category.id_comp] }
  have hφ : φ.hom ≫ N.ι ≫ evalAtVertex v0 O = (nullArrows r).ι ≫ e₀ r := by
    rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, e₀]
  have := φ.isIso_hom
  exact HigherToposTheory.isCartesianFibration_of_isPullback
    (IsPullback.of_horiz_isIso (fst := φ.hom) (snd := (nullArrows r).ι ≫ e₀ r)
      (f := N.ι ≫ evalAtVertex v0 O) (g := 𝟙 O) ⟨by rw [hφ, Category.comp_id]⟩) h

variable {C MMod AAlg : SSet.{u}} [C.Quasicategory] {q : C ⟶ O} {πM : MMod ⟶ O}
  {evM : pullback πM (e₀ r) ⟶ C} {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}
  {πA : AAlg ⟶ O} {evA : pullback πA ((nullArrows r).ι ≫ e₀ r) ⟶ C}
  {hevA : evA ≫ q = pullback.snd πA ((nullArrows r).ι ≫ e₀ r) ≫ (nullArrows r).ι ≫ e₁ r}

/-- Restriction from module objects to diagrams on null arrows is a categorical fibration, if
evaluation at the source of semi-inert arrows is a flat categorical fibration. The target may be any
subcomplex `Q` of the diagrams on null arrows through which the restriction factors. -/
theorem categoricalFibrations_nullArrowRestriction (hr : IsInfinityOperad r)
    (ha : categoricalFibrations (e₀ r)) (hflat : IsFlat (e₀ r)) (hq : categoricalFibrations q)
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM)
    (hA : IsPushforward (nullArrows r : SSet.{u}) ((nullArrows r).ι ≫ e₀ r)
      ((nullArrows r).ι ≫ e₁ r) q AAlg πA evA hevA)
    (Q : AAlg.Subcomplex) (θ : (ModTilde r q πM evM : SSet.{u}) ⟶ (Q : SSet.{u}))
    (hθ : θ ≫ Q.ι ≫ πA = (ModTilde r q πM evM).ι ≫ πM)
    (hθev : pullback.map ((ModTilde r q πM evM).ι ≫ πM) ((nullArrows r).ι ≫ e₀ r) πA
        ((nullArrows r).ι ≫ e₀ r) (θ ≫ Q.ι) (𝟙 _) (𝟙 O) (by simp [hθ]) (by simp) ≫ evA =
      pullback.map ((ModTilde r q πM evM).ι ≫ πM) ((nullArrows r).ι ≫ e₀ r) πM (e₀ r)
        (ModTilde r q πM evM).ι (nullArrows r).ι (𝟙 O) (by simp) (by simp) ≫ evM) :
    categoricalFibrations θ := by
  have hN := isCartesianFibration_nullArrows_source hr
  -- Restriction to null arrows is defined on the whole pushforward.
  obtain ⟨⟨ρ, hρ⟩, hρev⟩ := (hA MMod πM).2 ⟨pullback.map πM ((nullArrows r).ι ≫ e₀ r) πM (e₀ r)
    (𝟙 MMod) (nullArrows r).ι (𝟙 O) (by simp) (by simp) ≫ evM, by
      rw [Category.assoc, hevM, pullback.lift_snd_assoc, Category.assoc]⟩
  replace hρev : pullback.map πM ((nullArrows r).ι ≫ e₀ r) πA ((nullArrows r).ι ≫ e₀ r) ρ (𝟙 _)
      (𝟙 O) (by simp [hρ]) (by simp) ≫ evA = pullback.map πM ((nullArrows r).ι ≫ e₀ r) πM (e₀ r)
        (𝟙 MMod) (nullArrows r).ι (𝟙 O) (by simp) (by simp) ≫ evM := congrArg Subtype.val hρev
  have hρf : categoricalFibrations ρ := categoricalFibrations_restriction ha hflat
    hN.categoricalFibrations (isFlat_of_isCartesianFibration hN) hq hM hA ρ hρ hρev
  have hMf : categoricalFibrations πM := categoricalFibrations_of_isPushforward ha hflat hq hM
  have : InnerFibration πM := ((SSet.quasicategoryIsofibrations_iff πM).1
    (SSet.categoricalFibrations_le_quasicategoryIsofibrations _ hMf)).1
  have : MMod.Quasicategory := SSet.quasicategory_of_innerFibration πM
  have : ObjectProperty.IsClosedUnderIsomorphisms fun v : MMod.HomotopyCategory ↦
      FiberPreservesInert r q (KO r : SSet.{u}) (e₀ r) (e₁ r) MMod πM evM
        (HomotopyCategory.objEquiv v) := isClosedUnderIsomorphisms_fiberPreservesInert ha
  have hι : categoricalFibrations (ModTilde r q πM evM).ι :=
    HigherToposTheory.categoricalFibrations_fullSubcategory_ι _
  have hfac : θ ≫ Q.ι = (ModTilde r q πM evM).ι ≫ ρ := by
    refine congrArg Subtype.val ((hA _ ((ModTilde r q πM evM).ι ≫ πM)).1
      (a₁ := ⟨θ ≫ Q.ι, by rw [Category.assoc, hθ]⟩)
      (a₂ := ⟨(ModTilde r q πM evM).ι ≫ ρ, by rw [Category.assoc, hρ]⟩) (Subtype.ext ?_))
    refine hθev.trans ?_
    have e₁ : pullback.map ((ModTilde r q πM evM).ι ≫ πM) ((nullArrows r).ι ≫ e₀ r) πM (e₀ r)
        (ModTilde r q πM evM).ι (nullArrows r).ι (𝟙 O) (by simp) (by simp) =
        pullback.map ((ModTilde r q πM evM).ι ≫ πM) ((nullArrows r).ι ≫ e₀ r) πM
          ((nullArrows r).ι ≫ e₀ r) (ModTilde r q πM evM).ι (𝟙 _) (𝟙 O) (by simp) (by simp) ≫
        pullback.map πM ((nullArrows r).ι ≫ e₀ r) πM (e₀ r)
          (𝟙 MMod) (nullArrows r).ι (𝟙 O) (by simp) (by simp) := by
      apply pullback.hom_ext <;> simp
    rw [e₁, Category.assoc, ← hρev]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ evA) ?_)
    apply pullback.hom_ext <;> simp
  rintro A B i hi
  have h₁ : HasLiftingProperty i ((ModTilde r q πM evM).ι ≫ ρ) := by
    have := hι i hi
    have := hρf i hi
    infer_instance
  refine ⟨fun {f g} sq ↦ ?_⟩
  have sq' : CommSq f i ((ModTilde r q πM evM).ι ≫ ρ) (g ≫ Q.ι) :=
    ⟨by rw [← hfac, ← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨sq'.lift, sq'.fac_left, ?_⟩⟩
  rw [← cancel_mono Q.ι, Category.assoc, hfac]
  exact sq'.fac_right

end HigherAlgebra.Module
