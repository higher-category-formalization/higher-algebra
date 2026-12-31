module

public import HigherAlgebra.Quasicategory.FiberFinalObjects
public import HigherToposTheory.Chapter2.InitialFinalObjects
public import LeanFormalizations.Quasicategories.TwistedArrow
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.RightFibrationPresheaves
-- `import all` unfolds `twistedArrowFiberInclusion` and `rightMappingSpaceHomEquiv_vertex_val`,
-- which are not exposed upstream.
import all LeanFormalizations.Quasicategories.RightMappingSpaces
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredFibers
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.TwistedArrowHorn
import LeanFormalizations.Quasicategories.TwistedArrowMappingSpace

/-!
# Representability and universal objects of the twisted arrows pairing

For a quasicategory `X`, the twisted arrow projection
`twistedArrowProjection X : twistedArrow X ⟶ X ⨯ X.op` is a right fibration whose two component
projections are both representable (every fiber admits a final object). Moreover, a vertex
`e : x ⟶ y` of `twistedArrow X` is final in the fiber of the first projection, or in the fiber of
the second projection, if and only if `e` is an equivalence (represents an isomorphism in
`X.HomotopyCategory`).

For the second projection (fixed target `y`), the comparison map
`pointOvercategoryToTargetFiber y` from `leftJoinExtensions (SSet.const y)` to the fiber of
`twistedArrowProjection X ≫ prod.snd` over `SSet.opObjEquiv.symm y` is a morphism of right
fibrations over `X` whose induced map on every strict vertex fiber is a homotopy equivalence
between Kan complexes (`hasSimplicialHomotopyInverse_rightMappingSpaceToTwistedArrowFiber`), hence
a categorical equivalence. In `leftJoinExtensions (SSet.const y)`, the identity vertex is final, and
an edge `e : x ⟶ y` is final iff it is isomorphic to the identity in the homotopy category, which
by conservativity of the right fibration projection holds iff `e` is an equivalence in `X`. The
result for the first projection follows by symmetry via `twistedArrowOpIso X`.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet
open HigherAlgebra.Quasicategory (IsFiberFinal IsFiberRepresentable)
open LeanFormalizations.Quasicategories
  (rightFibrations rightHornInclusions IsFinal leftJoinExtensions leftJoinExtensionsProjection
    leftJoinExtensionsSimplexEquiv leftJoinExtensionsArrow
    rightFibrations_leftJoinExtensionsProjection pointOvercategoryIdentity
    pointOvercategoryIdentity_right leftJoinExtensionsProjection_app_identity
    isFinal_pointOvercategoryIdentity twistedArrow twistedArrowOrdinal twistedArrowSource
    twistedArrowTarget twistedArrowTarget_app
    twistedArrowProjection twistedArrowProjection_fst twistedArrowProjection_snd
    twistedArrow_endpoints rightFibrations_twistedArrowProjection pointOvercategoryToTwistedArrow
    pointOvercategoryToTwistedArrow_source pointOvercategoryToTwistedArrow_target
    twistedArrowFiber twistedArrowFiberInclusion rightMappingSpaceToTwistedArrowFiber
    rightMappingSpaceToTwistedArrowFiber_inclusion
    hasSimplicialHomotopyInverse_rightMappingSpaceToTwistedArrowFiber
    rightMappingSpaceToTwistedArrowFiber_vertex rightMappingSpaceVertexEquiv
    rightMappingSpaceHomEquiv rightMappingSpaceHomEquiv_vertex_val
    simplicialJoinUnderRightAdjunction simplicialJoinUnderRight_homEquiv_app_right
    kanComplex_standardPoint kanComplex_pullback_of_rightFibrations
    exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategories

section FiberFinalHelpers

private theorem pullback_fst_const_injective {M B : SSet.{u}} (q : M ⟶ B) (b : B _⦋0⦌) :
    Function.Injective
      ((pullback.fst q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌)) := by
  intro z₁ z₂ h
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact h
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem isFiberFinal_iff_of_vertex {M B : SSet.{u}} {q : M ⟶ B} {m : M _⦋0⦌}
    (z : (pullback q (SSet.const (q.app (op ⦋0⦌) m) : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌)
    (hz : (pullback.fst q (SSet.const (q.app (op ⦋0⦌) m) : (Δ[0] : SSet.{u}) ⟶ B)).app
      (op ⦋0⦌) z = m) :
    IsFiberFinal q m ↔ SimplicialMap.IsHFinal z := by
  constructor
  · rintro ⟨z', hz', hFinal⟩
    have : z' = z := pullback_fst_const_injective q (q.app (op ⦋0⦌) m) (hz'.trans hz.symm)
    rwa [← this]
  · intro hFinal
    exact ⟨z, hz, hFinal⟩

private theorem isFiberFinal_iff_of_eq {M B : SSet.{u}} {q : M ⟶ B} {m : M _⦋0⦌} {b : B _⦋0⦌}
    (hb : q.app (op ⦋0⦌) m = b)
    (z : (pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌)
    (hz : (pullback.fst q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌) z = m) :
    IsFiberFinal q m ↔ SimplicialMap.IsHFinal z := by
  subst hb
  exact isFiberFinal_iff_of_vertex z hz

private theorem isFiberFinal_iff_of_arrowIso {M B M' B' : SSet.{u}} {q : M ⟶ B} {q' : M' ⟶ B'}
    (eM : M ≅ M') (eB : B ≅ B') (h : eM.hom ≫ q' = q ≫ eB.hom) (m : M _⦋0⦌) :
    IsFiberFinal q m ↔ IsFiberFinal q' (eM.hom.app (op ⦋0⦌) m) := by
  let b := q.app (op ⦋0⦌) m
  let m' := eM.hom.app (op ⦋0⦌) m
  let b' := q'.app (op ⦋0⦌) m'
  have hb' : eB.hom.app (op ⦋0⦌) b = b' := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) m
    exact this.symm
  have hconst : (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫ eB.hom = SSet.const b' := by
    rw [SSet.const_comp, hb']
  have hconst' : (SSet.const b' : (Δ[0] : SSet.{u}) ⟶ B') ≫ eB.inv = SSet.const b := by
    rw [← hconst, Category.assoc, eB.hom_inv_id, Category.comp_id]
  have h' : eM.inv ≫ q = q' ≫ eB.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, eB.hom_inv_id, Category.comp_id]
  let eF : pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≅
      pullback q' (SSet.const b' : (Δ[0] : SSet.{u}) ⟶ B') :=
    { hom := pullback.lift (pullback.fst _ _ ≫ eM.hom) (pullback.snd _ _) (by
        rw [Category.assoc, h, ← Category.assoc, pullback.condition, Category.assoc, hconst])
      inv := pullback.lift (pullback.fst _ _ ≫ eM.inv) (pullback.snd _ _) (by
        rw [Category.assoc, h', ← Category.assoc, pullback.condition, Category.assoc, hconst'])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp [Category.assoc]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply pullback.hom_ext
        · simp [Category.assoc]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  constructor
  · rintro ⟨z, hz, hFinal⟩
    refine ⟨eF.hom.app (op ⦋0⦌) z, ?_, (SimplicialMap.isHFinal_iff_of_iso eF z).2 hFinal⟩
    have hf : eF.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ eM.hom := pullback.lift_fst _ _ _
    have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) z
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hcomp
    change (pullback.fst q' (SSet.const b')).app (op ⦋0⦌) (eF.hom.app (op ⦋0⦌) z) = _
    rw [hcomp, hz]
  · rintro ⟨z', hz', hFinal⟩
    refine ⟨eF.inv.app (op ⦋0⦌) z', ?_, (SimplicialMap.isHFinal_iff_of_iso eF.symm z').2 hFinal⟩
    have hf : eF.inv ≫ pullback.fst _ _ = pullback.fst _ _ ≫ eM.inv := pullback.lift_fst _ _ _
    have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) z'
    have hminv := ConcreteCategory.congr_hom (NatTrans.congr_app eM.hom_inv_id (op ⦋0⦌)) m
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
      ConcreteCategory.id_apply] at hcomp hminv
    rw [hcomp, hz']
    exact hminv

private theorem quasicategory_of_rightFibrations {E X : SSet.{u}} [X.Quasicategory]
    {q : E ⟶ X} (hq : rightFibrations q) : E.Quasicategory := by
  have : InnerFibration q := ((isRightFibration_iff_rightFibrations q).2 hq).innerFibration
  exact SSet.quasicategory_of_innerFibration q

private theorem exists_edge_homMk_eq {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : mk x ⟶ mk y) : ∃ e : SSet.Edge x y, homMk e = f := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom f
  exact ⟨SSet.Edge.mk e.edge e.src_eq e.tgt_eq, he⟩

private theorem isIso_homMk_of_edge_eq {C : SSet.{u}} [C.Quasicategory] {x y x' y' : C _⦋0⦌}
    (e₁ : SSet.Edge x y) (e₂ : SSet.Edge x' y') (he : e₁.edge = e₂.edge)
    (h : IsIso (homMk e₁)) : IsIso (homMk e₂) := by
  have hx : x = x' := e₁.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e₂.src_eq)
  have hy : y = y' := e₁.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e₂.tgt_eq)
  subst hx hy
  rwa [SSet.Edge.ext he] at h

private theorem exists_leftInverse_of_rightFibrations {E X : SSet.{u}} [X.Quasicategory]
    {q : E ⟶ X} (hq : rightFibrations q) {u v : E _⦋0⦌} (α : SSet.Edge u v)
    (hIso : IsIso (homMk (α.map q))) :
    ∃ β : SSet.Edge v u, homMk β ≫ homMk α = 𝟙 (mk v) := by
  have : E.Quasicategory := quasicategory_of_rightFibrations hq
  obtain ⟨eg, heg⟩ := exists_edge_homMk_eq (inv (homMk (α.map q)))
  have hcomp : homMk eg ≫ homMk (α.map q) = homMk (SSet.Edge.id (q.app (op ⦋0⦌) v)) := by
    rw [heg, IsIso.inv_hom_id, SSet.HomotopyCategory.homMk_id]
  obtain ⟨τ⟩ := compStruct_of_homMk_comp_eq hcomp
  let f₁ : (Δ[1] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm (SSet.Edge.id v).edge
  let f₀ : (Δ[1] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm α.edge
  have hw : stdSimplex.δ (0 : Fin 2) ≫ f₁ = stdSimplex.δ (0 : Fin 2) ≫ f₀ := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, (SSet.Edge.id v).tgt_eq, α.tgt_eq]
  let h : (Λ[2, 2] : SSet.{u}) ⟶ E := horn₂₂.isPushout.desc f₁ f₀ hw
  have hsq : CommSq h (horn 2 2).ι q (SSet.yonedaEquiv.symm τ.simplex) := ⟨by
    apply horn₂₂.isPushout.hom_ext
    · rw [horn₂₂.isPushout.inl_desc_assoc, horn.ι_ι_assoc]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, τ.d₁]
      change (E.map (SimplexCategory.σ (0 : Fin 1)).op ≫ q.app (op ⦋0 + 1⦌)) v =
        (q.app (op ⦋0⦌) ≫ X.map (SimplexCategory.σ (0 : Fin 1)).op) v
      exact ConcreteCategory.congr_hom (q.naturality (SimplexCategory.σ (0 : Fin 1)).op) v
    · rw [horn₂₂.isPushout.inr_desc_assoc, horn.ι_ι_assoc]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, τ.d₀]
      rfl⟩
  have : HasLiftingProperty (horn 2 2).ι q := hq _ (rightHornInclusions.intro 2 (by decide))
  let s : (Δ[2] : SSet.{u}) ⟶ E := hsq.lift
  have hs₁ : stdSimplex.δ (1 : Fin 3) ≫ s = f₁ := by
    rw [← horn.ι_ι (2 : Fin 3) 1 (by decide), Category.assoc, hsq.fac_left]
    exact horn₂₂.isPushout.inl_desc f₁ f₀ hw
  have hs₀ : stdSimplex.δ (0 : Fin 3) ≫ s = f₀ := by
    rw [← horn.ι_ι (2 : Fin 3) 0 (by decide), Category.assoc, hsq.fac_left]
    exact horn₂₂.isPushout.inr_desc f₁ f₀ hw
  let σ : E _⦋2⦌ := SSet.yonedaEquiv s
  have hσ₁ : E.δ 1 σ = (SSet.Edge.id v).edge := by
    have := congrArg SSet.yonedaEquiv hs₁
    rwa [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at this
  have hσ₀ : E.δ 0 σ = α.edge := by
    have := congrArg SSet.yonedaEquiv hs₀
    rwa [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at this
  have hsrc : E.δ 1 (E.δ 2 σ) = v := by
    have hδ := congrArg (fun a ↦ E.map a.op σ)
      (SimplexCategory.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl)
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hδ
    change E.δ 1 (E.δ 2 σ) = E.δ 1 (E.δ 1 σ) at hδ
    rw [hδ, hσ₁]
    exact (SSet.Edge.id v).src_eq
  have htgt : E.δ 0 (E.δ 2 σ) = u := by
    have hδ := congrArg (fun a ↦ E.map a.op σ)
      (SimplexCategory.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide))
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hδ
    change E.δ 0 (E.δ 2 σ) = E.δ 1 (E.δ 0 σ) at hδ
    rw [hδ, hσ₀]
    exact α.src_eq
  let β : SSet.Edge v u := SSet.Edge.mk (E.δ 2 σ) hsrc htgt
  refine ⟨β, ?_⟩
  rw [← SSet.HomotopyCategory.homMk_id v]
  exact SSet.HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.mk σ rfl hσ₀ hσ₁)

private theorem isIso_homMk_of_rightFibrations {E X : SSet.{u}} [X.Quasicategory]
    {q : E ⟶ X} (hq : rightFibrations q) {u v : E _⦋0⦌} (α : SSet.Edge u v)
    (hIso : IsIso (homMk (α.map q))) :
    IsIso (homMk α) := by
  have : E.Quasicategory := quasicategory_of_rightFibrations hq
  obtain ⟨β, hβα⟩ := exists_leftInverse_of_rightFibrations hq α hIso
  have hqβα : homMk (β.map q) ≫ homMk (α.map q) = 𝟙 (mk (q.app (op ⦋0⦌) v)) := by
    have h := congrArg (SSet.mapHomotopyCategory q).map hβα
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h
  have hIsoβ : IsIso (homMk (β.map q)) := by
    have heq : homMk (β.map q) = inv (homMk (α.map q)) := by
      rw [← Category.comp_id (homMk (β.map q)), ← IsIso.hom_inv_id (homMk (α.map q)),
        ← Category.assoc, hqβα, Category.id_comp]
    rw [heq]
    infer_instance
  obtain ⟨γ, hγβ⟩ := exists_leftInverse_of_rightFibrations hq β hIsoβ
  have hαβ : homMk α ≫ homMk β = 𝟙 (mk u) := by
    have hαγ : homMk α = homMk γ := by
      calc homMk α = 𝟙 (mk u) ≫ homMk α := (Category.id_comp _).symm
        _ = (homMk γ ≫ homMk β) ≫ homMk α := by rw [hγβ]
        _ = homMk γ ≫ (homMk β ≫ homMk α) := Category.assoc _ _ _
        _ = homMk γ ≫ 𝟙 (mk v) := by rw [hβα]
        _ = homMk γ := Category.comp_id _
    rw [hαγ, hγβ]
  exact ⟨⟨homMk β, hαβ, hβα⟩⟩

end FiberFinalHelpers

section PointOvercategoryFinality

variable {X : SSet.{u}}

private noncomputable def pointOvercategoryEdgeVertex {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
  (leftJoinExtensionsSimplexEquiv (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ⦋0⦌).symm
    ⟨(LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
      SSet.yonedaEquiv.symm e.edge, by
      rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      have hr : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 0 := by decide
      rw [hr]
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm e.edge) =
        SSet.yonedaEquiv (SSet.const y)
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.tgt_eq, SSet.yonedaEquiv_const]⟩

private theorem pointOvercategoryEdgeVertex_right {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (pointOvercategoryEdgeVertex e).right =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
        SSet.yonedaEquiv.symm e.edge := rfl

private theorem leftJoinExtensionsProjection_app_edgeVertex {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).app (op ⦋0⦌)
      (pointOvercategoryEdgeVertex e) = x := by
  change SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0] ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
    SSet.yonedaEquiv.symm e.edge) = x
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  have hl : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 1 := by decide
  rw [hl]
  change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e.edge) = x
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem pointOvercategoryEdgeVertex_eq_rightMappingSpace {x y : X _⦋0⦌}
    (e : SSet.Edge x y) :
    (pullback.fst (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).app (op ⦋0⦌)
      ((rightMappingSpaceVertexEquiv x y).symm e) = pointOvercategoryEdgeVertex e := by
  let K : SSet.{u} := Δ[0]
  let p : Under K := Under.mk (SSet.const y)
  let π := pullback.fst (leftJoinExtensionsProjection p.hom) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  let v := (rightMappingSpaceVertexEquiv x y).symm e
  let adj := (simplicialJoinUnderRightAdjunction K).homEquiv K p
  let g : K ⟶ (leftJoinExtensionsArrow K ⋙ Arrow.leftFunc).obj p := SSet.yonedaEquiv.symm v ≫ π
  let a := adj.symm g
  have he := simplicialJoinUnderRight_homEquiv_app_right a (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 K))
  rw [show adj a = g from adj.apply_symm_apply g, ← SSet.yonedaEquiv_comp,
    Category.id_comp, Equiv.symm_apply_apply] at he
  change (SSet.yonedaEquiv g).right =
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (K, K)) ≫ a.right at he
  rw [LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id, Category.id_comp] at he
  have hg : SSet.yonedaEquiv g = π.app (op ⦋0⦌) v := by
    dsimp only [g]
    erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [hg] at he
  apply Under.UnderMorphism.ext
  refine he.trans ?_
  change (rightMappingSpaceHomEquiv Δ[0] x y (SSet.yonedaEquiv.symm v)).val = _
  rw [rightMappingSpaceHomEquiv_vertex_val, Equiv.apply_symm_apply]
  rfl

private theorem pointOvercategoryToTwistedArrow_app_edgeVertex {x y : X _⦋0⦌}
    (e : SSet.Edge x y) :
    (pointOvercategoryToTwistedArrow y).app (op ⦋0⦌) (pointOvercategoryEdgeVertex e) = e.edge := by
  rw [← pointOvercategoryEdgeVertex_eq_rightMappingSpace e]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (rightMappingSpaceToTwistedArrowFiber_inclusion x y) (op ⦋0⦌))
    ((rightMappingSpaceVertexEquiv x y).symm e)
  have h' : (pointOvercategoryToTwistedArrow y).app (op ⦋0⦌)
      ((pullback.fst (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).app (op ⦋0⦌)
        ((rightMappingSpaceVertexEquiv x y).symm e)) =
      (twistedArrowFiberInclusion x y).app (op ⦋0⦌)
        ((rightMappingSpaceToTwistedArrowFiber x y).app (op ⦋0⦌)
          ((rightMappingSpaceVertexEquiv x y).symm e)) := h.symm
  rw [h', rightMappingSpaceToTwistedArrowFiber_vertex, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem isHFinal_pointOvercategoryEdgeVertex_iff [X.Quasicategory] {x y : X _⦋0⦌}
    (e : SSet.Edge x y) :
    SimplicialMap.IsHFinal (pointOvercategoryEdgeVertex e) ↔ IsIso (homMk e) := by
  let p := SSet.const y (X := (Δ[0] : SSet.{u}))
  let E := leftJoinExtensions p
  let π := leftJoinExtensionsProjection p
  have hπ : rightFibrations π := rightFibrations_leftJoinExtensionsProjection p
  have : E.Quasicategory := quasicategory_of_rightFibrations hπ
  let v₀ : E _⦋0⦌ := pointOvercategoryEdgeVertex e
  let idy : E _⦋0⦌ := pointOvercategoryIdentity y
  have hIdFinal : IsFinal E idy := isFinal_pointOvercategoryIdentity y
  have hIdHFinal : SimplicialMap.IsHFinal idy := SimplicialMap.isHFinal_of_isFinal hIdFinal
  obtain ⟨αedge, hαsrc, hαtgt⟩ := hIdFinal.exists_hom v₀
  let α : SSet.Edge v₀ idy := SSet.Edge.mk αedge hαsrc hαtgt
  have hstep1 : SimplicialMap.IsHFinal v₀ ↔ IsIso (homMk α) := by
    constructor
    · intro hv₀
      obtain ⟨t₀⟩ := hv₀.isTerminal_homotopyCategory
      obtain ⟨t₁⟩ := hIdHFinal.isTerminal_homotopyCategory
      let iso : mk v₀ ≅ mk idy := t₀.uniqueUpToIso t₁
      have heq : homMk α = iso.hom := t₁.hom_ext _ _
      rw [heq]
      infer_instance
    · intro hIso
      exact (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (asIso (homMk α))).2 hIdHFinal
  have hstep2 : IsIso (homMk α) ↔ IsIso (homMk (α.map π)) := by
    constructor
    · intro hIso
      have : (SSet.mapHomotopyCategory π).map (homMk α) = homMk (α.map π) := rfl
      rw [← this]
      infer_instance
    · exact isIso_homMk_of_rightFibrations hπ α
  have hstep3 : IsIso (homMk (α.map π)) ↔ IsIso (homMk e) := by
    let σMap : (Δ[2] : SSet.{u}) ⟶ X :=
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫ α.edge.right
    let σ : X _⦋2⦌ := SSet.yonedaEquiv σMap
    have hσ₂ : X.δ 2 σ = (α.map π).edge := by
      have hl : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ 2 := by decide
      rw [← stdSimplex.yonedaEquiv_δ_comp σMap 2]
      dsimp only [σMap]
      change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 2) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫ α.edge.right) =
        SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[1] Δ[0] ≫
          α.edge.right)
      rw [← hl, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 1 0,
        Category.assoc, Iso.hom_inv_id_assoc]
    have hσ₁ : X.δ 1 σ = e.edge := by
      have hδ1 : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) =
          SimplexCategory.δ (1 : Fin 3) := by decide
      rw [← stdSimplex.yonedaEquiv_δ_comp σMap 1]
      dsimp only [σMap]
      change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫ α.edge.right) = _
      rw [← hδ1]
      have hnat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality
        (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hnat
      have hnat' : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
          (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact hnat.symm
      rw [← Category.assoc, hnat', Category.assoc]
      have hface : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) ≫ α.edge.right = v₀.right :=
        congrArg Under.Hom.right α.src_eq
      rw [hface, pointOvercategoryEdgeVertex_right, Iso.inv_hom_id_assoc]
      exact Equiv.apply_symm_apply _ _
    have hσ₀ : X.δ 0 σ = (SSet.Edge.id y).edge := by
      have hδ0 : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
          SimplexCategory.δ (0 : Fin 3) := by decide
      rw [← stdSimplex.yonedaEquiv_δ_comp σMap 0]
      dsimp only [σMap]
      change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫ α.edge.right) = _
      rw [← hδ0]
      have hnat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality
        (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hnat
      have hnat' : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
          (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact hnat.symm
      rw [← Category.assoc, hnat', Category.assoc]
      have hface : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) ≫ α.edge.right = idy.right :=
        congrArg Under.Hom.right α.tgt_eq
      rw [hface, pointOvercategoryIdentity_right, SSet.comp_const,
        ← HigherToposTheory.yonedaEquiv_symm_id_edge y]
      exact Equiv.apply_symm_apply _ _
    let e₁ : SSet.Edge x y := SSet.Edge.mk (α.map π).edge
      (by rw [(α.map π).src_eq, leftJoinExtensionsProjection_app_edgeVertex e])
      (by rw [(α.map π).tgt_eq, leftJoinExtensionsProjection_app_identity y])
    have he₁ : homMk e₁ = homMk e := by
      have hc := SSet.HomotopyCategory.homMk_comp_homMk
        (SSet.Edge.CompStruct.mk (e₀₁ := e₁) (e₁₂ := SSet.Edge.id y) (e₀₂ := e) σ hσ₂ hσ₀ hσ₁)
      simpa only [SSet.HomotopyCategory.homMk_id, Category.comp_id] using hc
    constructor
    · intro hIso
      rw [← he₁]
      exact isIso_homMk_of_edge_eq (α.map π) e₁ rfl hIso
    · intro hIso
      rw [← he₁] at hIso
      exact isIso_homMk_of_edge_eq e₁ (α.map π) rfl hIso
  exact hstep1.trans (hstep2.trans hstep3)

end PointOvercategoryFinality

section TargetFiberEquivalence

variable {X : SSet.{u}}

private noncomputable abbrev targetFiber (y : X _⦋0⦌) : SSet.{u} :=
  pullback (twistedArrowProjection X ≫ prod.snd)
    (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ X.op)

private noncomputable abbrev targetFiberProj (y : X _⦋0⦌) : targetFiber y ⟶ X :=
  pullback.fst _ _ ≫ twistedArrowSource X

private theorem isPullback_targetFiber (y : X _⦋0⦌) :
    IsPullback
      (pullback.fst (twistedArrowProjection X ≫ prod.snd)
        (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ X.op))
      (targetFiberProj y)
      (twistedArrowProjection X)
      (prod.lift (𝟙 X) (SSet.const (SSet.opObjEquiv.symm y))) := by
  have hw : pullback.fst (twistedArrowProjection X ≫ prod.snd)
      (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ X.op) ≫
      twistedArrowProjection X =
      targetFiberProj y ≫ prod.lift (𝟙 X) (SSet.const (SSet.opObjEquiv.symm y)) := by
    apply prod.hom_ext
    · rw [Category.assoc, twistedArrowProjection_fst, Category.assoc, prod.lift_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, SSet.comp_const]
      exact (pullback.condition).trans (SSet.comp_const _ _)
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun s ↦ pullback.lift s.fst (stdSimplex.isTerminalObj₀.from s.pt) (by
      rw [← Category.assoc, s.condition, Category.assoc, prod.lift_snd, SSet.comp_const,
        SSet.comp_const]))
    (fun s ↦ pullback.lift_fst _ _ _)
    (fun s ↦ by
      rw [targetFiberProj, pullback.lift_fst_assoc, ← twistedArrowProjection_fst,
        ← Category.assoc, s.condition, Category.assoc, prod.lift_fst, Category.comp_id])
    (fun s m hm _ ↦ by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hm]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩

private theorem rightFibrations_targetFiberProj [X.Quasicategory] (y : X _⦋0⦌) :
    rightFibrations (targetFiberProj y) :=
  rightFibrations.of_isPullback (isPullback_targetFiber y)
    (rightFibrations_twistedArrowProjection X)

private noncomputable def pointOvercategoryToTargetFiber (y : X _⦋0⦌) :
    leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ⟶ targetFiber y :=
  pullback.lift (pointOvercategoryToTwistedArrow y) (stdSimplex.isTerminalObj₀.from _) (by
    rw [twistedArrowProjection_snd, pointOvercategoryToTwistedArrow_target, SSet.comp_const])

private theorem pointOvercategoryToTargetFiber_comp (y : X _⦋0⦌) :
    pointOvercategoryToTargetFiber y ≫ targetFiberProj y =
      leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) := by
  rw [pointOvercategoryToTargetFiber, targetFiberProj, pullback.lift_fst_assoc,
    pointOvercategoryToTwistedArrow_source]

set_option backward.isDefEq.respectTransparency false in
private noncomputable def targetFiberVertexIso (x y : X _⦋0⦌) :
    pullback (targetFiberProj y) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≅
      twistedArrowFiber x y := by
  let f : pullback (targetFiberProj y) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶
      twistedArrowFiber x y :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _) (by
      apply prod.hom_ext
      · rw [Category.assoc, Category.assoc, twistedArrowProjection_fst, Category.assoc,
          prod.lift_fst, SSet.comp_const]
        exact (pullback.condition (f := targetFiberProj y) (g := SSet.const x)).trans
          (SSet.comp_const _ _)
      · rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
          Category.assoc, prod.lift_snd, SSet.comp_const])
  let g₁ : twistedArrowFiber x y ⟶ targetFiber y :=
    pullback.lift (twistedArrowFiberInclusion x y) (stdSimplex.isTerminalObj₀.from _) (by
      change pullback.fst _ _ ≫ twistedArrowProjection X ≫ prod.snd = _
      rw [← Category.assoc, pullback.condition, Category.assoc, prod.lift_snd, SSet.comp_const,
        SSet.comp_const])
  let g : twistedArrowFiber x y ⟶
      pullback (targetFiberProj y) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) :=
    pullback.lift g₁ (stdSimplex.isTerminalObj₀.from _) (by
      rw [targetFiberProj, pullback.lift_fst_assoc]
      change pullback.fst _ _ ≫ twistedArrowSource X = _
      rw [← twistedArrowProjection_fst, ← Category.assoc, pullback.condition,
        Category.assoc, prod.lift_fst, SSet.comp_const, SSet.comp_const])
  have hf : f ≫ twistedArrowFiberInclusion x y = pullback.fst _ _ ≫ pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  have hg₁ : g₁ ≫ pullback.fst _ _ = twistedArrowFiberInclusion x y := pullback.lift_fst _ _ _
  have hg : g ≫ pullback.fst _ _ = g₁ := pullback.lift_fst _ _ _
  refine ⟨f, g, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, hg, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, hg₁, hf]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · change (g ≫ f) ≫ twistedArrowFiberInclusion x y = 𝟙 _ ≫ twistedArrowFiberInclusion x y
      rw [Category.assoc, hf, ← Category.assoc, hg, hg₁, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem isCategoricalEquivalence_pointOvercategoryToTargetFiber [X.Quasicategory]
    (y : X _⦋0⦌) :
    SimplicialMap.IsCategoricalEquivalence (pointOvercategoryToTargetFiber y) := by
  have hRight₁ : IsRightFibration (pointOvercategoryToTargetFiber y ≫ targetFiberProj y) := by
    rw [pointOvercategoryToTargetFiber_comp]
    exact (isRightFibration_iff_rightFibrations _).2 (rightFibrations_leftJoinExtensionsProjection _)
  have hRight₂ : IsRightFibration (targetFiberProj y) :=
    (isRightFibration_iff_rightFibrations _).2 (rightFibrations_targetFiberProj y)
  have hCart₁ := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hRight₁
  have hCart₂ := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hRight₂
  apply categoricalEquivalence_of_cartesianFibration_vertexFibers
    (pointOvercategoryToTargetFiber y) (targetFiberProj y) hCart₁.1 hCart₂.1
    (fun e _ ↦ hCart₂.2 (e ≫ pointOvercategoryToTargetFiber y))
  intro x
  let e₁ : pullback (pointOvercategoryToTargetFiber y ≫ targetFiberProj y)
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace x y :=
    pullback.congrHom (pointOvercategoryToTargetFiber_comp y) rfl
  let e₂ : pullback (targetFiberProj y) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≅
      twistedArrowFiber x y := targetFiberVertexIso x y
  have hcomm : e₁.inv ≫
      baseChangeMap (r := pointOvercategoryToTargetFiber y) (q := targetFiberProj y)
        (p := pointOvercategoryToTargetFiber y ≫ targetFiberProj y) rfl
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ e₂.hom =
      rightMappingSpaceToTwistedArrowFiber x y := by
    apply pullback.hom_ext
    · change _ ≫ twistedArrowFiberInclusion x y =
        rightMappingSpaceToTwistedArrowFiber x y ≫ twistedArrowFiberInclusion x y
      rw [rightMappingSpaceToTwistedArrowFiber_inclusion]
      change e₁.inv ≫ baseChangeMap (r := pointOvercategoryToTargetFiber y) (q := targetFiberProj y)
        (p := pointOvercategoryToTargetFiber y ≫ targetFiberProj y) rfl
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ (targetFiberVertexIso x y).hom ≫
        pullback.fst _ _ = _
      have h1 : (targetFiberVertexIso x y).hom ≫
          pullback.fst (twistedArrowProjection X)
            (prod.lift (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const (SSet.opObjEquiv.symm y))) =
          pullback.fst (targetFiberProj y) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫
            pullback.fst (twistedArrowProjection X ≫ prod.snd)
              (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ X.op) :=
        pullback.lift_fst _ _ _
      have h2 : baseChangeMap (r := pointOvercategoryToTargetFiber y) (q := targetFiberProj y)
          (p := pointOvercategoryToTargetFiber y ≫ targetFiberProj y) rfl
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫
          pullback.fst (targetFiberProj y) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
          pullback.fst (pointOvercategoryToTargetFiber y ≫ targetFiberProj y)
            (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ pointOvercategoryToTargetFiber y :=
        pullback.lift_fst _ _ _
      have h3 : pointOvercategoryToTargetFiber y ≫
          pullback.fst (twistedArrowProjection X ≫ prod.snd)
            (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ X.op) =
          pointOvercategoryToTwistedArrow y := pullback.lift_fst _ _ _
      have h4 : e₁.inv ≫ pullback.fst (pointOvercategoryToTargetFiber y ≫ targetFiberProj y)
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
          pullback.fst (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
            (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) := by
        simp [e₁, pullback.map]
        exact pullback.lift_fst _ _ _
      rw [h1, ← Category.assoc (baseChangeMap _ _), h2, Category.assoc, h3, ← Category.assoc, h4]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection _) _
  have : (twistedArrowFiber x y).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_twistedArrowProjection X) _
  have hFibCat : SimplicialMap.IsCategoricalEquivalence (rightMappingSpaceToTwistedArrowFiber x y) :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      ((SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
        (hasSimplicialHomotopyInverse_rightMappingSpaceToTwistedArrowFiber x y))
  have hBaseEq : baseChangeMap (r := pointOvercategoryToTargetFiber y) (q := targetFiberProj y)
      (p := pointOvercategoryToTargetFiber y ≫ targetFiberProj y) rfl
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
      e₁.hom ≫ rightMappingSpaceToTwistedArrowFiber x y ≫ e₂.inv := by
    rw [← hcomm]
    simp [Category.assoc]
  rw [hBaseEq]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso e₁.hom).comp
    (hFibCat.comp (SimplicialMap.IsCategoricalEquivalence.of_isIso e₂.inv))

end TargetFiberEquivalence

section MainResults

variable {X : SSet.{u}}

/-- A vertex `e : x ⟶ y` of `twistedArrow X` is final in the fiber of the second projection
(right universal) if and only if `e` represents an isomorphism in `X.HomotopyCategory`. -/
theorem isFiberFinal_twistedArrowProjection_snd_iff [X.Quasicategory] {x y : X _⦋0⦌}
    (e : SSet.Edge x y) :
    IsFiberFinal (twistedArrowProjection X ≫ prod.snd) e.edge ↔ IsIso (homMk e) := by
  have ht : (twistedArrowProjection X ≫ prod.snd).app (op ⦋0⦌) e.edge =
      SSet.opObjEquiv.symm y := by
    rw [twistedArrowProjection_snd]
    exact SSet.opObjEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact (twistedArrow_endpoints e).2)
  let z := (pointOvercategoryToTargetFiber y).app (op ⦋0⦌) (pointOvercategoryEdgeVertex e)
  have hz : (pullback.fst (twistedArrowProjection X ≫ prod.snd)
      (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ X.op)).app (op ⦋0⦌) z =
      e.edge := by
    have hf : pointOvercategoryToTargetFiber y ≫ pullback.fst _ _ =
        pointOvercategoryToTwistedArrow y := pullback.lift_fst _ _ _
    have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌))
      (pointOvercategoryEdgeVertex e)
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, z] using
      hcomp.trans (pointOvercategoryToTwistedArrow_app_edgeVertex e)
  rw [isFiberFinal_iff_of_eq ht z hz,
    SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      (isCategoricalEquivalence_pointOvercategoryToTargetFiber y),
    isHFinal_pointOvercategoryEdgeVertex_iff e]

/-- The second projection `twistedArrowProjection X ≫ prod.snd` is representable. -/
theorem isFiberRepresentable_twistedArrowProjection_snd [X.Quasicategory] :
    IsFiberRepresentable (twistedArrowProjection X ≫ prod.snd) := by
  intro b
  let y : X _⦋0⦌ := SSet.opObjEquiv b
  refine ⟨(SSet.Edge.id y).edge, ?_, ?_⟩
  · rw [twistedArrowProjection_snd]
    exact SSet.opObjEquiv.injective ((twistedArrow_endpoints (SSet.Edge.id y)).2)
  · rw [isFiberFinal_twistedArrowProjection_snd_iff (SSet.Edge.id y),
      SSet.HomotopyCategory.homMk_id]
    infer_instance

private theorem opEdge_id_eq (x : X _⦋0⦌) :
    opEdge (SSet.Edge.id x) = SSet.Edge.id (SSet.opObjEquiv (X := X).symm x) := by
  apply SSet.Edge.ext
  simp only [opEdge_edge, SSet.Edge.id_edge, SSet.op_σ, Equiv.apply_symm_apply,
    show (0 : Fin 1).rev = 0 from rfl]

private theorem isIso_homMk_opEdge_iff [X.Quasicategory] {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    IsIso (homMk (opEdge e)) ↔ IsIso (homMk e) := by
  have : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  constructor
  · intro hIso
    obtain ⟨f, hf⟩ := exists_edge_homMk_eq (inv (homMk (opEdge e)))
    obtain ⟨g, rfl⟩ := opEdge_surjective f
    have h₁ : homMk e ≫ homMk g = 𝟙 (mk x) := by
      rw [← SSet.HomotopyCategory.homMk_id x, ← homMk_opEdge_comp_iff, opEdge_id_eq,
        SSet.HomotopyCategory.homMk_id, hf, IsIso.inv_hom_id]
    have h₂ : homMk g ≫ homMk e = 𝟙 (mk y) := by
      rw [← SSet.HomotopyCategory.homMk_id y, ← homMk_opEdge_comp_iff, opEdge_id_eq,
        SSet.HomotopyCategory.homMk_id, hf, IsIso.hom_inv_id]
    exact ⟨⟨homMk g, h₁, h₂⟩⟩
  · intro hIso
    obtain ⟨g, hg⟩ := exists_edge_homMk_eq (inv (homMk e))
    have h₁ : homMk (opEdge e) ≫ homMk (opEdge g) = 𝟙 (mk (SSet.opObjEquiv.symm y)) := by
      rw [← SSet.HomotopyCategory.homMk_id, ← opEdge_id_eq, homMk_opEdge_comp_iff, hg,
        IsIso.inv_hom_id, SSet.HomotopyCategory.homMk_id]
    have h₂ : homMk (opEdge g) ≫ homMk (opEdge e) = 𝟙 (mk (SSet.opObjEquiv.symm x)) := by
      rw [← SSet.HomotopyCategory.homMk_id, ← opEdge_id_eq, homMk_opEdge_comp_iff, hg,
        IsIso.hom_inv_id, SSet.HomotopyCategory.homMk_id]
    exact ⟨⟨homMk (opEdge g), h₁, h₂⟩⟩

private theorem rev_inl_self (d : SimplexCategory) :
    SimplexCategory.rev.map (AugmentedSimplexCategory.inl' d d) =
      AugmentedSimplexCategory.inr' d d := by
  ext j
  change ((AugmentedSimplexCategory.inl' d d).toOrderHom j.rev).rev.val =
    ((AugmentedSimplexCategory.inr' d d).toOrderHom j).val
  simp only [Fin.val_rev, AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval,
    Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  have hj : j.val < d.len + 1 := j.isLt
  change d.len + d.len + 1 + 1 - (d.len + 1 - (j.val + 1) + 1) = d.len + 1 + j.val
  omega

private theorem rev_inr_self (d : SimplexCategory) :
    SimplexCategory.rev.map (AugmentedSimplexCategory.inr' d d) =
      AugmentedSimplexCategory.inl' d d := by
  ext j
  change ((AugmentedSimplexCategory.inr' d d).toOrderHom j.rev).rev.val =
    ((AugmentedSimplexCategory.inl' d d).toOrderHom j).val
  simp only [Fin.val_rev, AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval,
    Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  have hj : j.val < d.len + 1 := j.isLt
  change d.len + d.len + 1 + 1 - (d.len + 1 + (d.len + 1 - (j.val + 1)) + 1) = j.val
  omega

private theorem rev_twistedArrowOrdinal_map {d e : SimplexCategory} (f : d ⟶ e) :
    SimplexCategory.rev.map (twistedArrowOrdinal.map f) = twistedArrowOrdinal.map f := by
  have hrev_rev : SimplexCategory.rev.map (SimplexCategory.rev.map f) = f := by
    ext j
    simp
  have h1 : AugmentedSimplexCategory.inr' d d ≫ twistedArrowOrdinal.map f =
      SimplexCategory.rev.map f ≫ AugmentedSimplexCategory.inr' e e :=
    AugmentedSimplexCategory.inr_comp_tensorHom (x₁ := .of d) (x₂ := .of d)
      (y₁ := .of e) (y₂ := .of e) f (SimplexCategory.rev.map f)
  have h2 : AugmentedSimplexCategory.inl' d d ≫ twistedArrowOrdinal.map f =
      f ≫ AugmentedSimplexCategory.inl' e e :=
    AugmentedSimplexCategory.inl_comp_tensorHom (x₁ := .of d) (x₂ := .of d)
      (y₁ := .of e) (y₂ := .of e) f (SimplexCategory.rev.map f)
  apply AugmentedSimplexCategory.tensorObj_hom_ext (x := .of d) (y := .of d)
    (z := .of (twistedArrowOrdinal.obj e))
  · calc AugmentedSimplexCategory.inl' d d ≫ SimplexCategory.rev.map (twistedArrowOrdinal.map f)
        = SimplexCategory.rev.map (AugmentedSimplexCategory.inr' d d) ≫
            SimplexCategory.rev.map (twistedArrowOrdinal.map f) := by rw [rev_inr_self d]
      _ = SimplexCategory.rev.map (AugmentedSimplexCategory.inr' d d ≫
            twistedArrowOrdinal.map f) := (CategoryTheory.Functor.map_comp _ _ _).symm
      _ = SimplexCategory.rev.map (SimplexCategory.rev.map f ≫
            AugmentedSimplexCategory.inr' e e) := by rw [h1]
      _ = SimplexCategory.rev.map (SimplexCategory.rev.map f) ≫
            SimplexCategory.rev.map (AugmentedSimplexCategory.inr' e e) :=
          CategoryTheory.Functor.map_comp _ _ _
      _ = f ≫ AugmentedSimplexCategory.inl' e e := by rw [hrev_rev, rev_inr_self e]
      _ = AugmentedSimplexCategory.inl' d d ≫ twistedArrowOrdinal.map f := h2.symm
  · calc AugmentedSimplexCategory.inr' d d ≫ SimplexCategory.rev.map (twistedArrowOrdinal.map f)
        = SimplexCategory.rev.map (AugmentedSimplexCategory.inl' d d) ≫
            SimplexCategory.rev.map (twistedArrowOrdinal.map f) := by rw [rev_inl_self d]
      _ = SimplexCategory.rev.map (AugmentedSimplexCategory.inl' d d ≫
            twistedArrowOrdinal.map f) := (CategoryTheory.Functor.map_comp _ _ _).symm
      _ = SimplexCategory.rev.map (f ≫ AugmentedSimplexCategory.inl' e e) := by rw [h2]
      _ = SimplexCategory.rev.map f ≫
            SimplexCategory.rev.map (AugmentedSimplexCategory.inl' e e) :=
          CategoryTheory.Functor.map_comp _ _ _
      _ = SimplexCategory.rev.map f ≫ AugmentedSimplexCategory.inr' e e := by rw [rev_inl_self e]
      _ = AugmentedSimplexCategory.inr' d d ≫ twistedArrowOrdinal.map f := h1.symm

private noncomputable def twistedArrowOpIso (X : SSet.{u}) :
    twistedArrow X ≅ twistedArrow X.op :=
  NatIso.ofComponents (fun d ↦
    Equiv.toIso (SSet.opObjEquiv (X := X) (n := op (twistedArrowOrdinal.obj d.unop))).symm) (by
    rintro ⟨d⟩ ⟨e⟩ f
    apply ConcreteCategory.hom_ext
    intro a
    apply SSet.opObjEquiv.injective
    change X.map (twistedArrowOrdinal.map f.unop).op a =
      X.map (SimplexCategory.rev.map (twistedArrowOrdinal.map f.unop)).op a
    rw [rev_twistedArrowOrdinal_map])

private theorem twistedArrowOpIso_target (X : SSet.{u}) :
    (twistedArrowOpIso X).hom ≫ twistedArrowTarget X.op ≫
      SSet.opFunctorCompOpFunctorIso.hom.app X = twistedArrowSource X := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro a
  let a' : (twistedArrow X.op).obj (op d) := SSet.opObjEquiv.symm a
  change SSet.opObjEquiv (SSet.opObjEquiv ((twistedArrowTarget X.op).app (op d) a')) =
    X.map (AugmentedSimplexCategory.inl' d d).op a
  rw [twistedArrowTarget_app X.op a']
  change X.map (SimplexCategory.rev.map (AugmentedSimplexCategory.inr' d d)).op a = _
  rw [rev_inr_self]

/-- A vertex `e : x ⟶ y` of `twistedArrow X` is final in the fiber of the first projection
(left universal) if and only if `e` represents an isomorphism in `X.HomotopyCategory`. -/
theorem isFiberFinal_twistedArrowProjection_fst_iff [X.Quasicategory] {x y : X _⦋0⦌}
    (e : SSet.Edge x y) :
    IsFiberFinal (twistedArrowProjection X ≫ prod.fst) e.edge ↔ IsIso (homMk e) := by
  have : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hsq : (twistedArrowOpIso X).hom ≫ (twistedArrowProjection X.op ≫ prod.snd) =
      (twistedArrowProjection X ≫ prod.fst) ≫ (SSet.opFunctorCompOpFunctorIso.app X).inv := by
    rw [twistedArrowProjection_snd, twistedArrowProjection_fst, Iso.eq_comp_inv]
    exact twistedArrowOpIso_target X
  have hm : (twistedArrowOpIso X).hom.app (op ⦋0⦌) e.edge = (opEdge e).edge := rfl
  rw [isFiberFinal_iff_of_arrowIso (twistedArrowOpIso X)
      (SSet.opFunctorCompOpFunctorIso.app X).symm hsq e.edge,
    hm, isFiberFinal_twistedArrowProjection_snd_iff (opEdge e), isIso_homMk_opEdge_iff e]

/-- The first projection `twistedArrowProjection X ≫ prod.fst` is representable. -/
theorem isFiberRepresentable_twistedArrowProjection_fst [X.Quasicategory] :
    IsFiberRepresentable (twistedArrowProjection X ≫ prod.fst) := by
  intro x
  refine ⟨(SSet.Edge.id x).edge, ?_, ?_⟩
  · rw [twistedArrowProjection_fst]
    exact (twistedArrow_endpoints (SSet.Edge.id x)).1
  · rw [isFiberFinal_twistedArrowProjection_fst_iff (SSet.Edge.id x),
      SSet.HomotopyCategory.homMk_id]
    infer_instance

/-- Representability and characterization of left and right universal objects of the twisted
arrows pairing of a quasicategory (Higher Algebra, Proposition 5.2.1.10). -/
theorem twistedArrowRepresentability (X : SSet.{u}) [X.Quasicategory] :
    (IsFiberRepresentable (twistedArrowProjection X ≫ prod.fst) ∧
      IsFiberRepresentable (twistedArrowProjection X ≫ prod.snd)) ∧
    ∀ (x y : X _⦋0⦌) (e : SSet.Edge x y),
      List.TFAE [IsFiberFinal (twistedArrowProjection X ≫ prod.fst) e.edge,
        IsFiberFinal (twistedArrowProjection X ≫ prod.snd) e.edge,
        IsIso (homMk e)] := by
  refine ⟨⟨isFiberRepresentable_twistedArrowProjection_fst,
      isFiberRepresentable_twistedArrowProjection_snd⟩, fun x y e ↦ ?_⟩
  tfae_have 1 ↔ 3 := isFiberFinal_twistedArrowProjection_fst_iff e
  tfae_have 2 ↔ 3 := isFiberFinal_twistedArrowProjection_snd_iff e
  tfae_finish

end MainResults

end HigherAlgebra.Quasicategories
