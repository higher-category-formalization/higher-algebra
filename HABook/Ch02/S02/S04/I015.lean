module

public import HASpec.Ch02.S02.S04.I015
import HABook.Ch02.S02.S04.I014
import HigherAlgebra.Limits.LocalizedCones
import HigherAlgebra.Localization.RelativeReflection
import HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.CommaProjection
import HigherAlgebra.Quasicategory.MapsOver
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open HigherAlgebra.Localization HigherAlgebra.Quasicategory
open HigherAlgebra.Operad (HasInertLifts)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open LeanFormalizations.Quasicategories
  (isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first)
open scoped Simplicial

universe u

namespace HABook

-- In the ambient comma category D the first step of a transport projects to an
-- equivalence in C. On the reflective subcategory the second step has to be
-- inverted by the reflector. Its target is local, so this is exactly the test
-- for a localization in 2.2.4.14.
private theorem reflectiveTransport {D C O : SSet.{u}} [D.Quasicategory] [C.Quasicategory]
    [O.Quasicategory] {P : ObjectProperty D.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    {L R : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hC : IsFactorizationSystem L R)
    (a : D ⟶ C) (q : D ⟶ O) (hq : IsCocartesianFibration q)
    (ha : ∀ f, IsCocartesianEdge q f ↔ IsEquivalenceEdge (f ≫ a))
    (hP : IsReflectiveSubcategory P)
    (test : ∀ f, IsLocalizationMorphism P f ↔
      P (HomotopyCategory.mk (edgeTarget f)) ∧ f ≫ a ∈ L ∧ IsEquivalenceEdge (f ≫ q)) :
    IsCocartesianFibration ((fullSubcategory D P).ι ≫ q) ∧
    ∀ f, IsCocartesianEdge ((fullSubcategory D P).ι ≫ q) f ↔
      f ≫ (fullSubcategory D P).ι ≫ a ∈ L := by
  let i := (fullSubcategory D P).ι
  have : (fullSubcategory D P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  obtain ⟨F, α, hFq, -, hα⟩ := exists_reflection_over (P := P) hq fun x ↦ by
    obtain ⟨f, hf, h⟩ := (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism P).1 hP x
    obtain ⟨d, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
    let e := Edge.mk' d
    change edgeSource (SSet.yonedaEquiv.symm e.edge) = x at hf
    rw [ColimitCompletion.edgeSource_yonedaEquiv_symm] at hf
    subst x
    refine ⟨_, e, h, (isEquivalenceEdge_edge_iff (e.map q)).mp ?_⟩
    have hqf := ((test _).mp h).2.2
    rw [SSet.yonedaEquiv_symm_comp] at hqf
    exact hqf
  have adj : IsQuasicategoryLeftAdjoint F i :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).mpr ⟨α, hα⟩
  have hiq := isCocartesianFibration_fullSubcategory_over hq adj hFq
  have : InnerFibration (i ≫ q) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).mp hiq).1
  refine ⟨hiq, fun f ↦ ?_⟩
  -- HTT 5.2.8.15 factors the edge before reflection.
  obtain ⟨σ, h₁, h₂, h₀⟩ := hq.factorizationSystem.exists_factorization (f ≫ i)
  change IsCocartesianEdge q (stdSimplex.δ 2 ≫ σ) at h₂
  change IsEquivalenceEdge ((stdSimplex.δ 0 ≫ σ) ≫ q) at h₀
  have h₂F : IsCocartesianEdge (i ≫ q) (stdSimplex.δ 2 ≫ σ ≫ F) := by
    rw [← Category.assoc]
    exact isCocartesianEdge_comp_reflector_over adj hFq h₂
  have h₀F : IsEquivalenceEdge ((stdSimplex.δ 0 ≫ σ ≫ F) ≫ i ≫ q) := by
    rwa [Category.assoc, Category.assoc, hFq, ← Category.assoc]
  have ht : P (HomotopyCategory.mk (edgeTarget (stdSimplex.δ 0 ≫ σ))) := by
    have h : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ σ =
        stdSimplex.δ (0 : Fin 2) ≫ f ≫ i := by
      rw [← h₁]
      exact (stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide) σ).symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.const_comp] at h
    have hv := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hv
    unfold edgeTarget
    rw [hv]
    exact (mem_fullSubcategory_obj_zero P _).mp (f.app _ _).property
  obtain ⟨H, hH⟩ := (areHomotopic_ι_comp_reflector adj).exists_homotopy
  have he := isCocartesianEdge_comp_iff_of_homotopy (q := i ≫ q) H hH f
  rw [Category.comp_id, ← Category.assoc, ← h₁, Category.assoc] at he
  -- The first leg projects to an equivalence, so HTT 5.2.8.6(4) cancels it in C.
  have hleft : stdSimplex.δ 2 ≫ σ ≫ a ∈ leftOrthogonal R := by
    rw [← hC.left_eq_leftOrthogonal, ← Category.assoc]
    exact hC.left_of_isEquivalenceEdge ((ha _).mp h₂)
  have hcancel := mem_leftOrthogonal_triangle_iff (σ ≫ a) hleft
  rw [← hC.left_eq_leftOrthogonal, ← Category.assoc, ← Category.assoc, h₁,
    Category.assoc f] at hcancel
  refine he.symm.trans (Iff.trans ?_ hcancel)
  -- After reflection, the last edge lies over an equivalence.
  have cancel := isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
    (i ≫ q) (σ ≫ F) ((isCocartesianEdge_iff_shared _ _).mp h₂F)
  rw [isCocartesianEdge_iff_shared, ← cancel, ← isCocartesianEdge_iff_shared]
  have hinv : IsCocartesianEdge (i ≫ q) (stdSimplex.δ 0 ≫ σ ≫ F) ↔
      IsEquivalenceEdge (stdSimplex.δ 0 ≫ σ ≫ F) := by
    refine ⟨fun h ↦ ?_, fun h ↦ hiq.factorizationSystem.left_of_isEquivalenceEdge h⟩
    obtain ⟨d, hd⟩ := SSet.yonedaEquiv.symm.surjective (stdSimplex.δ 0 ≫ σ ≫ F)
    rw [← hd] at h h₀F ⊢
    rw [SSet.yonedaEquiv_symm_comp] at h₀F
    let e := Edge.mk' d
    exact (isEquivalenceEdge_edge_iff e).mpr ((isIso_homMk_iff_nonempty_invStruct e).mpr
      (nonempty_invStruct_of_isCocartesianEdge e h
        ((isIso_homMk_iff_nonempty_invStruct _).mp
          ((isEquivalenceEdge_edge_iff (e.map (i ≫ q))).mp h₀F))))
  rw [hinv, ← Category.assoc,
    HigherAlgebra.Limits.isEquivalenceEdge_comp_iff_mem_arrowsInvertedBy adj]
  have hc := test (stdSimplex.δ 0 ≫ σ)
  rw [isLocalizationMorphism_iff_mem_arrowsInvertedBy, and_iff_right ht, and_iff_right ht,
    and_iff_left h₀] at hc
  exact hc

/-- HA Lemma 2.2.4.15. Target evaluation on the unrestricted pullback is the
comma projection. Restrict it to active arrows via the relative reflector of
Lemma 2.2.4.14. The reflection-over-the-base argument of 2.2.4.11–12 applies
directly because the active class is closed under equivalences. -/
public theorem monoidalEnvelopeCocartesianEdges :
    HASpec.monoidalEnvelopeCocartesianEdges.{u} := by
  intro O C _ _ r s p hr hs hp ev₀ ev₁ D q' Env q
  have hq' : IsCocartesianFibration q' := isCocartesianFibration_commaProjection p
  have test (f : (Δ[1] : SSet.{u}) ⟶ D) :
      IsCocartesianEdge q' f ↔ IsEquivalenceEdge (f ≫ pullback.fst p ev₀) :=
    isCocartesianEdge_commaProjection_iff p f
  refine ⟨hq', test, ?_⟩
  have : InnerFibration q' :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).mp hq').1
  have : D.Quasicategory := quasicategory_of_innerFibration q'
  obtain ⟨⟨e, he₁, he₂⟩, refl, loc⟩ := monoidalEnvelopeReflective O C r s p hr hs hp
  let E := functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O
  let b := pullback.snd p ev₀
  let R : Set ((Δ[1] : SSet.{u}) ⟶ O) :=
    {f | ∃ (M N : FinitePointed.{u}) (g : M ⟶ N),
      f ≫ r = nerveEdge g ∧ g.toFun ⁻¹' {none} = {none}}
  let P : ObjectProperty D.HomotopyCategory := fun x ↦
    E.symm (b.app _ (HomotopyCategory.objEquiv x)) ∈ R
  let i := (fullSubcategory D P).ι
  -- An isomorphism projects to an isomorphism in the arrow category,
  -- where active edges are closed under retracts.
  have : P.IsClosedUnderIsomorphisms := by
    refine ⟨fun {x y} j hx ↦ ?_⟩
    apply (HasInertLifts.isFactorizationSystem (p := r) hr.1).right_retract _ hx
    have h (x : D.HomotopyCategory) :
        HomotopyCategory.mk (arrowVertex (E.symm (b.app _ (HomotopyCategory.objEquiv x)))) =
          (mapHomotopyCategory b).obj x :=
      congrArg HomotopyCategory.mk (E.apply_symm_apply _)
    unfold IsEdgeRetract
    rw [h, h]
    let k := (mapHomotopyCategory b).mapIso j
    exact ⟨⟨k.inv, k.hom, k.inv_hom_id⟩⟩
  obtain ⟨hq, htest⟩ := reflectiveTransport (P := P)
    (HasInertLifts.isFactorizationSystem (p := s) hs.1) (pullback.fst p ev₀) q' hq' test refl loc
  -- Transport both conclusions along the comparison isomorphism of 2.2.4.14.
  have sq : IsPullback e.hom q (i ≫ q') (𝟙 O) := by
    apply IsPullback.of_horiz_isIso
    constructor
    change e.hom ≫ i ≫ b ≫ ev₁ = q ≫ 𝟙 O
    rw [← Category.assoc i, ← Category.assoc, Category.comp_id]
    exact (congrArg (· ≫ ev₁) he₂).trans (Category.assoc _ _ _)
  refine ⟨isCocartesianFibration_of_isPullback sq hq, fun f ↦ ?_⟩
  erw [CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hq sq,
    htest, Category.assoc, he₁]
  rfl

end HABook
