module

public import HASpec.Ch02.S02.S04.I014
import HABook.Ch02.S02.S04.I013
import HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import HigherToposTheory.Chapter7.ProductBoundaryRestriction

public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open HigherAlgebra.Operad (IsInertEdge IsOperadFibration HasInertLifts)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Lemma 2.2.4.14. The full subcategory on active arrows is reflective by
HTT 5.2.8.19. Its localization squares have inert source component. Lifting that component
along the operad fibration allows us to apply Lemma 2.2.4.13 to the pullback. -/
theorem monoidalEnvelopeReflective : HASpec.monoidalEnvelopeReflective.{u} := by
  intro O C _ _ r s p hr hs hp ev₀ ev₁ D Env isActiveObj EnvSub
  let A := (ihom (Δ[1] : SSet.{u})).obj O
  let R : Set ((Δ[1] : SSet.{u}) ⟶ O) :=
    {e | ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ r = nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}}
  let E := functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O
  let Q : ObjectProperty A.HomotopyCategory := fun x ↦ E.symm (HomotopyCategory.objEquiv x) ∈ R
  let Act := fullSubcategory A Q
  let a := pullback.fst p ev₀
  let q := pullback.snd p ev₀
  have sq : IsPullback a q p ev₀ := IsPullback.of_hasPullback p ev₀
  constructor
  · -- Pulling the full subcategory back along q and pasting gives the envelope.
    have h : EnvSub = Act.preimage q := by
      ext n x
      simp only [EnvSub, Act, Subcomplex.preimage_obj, Set.mem_preimage, mem_fullSubcategory_obj,
        ← NatTrans.naturality_apply]
      rfl
    rw [h]
    have t := isPullback_preimage_lift q Act
    have u := t.paste_horiz sq
    refine ⟨u.isoPullback.symm, ?_, ?_⟩
    · exact (Iso.inv_comp_eq _).2 u.isoPullback_hom_fst.symm
    · rw [Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc]
      exact t.w.trans (congrArg (· ≫ Act.ι) u.isoPullback_hom_snd.symm)
  have : A.Quasicategory := quasicategory_ihom _ O
  have hp' : IsOperadFibration s r p := hp
  have : InnerFibration p := SimplicialMap.IsCategoricalFibration.innerFibration hp'.2
  have : InnerFibration q := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations p))
  have : D.Quasicategory := quasicategory_of_innerFibration q
  have hQ : rightClassArrowObjects R = Q := by
    funext x
    apply propext
    have h := rightClassArrowObjects_mk_arrowVertex R (E.symm (HomotopyCategory.objEquiv x))
    have hx : HomotopyCategory.mk (arrowVertex (E.symm (HomotopyCategory.objEquiv x))) = x :=
      congrArg HomotopyCategory.mk (E.apply_symm_apply (HomotopyCategory.objEquiv x))
    rw [hx] at h
    exact h
  have fac := HasInertLifts.isFactorizationSystem (p := r) hr.1
  have refl : IsReflectiveSubcategory Q := hQ ▸ fac.rightClassLocalization.1
  have test (g : (Δ[1] : SSet.{u}) ⟶ A) :
      IsLocalizationMorphism Q g ↔ Q (HomotopyCategory.mk (edgeTarget g)) ∧
        IsInertEdge r (g ≫ ev₀) ∧ IsEquivalenceEdge (g ≫ ev₁) := by
    rw [← hQ]
    exact fac.rightClassLocalization.2 g
  -- The source component of a localization has a prescribed inert lift in C.
  have lift (x : D _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ A)
      (hx : edgeSource g = q.app (op ⦋0⦌) x) (hi : IsInertEdge r (g ≫ ev₀)) :
      ∃ (y : C _⦋0⦌) (e : Edge (a.app (op ⦋0⦌) x) y),
        IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) ∧
        p.app (op ⦋1⦌) e.edge = SSet.yonedaEquiv (g ≫ ev₀) := by
    have hsrc : O.δ 1 (SSet.yonedaEquiv (g ≫ ev₀)) = p.app _ (a.app _ x) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]
      change ev₀.app _ (edgeSource g) = _
      rw [hx]
      exact ConcreteCategory.congr_hom (congr_app sq.w.symm _) x
    let d := Edge.mk (SSet.yonedaEquiv (g ≫ ev₀)) hsrc rfl
    obtain ⟨y, e, he, h⟩ := hp'.exists_inertLift hs.1 _ d (by
      change IsInertEdge r (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))
      rwa [Equiv.symm_apply_apply])
    exact ⟨y, e, ((hp'.isInertEdge_iff _).1 he).1, h⟩
  have lifts (x : D _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ A)
      (hx : edgeSource g = q.app (op ⦋0⦌) x) (hg : IsLocalizationMorphism Q g) :
      ∃ f : (Δ[1] : SSet.{u}) ⟶ D, edgeSource f = x ∧ f ≫ q = g ∧ IsCocartesianEdge q f := by
    obtain ⟨y, e, he, heq⟩ := lift x g hx ((test g).1 hg).2.1
    have w : SSet.yonedaEquiv.symm e.edge ≫ p = g ≫ ev₀ := by
      rw [SSet.yonedaEquiv_symm_comp, heq, Equiv.symm_apply_apply]
    let f := sq.lift _ _ w
    have ha : f ≫ a = SSet.yonedaEquiv.symm e.edge := sq.lift_fst _ _ _
    have hq : f ≫ q = g := sq.lift_snd _ _ _
    refine ⟨f, ?_, hq, isCocartesianEdge_of_isPullback sq f (ha.symm ▸ he)⟩
    apply SSet.yonedaEquiv.symm.injective
    apply sq.hom_ext
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      apply congrArg SSet.yonedaEquiv.symm
      change edgeSource (f ≫ a) = _
      rw [ha]
      exact ColimitCompletion.edgeSource_yonedaEquiv_symm e
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm ((congrArg edgeSource hq).trans hx)
  obtain ⟨localize, href⟩ := innerFibrationReflectivePullback D A q Q refl lifts
  refine ⟨href, fun α ↦ (localize α).trans ?_⟩
  change _ ↔ Q (HomotopyCategory.mk (edgeTarget (α ≫ q))) ∧
    IsInertEdge s (α ≫ a) ∧ IsEquivalenceEdge ((α ≫ q) ≫ ev₁)
  rw [test, hp'.isInertEdge_iff]
  have w : (α ≫ a) ≫ p = (α ≫ q) ≫ ev₀ := by rw [Category.assoc, sq.w, Category.assoc]
  rw [w]
  refine ⟨fun ⟨⟨ht, hi, he⟩, hc⟩ ↦ ⟨ht, ⟨?_, hi⟩, he⟩,
    fun ⟨ht, ⟨hc, hi⟩, he⟩ ↦ ⟨⟨ht, hi, he⟩, isCocartesianEdge_of_isPullback sq α hc⟩⟩
  obtain ⟨d, rfl⟩ := SSet.yonedaEquiv.symm.surjective α
  have hsrc := ColimitCompletion.edgeSource_yonedaEquiv_symm (Edge.mk' d)
  obtain ⟨y, e, he, h⟩ := lift (D.δ 1 d) _ (congrArg (q.app _) hsrc) hi
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  rw [SSet.yonedaEquiv_symm_comp]
  exact Quasicategory.isCocartesianEdge_map_of_isPullback sq (Edge.mk' d) hc e he h

end HABook
