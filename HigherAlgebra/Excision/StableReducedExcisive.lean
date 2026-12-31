module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.ConstantFinal
import HigherAlgebra.Excision.FunctorCategory
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.Excision.PointedTarget
import HigherAlgebra.Excision.PointwiseLimits
import HigherAlgebra.Pointed.LoopFunctor
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.SuspensionFunctor
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.SuspensionEquivalence
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PointedObjects
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Stability of reduced excisive functors

For a pointed quasicategory `C` admitting pushouts and a quasicategory `D` with a final object and
pullbacks, the full subcategory `Exc∗(C, D)` of reduced excisive functors is stable.

Passing to pointed objects reduces to the case where `D` is pointed. In that case `Exc∗(C, D)` is
pointed and admits pullbacks (computed pointwise), so every arrow has a fiber. Postcomposition by a
loop section on `D` transfers via the variable-swap isomorphism `reducedExcisiveFunctorCategoryIso`
to an intrinsic loop section on `Exc∗(C, D)` whose loop functor is postcomposition by loops on `D`.
By `preSuspension_postLoop`, this loop functor is inverse to precomposition by suspension and hence
a categorical equivalence. Applying `isStable_of_categoricalEquivalences_suspension` to the opposite
quasicategory yields stability of `Exc∗(C, D)`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Stable
open HigherToposTheory.CoefficientSheafIntersection (functorSwapIso functorSwapIso_inv_evalAtVertex)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open LeanFormalizations.Quasicategories (IsPointed IsFinal IsZero)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

private abbrev Q := (Δ[1] : SSet.{u}) ⊗ Δ[1]

private theorem reducedExcisiveFunctors_eq_fullSubcategory (C D : SSet.{u}) :
    reducedExcisiveFunctors C D = fullSubcategory ((ihom C).obj D) fun x =>
      let F := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)
      IsExcisive F ∧ IsReduced F := by
  ext n σ
  exact forall_and.symm

private theorem isFullyFaithful_reducedExcisiveFunctors_ι (C D : SSet.{u}) [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (reducedExcisiveFunctors C D).ι := by
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  rw [reducedExcisiveFunctors_eq_fullSubcategory]
  exact isFullyFaithful_fullSubcategory_ι _

/-- Reduced excisive functors admit pullbacks when the target admits pullbacks. -/
theorem admitsPullbacks_reducedExcisiveFunctors {C D : SSet.{u}} [D.Quasicategory]
    (hp : AdmitsPullbacks D) :
    AdmitsPullbacks (reducedExcisiveFunctors C D : SSet.{u}) := by
  let E := reducedExcisiveFunctors C D
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  have : (E : SSet.{u}).Quasicategory := quasicategory_reducedExcisiveFunctors C D
  intro p
  obtain ⟨q, hqp, hqlim, hqpt⟩ := exists_pointwiseLimitDiagram (p ≫ E.ι) (fun _ => hp _)
  have hbase : Subcomplex.range (simplicialLeftConeDiagram.app _ ≫ q) ≤ E := by
    rw [hqp]
    intro n x ⟨y, hy⟩
    rw [← hy]
    exact (p.app n y).2
  have hqE : Subcomplex.range q ≤ E :=
    range_le_reducedExcisiveFunctors_of_pointwiseLimit q hqpt hbase
  have hl : Subcomplex.lift q hqE ≫ E.ι = q := Subcomplex.lift_ι q hqE
  refine ⟨Subcomplex.lift q hqE, (cancel_mono E.ι).mp (by rw [Category.assoc, hl, hqp]), ?_⟩
  exact isLimitDiagram_of_fullyFaithful (isFullyFaithful_reducedExcisiveFunctors_ι C D) _
    (hl.symm ▸ hqlim)

private theorem isExcisive_of_forall_isFinal {C D : SSet.{u}} [D.Quasicategory]
    {F : C ⟶ D} (hF : ∀ x : C _⦋0⦌, IsFinal D (F.app (op ⦋0⦌) x)) : IsExcisive F := by
  intro σ _
  rw [IsPullbackSquare, ← Category.assoc]
  exact isLimitDiagram_of_forall_isFinal _ fun v => hF _

private theorem range_comp_loopSection_le_reducedExcisive {C D : SSet.{u}} [D.Quasicategory]
    (hfin : ∃ z, IsFinal D z) (hp : AdmitsPullbacks D)
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t)
    {L : (reducedExcisiveFunctors C D : SSet.{u}) ⟶ (reducedExcisiveFunctors C D : SSet.{u})}
    (hL : L ≫ (reducedExcisiveFunctors C D).ι =
      (reducedExcisiveFunctors C D).ι ≫ (ihom C).map (loopFunctor t)) :
    Subcomplex.range ((reducedExcisiveFunctors C D).ι ≫ (ihom C).map t) ≤
      reducedExcisiveFunctors C ((ihom Q).obj D) := by
  have test (x : (reducedExcisiveFunctors C D : SSet.{u}) _⦋0⦌) :
      let G := (functionSpaceVertexEquiv C ((ihom Q).obj D)).symm
        (((reducedExcisiveFunctors C D).ι ≫ (ihom C).map t).app (op ⦋0⦌) x)
      IsExcisive G ∧ IsReduced G := by
    let F := (functionSpaceVertexEquiv C D).symm x.val
    have hF_exc : IsExcisive F := (mem_fullSubcategory_obj_zero _ _).mp x.property.1
    have hF_red : IsReduced F := (mem_fullSubcategory_obj_zero _ _).mp x.property.2
    have hG : (functionSpaceVertexEquiv C ((ihom Q).obj D)).symm
        (((reducedExcisiveFunctors C D).ι ≫ (ihom C).map t).app (op ⦋0⦌) x) = F ≫ t := by
      change (functionSpaceVertexEquiv C ((ihom Q).obj D)).symm
        (((ihom C).map t).app (op ⦋0⦌) x.val) = F ≫ t
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv C D) x.val,
        functionSpaceVertexEquiv_post, Equiv.symm_apply_apply]
    rw [hG]
    dsimp only
    rw [isExcisive_iff_evalAtVertex hp, isReduced_iff_evalAtVertex hfin, ← forall_and]
    intro v
    have hv : v = squareShapeVertex (stdSimplex.obj₀Equiv v.1) (stdSimplex.obj₀Equiv v.2) :=
      Prod.ext (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm
    rw [hv, Category.assoc]
    match stdSimplex.obj₀Equiv v.1, stdSimplex.obj₀Equiv v.2 with
    | 0, 0 =>
      have hLx : (L.app (op ⦋0⦌) x).val = functionSpaceVertexEquiv C D (F ≫ loopFunctor t) := by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) x
        change (L.app (op ⦋0⦌) x).val = ((ihom C).map (loopFunctor t)).app (op ⦋0⦌) x.val at h1
        rw [h1, ← Equiv.apply_symm_apply (functionSpaceVertexEquiv C D) x.val,
          functionSpaceVertexEquiv_post]
      have h1 : IsExcisive ((functionSpaceVertexEquiv C D).symm (L.app (op ⦋0⦌) x).val) :=
        (mem_fullSubcategory_obj_zero _ _).mp (L.app (op ⦋0⦌) x).property.1
      have h2 : IsReduced ((functionSpaceVertexEquiv C D).symm (L.app (op ⦋0⦌) x).val) :=
        (mem_fullSubcategory_obj_zero _ _).mp (L.app (op ⦋0⦌) x).property.2
      rw [hLx, Equiv.symm_apply_apply] at h1 h2
      exact ⟨h1, h2⟩
    | 0, 1 =>
      have hfinv : ∀ c : C _⦋0⦌,
          IsFinal D ((F ≫ t ≫ evalAtVertex (squareShapeVertex 0 1) D).app (op ⦋0⦌) c) :=
        fun c => (ht.isLoopSquare (F.app (op ⦋0⦌) c)).zero_one.2
      exact ⟨isExcisive_of_forall_isFinal hfinv, fun c _ => hfinv c⟩
    | 1, 0 =>
      have hfinv : ∀ c : C _⦋0⦌,
          IsFinal D ((F ≫ t ≫ evalAtVertex (squareShapeVertex 1 0) D).app (op ⦋0⦌) c) :=
        fun c => (ht.isLoopSquare (F.app (op ⦋0⦌) c)).one_zero.2
      exact ⟨isExcisive_of_forall_isFinal hfinv, fun c _ => hfinv c⟩
    | 1, 1 =>
      rw [ht.comp_evalAtVertex_one_one, Category.comp_id]
      exact ⟨hF_exc, hF_red⟩
  exact le_inf (range_le_fullSubcategory_of_vertices _ _ fun x => (test x).1)
    (range_le_fullSubcategory_of_vertices _ _ fun x => (test x).2)

private theorem exists_isLoopSection_eq {C D : SSet.{u}} [D.Quasicategory]
    (hfin : ∃ z, IsFinal D z) (hp : AdmitsPullbacks D)
    {zE : (reducedExcisiveFunctors C D : SSet.{u}) _⦋0⦌}
    (hzE : IsZero (reducedExcisiveFunctors C D : SSet.{u}) zE)
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t)
    {L : (reducedExcisiveFunctors C D : SSet.{u}) ⟶ (reducedExcisiveFunctors C D : SSet.{u})}
    (hL : L ≫ (reducedExcisiveFunctors C D).ι =
      (reducedExcisiveFunctors C D).ι ≫ (ihom C).map (loopFunctor t)) :
    ∃ τ : (reducedExcisiveFunctors C D : SSet.{u}) ⟶
        (ihom Q).obj (reducedExcisiveFunctors C D : SSet.{u}),
      IsLoopSection τ ∧ loopFunctor τ = L := by
  let E := reducedExcisiveFunctors C D
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  have : (E : SSet.{u}).Quasicategory := quasicategory_reducedExcisiveFunctors C D
  have h_range := range_comp_loopSection_le_reducedExcisive hfin hp ht hL
  obtain ⟨τ, hτ_eval, hτ_map_eval⟩ :
      ∃ τ : (E : SSet.{u}) ⟶ (ihom Q).obj (E : SSet.{u}),
        (∀ v : Q _⦋0⦌,
          τ ≫ evalAtVertex v (E : SSet.{u}) ≫ E.ι = E.ι ≫ (ihom C).map (t ≫ evalAtVertex v D)) ∧
        (∀ c : C _⦋0⦌,
          τ ≫ (ihom Q).map (E.ι ≫ evalAtVertex c D) = E.ι ≫ evalAtVertex c D ≫ t) := by
    let τ₀ : (E : SSet.{u}) ⟶ (reducedExcisiveFunctors C ((ihom Q).obj D) : SSet.{u}) :=
      Subcomplex.lift (E.ι ≫ (ihom C).map t) h_range
    refine ⟨τ₀ ≫ (reducedExcisiveFunctorCategoryIso C Q hfin hp).hom, fun v => ?_, fun c => ?_⟩
    · rw [Category.assoc, reducedExcisiveFunctorCategoryIso_hom_evalAtVertex,
        ← Category.assoc, Subcomplex.lift_ι, Category.assoc, ← Functor.map_comp]
    · rw [Functor.map_comp, ← Category.assoc, Category.assoc τ₀,
        reducedExcisiveFunctorCategoryIso_hom_ι, ← Category.assoc τ₀, Subcomplex.lift_ι,
        Category.assoc, Category.assoc, ← functorSwapIso_inv_evalAtVertex, Iso.hom_inv_id_assoc,
        ihom_map_comp_evalAtVertex]
  have hτ_11 : τ ≫ evalAtVertex (squareShapeVertex 1 1) (E : SSet.{u}) = 𝟙 (E : SSet.{u}) := by
    apply (cancel_mono E.ι).mp
    rw [Category.assoc, hτ_eval, ht.comp_evalAtVertex_one_one, (ihom C).map_id,
      Category.comp_id, Category.id_comp]
  have hτL : loopFunctor τ = L := by
    apply (cancel_mono E.ι).mp
    rw [loopFunctor, Category.assoc, hτ_eval, hL]
    rfl
  refine ⟨τ, isLoopSection_iff.mpr ⟨hτ_11, fun x => ?_⟩, hτL⟩
  let σ := (functionSpaceVertexEquiv Q (E : SSet.{u})).symm (τ.app (op ⦋0⦌) x)
  have hzero (v : Q _⦋0⦌)
      (hv : ∀ d : D _⦋0⦌, IsFinal D ((evalAtVertex v D).app (op ⦋0⦌) (t.app (op ⦋0⦌) d))) :
      IsZero (E : SSet.{u}) (σ.app (op ⦋0⦌) v) := by
    refine isZero_of_isFinal hzE ?_
    refine isFinal_of_isFullyFaithful (isFullyFaithful_reducedExcisiveFunctors_ι C D) ?_
    apply SliceClassification.isFinal_functor_of_pointwise
    intro c
    have hσv : σ.app (op ⦋0⦌) v = (τ ≫ evalAtVertex v (E : SSet.{u})).app (op ⦋0⦌) x := by
      rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
      rfl
    have h1 : (evalAtVertex c D).app (op ⦋0⦌) (E.ι.app (op ⦋0⦌) (σ.app (op ⦋0⦌) v)) =
        (evalAtVertex v D).app (op ⦋0⦌)
          (t.app (op ⦋0⦌) ((evalAtVertex c D).app (op ⦋0⦌) x.val)) := by
      rw [hσv]
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (hτ_eval v) (op ⦋0⦌)) x
      change E.ι.app (op ⦋0⦌) ((τ ≫ evalAtVertex v (E : SSet.{u})).app (op ⦋0⦌) x) =
        ((ihom C).map (t ≫ evalAtVertex v D)).app (op ⦋0⦌) x.val at h2
      rw [h2]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (ihom_map_comp_evalAtVertex c (t ≫ evalAtVertex v D)) (op ⦋0⦌)) x.val
    rw [h1]
    exact hv _
  refine ⟨hzero _ fun d => (ht.isLoopSquare d).one_zero.2,
    hzero _ fun d => (ht.isLoopSquare d).zero_one.2, ?_⟩
  refine isPullbackSquare_of_fullyFaithful (isFullyFaithful_reducedExcisiveFunctors_ι C D) σ ?_
  refine SliceClassification.isPullbackSquare_functor_of_pointwise fun c => ?_
  have hσc : (σ ≫ E.ι) ≫ evalAtVertex c D =
      (functionSpaceVertexEquiv Q D).symm
        (t.app (op ⦋0⦌) ((evalAtVertex c D).app (op ⦋0⦌) (E.ι.app (op ⦋0⦌) x))) := by
    apply (functionSpaceVertexEquiv Q D).injective
    rw [Category.assoc, Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post]
    have hσ' : functionSpaceVertexEquiv Q (E : SSet.{u}) σ = τ.app (op ⦋0⦌) x :=
      Equiv.apply_symm_apply _ _
    rw [hσ']
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hτ_map_eval c) (op ⦋0⦌)) x
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using h1
  rw [hσc]
  exact (ht.isLoopSquare ((evalAtVertex c D).app (op ⦋0⦌) (E.ι.app (op ⦋0⦌) x))).isPullbackSquare

/-- For a pointed target admitting pullbacks, the full subcategory of reduced excisive functors
from a pointed quasicategory admitting pushouts is stable. -/
theorem isStable_reducedExcisiveFunctors_of_pointed
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsPointed C) (hc : AdmitsPushouts C)
    (hD : IsPointed D) (hp : AdmitsPullbacks D) :
    IsStable (reducedExcisiveFunctors C D : SSet.{u}) := by
  let E := reducedExcisiveFunctors C D
  have : (E : SSet.{u}).Quasicategory := quasicategory_reducedExcisiveFunctors C D
  have : (E : SSet.{u}).op.Quasicategory := quasicategory_op
  obtain ⟨zD, hzD⟩ := hD
  obtain ⟨zE, -, hzE⟩ := isZero_const_reducedExcisive (C := C) hC hzD.2
  have hE : IsPointed (E : SSet.{u}) := ⟨zE, hzE⟩
  have hpbE : AdmitsPullbacks (E : SSet.{u}) := admitsPullbacks_reducedExcisiveFunctors hp
  obtain ⟨s, hs⟩ := exists_isSuspensionSection hC (hasCofiber_of_admitsPushouts hC hc)
  obtain ⟨t, ht⟩ := exists_isLoopSection ⟨zD, hzD⟩ (hasFiber_of_admitsPullbacks ⟨zD, hzD⟩ hp)
  obtain ⟨T, L, -, hL, hTL, hLT, -⟩ := preSuspension_postLoop hC hc ⟨zD, hzD⟩ hp hs ht
  obtain ⟨τ, hτ, hτL⟩ := exists_isLoopSection_eq ⟨zD, hzD.2⟩ hp hzE ht hL
  refine isStable_op_iff.mp ?_
  refine isStable_of_categoricalEquivalences_suspension
    ⟨_, (isZero_op_iff zE).mpr hzE⟩ ?_ hτ.isSuspensionSection_oppositeSection ?_
  · intro g
    obtain ⟨f, rfl⟩ := oppositeEdge_surjective g
    obtain ⟨σ, hσ, e⟩ := hasFiber_of_admitsPullbacks hE hpbE f
    exact ⟨oppositeSquare σ, (isCofiberSequence_oppositeSquare_iff σ).mpr hσ,
      (squareTopEdge_oppositeSquare σ).trans (congrArg oppositeEdge e)⟩
  · rw [suspension_oppositeSection, hτL, SSet.categoricalEquivalences_op_iff]
    exact (SSet.categoricalEquivalences_iff_exists_inverse L).mpr
      ⟨T, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hLT,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hTL⟩

/-- Higher Algebra, Proposition 1.4.2.16: if `C` is pointed and admits pushouts and `D` has a
final object and admits pullbacks, then the quasicategory of reduced excisive functors from `C`
to `D` is stable. -/
theorem isStable_reducedExcisiveFunctors
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsPointed C) (hc : AdmitsPushouts C)
    (ht : ∃ t, IsFinal D t) (hp : AdmitsPullbacks D) :
    IsStable (reducedExcisiveFunctors C D : SSet.{u}) := by
  let P : SSet.{u} := (pointedObjects D : SSet.{u})
  have : (reducedExcisiveFunctors C P : SSet.{u}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors C P
  have : (reducedExcisiveFunctors C D : SSet.{u}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors C D
  have hP : IsPointed P := exists_isZeroObject_pointedObjects ht
  have hpb : AdmitsPullbacks P := by
    intro p
    obtain ⟨q, hq, h, _⟩ := exists_isLimitDiagram_pointedObjects hp p
    exact ⟨q, hq, h⟩
  obtain ⟨u, -, hu⟩ := exists_trivialKanFibration_reducedExcisiveFunctors hC ht hp
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hu
  exact (isStable_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalence_of_rlp_monomorphisms hu)).mp
      (isStable_reducedExcisiveFunctors_of_pointed hC hc hP hpb)

end HigherAlgebra.Excision
