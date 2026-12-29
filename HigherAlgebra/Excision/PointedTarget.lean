module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter7.PointedObjects
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter3.LeftFibrationCotensor
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.PointedObjectsFibration
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.ProductBoundaryRestriction
import HigherToposTheory.Chapter7.ProductFiniteLimits
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion

/-!
# Forgetting basepoints of reduced functors

A lift of a functor to pointed objects is a section of a left fibration.
For a functor taking an initial vertex to a final vertex, the choices of
such sections form a contractible Kan complex. This applies in particular
to reduced functors on a pointed source.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {A C : SSet.{u}} [C.Quasicategory]

/-- The forgetful functor from pointed objects reflects arbitrary limit cones.
The sources of the pointed arrows form a diagram of final objects. -/
theorem isLimitDiagram_of_pointedObjectsTarget {K : SSet.{u}}
    (q : simplicialLeftCone K ⟶ (pointedObjects C : SSet.{u}))
    (hq : IsLimitDiagram (q ≫ pointedObjectsTarget C)) : IsLimitDiagram q := by
  have hf : SimplicialMap.IsFullyFaithful (pointedObjects C).ι := by
    rw [pointedObjects_eq_fullSubcategory]
    exact isFullyFaithful_fullSubcategory_ι _
  apply isLimitDiagram_of_fullyFaithful hf
  refine Chapter5.ArrowLimits.isLimitDiagram_arrow_of_eval _ ?_ hq
  exact isLimitDiagram_of_all_isFinal _ fun v =>
    PointedGroupEMDefinition.pointedObjects_source_isFinal (q.app (op ⦋0⦌) v)

/-- The underlying functor detects and preserves reduction. -/
theorem isReduced_iff_pointedObjectsTarget (F : A ⟶ (pointedObjects C : SSet.{u})) :
    IsReduced F ↔ IsReduced (F ≫ pointedObjectsTarget C) :=
  forall_congr' fun _ => forall_congr' fun _ => isFinal_pointedObjects_iff _

/-- With pullbacks in the target, excision can be tested after forgetting the points. -/
theorem isExcisive_iff_pointedObjectsTarget (hp : AdmitsPullbacks C)
    (F : A ⟶ (pointedObjects C : SSet.{u})) :
    IsExcisive F ↔ IsExcisive (F ≫ pointedObjectsTarget C) := by
  constructor
  · intro h σ hσ
    exact isLimitDiagram_pointedObjectsTarget hp (horn22LeftConeIsoSquare.hom ≫ σ ≫ F)
      (h σ hσ)
  · intro h σ hσ
    exact isLimitDiagram_of_pointedObjectsTarget (horn22LeftConeIsoSquare.hom ≫ σ ≫ F)
      (h σ hσ)

/-- Restricting the projection to final vertices gives a left fibration
between contractible Kan complexes. -/
private theorem trivial_over_finals (ht : ∃ t, IsFinal C t) :
    trivialKanFibrations ((fullSubcategory C (stronglyFinal C)).fromPreimage
      (pointedObjectsTarget C)) := by
  let p := pointedObjectsTarget C
  let W := fullSubcategory C (stronglyFinal C)
  have eq : W.preimage p = fullSubcategory _ (stronglyFinal (pointedObjects C)) := by
    ext n x
    change p.app n x ∈ W.obj n ↔ _
    unfold W
    rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
    apply forall_congr'
    intro v
    rw [← p.naturality_apply v.op x, stronglyFinal_iff_isFinal, stronglyFinal_iff_isFinal]
    exact (isFinal_pointedObjects_iff _).symm
  have hl : IsLeftFibration (W.fromPreimage p) := by
    apply (isLeftFibration_iff_leftFibrations _).mpr
    exact leftFibrations.of_isPullback (isPullback_preimage_lift p W)
      ((isLeftFibration_iff_leftFibrations _).mp (isLeftFibration_pointedObjectsTarget ht))
  obtain ⟨z, hz⟩ := exists_isZeroObject_pointedObjects ht
  obtain ⟨t, ht⟩ := ht
  have hW : trivialKanFibrations (terminal.from (W : SSet.{u})) :=
    (fullSubcategory_stronglyFinal_contractibleKan
      ⟨HomotopyCategory.mk t, (stronglyFinal_iff_isFinal _).mpr ht⟩).2
  refine trivialKanFibrations_of_isLeftFibration_of_comp_right hl hW ?_
  rw [terminal.comp_from, eq]
  exact (fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk z, (stronglyFinal_iff_isFinal _).mpr hz.2⟩).2

private theorem trivial_fiber_at_final {t : C _⦋0⦌} (ht : IsFinal C t) :
    (monomorphisms SSet).rlp (terminal.from
      (pullback (pointedObjectsTarget C) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C))) := by
  let p := pointedObjectsTarget C
  let W := fullSubcategory C (stronglyFinal C)
  let i := finalVertexPoint ht
  have sq : IsPullback (W.preimage p).ι (W.fromPreimage p) p W.ι :=
    isPullback_preimage_lift p W
  have hb := (IsPullback.of_hasPullback (W.fromPreimage p) i).paste_horiz sq
  rw [show i ≫ W.ι = SSet.const t from finalVertexPoint_ι ht] at hb
  rw [← terminal.comp_from hb.isoPullback.inv]
  refine (monomorphisms SSet).rlp.comp_mem _ _ (rlp_of_isIso _ _) ?_
  rw [← terminal.comp_from (pullback.snd (W.fromPreimage p) i)]
  refine (monomorphisms SSet).rlp.comp_mem _ _ ?_ ?_
  · have h := trivial_over_finals ⟨t, ht⟩
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
    exact (monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasPullback _ _) h
  · let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
    rw [show terminal.from (Δ[0] : SSet.{u}) = e.hom from terminal.hom_ext _ _]
    exact rlp_of_isIso _ _

/-- For a family of functors that all take the same initial vertex to
a final vertex, forgetting the points is a trivial Kan fibration over
the entire subcomplex. The subcomplex need not be full. -/
theorem trivialKanFibrations_restrict_pointedObjectsTarget [A.Quasicategory]
    {a : A _⦋0⦌} (ha : IsInitial A a) (ht : ∃ t, IsFinal C t)
    (B : ((ihom A).obj C).Subcomplex)
    (hB : ∀ x : (B : SSet.{u}) _⦋0⦌, IsFinal C
      (((functionSpaceVertexEquiv A C).symm x.val).app (op ⦋0⦌) a)) :
    trivialKanFibrations (B.fromPreimage ((ihom A).map (pointedObjectsTarget C))) := by
  let p := pointedObjectsTarget C
  let f := (ihom A).map p
  have hp : leftFibrations p :=
    (isLeftFibration_iff_leftFibrations _).mp (isLeftFibration_pointedObjectsTarget ht)
  have sq : IsPullback (B.preimage f).ι (B.fromPreimage f) f B.ι :=
    isPullback_preimage_lift f B
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  refine rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers (B.fromPreimage f)
    (leftFibrations.of_isPullback sq (leftFibrations_ihom_map A hp)) ?_
  intro v
  -- The fiber at a diagram F is its space of lifts along the left fibration.
  have hb := (IsPullback.of_hasPullback (B.fromPreimage f) v).paste_horiz sq
  let F := (functionSpaceVertexEquiv A C).symm (SSet.yonedaEquiv (v ≫ B.ι))
  have hF : IsFinal C (F.app (op ⦋0⦌) a) := by
    unfold F
    rw [SSet.yonedaEquiv_comp]
    exact hB (SSet.yonedaEquiv v)
  have hv : v ≫ B.ι = functionSpaceDiagramPoint F := by
    unfold functionSpaceDiagramPoint F
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [hv] at hb
  rw [← terminal.comp_from hb.isoPullback.hom]
  refine (monomorphisms SSet).rlp.comp_mem _ _ (rlp_of_isIso _ _) ?_
  -- Restriction to a is trivial Kan, as is the remaining fiber over F(a).
  change (monomorphisms SSet).rlp (terminal.from (sectionSpace p F))
  rw [← terminal.comp_from (pointSectionEvaluation p F (SSet.const a))]
  refine (monomorphisms SSet).rlp.comp_mem _ _
    (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne _ hp _ _
      ha.leftAnodyneExtensions_point) ?_
  exact (congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ C =>
    (monomorphisms SSet).rlp (terminal.from (pullback p g)))
    (SSet.const_comp a F)).mpr (trivial_fiber_at_final hF)

open HigherToposTheory.PresheafToposCotensors (funSub)

omit [C.Quasicategory] in
private theorem preimage_test (P : (A ⟶ C) → Prop)
    (Q : (A ⟶ (pointedObjects C : SSet.{u})) → Prop)
    (h : ∀ F, Q F ↔ P (F ≫ pointedObjectsTarget C)) :
    (funSub A C P).preimage ((ihom A).map (pointedObjectsTarget C)) =
      funSub A (pointedObjects C) Q := by
  let p := pointedObjectsTarget C
  ext n σ
  change ((ihom A).map p).app n σ ∈ (funSub A C P).obj n ↔ _
  rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
  apply forall_congr'
  intro v
  rw [← ((ihom A).map p).naturality_apply v.op σ]
  generalize ((ihom A).obj (pointedObjects C : SSet.{u})).map v.op σ = x
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective x
  rw [functionSpaceVertexEquiv_post]
  change P ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ (F ≫ p))) ↔
    Q ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ F))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (h F).symm

variable [A.Quasicategory]

private theorem restrict_reduced (hA : IsPointed A) (ht : ∃ t, IsFinal C t)
    (B : ((ihom A).obj C).Subcomplex) (hb : B ≤ reducedFunctors A C)
    (D : ((ihom A).obj (pointedObjects C : SSet.{u})).Subcomplex)
    (hd : B.preimage ((ihom A).map (pointedObjectsTarget C)) = D) :
    ∃ f : (D : SSet.{u}) ⟶ (B : SSet.{u}),
      f ≫ B.ι = D.ι ≫ (ihom A).map (pointedObjectsTarget C) ∧ trivialKanFibrations f := by
  subst D
  obtain ⟨a, ha, ha'⟩ := hA
  refine ⟨B.fromPreimage _, Subcomplex.fromPreimage_ι _ _,
    trivialKanFibrations_restrict_pointedObjectsTarget ha ht B ?_⟩
  intro x
  have hx : x.val ∈ (reducedFunctors A C).obj (op ⦋0⦌) := hb _ x.property
  unfold reducedFunctors at hx
  exact ((mem_fullSubcategory_obj_zero _ _).mp hx) a ha'

/-- On reduced functors from a pointed category, postcomposition by the
forgetful functor is a trivial Kan fibration. -/
theorem exists_trivialKanFibration_reducedFunctors (hA : IsPointed A)
    (ht : ∃ t, IsFinal C t) :
    ∃ f : (reducedFunctors A (pointedObjects C) : SSet.{u}) ⟶ (reducedFunctors A C : SSet.{u}),
      f ≫ (reducedFunctors A C).ι = (reducedFunctors A (pointedObjects C)).ι ≫
        (ihom A).map (pointedObjectsTarget C) ∧ trivialKanFibrations f :=
  restrict_reduced hA ht _ le_rfl _
    (preimage_test IsReduced IsReduced isReduced_iff_pointedObjectsTarget)

/-- The same forgetful map on reduced excisive functors is a trivial Kan
fibration if the target admits pullbacks and has a final object. -/
theorem exists_trivialKanFibration_reducedExcisiveFunctors (hA : IsPointed A)
    (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C) :
    ∃ f : (reducedExcisiveFunctors A (pointedObjects C) : SSet.{u}) ⟶
        (reducedExcisiveFunctors A C : SSet.{u}),
      f ≫ (reducedExcisiveFunctors A C).ι = (reducedExcisiveFunctors A (pointedObjects C)).ι ≫
        (ihom A).map (pointedObjectsTarget C) ∧ trivialKanFibrations f := by
  refine restrict_reduced hA ht _ inf_le_right _ ?_
  unfold reducedExcisiveFunctors
  rw [Subcomplex.preimage_min]
  exact congrArg₂ (· ⊓ ·)
    (preimage_test IsExcisive IsExcisive (isExcisive_iff_pointedObjectsTarget hp))
    (preimage_test IsReduced IsReduced isReduced_iff_pointedObjectsTarget)

end HigherAlgebra.Excision
