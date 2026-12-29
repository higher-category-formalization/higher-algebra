module

public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter5.Localizations
import HigherAlgebra.Limits.PushoutLocality
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.TCompleteness
import HigherToposTheory.Chapter7.ClosedComplementSubtopos
import HigherToposTheory.Chapter7.ToposShape.PointInitiality

/-!
# Truncation functors of a stable quasicategory

Let `A` and `B` form a truncation pair on a stable quasicategory `C`. We show that the full
subcategory on `B` is reflective and that the full subcategory on `A` is coreflective. The two
adjoints are the truncation functors. For a t-structure they are the functors `τ≤n` and `τ≥n`.

Let `a ⟶ x ⟶ b` be the fiber sequence of an object `x`. The arrow `x ⟶ b` is a pushout of the
arrow `a ⟶ 0`, and this arrow is inverted by the maps to the objects of `B`, because the mapping
spaces from `a` and from `0` are contractible. So `x ⟶ b` is a localization of `x`. The statement
for `A` follows by passing to the opposite quasicategory.

We also show that `B` is closed under all limits that exist in `C`, and `A` under all colimits.
-/

public section

open CategoryTheory Opposite
open HigherToposTheory hiding simplicialJoin simplicialJoinInl simplicialJoinInr
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (IsZero simplicialJoin simplicialJoinInl simplicialJoinInr)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open SSet (Edge)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable.IsTruncationPair

variable {C : SSet.{u}} [C.Quasicategory] {A B : ObjectProperty C.HomotopyCategory}
  {a b x : C _⦋0⦌} {f : Edge a x} {g : Edge x b}

/-- In a fiber sequence `a ⟶ x ⟶ b` with `a` in the first class and `b` in the second class of a
truncation pair, the arrow `x ⟶ b` is a localization with respect to the second class. -/
theorem isLocalizationMorphism (hC : IsStable C) (h : IsTruncationPair A B)
    (hfg : HasFiberSequence f g) (ha : A (mk a)) (hb : B (mk b)) :
    IsLocalizationMorphism B (SSet.yonedaEquiv.symm g.edge) := by
  refine (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition B g).2 ⟨hb, fun w hw ↦ ?_⟩
  obtain ⟨σ, z, p, q, hσ, hs⟩ := hfg
  have hz : IsZero C z := hs.corners.2.2.1 ▸ hσ.1
  have hz' : A (mk z) := (h.left_iff hC).2 fun _ _ ↦ ⟨hom_ext_of_isZero_left hz⟩
  have key := isIso_nativePrecomposition_of_isWeaklyContractible p
    (h.isWeaklyContractible_leftMappingSpace hC ha hw)
    (h.isWeaklyContractible_leftMappingSpace hC hz' hw)
  rw [hs.top] at key
  rw [hs.bottom]
  exact ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ).2.isIso_nativePrecomposition
    (hC.admitsFiniteColimits (Λ[2, 0] : SSet.{u})) w key

/-- The full subcategory on the second class of a truncation pair is reflective. -/
theorem isReflectiveSubcategory (hC : IsStable C) (h : IsTruncationPair A B) :
    IsReflectiveSubcategory B := by
  refine isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism B fun x ↦ ?_
  obtain ⟨a, b, f, g, hfg, ha, hb⟩ := h.exists_hasFiberSequence x
  refine ⟨_, ?_, h.isLocalizationMorphism hC hfg ha hb⟩
  have h₀ := congrArg SSet.yonedaEquiv g.δ_one_yonedaEquiv_symm
  rw [Equiv.apply_symm_apply, SSet.stdSimplex.δ_one_eq_const, SSet.const_comp,
    SSet.yonedaEquiv_const] at h₀
  exact h₀

/-- The inclusion of the full subcategory on the first class of a truncation pair has a right
adjoint. -/
theorem exists_isQuasicategoryLeftAdjoint_ι (hC : IsStable C) (h : IsTruncationPair A B) :
    ∃ τ : C ⟶ (fullSubcategory C A : SSet.{u}),
      IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι τ := by
  have : C.op.Quasicategory := quasicategory_op
  have : (fullSubcategory C A : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (SSet.opFunctor.obj (fullSubcategory C A : SSet.{u})).Quasicategory := quasicategory_op
  have : (SSet.opFunctor.obj C).Quasicategory := quasicategory_op
  obtain ⟨L, hL⟩ := (h.opposite hC).isReflectiveSubcategory (isStable_op_iff.2 hC)
  let e := fullSubcategoryOppositeIso A
  have : SSet.opFunctor.{u}.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
  obtain ⟨τ, hτ⟩ := SSet.opFunctor.map_surjective (L ≫ e.inv)
  refine ⟨τ, isQuasicategoryLeftAdjoint_of_op ?_⟩
  refine hL.of_endpointIso (Iso.refl _) e ?_ ?_
  · rw [hτ, Category.assoc, e.inv_hom_id, Category.comp_id, Iso.refl_hom]
    exact Category.id_comp _
  · rw [fullSubcategoryOppositeIso_hom_ι, Iso.refl_hom]
    exact (Category.comp_id _).symm

omit [C.Quasicategory] in
/-- A map from a join lies in the full subcategory on `P` if it sends the vertices of both factors
to objects of `P`. -/
private theorem range_le_fullSubcategory (P : ObjectProperty C.HomotopyCategory)
    {L R : SSet.{u}} (p : simplicialJoin L R ⟶ C)
    (hL : ∀ y, P (mk ((simplicialJoinInl L R ≫ p).app (op ⦋0⦌) y)))
    (hR : ∀ y, P (mk ((simplicialJoinInr L R ≫ p).app (op ⦋0⦌) y))) :
    SSet.Subcomplex.range p ≤ fullSubcategory C P := by
  refine range_le_fullSubcategory_of_vertices P p fun x ↦ ?_
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := simplicialJoin_vertex_mem_range _ _ x
  · exact hL y
  · exact hR y

/-- The second class of a truncation pair is closed under limits: a limit cone whose base lies in
the full subcategory on this class lies in it. -/
theorem range_le_of_isLimitDiagram (hC : IsStable C) (h : IsTruncationPair A B) {K : SSet.{u}}
    {p : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C} (hp : IsLimitDiagram p)
    (hK : SSet.Subcomplex.range (simplicialJoinInr Δ[0] K ≫ p) ≤ fullSubcategory C B) :
    SSet.Subcomplex.range p ≤ fullSubcategory C B := by
  have hK' (k) := (mem_fullSubcategory_obj_zero B _).1 (hK _ ⟨k, rfl⟩)
  refine range_le_fullSubcategory B p (fun y ↦ ?_) hK'
  refine (h.right_iff hC).2 fun a ha ↦ ?_
  -- The objects of the second class are local for the arrow from `a` to a zero object.
  obtain ⟨z, hz⟩ := hC.1
  obtain ⟨e⟩ := nonempty_edge_of_isZero_right hz a
  have hz' : A (mk z) := (h.left_iff hC).2 fun _ _ ↦ ⟨hom_ext_of_isZero_left hz⟩
  have hloc := isLocal_of_isLimitDiagram {SSet.yonedaEquiv.symm e.edge} hp fun k ↦
    (isLocal_iff_nativePrecomposition _ _).2 (by
      rintro _ rfl
      exact isIso_nativePrecomposition_of_isWeaklyContractible e
        (h.isWeaklyContractible_leftMappingSpace hC ha (hK' k))
        (h.isWeaklyContractible_leftMappingSpace hC hz' (hK' k)))
  have key := (bijective_homMk_comp_of_isIso_nativePrecomposition e
    ((isLocal_iff_nativePrecomposition _ _).1 hloc _ rfl)).2
  have hy : simplicialLeftConeVertex K = (simplicialJoinInl Δ[0] K).app (op ⦋0⦌) y :=
    congrArg ((simplicialJoinInl Δ[0] K).app (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  rw [hy] at key
  have : Subsingleton (mk z ⟶ mk (p.app (op ⦋0⦌) ((simplicialJoinInl Δ[0] K).app (op ⦋0⦌) y))) :=
    ⟨hom_ext_of_isZero_left hz⟩
  exact key.subsingleton

/-- The first class of a truncation pair is closed under colimits: a colimit cone whose base lies in
the full subcategory on this class lies in it. -/
theorem range_le_of_isColimitDiagram (hC : IsStable C) (h : IsTruncationPair A B) {K : SSet.{u}}
    {p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hp : IsColimitDiagram p)
    (hK : SSet.Subcomplex.range (simplicialJoinInl K Δ[0] ≫ p) ≤ fullSubcategory C A) :
    SSet.Subcomplex.range p ≤ fullSubcategory C A := by
  have hK' (k) := (mem_fullSubcategory_obj_zero A _).1 (hK _ ⟨k, rfl⟩)
  refine range_le_fullSubcategory A p hK' fun y ↦ ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective y
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine (h.left_iff hC).2 fun b hb ↦ ?_
  obtain ⟨u⟩ := ToposShape.nonempty_unique_hom_of_isWeaklyContractible
    (ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram p hp b
      fun k ↦ h.isWeaklyContractible_leftMappingSpace hC (hK' k) hb)
  exact u.instSubsingleton

end HigherAlgebra.Stable.IsTruncationPair
