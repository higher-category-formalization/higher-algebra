module

public import HigherAlgebra.Operad.Tuples
public import HigherAlgebra.Operad.InertFactorizations
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.Examples
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.SingularGroupoidCompletion
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# A non-Kan source of the tuple comparison

Send the walking arrow to arity zero in the commutative operad. All inert
arrows out of this arity are identities. The comparison at the final vertex
admits the interval as a retract of its source. This prevents the source
from being Kan even under the compatible lifting hypothesis.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.Tuples

open scoped SSet.modelCategoryQuillen

private theorem kanRetract {X Y : SSet.{u}} [Y.KanComplex] (i : X ⟶ Y) (r : Y ⟶ X)
    (w : i ≫ r = 𝟙 X) : X.KanComplex := by
  apply SSet.KanComplex.iff.2
  intro n k f hf
  obtain ⟨g, hg⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ i)
  refine ⟨g ≫ r, fun j hj ↦ ?_⟩
  have h := congrArg (fun t ↦ horn.ι k j hj ≫ t ≫ r) hg
  simpa [← Category.assoc, hf.ι_desc j hj, Category.assoc, w] using h.symm

private noncomputable abbrev zeroMap : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))

private theorem constVertex {X Y : SSet.{u}} (b : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const (X := X) b).app (op ⦋0⦌) x = b := by
  have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm x) b)
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h

private theorem idEdge (N : FinitePointed.{u}) :
    nerveEdge (𝟙 N) = SSet.const (ComposableArrows.mk₀ N) :=
  SSet.yonedaEquiv.symm_apply_eq.2 (CategoryTheory.nerve.σ₀_mk₀_eq N).symm

/-- Every inert arrow out of arity zero is its identity. -/
private theorem lifts : HasCompatibleInertLifts (𝟙 FinitePointed.nerve.{u}) zeroMap := by
  intro c M N β hc hβ
  erw [Category.comp_id, zeroMap, constVertex (Y := FinitePointed.nerve.{u}) _ c] at hc
  have hm : FinitePointed.obj 0 = M := congrArg CategoryTheory.nerveEquiv hc
  subst M
  have hn : N = FinitePointed.obj 0 := by
    obtain ⟨_ | n⟩ := N
    · rfl
    · obtain ⟨a, ha, _⟩ := hβ ⟨0⟩
      have hz : a = none := Subsingleton.elim _ _
      rw [hz, show β.toFun none = none from β.2] at ha
      contradiction
  subst N
  have he : β = 𝟙 (FinitePointed.obj 0) := FinitePointed.zero_isZero_obj.isInitial.hom_ext _ _
  subst β
  have : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  have : InnerFibration zeroMap.{u} := (innerFibration_nerve_iff_quasicategory _).2 inferInstance
  have : InnerFibration (𝟙 FinitePointed.nerve.{u}) :=
    (innerFibration_nerve_iff_quasicategory _).2 inferInstance
  refine ⟨SSet.const c, SSet.comp_const _ _, ?_, ?_, ?_⟩
  · erw [Category.comp_id, zeroMap, SSet.comp_const, idEdge]
  · rw [Category.comp_id]
    exact (isCocartesianEdge_iff_shared _ _).2 (LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _)
  · erw [zeroMap, SSet.comp_const]
    refine ⟨⟨_, _, _, ?_, hβ⟩, ?_⟩
    · rw [Category.comp_id, idEdge]
    · exact (isCocartesianEdge_iff_shared _ _).2 (LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _)

private theorem sameImage {X : SSet.{u}} {c : (Δ[1] : SSet.{u}) _⦋0⦌}
    (s t : X ⟶ sliceAt c) : s ≫ onSlice zeroMap c = t ≫ onSlice zeroMap c := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply (simplicialOvercategorySimplexEquiv
    (SSet.const (zeroMap.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ _) n.unop).injective
  apply Subtype.ext
  let E := simplicialOvercategorySimplexEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ _) n.unop
  change (E (s.app n x)).val ≫ zeroMap = (E (t.app n x)).val ≫ zeroMap
  erw [zeroMap, SSet.comp_const]

private theorem imageActive {c : (Δ[1] : SSet.{u}) _⦋0⦌} (x : (sliceAt c) _⦋0⦌) :
    isActiveVertex ((onSlice zeroMap c).app (op ⦋0⦌) x) := by
  refine ⟨_, _, 𝟙 (FinitePointed.obj 0), ?_, rfl⟩
  rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryHomEquiv_stdSimplex]
  simp only [simplicialOvercategoryStdHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  let E := simplicialOvercategorySimplexEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ _) ⦋0⦌
  change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ (E x).val ≫ zeroMap = _
  erw [zeroMap, SSet.comp_const, idEdge]

private noncomputable abbrev tip : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

/-- The interval is a retract of the restricted source via the active identity. -/
private theorem source :
    ¬ (pullback (onSlice zeroMap.{u} tip)
      (tupleInclusion (zeroMap.app (op ⦋0⦌) tip))).KanComplex := by
  intro h
  let c := tip.{u}
  let b := zeroMap.app (op ⦋0⦌) c
  let π := simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ _)
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection c).1
      LeanFormalizations.Quasicategories.isFinal_stdSimplexOne_one)
  let x := s.app (op ⦋0⦌) c
  let v := equivalenceCoreVertex ((onSlice zeroMap c).app (op ⦋0⦌) x)
  have hv : v ∈ (tuples b).obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero _ v).2 (imageActive x)
  let y : (tuples b : SSet.{u}) _⦋0⦌ := ⟨v, hv⟩
  have w : s ≫ onSlice zeroMap c = (SSet.const y : (Δ[1] : SSet.{u}) ⟶ _) ≫ tupleInclusion b := by
    rw [sameImage s (SSet.const x), SSet.const_comp, SSet.const_comp]
    rfl
  exact not_kanComplex_stdSimplex_one
    (kanRetract (pullback.lift s (SSet.const y) w) (pullback.fst _ _ ≫ π)
      (by rw [pullback.lift_fst_assoc]; exact hs))

/-- Under all the hypotheses of HA 2.3.3.14 the target is Kan, but the source
can fail to be Kan. Here the operad is the identity and the source is the
walking arrow, sent constantly to arity zero. -/
public theorem exists_nonKan_source :
    ∃ (O : SSet.{u}) (_ : O.Quasicategory) (p : O ⟶ FinitePointed.nerve.{u}),
      IsInfinityOperad p ∧ (nerveFiber p (FinitePointed.obj 1)).KanComplex ∧
      ∃ (C : SSet.{u}) (_ : C.Quasicategory) (f : C ⟶ O) (c : C _⦋0⦌),
        HasCompatibleInertLifts p f ∧
        let t := tupleInclusion ((f ≫ p).app (op ⦋0⦌) c)
        (pullback (onSlice p (f.app (op ⦋0⦌) c)) t).KanComplex ∧
        ¬ (pullback (onSlice f c ≫ onSlice p (f.app (op ⦋0⦌) c)) t).KanComplex := by
  have hp : IsInfinityOperad (𝟙 FinitePointed.nerve.{u}) := Operad.isInfinityOperad_id
  have hu : (nerveFiber (𝟙 FinitePointed.nerve.{u}) (FinitePointed.obj 1)).KanComplex := by
    have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
    let q := pullback.snd (𝟙 FinitePointed.nerve.{u})
      (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) : (Δ[0] : SSet.{u}) ⟶ _)
    have : HomotopicalAlgebra.Fibration q := (SSet.modelCategoryQuillen.fibration_iff _).2
      ((HomotopicalAlgebra.fibrations SSet.{u}).of_isIso _)
    exact HomotopicalAlgebra.isFibrant_of_fibration q
  exact ⟨_, inferInstance, 𝟙 _, hp, hu, Δ[1], quasicategory_stdSimplex 1, zeroMap, tip,
    lifts, kanComplex_target _ hp hu _, source⟩

end HigherAlgebra.Operad.Tuples
