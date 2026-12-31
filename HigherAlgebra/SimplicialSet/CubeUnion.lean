module

public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import HigherToposTheory.Chapter4.CofinalUndercategories
public import LeanFormalizations.Quasicategories.PosetNerveSubsets
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.Data.Set.Card

/-!
# The three corners in the union of two downsets

The proof of HA 6.1.1.15 (1) ⇒ (2), p. 1018, uses three posets. Here
`pieces`, `small` and `corners` denote P, P₀ and P₁. The inclusion into P is
right adjoint to rounding up to the least corner. An inclusion into P₀
would require both sets to have at most one element.

The construction allows comparable and equal sets. It needs no finiteness
hypothesis on the ambient type. Quillen's Theorem A and cofinal restriction
give the colimit comparison in an arbitrary quasicategory.
-/

@[expose] public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
  (nerveSubsetInclusion nerveSubsetInclusion_app_obj exists_lift_nerveSubset)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherAlgebra.SimplicialSet.CubeUnion

variable {S : Type u} (T U : Set S)

/-- The union of the two principal downsets. -/
def pieces : Set (Set S) := {A | A ⊆ T ∨ A ⊆ U}

/-- The small subsets in the union of the downsets. -/
def small : Set (Set S) := {A | A ∈ pieces T U ∧ A.encard ≤ 1}

/-- The three corners of the union square, with coincidences allowed. -/
def corners : Set (Set S) := {A | A = T ∨ A = U ∨ A = T ∩ U}

/-- An empty set or singleton in the union lies entirely on one side. -/
theorem small_eq : small T U = {A | A ⊆ T ∪ U ∧ A.encard ≤ 1} := by
  ext A
  change ((A ⊆ T ∨ A ⊆ U) ∧ A.encard ≤ 1) ↔ _
  constructor
  · rintro ⟨h | h, hA⟩
    · exact ⟨h.trans Set.subset_union_left, hA⟩
    · exact ⟨h.trans Set.subset_union_right, hA⟩
  · rintro ⟨h, hA⟩
    refine ⟨?_, hA⟩
    rcases Set.encard_le_one_iff_eq.mp hA with rfl | ⟨a, rfl⟩
    · exact Or.inl (Set.empty_subset _)
    · simpa only [Set.singleton_subset_iff] using
        (show a ∈ T ∨ a ∈ U from h (Set.mem_singleton a))

theorem corners_subset_pieces : corners T U ⊆ pieces T U := by
  rintro A (rfl | rfl | rfl)
  · exact Or.inl (Set.Subset.rfl)
  · exact Or.inr (Set.Subset.rfl)
  · exact Or.inl Set.inter_subset_left

/-- Exact condition under which the printed target P₀ admits the inclusion. -/
theorem corners_subset_small_iff :
    corners T U ⊆ small T U ↔ T.encard ≤ 1 ∧ U.encard ≤ 1 := by
  constructor
  · intro h
    exact ⟨(h (show T ∈ corners T U from Or.inl rfl)).2,
      (h (show U ∈ corners T U from Or.inr (Or.inl rfl))).2⟩
  · rintro ⟨hT, hU⟩ A hA
    have h := corners_subset_pieces T U hA
    refine ⟨h, ?_⟩
    exact h.elim (fun e ↦ (Set.encard_mono e).trans hT)
      (fun e ↦ (Set.encard_mono e).trans hU)

/-- Exactly when the indicated map into the cube factors through the printed target.
The forward implication only needs vertices. -/
theorem factorsThroughSmall_iff :
    (∃ i : nerve (↥(corners T U)) ⟶ nerve (↥(small T U)),
      i ≫ nerveSubsetInclusion (small T U) = nerveSubsetInclusion (corners T U)) ↔
        T.encard ≤ 1 ∧ U.encard ≤ 1 := by
  rw [← corners_subset_small_iff]
  constructor
  · rintro ⟨i, h⟩ A hA
    let x : (nerve (↥(corners T U))) _⦋0⦌ := nerveEquiv.symm ⟨A, hA⟩
    have h' := congrArg (fun f : nerve (↥(corners T U)) ⟶ nerve (Set S) ↦
        (f.app (Opposite.op ⦋0⦌) x).obj 0) h
    let d := Opposite.op ⦋0⦌
    change ((nerveSubsetInclusion (small T U)).app d (i.app d x)).obj 0 =
      ((nerveSubsetInclusion (corners T U)).app d x).obj 0 at h'
    rw [nerveSubsetInclusion_app_obj, nerveSubsetInclusion_app_obj] at h'
    change _ = A at h'
    rw [← h']
    exact ((i.app d x).obj 0).property
  · intro h
    apply exists_lift_nerveSubset
    intro x
    rw [nerveSubsetInclusion_app_obj]
    exact h (x.obj 0).property

/-- Forget the corner condition, retaining membership in P. -/
def includeCorner (B : ↥(corners T U)) : ↥(pieces T U) :=
  ⟨B.1, corners_subset_pieces T U B.2⟩

open Classical in
/-- Round up to the intersection if possible, otherwise to the unique side. -/
noncomputable def roundUp (A : ↥(pieces T U)) : ↥(corners T U) :=
  if A.1 ⊆ T then
    if A.1 ⊆ U then ⟨T ∩ U, Or.inr (Or.inr rfl)⟩ else ⟨T, Or.inl rfl⟩
  else ⟨U, Or.inr (Or.inl rfl)⟩

/-- This gives a least object of the comma category above every A. -/
theorem roundUp_gc : GaloisConnection (roundUp T U) (includeCorner T U) := by
  intro A B
  change (roundUp T U A).val ⊆ B.val ↔ A.val ⊆ B.val
  have hA : A.val ⊆ T ∨ A.val ⊆ U := A.property
  have hB : B.val = T ∨ B.val = U ∨ B.val = T ∩ U := B.property
  unfold roundUp
  split
  · rename_i hT
    split
    · rename_i hU
      change T ∩ U ⊆ B.val ↔ _
      refine ⟨fun h ↦ (Set.subset_inter hT hU).trans h, fun _ ↦ ?_⟩
      rcases hB with h | h | h <;> rw [h]
      · exact Set.inter_subset_left
      · exact Set.inter_subset_right
    · rename_i hU
      change T ⊆ B.val ↔ _
      refine ⟨fun h ↦ hT.trans h, fun h ↦ ?_⟩
      rcases hB with e | e | e
      · exact e.ge
      · exact (hU (h.trans e.le)).elim
      · rw [e] at h
        exact (hU (h.trans Set.inter_subset_right)).elim
  · rename_i hT
    change U ⊆ B.val ↔ _
    refine ⟨fun h ↦ (hA.resolve_left hT).trans h, fun h ↦ ?_⟩
    rcases hB with e | e | e
    · exact (hT (h.trans e.le)).elim
    · exact e.ge
    · rw [e] at h
      exact (hT (h.trans Set.inter_subset_left)).elim

/-- The inclusion from P₁ into P. -/
def inclusion : ↥(corners T U) ⥤ ↥(pieces T U) :=
  (roundUp_gc T U).monotone_u.functor

/-- The inclusion is a right adjoint. -/
noncomputable def adjunction :
    (roundUp_gc T U).monotone_l.functor ⊣ inclusion T U :=
  (roundUp_gc T U).adjunction

/-- Each structured arrow category has the indicated initial object. -/
noncomputable def commaInitial (A : ↥(pieces T U)) :
    IsInitial (StructuredArrow.mk ((adjunction T U).unit.app A) :
      StructuredArrow A (inclusion T U)) :=
  mkInitialOfLeftAdjoint _ (adjunction T U) A

theorem final_inclusion : (inclusion T U).Final :=
  Functor.final_of_adjunction (adjunction T U)

/-- In an ordinary category one may test a colimit on the three corners. -/
noncomputable def isColimitEquiv {C : Type v} [Category.{w} C]
    {F : ↥(pieces T U) ⥤ C} (c : Cocone F) :
    IsColimit (c.whisker (inclusion T U)) ≃ IsColimit c := by
  letI := final_inclusion T U
  exact Functor.Final.isColimitWhiskerEquiv _ c

open HigherToposTheory

/-- The nerve of the inclusion of the three corners into P is cofinal. -/
theorem cofinal_inclusion : IsCofinal (nerveMap (inclusion T U)) :=
  (isCofinal_nerveMap_iff _).2 fun A ↦
    isWeaklyContractible_nerve_of_isInitial (commaInitial T U A)

/-- The specified cocone over P is a colimit precisely when its restriction to
the three corners is a colimit. This uses the same cone point on both sides. -/
theorem isColimitDiagram_iff_corners {C : SSet.{u}} [C.Quasicategory]
    (c : simplicialJoin (nerve (↥(pieces T U))) (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram c ↔ IsColimitDiagram
      (simplicialJoinBifunctor.map (nerveMap (inclusion T U) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) :=
  isColimitDiagram_restrict_iff (cofinal_inclusion T U) c

end HigherAlgebra.SimplicialSet.CubeUnion
