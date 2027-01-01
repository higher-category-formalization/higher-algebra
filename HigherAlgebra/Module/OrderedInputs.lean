module

public import HigherAlgebra.Module.LeftModuleOperad
public import HigherAlgebra.Operad.FiberOrderLists

/-!
# Ordered inputs of a left module operation

The list convention of HA 4.2.1.6 and 4.7.3.12 distinguishes the last input over
each module output. In the relation convention this input is the unique module
input in that fiber and is greatest in the fiber order.
-/

public section

open CategoryTheory

universe u

namespace HigherAlgebra.LeftModuleOperators

open FiberOrderedOperators.Hom

variable {X Y : LeftModuleOperators.{u}}

private theorem last_input_iff (f : X.1 ⟶ Y.1) (j : ULift.{u} (Fin Y.1.down)) :
    (∃ i ∈ X.2, f.1.toFun (some i) = some j ∧
      (∀ i' ∈ X.2, f.1.toFun (some i') = some j → i' = i) ∧
        ∀ x, f.1.toFun (some x) = some j → f.rel x i) ↔
    ∃ es m, f.orderedFiberList j = es ++ [m] ∧ (∀ x ∈ es, x ∉ X.2) ∧ m ∈ X.2 := by
  have hp := pairwise_orderedFiberList f j
  have hn := nodup_orderedFiberList f j
  have ho := f.isFiberwiseOrder_rel
  constructor
  · rintro ⟨i, hi, hij, hu, hmax⟩
    have hm : i ∈ f.orderedFiberList j := mem_orderedFiberList.mpr hij
    obtain ⟨es, m, he⟩ : ∃ es m, f.orderedFiberList j = es ++ [m] := by
      cases e : (f.orderedFiberList j).reverse with
      | nil => simp [List.reverse_eq_nil_iff.mp e] at hm
      | cons m t => exact ⟨t.reverse, m, by simpa using congrArg List.reverse e⟩
    rw [he] at hp hn hm
    have hm' : m ∈ f.orderedFiberList j := by simp [he]
    have eq : i = m := by
      rcases List.mem_append.mp hm with h | h
      · exact ho.2.2.2.1 _ _ ((List.pairwise_append.mp hp).2.2 _ h _ (by simp))
          (hmax _ (mem_orderedFiberList.mp hm'))
      · exact List.mem_singleton.mp h
    subst m
    refine ⟨es, i, he, ?_, hi⟩
    intro x hx h
    have h' : x ∈ f.orderedFiberList j := by simp [he, hx]
    exact (List.pairwise_append.mp hn).2.2 _ hx i (by simp) (hu x h (mem_orderedFiberList.mp h'))
  · rintro ⟨es, m, he, hes, hm⟩
    rw [he] at hp
    have h : f.1.toFun (some m) = some j :=
      mem_orderedFiberList.mp (by simp [he])
    refine ⟨m, hm, h, ?_, ?_⟩
    · intro x hx hxj
      have hmem := mem_orderedFiberList.mpr hxj
      rw [he] at hmem
      exact List.mem_singleton.mp ((List.mem_append.mp hmem).resolve_left fun t ↦ hes x t hx)
    · intro x hx
      have hmem := mem_orderedFiberList.mpr hx
      rw [he] at hmem
      rcases List.mem_append.mp hmem with h' | h'
      · exact (List.pairwise_append.mp hp).2.2 _ h' _ (by simp)
      · rw [List.mem_singleton.mp h']
        exact ho.2.1 m j h

/-- The ordered lists of inputs describe a left module operation precisely when
module inputs with ordinary image have module output, and each module output has
a list of algebra inputs followed by a single module input. -/
theorem isOperation_iff_orderedFiberList (f : X.1 ⟶ Y.1) :
    IsOperation X Y f ↔
      (∀ i ∈ X.2, ∀ j, f.1.toFun (some i) = some j → j ∈ Y.2) ∧
      ∀ j ∈ Y.2, ∃ es m, f.orderedFiberList j = es ++ [m] ∧
        (∀ x ∈ es, x ∉ X.2) ∧ m ∈ X.2 := by
  rw [isOperation_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦
    forall_congr' fun _ ↦ last_input_iff (X := X) (Y := Y) f j

end HigherAlgebra.LeftModuleOperators
