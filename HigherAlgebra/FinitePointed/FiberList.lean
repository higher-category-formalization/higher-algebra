module

public import HigherAlgebra.FinitePointed.Fiber
public import Mathlib.Data.List.FinRange

/-!
# The ordered fibers of maps of finite pointed sets

For a map `α : S ⟶ T` of finite pointed sets and an ordinary element `j` of `T`, the list
`fiberList α j` contains the ordinary elements of `S` that go to `j` in increasing order. For a
composite `α ≫ β`, the ordered fiber over `k` is a permutation of the ordered fibers of `α`, put
together along the ordered fiber of `β`.

A map to `⟨1⟩` is the same as a set of ordinary elements of the source. For a list `l` of ordinary
elements, `indicator l` is the map to `⟨1⟩` that sends the elements of `l` to the ordinary element.
-/

@[expose] public section

open CategoryTheory

universe w

namespace HigherAlgebra

namespace FinitePointed

variable {S T U : FinitePointed.{w}}

/-- The ordinary elements that go to `j`, in increasing order. -/
def fiberList (α : S ⟶ T) (j : ULift.{w} (Fin T.arity)) : List (ULift.{w} (Fin S.arity)) :=
  ((List.finRange S.arity).map ULift.up).filter fun i ↦ α.toFun (some i) = some j

/-- The elements of `fiberList α j` are the ordinary elements that go to `j`. -/
@[simp]
theorem mem_fiberList {α : S ⟶ T} {j : ULift.{w} (Fin T.arity)} {i : ULift.{w} (Fin S.arity)} :
    i ∈ fiberList α j ↔ α.toFun (some i) = some j := by
  simp [fiberList, List.mem_map, List.mem_finRange]

/-- The list `fiberList α j` has no repetitions. -/
theorem nodup_fiberList (α : S ⟶ T) (j : ULift.{w} (Fin T.arity)) : (fiberList α j).Nodup :=
  ((List.nodup_finRange _).map ULift.up_injective).filter _

/-- Every list of the elements that go to `j` without repetitions is a permutation of
`fiberList α j`. -/
theorem perm_fiberList {α : S ⟶ T} {j : ULift.{w} (Fin T.arity)}
    {l : List (ULift.{w} (Fin S.arity))}
    (hl : l.Nodup) (h : ∀ i, i ∈ l ↔ α.toFun (some i) = some j) : l.Perm (fiberList α j) :=
  (List.perm_ext_iff_of_nodup hl (nodup_fiberList α j)).2 fun i ↦ (h i).trans mem_fiberList.symm

/-- The fiber of the identity over `j` contains only `j`. -/
theorem fiberList_id (j : ULift.{w} (Fin S.arity)) : fiberList (𝟙 S) j = [j] :=
  List.perm_singleton.1 (perm_fiberList (List.nodup_singleton _) fun i ↦ by
    rw [List.mem_singleton]
    exact Option.some_inj.symm).symm

/-- The ordered fibers of `α` over the elements of a list without repetitions are disjoint. -/
theorem nodup_flatMap_fiberList (α : S ⟶ T) {l : List (ULift.{w} (Fin T.arity))} (hl : l.Nodup) :
    (l.flatMap (fiberList α)).Nodup :=
  List.nodup_flatMap.2 ⟨fun _ _ ↦ nodup_fiberList _ _, hl.imp fun hab _ hi hj ↦
    hab (Option.some_inj.1 ((mem_fiberList.1 hi).symm.trans (mem_fiberList.1 hj)))⟩

/-- The ordered fiber of a composite consists of the ordered fibers of the first map. -/
theorem perm_fiberList_comp (α : S ⟶ T) (β : T ⟶ U) (k : ULift.{w} (Fin U.arity)) :
    (fiberList (α ≫ β) k).Perm ((fiberList β k).flatMap (fiberList α)) := by
  refine (perm_fiberList (nodup_flatMap_fiberList α (nodup_fiberList β k)) fun i ↦ ?_).symm
  simp only [List.mem_flatMap, mem_fiberList]
  change _ ↔ β.toFun (α.toFun (some i)) = some k
  constructor
  · rintro ⟨j, hj, hi⟩
    rw [hi, hj]
  · intro hi
    cases hj : α.toFun (some i) with
    | none => rw [hj, β.map_point] at hi; cases hi
    | some j => exact ⟨j, hj ▸ hi, rfl⟩

/-! ### Maps to `⟨1⟩` -/

/-- A map to `⟨1⟩` is determined by the ordinary elements that go to the ordinary element. -/
theorem hom_one_ext {α β : S ⟶ obj.{w} 1}
    (h : ∀ i, α.toFun (some i) = some ⟨0⟩ ↔ β.toFun (some i) = some ⟨0⟩) : α = β := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  cases x with
  | none => exact α.map_point.trans β.map_point.symm
  | some i =>
    refine Option.ext fun j ↦ ?_
    rw [eq_up_zero j]
    exact h i

open Classical in
/-- The map to `⟨1⟩` that sends the elements of `l` to the ordinary element and all other elements
to the basepoint. -/
noncomputable def indicator (l : List (ULift.{w} (Fin S.arity))) : S ⟶ obj.{w} 1 :=
  ⟨fun x ↦ x.bind fun i ↦ if i ∈ l then some ⟨0⟩ else none, rfl⟩

/-- The elements that `indicator l` sends to the ordinary element are the elements of `l`. -/
@[simp]
theorem indicator_toFun_eq_some_iff {l : List (ULift.{w} (Fin S.arity))} {i} :
    (indicator l).toFun (some i) = some ⟨0⟩ ↔ i ∈ l := by
  classical
  change (if i ∈ l then some _ else none) = some _ ↔ _
  split_ifs with h <;> simp [h]

/-- A list without repetitions is a permutation of the ordered fiber of its indicator map. -/
theorem perm_fiberList_indicator {l : List (ULift.{w} (Fin S.arity))} (hl : l.Nodup) :
    l.Perm (fiberList (indicator l) ⟨0⟩) :=
  perm_fiberList hl fun _ ↦ indicator_toFun_eq_some_iff.symm

/-- A map to `⟨1⟩` is the indicator map of every permutation of its ordered fiber. -/
theorem eq_indicator {α : S ⟶ obj.{w} 1} {l : List (ULift.{w} (Fin S.arity))}
    (h : l.Perm (fiberList α ⟨0⟩)) : α = indicator l :=
  hom_one_ext fun _ ↦ mem_fiberList.symm.trans (h.mem_iff.symm.trans
    indicator_toFun_eq_some_iff.symm)

/-- The composite of `β` and an indicator map is the indicator map of the preimage. -/
theorem comp_indicator (β : S ⟶ T) (m : List (ULift.{w} (Fin T.arity))) :
    β ≫ indicator m = indicator (m.flatMap (fiberList β)) := by
  refine hom_one_ext fun i ↦ ?_
  rw [indicator_toFun_eq_some_iff, List.mem_flatMap]
  change (indicator m).toFun (β.toFun (some i)) = _ ↔ _
  cases h : β.toFun (some i) with
  | none =>
    refine ⟨fun h' ↦ ?_, fun ⟨j, _, hj⟩ ↦ ?_⟩
    · cases (indicator m).map_point.symm.trans h'
    · cases h.symm.trans (mem_fiberList.1 hj)
  | some j =>
    rw [indicator_toFun_eq_some_iff]
    refine ⟨fun hj ↦ ⟨j, hj, mem_fiberList.2 h⟩, fun ⟨k, hk, hi⟩ ↦ ?_⟩
    rwa [Option.some_inj.1 (h.symm.trans (mem_fiberList.1 hi))]

/-- Two disjoint lists without repetitions are the ordered fibers of a map to `⟨2⟩`, up to
permutations. -/
theorem exists_perm_fiberList {l l' : List (ULift.{w} (Fin S.arity))} (hl : l.Nodup)
    (hl' : l'.Nodup) (h : l.Disjoint l') :
    ∃ β : S ⟶ obj.{w} 2, l.Perm (fiberList β ⟨0⟩) ∧ l'.Perm (fiberList β ⟨1⟩) := by
  classical
  let β : S ⟶ obj.{w} 2 := ⟨fun x ↦ x.bind fun i ↦
    if i ∈ l then some ⟨0⟩ else if i ∈ l' then some ⟨1⟩ else none, rfl⟩
  have hβ (i) : β.toFun (some i) = if i ∈ l then some ⟨0⟩ else if i ∈ l' then some ⟨1⟩ else none :=
    rfl
  refine ⟨β, perm_fiberList hl fun i ↦ ?_, perm_fiberList hl' fun i ↦ ?_⟩
  · rw [hβ]
    split_ifs with h₁ h₂ <;> simp [h₁]
  · rw [hβ]
    split_ifs with h₁ h₂
    · simpa using h h₁
    · simp [h₂]
    · simp [h₂]

end FinitePointed

end HigherAlgebra
