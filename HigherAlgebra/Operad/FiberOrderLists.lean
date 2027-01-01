module

public import HigherAlgebra.Operad.AssociativeFiberOrders
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup

/-!
# Listing the inputs of an associative operation

We list each ordinary fiber in the order specified by the morphism. The lexicographic order on
a composite gives concatenation of the lists. Conversely, lists without repetitions enumerating
the fibers determine a unique morphism over the given map of finite pointed sets.
-/

public section

open CategoryTheory

universe u

namespace HigherAlgebra.FiberOrderedOperators.Hom

variable {S T U : FiberOrderedOperators.{u}}

private theorem exists_orderedFiberList (f : Hom S T) (j : ULift.{u} (Fin T.down)) :
    ∃ l : List (ULift.{u} (Fin S.down)), l.Nodup ∧
      (∀ i, i ∈ l ↔ f.1.toFun (some i) = some j) ∧ l.Pairwise f.rel := by
  classical
  let r := (f.2 j).1
  let : IsTrans _ r := ⟨(f.2 j).2.2.1⟩
  let : Std.Antisymm r := ⟨(f.2 j).2.2.2.1⟩
  let : Std.Total r := ⟨(f.2 j).2.2.2.2⟩
  refine ⟨(Finset.univ.sort r).map Subtype.val,
    (Finset.univ.sort_nodup r).map Subtype.val_injective, fun i ↦ ?_, ?_⟩
  · rw [List.mem_map]
    constructor
    · rintro ⟨x, _, rfl⟩
      exact x.2
    · intro hi
      exact ⟨⟨i, hi⟩, (Finset.mem_sort r).2 (Finset.mem_univ _), rfl⟩
  · exact (Finset.univ.pairwise_sort r).map Subtype.val fun a b h ↦ (f.rel_iff a.2 b.2).2 h

/-- The inputs at an ordinary output, in the order specified by the operation. -/
noncomputable def orderedFiberList (f : Hom S T) (j : ULift.{u} (Fin T.down)) :
    List (ULift.{u} (Fin S.down)) :=
  (exists_orderedFiberList f j).choose

/-- The inputs at an output are precisely the ordinary elements in its fiber. -/
@[simp]
theorem mem_orderedFiberList {f : Hom S T} {j : ULift.{u} (Fin T.down)}
    {i : ULift.{u} (Fin S.down)} :
    i ∈ f.orderedFiberList j ↔ f.1.toFun (some i) = some j :=
  (exists_orderedFiberList f j).choose_spec.2.1 i

/-- Each input occurs at most once. -/
theorem nodup_orderedFiberList (f : Hom S T) (j : ULift.{u} (Fin T.down)) :
    (f.orderedFiberList j).Nodup :=
  (exists_orderedFiberList f j).choose_spec.1

/-- The list is ordered by the operation's fiber relation. -/
theorem pairwise_orderedFiberList (f : Hom S T) (j : ULift.{u} (Fin T.down)) :
    (f.orderedFiberList j).Pairwise f.rel :=
  (exists_orderedFiberList f j).choose_spec.2.2

private theorem orderedFiberList_eq (f : Hom S T) (j : ULift.{u} (Fin T.down))
    (l : List (ULift.{u} (Fin S.down))) (hn : l.Nodup)
    (hm : ∀ i, i ∈ l ↔ f.1.toFun (some i) = some j) (hp : l.Pairwise f.rel) :
    f.orderedFiberList j = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ ↦ f.isFiberwiseOrder_rel.2.2.2.1 a b)
    (f.pairwise_orderedFiberList j) hp
    ((List.perm_ext_iff_of_nodup (f.nodup_orderedFiberList j) hn).2 fun i ↦
      mem_orderedFiberList.trans (hm i).symm)

/-- The identity has a single input at each output. -/
theorem orderedFiberList_id (j : ULift.{u} (Fin S.down)) :
    orderedFiberList (𝟙 S) j = [j] := by
  refine orderedFiberList_eq _ _ _ (List.nodup_singleton _) (fun i ↦ ?_)
    (List.pairwise_singleton _ _)
  rw [List.mem_singleton]
  exact Option.some_inj.symm

private theorem rel_comp_of_rel (f : Hom S T) (g : Hom T U) {a b i j}
    (ha : f.1.toFun (some a) = some i) (hb : f.1.toFun (some b) = some j)
    (h : g.rel i j) (h' : i = j → f.rel a b) : rel (comp f g) a b := by
  change (comp f g).toAssociative.1.2 a b
  rw [toAssociative_comp]
  exact ⟨i, j, ha, hb, h, h'⟩

/-- Composition concatenates the input lists in the order of the intermediate inputs. -/
theorem orderedFiberList_comp (f : Hom S T) (g : Hom T U) (k : ULift.{u} (Fin U.down)) :
    orderedFiberList (comp f g) k = (g.orderedFiberList k).flatMap f.orderedFiberList := by
  refine orderedFiberList_eq _ _ _ ?_ (fun a ↦ ?_) ?_
  · exact List.nodup_flatMap.2 ⟨fun i _ ↦ f.nodup_orderedFiberList i,
      (g.nodup_orderedFiberList k).imp fun {i j} h x ha hb ↦ h (Option.some.inj
        (((mem_orderedFiberList (f := f) (j := i) (i := x)).1 ha).symm.trans
          ((mem_orderedFiberList (f := f) (j := j) (i := x)).1 hb)))⟩
  · simp only [List.mem_flatMap, mem_orderedFiberList]
    change _ ↔ g.1.toFun (f.1.toFun (some a)) = some k
    constructor
    · rintro ⟨j, hj, ha⟩
      rw [ha, hj]
    · intro h
      cases ha : f.1.toFun (some a) with
      | none => rw [ha, g.1.map_point] at h; cases h
      | some j => exact ⟨j, by rwa [ha] at h, rfl⟩
  · refine List.pairwise_flatMap.2 ⟨fun i hi ↦ ?_, ?_⟩
    · exact (f.pairwise_orderedFiberList i).imp_of_mem fun ha hb hab ↦
        rel_comp_of_rel f g (mem_orderedFiberList.1 ha) (mem_orderedFiberList.1 hb)
          (g.isFiberwiseOrder_rel.2.1 i k (mem_orderedFiberList.1 hi)) (fun _ ↦ hab)
    · exact ((g.pairwise_orderedFiberList k).and (g.nodup_orderedFiberList k)).imp
        fun h _ ha _ hb ↦ rel_comp_of_rel f g (mem_orderedFiberList.1 ha)
          (mem_orderedFiberList.1 hb) h.1 (fun e ↦ (h.2 e).elim)

attribute [local instance high] instBEqOfDecidableEq

private theorem rel_iff_idxOf_le (f : Hom S T) {a b j}
    (ha : f.1.toFun (some a) = some j) (hb : f.1.toFun (some b) = some j) :
    f.rel a b ↔ (f.orderedFiberList j).idxOf a ≤ (f.orderedFiberList j).idxOf b := by
  let l := f.orderedFiberList j
  have ma : a ∈ l := mem_orderedFiberList.2 ha
  have mb : b ∈ l := mem_orderedFiberList.2 hb
  have lt_rel {x y} (hx : x ∈ l) (hy : y ∈ l) (h : l.idxOf x < l.idxOf y) : f.rel x y := by
    have hxy := (f.pairwise_orderedFiberList j).rel_getElem_of_lt
      (List.idxOf_lt_length_iff.2 hx) (List.idxOf_lt_length_iff.2 hy) h
    simpa only [List.getElem_idxOf] using hxy
  constructor
  · intro hab
    by_contra! h
    obtain rfl := f.isFiberwiseOrder_rel.2.2.2.1 _ _ hab (lt_rel mb ma h)
    exact lt_irrefl _ h
  · intro h
    rcases h.eq_or_lt with e | h'
    · obtain rfl := (List.idxOf_inj ma).1 e
      exact f.isFiberwiseOrder_rel.2.1 a j ha
    · exact lt_rel ma mb h'

private theorem eq_of_orderedFiberList_eq {f g : Hom S T} (h : f.1 = g.1)
    (hl : ∀ j, f.orderedFiberList j = g.orderedFiberList j) : f = g := by
  refine ext_rel h fun a b ↦ ?_
  by_cases e : ∃ j, f.1.toFun (some a) = some j ∧ f.1.toFun (some b) = some j
  · obtain ⟨j, ha, hb⟩ := e
    rw [rel_iff_idxOf_le f ha hb, hl j, rel_iff_idxOf_le g (h ▸ ha) (h ▸ hb)]
  · refine ⟨fun hab ↦ (e (f.isFiberwiseOrder_rel.1 _ _ hab)).elim, fun hab ↦ ?_⟩
    rw [h] at e
    exact (e (g.isFiberwiseOrder_rel.1 _ _ hab)).elim

/-- Enumerating each fiber without repetition specifies a unique operation over the given map. -/
theorem existsUnique_of_lists (α : toFinitePointed S ⟶ toFinitePointed T)
    (l : ULift.{u} (Fin T.down) → List (ULift.{u} (Fin S.down)))
    (hn : ∀ j, (l j).Nodup) (hm : ∀ j i, i ∈ l j ↔ α.toFun (some i) = some j) :
    ∃! f : Hom S T, f.1 = α ∧ ∀ j, f.orderedFiberList j = l j := by
  let f : Hom S T := ⟨α, fun j ↦ ⟨fun a b ↦ (l j).idxOf a.1 ≤ (l j).idxOf b.1,
    fun _ ↦ le_rfl, fun _ _ _ ↦ le_trans,
    fun a b h h' ↦ Subtype.ext ((List.idxOf_inj ((hm j a.1).2 a.2)).1 (le_antisymm h h')),
    fun _ _ ↦ le_total _ _⟩⟩
  have hf (j) : f.orderedFiberList j = l j := by
    refine orderedFiberList_eq f j _ (hn j) (hm j) (List.pairwise_iff_get.2 ?_)
    intro x y h
    refine (f.rel_iff ((hm j _).1 (List.get_mem _ x)) ((hm j _).1 (List.get_mem _ y))).2 ?_
    change (l j).idxOf ((l j).get x) ≤ (l j).idxOf ((l j).get y)
    rw [List.get_idxOf (hn j), List.get_idxOf (hn j)]
    exact h.le
  exact ⟨f, ⟨rfl, hf⟩, fun g hg ↦
    eq_of_orderedFiberList_eq hg.1 fun j ↦ (hg.2 j).trans (hf j).symm⟩

end HigherAlgebra.FiberOrderedOperators.Hom
