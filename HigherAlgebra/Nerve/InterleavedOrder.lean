module

public import HigherAlgebra.Nerve.LinearOrderPairing
public import HigherToposTheory.Chapter5.WellOrderedDiagrams
import Mathlib.Data.Finset.Max
public import Mathlib.Order.SuccPred.Basic
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases

/-!
# Inserting factorizations into a linearly ordered diagram

The spine of the doubled index contains the whole original nerve, including
simplices crossing limit stages, and the triangles over successor edges. Glue
the prescribed data on this spine. To see that its inclusion is inner anodyne,
choose the last intermediate vertex of each missing simplex. Pair across the
following original vertex if the simplex continues past it, and across the
preceding original vertex otherwise.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Simplicial Prod.Lex

universe u

namespace HigherAlgebra.Nerve.InterleavedOrder

variable {I : Type u}

/-- The original copy of the index. -/
def first (i : I) : I ×ₗ Fin 2 := toLex (i, 0)

/-- The intermediate vertex after the original index. -/
def middle (i : I) : I ×ₗ Fin 2 := toLex (i, 1)

private theorem middle_injective : Function.Injective (middle (I := I)) :=
  fun _ _ h ↦ congrArg (fun x ↦ (ofLex x).1) h

private theorem middle_ne_first (i j : I) : middle i ≠ first j := by
  intro h
  exact (show (1 : Fin 2) ≠ 0 by decide) (congrArg (fun x ↦ (ofLex x).2) h)

variable [LinearOrder I] [SuccOrder I]

/-- The vertices of the triangle factoring the successor edge at `i`. -/
def triangle (i : I) : Finset (I ×ₗ Fin 2) :=
  {first i, middle i, first (Order.succ i)}

/-- The first copy of the nerve together with the triangles factoring its successor
edges. On a simplex the same triangle must work for all its vertices. -/
def spine (I : Type u) [LinearOrder I] [SuccOrder I] : (nerve (I ×ₗ Fin 2)).Subcomplex where
  obj _ := {x | (∀ j, (ofLex (x.obj j)).2 = 0) ∨ ∃ i, ∀ j, x.obj j ∈ triangle i}
  map f x hx := by
    rcases hx with h | ⟨i, h⟩
    · exact Or.inl fun j ↦ h (f.unop.toOrderHom j)
    · exact Or.inr ⟨i, fun j ↦ h (f.unop.toOrderHom j)⟩

open HigherToposTheory

noncomputable section

/-- The increasing inclusion of the original indices. -/
def firstOrderHom (I : Type u) [LinearOrder I] : I →o I ×ₗ Fin 2 :=
  ⟨first, fun _ _ h ↦ Prod.Lex.le_iff'.2 ⟨h, fun _ ↦ le_rfl⟩⟩

/-- Inclusion of the original diagram in the interleaved spine. -/
def firstMap (I : Type u) [LinearOrder I] [SuccOrder I] :
    nerve I ⟶ (spine I : SSet.{u}) :=
  Subcomplex.lift (nerveMap (firstOrderHom I).monotone.functor) (by
    rintro d x ⟨y, rfl⟩
    exact Or.inl fun _ ↦ rfl)

variable [NoMaxOrder I]

/-- The three vertices in a prescribed factorization. -/
def triOrderEmb (i : I) : Fin 3 ↪o (I ×ₗ Fin 2) :=
  OrderEmbedding.ofStrictMono ![first i, middle i, first (Order.succ i)] (by
    rw [Fin.strictMono_iff_lt_succ]
    intro j
    fin_cases j
    · exact Prod.Lex.lt_iff.2 (.inr ⟨rfl, show (0 : Fin 2) < 1 by decide⟩)
    · exact Prod.Lex.lt_iff.2 (.inl (Order.lt_succ i)))

private theorem triOrderEmb_range (i : I) (x : I ×ₗ Fin 2) :
    x ∈ Set.range (triOrderEmb i) ↔ x ∈ triangle i := by
  rw [triangle, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- Inclusion of the specified triangle at `i`. -/
def triangleMap (i : I) : (Δ[2] : SSet.{u}) ⟶ (spine I : SSet.{u}) :=
  Subcomplex.lift (nerveOrderHom (triOrderEmb i).toOrderHom) (by
    rintro d x ⟨y, rfl⟩
    exact Or.inr ⟨i, fun j ↦ (triOrderEmb_range _ _).mp ⟨stdSimplex.asOrderHom y j, rfl⟩⟩)

theorem δ_one_triangleMap (i : I) :
    stdSimplex.δ (1 : Fin 3) ≫ triangleMap i =
      nerveLEEdge (Order.le_succ i) ≫ firstMap I := by
  apply (cancel_mono (spine I).ι).mp
  refine nerve_hom_ext_of_vertices fun x ↦ ?_
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases j <;> rfl

omit [NoMaxOrder I] in
private theorem first_preimage {d : SimplexCategoryᵒᵖ} (x : (spine I : SSet.{u}).obj d)
    (h : ∀ j, (ofLex (x.val.obj j)).2 = 0) :
    ∃ y, (firstMap I).app d y = x := by
  have hy : Monotone fun j ↦ (ofLex (x.val.obj j)).1 :=
    fun _ _ h' ↦ (Prod.Lex.le_iff'.mp (leOfHom (x.val.map (homOfLE h')))).1
  refine ⟨hy.functor, Subtype.ext (ComposableArrows.ext (fun j ↦ ?_) (by subsingleton))⟩
  exact ofLex.injective (Prod.ext rfl (h j).symm)

private theorem triangle_preimage {d : SimplexCategoryᵒᵖ} (x : (spine I : SSet.{u}).obj d)
    (i : I) (h : ∀ j, x.val.obj j ∈ triangle i) :
    ∃ y, (triangleMap i).app d y = x := by
  have hm (j) := (triOrderEmb_range i _).mpr (h j)
  choose g hg using hm
  have hmono : Monotone g := fun a b hab ↦ (triOrderEmb i).le_iff_le.mp (by
    rw [hg, hg]
    exact leOfHom (x.val.map (homOfLE hab)))
  refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨g, hmono⟩), ?_⟩
  exact Subtype.ext (ComposableArrows.ext hg (by subsingleton))

omit [NoMaxOrder I] in
private theorem first_inj (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((firstMap I).app d) := by
  intro x y he
  refine ComposableArrows.ext (fun j ↦ ?_) (by subsingleton)
  exact congrArg (fun z : (spine I : SSet.{u}).obj d ↦ (ofLex (z.val.obj j)).1) he

private theorem triangle_inj (i : I) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((triangleMap i).app d) := by
  obtain ⟨⟨n⟩⟩ := d
  intro x y he
  refine stdSimplex.ext x y fun j ↦ (triOrderEmb i).injective ?_
  exact congrArg (fun z : (spine I : SSet.{u}) _⦋n⦌ ↦ z.val.obj j) he

private theorem triangle_longEdge {d : SimplexCategoryᵒᵖ} (i : I)
    (y : (Δ[2] : SSet.{u}).obj d)
    (h : ∀ j, ((triangleMap i).app d y).val.obj j ≠ middle i) :
    ∃ z, (stdSimplex.δ (1 : Fin 3)).app d z = y := by
  obtain ⟨⟨n⟩⟩ := d
  change y ∈ (Subcomplex.range (stdSimplex.δ (1 : Fin 3))).obj _
  rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
  intro j
  rw [Finset.mem_compl, Finset.mem_singleton]
  intro e
  apply h j
  change triOrderEmb i (y j) = middle i
  rw [e]
  rfl

omit [NoMaxOrder I] in
private theorem middle_unique {i j : I} (h : middle i ∈ triangle j) : i = j := by
  simp only [triangle, Finset.mem_insert, Finset.mem_singleton, middle_ne_first, false_or,
    or_false] at h
  exact middle_injective h

variable {C : SSet.{u}} (F : nerve I ⟶ C) (T : I → ((Δ[2] : SSet.{u}) ⟶ C))
  (h : ∀ i, stdSimplex.δ 1 ≫ T i = nerveLEEdge (Order.le_succ i) ≫ F)

include h in
private theorem first_triangle_compat {d : SimplexCategoryᵒᵖ} {x : (nerve I).obj d}
    (i : I) {y : (Δ[2] : SSet.{u}).obj d}
    (he : (firstMap I).app d x = (triangleMap i).app d y) :
    F.app d x = (T i).app d y := by
  obtain ⟨z, rfl⟩ := triangle_longEdge i y (by
    intro j
    rw [← he]
    exact fun e ↦ (show (0 : Fin 2) ≠ 1 by decide) (congrArg (fun a ↦ (ofLex a).2) e))
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (δ_one_triangleMap i) d) z
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at e
  rw [first_inj d (he.trans e)]
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (NatTrans.congr_app (h i).symm d) z

include h in
private theorem triangle_compat {d : SimplexCategoryᵒᵖ} {x y : (Δ[2] : SSet.{u}).obj d}
    (i j : I) (he : (triangleMap i).app d x = (triangleMap j).app d y) :
    (T i).app d x = (T j).app d y := by
  by_cases hij : i = j
  · subst j
    rw [triangle_inj i d he]
  obtain ⟨z, rfl⟩ := triangle_longEdge i x (by
    intro k
    rw [he]
    intro e
    apply hij
    apply middle_unique
    exact (triOrderEmb_range j _).mp ⟨stdSimplex.asOrderHom y k, e⟩)
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app (δ_one_triangleMap i).symm d) z
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hx
  exact (first_triangle_compat F T h i hx).symm.trans (first_triangle_compat F T h j (hx.trans he))

private theorem spine_cover {d : SimplexCategoryᵒᵖ} (x : (spine I : SSet.{u}).obj d) :
    (∃ z, (firstMap I).app d z = x) ∨ ∃ i z, (triangleMap i).app d z = x := by
  rcases x.property with h' | ⟨i, h'⟩
  · exact Or.inl (first_preimage x h')
  · exact Or.inr ⟨i, triangle_preimage x i h'⟩

include h in
/-- Glue a diagram and compatible factorizations of its successor edges on the spine. -/
theorem exists_spine_map :
    ∃ G : (spine I : SSet.{u}) ⟶ C, firstMap I ≫ G = F ∧ ∀ i, triangleMap i ≫ G = T i := by
  have value (d : SimplexCategoryᵒᵖ) (x : (spine I : SSet.{u}).obj d) :
      ∃ c : C.obj d, (∀ y, (firstMap I).app d y = x → c = F.app d y) ∧
        ∀ i y, (triangleMap i).app d y = x → c = (T i).app d y := by
    rcases spine_cover x with ⟨z, rfl⟩ | ⟨k, z, rfl⟩
    · exact ⟨F.app d z, fun _ e ↦ congrArg (F.app d) (first_inj d e.symm),
        fun i _ e ↦ first_triangle_compat F T h i e.symm⟩
    · exact ⟨(T k).app d z, fun _ e ↦ (first_triangle_compat F T h k e).symm,
        fun i _ e ↦ triangle_compat F T h k i e.symm⟩
  choose g gF gT using value
  let G : (spine I : SSet.{u}) ⟶ C := {
    app d := ↾(g d)
    naturality d e f := by
      apply ConcreteCategory.hom_ext
      intro x
      change g e ((spine I : SSet.{u}).map f x) = C.map f (g d x)
      rcases spine_cover x with ⟨z, rfl⟩ | ⟨i, z, rfl⟩
      · rw [gF _ _ z rfl, gF _ _ _ ((firstMap I).naturality_apply f z)]
        exact F.naturality_apply f z
      · rw [gT _ _ i z rfl, gT _ _ i _ ((triangleMap i).naturality_apply f z)]
        exact (T i).naturality_apply f z }
  exact ⟨G, SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ gF d _ x rfl,
    fun i ↦ SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ gT d _ i x rfl⟩

end

/-! ### Pairing the missing simplices -/

private noncomputable def indices (s : Finset (I ×ₗ Fin 2)) : Finset I :=
  s.preimage middle middle_injective.injOn

omit [LinearOrder I] [SuccOrder I] in
private theorem mem_indices {i : I} {s : Finset (I ×ₗ Fin 2)} :
    i ∈ indices s ↔ middle i ∈ s := Finset.mem_preimage

private def Missing (s : Finset (I ×ₗ Fin 2)) : Prop :=
  (indices s).Nonempty ∧ ∀ i, ¬s ⊆ triangle i

private theorem missing_iff {n : ℕ} (x : (nerve (I ×ₗ Fin 2)) _⦋n⦌) :
    x ∉ (spine I).obj (op ⦋n⦌) ↔ Missing (Finset.univ.image x.obj) := by
  change (¬((∀ j, (ofLex (x.obj j)).2 = 0) ∨ ∃ i, ∀ j, x.obj j ∈ triangle i)) ↔ _
  rw [not_or, not_exists, Missing]
  refine and_congr ?_ (forall_congr' fun i ↦ not_congr ?_)
  · rw [not_forall]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨(ofLex (x.obj j)).1, mem_indices.mpr (Finset.mem_image.mpr ⟨j,
        Finset.mem_univ _, ?_⟩)⟩
      apply ofLex.injective
      exact Prod.ext rfl (show (ofLex (x.obj j)).2 = 1 by omega)
    · rintro ⟨i, hi⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (mem_indices.mp hi)
      exact ⟨j, by rw [hj]; exact (show (1 : Fin 2) ≠ 0 by decide)⟩
  · constructor
    · rintro h z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact h j
    · exact fun h j ↦ h (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

variable [Nonempty I]

private noncomputable def point (s : Finset (I ×ₗ Fin 2)) : I :=
  if h : (indices s).Nonempty then (indices s).max' h else Classical.arbitrary I

private theorem mem_point {s : Finset (I ×ₗ Fin 2)} (h : Missing s) : middle (point s) ∈ s := by
  rw [point, dite_eq_left h.1]
  exact mem_indices.mp (Finset.max'_mem _ _)

private def Beyond (s : Finset (I ×ₗ Fin 2)) (i : I) : Prop :=
  ∃ x ∈ s, first (Order.succ i) < x

private noncomputable def pivot (s : Finset (I ×ₗ Fin 2)) : I ×ₗ Fin 2 := by
  classical
  exact if Beyond s (point s) then first (Order.succ (point s)) else first (point s)

private theorem pivot_triangle (s : Finset (I ×ₗ Fin 2)) :
    pivot s ∈ triangle (point s) := by
  unfold pivot
  split <;> simp [triangle]

private theorem middle_ne_pivot (i : I) (s : Finset (I ×ₗ Fin 2)) : middle i ≠ pivot s := by
  unfold pivot
  split <;> exact middle_ne_first _ _

variable [NoMaxOrder I]

private theorem pivot_le (s : Finset (I ×ₗ Fin 2)) :
    pivot s ≤ first (Order.succ (point s)) := by
  unfold pivot
  split
  · exact le_rfl
  · exact le_of_lt (Prod.Lex.lt_iff.mpr (.inl (Order.lt_succ _)))

omit [NoMaxOrder I] in
private theorem indices_insert (s : Finset (I ×ₗ Fin 2)) :
    indices (insert (pivot s) s) = indices s := by
  ext i
  rw [mem_indices, mem_indices, Finset.mem_insert, or_iff_right (middle_ne_pivot i s)]

omit [NoMaxOrder I] in
private theorem indices_erase (s : Finset (I ×ₗ Fin 2)) :
    indices (s.erase (pivot s)) = indices s := by
  ext i
  rw [mem_indices, mem_indices, Finset.mem_erase, and_iff_right (middle_ne_pivot i s)]

omit [NoMaxOrder I] [SuccOrder I] in
private theorem point_eq {s t : Finset (I ×ₗ Fin 2)} (h : indices s = indices t) :
    point s = point t := by
  unfold point
  rw [h]

private theorem beyond_insert (s : Finset (I ×ₗ Fin 2)) :
    Beyond (insert (pivot s) s) (point s) ↔ Beyond s (point s) := by
  constructor
  · rintro ⟨x, hx, h⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (not_lt_of_ge (pivot_le s) h).elim
    · exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, Finset.mem_insert_of_mem hx, h⟩

private theorem beyond_erase (s : Finset (I ×ₗ Fin 2)) :
    Beyond (s.erase (pivot s)) (point s) ↔ Beyond s (point s) := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, Finset.erase_subset _ _ hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, Finset.mem_erase.mpr ⟨(lt_of_le_of_lt (pivot_le s) h).ne', hx⟩, h⟩

omit [NoMaxOrder I] in
private theorem pivot_eq {s t : Finset (I ×ₗ Fin 2)} (he : point s = point t)
    (hh : Beyond s (point s) ↔ Beyond t (point t)) : pivot s = pivot t := by
  unfold pivot
  split <;> split
  · rw [he]
  · exact (‹¬ Beyond t (point t)› (hh.mp ‹_›)).elim
  · exact (‹¬ Beyond s (point s)› (hh.mpr ‹_›)).elim
  · rw [he]

private theorem pivot_insert (s : Finset (I ×ₗ Fin 2)) :
    pivot (insert (pivot s) s) = pivot s := by
  have h := point_eq (indices_insert s)
  apply pivot_eq h
  rw [h]
  exact beyond_insert s

private theorem pivot_erase (s : Finset (I ×ₗ Fin 2)) :
    pivot (s.erase (pivot s)) = pivot s := by
  have h := point_eq (indices_erase s)
  apply pivot_eq h
  rw [h]
  exact beyond_erase s

omit [NoMaxOrder I] in
private theorem missing_insert (s : Finset (I ×ₗ Fin 2)) (h : Missing s) :
    Missing (insert (pivot s) s) :=
  ⟨(indices_insert s).symm ▸ h.1, fun i hi ↦ h.2 i ((Finset.subset_insert _ _).trans hi)⟩

omit [NoMaxOrder I] in
private theorem missing_erase (s : Finset (I ×ₗ Fin 2)) (h : Missing s) :
    Missing (s.erase (pivot s)) := by
  refine ⟨by rw [indices_erase]; exact h.1, fun i hi ↦ ?_⟩
  have hz := hi (Finset.mem_erase.mpr ⟨middle_ne_pivot _ _, mem_point h⟩)
  simp only [triangle, Finset.mem_insert, Finset.mem_singleton, middle_ne_first, false_or,
    or_false] at hz
  obtain rfl := middle_injective hz
  apply h.2 (point s)
  intro x hx
  by_cases he : x = pivot s
  · exact he ▸ pivot_triangle s
  · exact hi (Finset.mem_erase.mpr ⟨he, hx⟩)

omit [Nonempty I] [NoMaxOrder I] in
private theorem in_interval {i : I} {x : I ×ₗ Fin 2}
    (hl : first i ≤ x) (hr : x ≤ first (Order.succ i)) : x ∈ triangle i := by
  obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective x
  have hi : i ≤ j := by
    rcases Prod.Lex.le_iff.mp hl with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  rcases hi.eq_or_lt with rfl | hij
  · fin_cases b <;> simp [triangle, first, middle]
  · rcases Prod.Lex.le_iff.mp hr with h | ⟨h, h'⟩
    · exact (not_lt_of_ge (Order.succ_le_of_lt hij) h).elim
    · change j = Order.succ i at h
      change b ≤ 0 at h'
      have hb : b = 0 := by omega
      subst j b
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private theorem interior (s : Finset (I ×ₗ Fin 2)) (h : Missing s) :
    (∃ l ∈ s, l < pivot s) ∧ (∃ r ∈ s, pivot s < r) := by
  unfold pivot
  split
  next ht =>
    exact ⟨⟨_, mem_point h, Prod.Lex.lt_iff.mpr (.inl (Order.lt_succ _))⟩, ht⟩
  next ht =>
    refine ⟨?_, ⟨_, mem_point h, Prod.Lex.lt_iff.mpr (.inr ⟨rfl, show (0 : Fin 2) < 1 by decide⟩)⟩⟩
    by_contra hn
    exact h.2 (point s) fun x hx ↦ in_interval
      (le_of_not_gt fun h ↦ hn ⟨x, hx, h⟩) (le_of_not_gt fun h ↦ ht ⟨x, hx, h⟩)

private noncomputable def rank (s : Finset (I ×ₗ Fin 2)) : ℕ := by
  classical
  exact 2 * (s.card + (indices s).card) + if Beyond s (point s) then 1 else 0

/- The number of middle vertices cannot increase in a face. If it stays fixed, the
chosen index stays fixed too. For two lower faces of equal size, a lost vertex
beyond the successor is then the only way for the pivot to change. -/
private theorem decreases {s t : Finset (I ×ₗ Fin 2)}
    (hs : pivot s ∉ s) (ht : pivot t ∉ t)
    (hne : s ≠ t) (h : s ⊂ insert (pivot t) t) : rank s < rank t := by
  classical
  have hc := Finset.card_lt_card h
  rw [Finset.card_insert_of_notMem ht] at hc
  have hi : indices s ⊆ indices t := by
    rw [← indices_insert t]
    exact fun i h' ↦ mem_indices.mpr (h.1 (mem_indices.mp h'))
  have hic := Finset.card_le_card hi
  by_cases hcard : (indices s).card = (indices t).card
  · have he := point_eq (Finset.eq_of_subset_of_card_le hi hcard.ge)
    have hbt : Beyond s (point s) → Beyond t (point t) := by
      rw [he]
      rintro ⟨x, hx, hlt⟩
      exact (beyond_insert t).mp ⟨x, h.1 hx, hlt⟩
    have hdiff : (Beyond s (point s) ↔ Beyond t (point t)) → s.card < t.card := by
      intro hh
      have eq := pivot_eq he hh
      have sub : s ⊆ t := by
        intro x hx
        rcases Finset.mem_insert.mp (h.1 hx) with hv | hv
        · exact (hs ((hv.trans eq.symm) ▸ hx)).elim
        · exact hv
      exact Finset.card_lt_card ⟨sub, fun h' ↦ hne (Finset.Subset.antisymm sub h')⟩
    unfold rank
    split <;> split
    · have := hdiff (iff_of_true ‹_› ‹_›)
      omega
    · exact (‹¬ Beyond t (point t)› (hbt ‹_›)).elim
    · omega
    · have := hdiff (iff_of_false ‹_› ‹_›)
      omega
  · unfold rank
    split <;> split <;> omega

/-- Inserting all the intermediate vertices and their prescribed successor triangles
leaves an inner anodyne inclusion, even across limit stages. -/
theorem innerAnodyneExtensions_spine (I : Type u) [LinearOrder I] [SuccOrder I]
    [Nonempty I] [NoMaxOrder I] : innerAnodyneExtensions (spine I).ι := by
  refine innerAnodyneExtensions_of_support_pairing (spine I) Missing missing_iff ?_
    pivot (fun s _ ↦ pivot_insert s) (fun s _ ↦ pivot_erase s) missing_insert missing_erase rank
    (fun _ _ _ _ ↦ decreases) (fun s h _ ↦ interior s h)
  rintro ⟨⟨i, hi⟩, _⟩
  exact Finset.notMem_empty _ (mem_indices.mp hi)

/-- A diagram on the first copy of a linear order, together with any triangle
factoring each successor arrow, extends over the doubled order with the specified
triangles. The equalities hold on the nose. -/
theorem exists_interleaved {C : SSet.{u}} [C.Quasicategory]
    (F : nerve I ⟶ C) (T : I → ((Δ[2] : SSet.{u}) ⟶ C))
    (h : ∀ i, stdSimplex.δ 1 ≫ T i = nerveLEEdge (Order.le_succ i) ≫ F) :
    ∃ G : nerve (I ×ₗ Fin 2) ⟶ C,
      nerveMap (firstOrderHom I).monotone.functor ≫ G = F ∧
      ∀ i, nerveOrderHom (triOrderEmb i).toOrderHom ≫ G = T i := by
  obtain ⟨f, hf, ht⟩ := exists_spine_map F T h
  let t := stdSimplex.isTerminalObj₀.from C
  have ht' : InnerFibration t :=
    (quasicategory_iff_of_isTerminal t stdSimplex.isTerminalObj₀).1 inferInstance
  let sq : CommSq f (spine I).ι t (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let _ := innerAnodyneExtensions_spine I _ ht'.mem
  refine ⟨sq.lift, ?_, fun i ↦ ?_⟩
  · change (firstMap I ≫ (spine I).ι) ≫ sq.lift = F
    rw [Category.assoc, sq.fac_left, hf]
  · change (triangleMap i ≫ (spine I).ι) ≫ sq.lift = T i
    rw [Category.assoc, sq.fac_left, ht]

end HigherAlgebra.Nerve.InterleavedOrder
