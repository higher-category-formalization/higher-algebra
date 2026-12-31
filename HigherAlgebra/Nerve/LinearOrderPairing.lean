module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore

/-!
# Pairing simplices in the nerve of a linear order

A nondegenerate simplex in the nerve of a linear order is determined by its finite set of
vertices. Inserting a distinguished vertex pairs two missing simplices along an inner face
if the vertex lies strictly between two of the old vertices. A rank on the smaller supports
controls the order of attachment.

The finite simplex precedent is `LeanFormalizations.Quasicategories.SimplexFacePairing` in
`LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary`. Here we enumerate each
finite support inside the given order, which can itself be infinite.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {I : Type u} [LinearOrder I]

private theorem support_le_iff {m n : ℕ} (x : (nerve I) _⦋m⦌) (y : (nerve I) _⦋n⦌) :
    Subcomplex.ofSimplex x ≤ Subcomplex.ofSimplex y ↔
      Finset.univ.image x.obj ⊆ Finset.univ.image y.obj := by
  rw [PartialOrder.nerve_ofSimplex_le_ofSimplex_iff, ← Finset.coe_subset,
    Finset.coe_image, Finset.coe_image, Finset.coe_univ, Finset.coe_univ,
    Set.image_univ, Set.image_univ]

private theorem eq_iff_same_support {m n : ℕ} {x : (nerve I) _⦋m⦌} {y : (nerve I) _⦋n⦌}
    (hx : x ∈ (nerve I).nonDegenerate m) (hy : y ∈ (nerve I).nonDegenerate n) :
    SSet.S.mk x = SSet.S.mk y ↔ Finset.univ.image x.obj = Finset.univ.image y.obj := by
  rw [SSet.S.eq_iff_ofSimplex_eq x y hx hy, le_antisymm_iff, support_le_iff,
    support_le_iff, Finset.Subset.antisymm_iff]

/-- Enumerate the enlarged support. The face opposite the new vertex has the old support. -/
private theorem exists_inserted_simplex {s : Finset I} (hs : s ≠ ∅) {p : I} (hp : p ∉ s) :
    ∃ (n : ℕ) (x : (nerve I) _⦋n + 1⦌) (j : Fin (n + 2)),
      x ∈ (nerve I).nonDegenerate (n + 1) ∧
      (nerve I).δ j x ∈ (nerve I).nonDegenerate n ∧ x.obj j = p ∧
      Finset.univ.image x.obj = insert p s ∧
      Finset.univ.image ((nerve I).δ j x).obj = s := by
  let n := s.card - 1
  have hc : (insert p s).card = n + 2 := by
    rw [Finset.card_insert_of_notMem hp]
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    omega
  let e := (insert p s).orderEmbOfFin hc
  have hr : Set.range e = ↑(insert p s) := Finset.range_orderEmbOfFin _ _
  obtain ⟨j, hj⟩ : p ∈ Set.range e := by rw [hr]; exact Finset.mem_insert_self _ _
  refine ⟨n, e.monotone.functor, j, ?_, ?_, hj, ?_, ?_⟩
  · exact (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 e.strictMono
  · rw [PartialOrder.mem_nerve_nonDegenerate_iff_strictMono]
    exact e.strictMono.comp (Fin.strictMono_succAbove j)
  · rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hr
  · rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    change Set.range (e ∘ j.succAbove) = ↑s
    have h : ({j} : Set (Fin (n + 2)))ᶜ = Set.univ \ {j} := by ext; simp
    rw [Set.range_comp, Fin.range_succAbove, h, Set.image_sdiff e.injective,
      Set.image_univ, Set.image_singleton, hj, hr, ← Finset.coe_erase, Finset.erase_insert hp]

private theorem interior_index {n : ℕ} {x : (nerve I) _⦋n + 1⦌} {j : Fin (n + 2)}
    {p : I} {s : Finset I} (hj : x.obj j = p) (hx : Finset.univ.image x.obj = insert p s)
    (h : (∃ l ∈ s, l < p) ∧ (∃ r ∈ s, p < r)) :
    j ≠ 0 ∧ j ≠ Fin.last _ := by
  have lift (a : I) (ha : a ∈ s) : ∃ k, x.obj k = a := by
    have hmem : a ∈ Finset.univ.image x.obj := hx.symm ▸ Finset.mem_insert_of_mem ha
    simpa using hmem
  obtain ⟨⟨l, hl, hlt⟩, ⟨r, hr, hgt⟩⟩ := h
  obtain ⟨a, rfl⟩ := lift l hl
  obtain ⟨b, rfl⟩ := lift r hr
  subst p
  exact ⟨fun h₀ ↦ hlt.not_ge (x.monotone (h₀.symm ▸ Fin.zero_le a)),
    fun h₁ ↦ hgt.not_ge (x.monotone (h₁.symm ▸ Fin.le_last b))⟩

/-- Suppose that the simplices outside `A` are described by a predicate on vertex supports.
Pair the missing supports by toggling a pivot, keeping both the predicate and the pivot
unchanged. If insertion is interior and every other lower face has smaller rank, then the
inclusion of `A` is inner anodyne. -/
theorem innerAnodyneExtensions_of_support_pairing
    (A : (nerve I).Subcomplex) (Missing : Finset I → Prop)
    (mem : ∀ {n : ℕ} (s : (nerve I) _⦋n⦌),
      s ∉ A.obj (op ⦋n⦌) ↔ Missing (Finset.univ.image s.obj))
    (empty : ¬ Missing ∅) (pivot : Finset I → I)
    (ins : ∀ s, Missing s → pivot (insert (pivot s) s) = pivot s)
    (erase : ∀ s, Missing s → pivot (s.erase (pivot s)) = pivot s)
    (mi : ∀ s, Missing s → Missing (insert (pivot s) s))
    (me : ∀ s, Missing s → Missing (s.erase (pivot s)))
    (rank : Finset I → ℕ)
    (decr : ∀ s t, Missing s → Missing t → pivot s ∉ s → pivot t ∉ t →
      s ≠ t → s ⊂ insert (pivot t) t → rank s < rank t)
    (interior : ∀ s, Missing s → pivot s ∉ s →
      (∃ l ∈ s, l < pivot s) ∧ (∃ r ∈ s, pivot s < r)) :
    SSet.innerAnodyneExtensions A.ι := by
  let L := {s : Finset I // Missing s ∧ pivot s ∉ s}
  choose n x j hx hd hj upper lower using fun s : L ↦
    exists_inserted_simplex (fun h ↦ empty (h ▸ s.property.1)) s.property.2
  have recover (s : L) :
      (Finset.univ.image (x s).obj).erase (pivot (Finset.univ.image (x s).obj)) = s.val := by
    rw [upper, ins _ s.property.1, Finset.erase_insert s.property.2]
  let P : A.PairingCore := {
    ι := L
    dim := n
    simplex := x
    index := j
    nonDegenerate₁ := hx
    nonDegenerate₂ := hd
    notMem₁ s := (mem _).2 (by rw [upper]; exact mi _ s.property.1)
    notMem₂ s := (mem _).2 (by rw [lower]; exact s.property.1)
    injective_type₁' {s t} h := by
      apply Subtype.ext
      rw [← recover s, (eq_iff_same_support (hx s) (hx t)).1 h, recover]
    injective_type₂' {s t} h := by
      apply Subtype.ext
      rw [← lower s, (eq_iff_same_support (hd s) (hd t)).1 h, lower]
    type₁_ne_type₂' s t h := by
      have e := (eq_iff_same_support (hx s) (hd t)).1 h
      rw [upper, lower] at e
      apply t.property.2
      rw [← e, ins _ s.property.1]
      exact Finset.mem_insert_self _ _
    surjective' a := by
      let v := Finset.univ.image a.simplex.obj
      have hv : Missing v := (mem _).1 a.notMem
      by_cases hp : pivot v ∈ v
      · let s : L := ⟨v.erase (pivot v), me _ hv, by rw [erase _ hv]; exact Finset.notMem_erase _ _⟩
        refine ⟨s, Or.inl ((eq_iff_same_support a.nonDegenerate (hx s)).2 ?_)⟩
        rw [upper]
        exact ((congrArg (fun p ↦ insert p (v.erase (pivot v))) (erase v hv)).trans
          (Finset.insert_erase hp)).symm
      · let s : L := ⟨v, hv, hp⟩
        exact ⟨s, Or.inr ((eq_iff_same_support a.nonDegenerate (hd s)).2 (lower s).symm)⟩ }
  have : P.IsInner := by
    have h (s : L) := interior_index (hj s) (upper s) (interior _ s.property.1 s.property.2)
    exact ⟨fun s ↦ (h s).1, fun s ↦ (h s).2⟩
  have : P.IsRegular := by
    constructor
    apply (measure (fun s : L ↦ rank s.val)).wf.mono
    intro s t h
    apply decr _ _ s.property.1 t.property.1 s.property.2 t.property.2
      (fun e ↦ h.1 (Subtype.ext e))
    have hst : Subcomplex.ofSimplex ((nerve I).δ (j s) (x s)) <
        Subcomplex.ofSimplex (x t) := h.2
    rw [lt_iff_le_not_ge, support_le_iff, support_le_iff, lower, upper] at hst
    exact hst
  exact P.pairing.innerAnodyneExtensions

end HigherAlgebra.Nerve
