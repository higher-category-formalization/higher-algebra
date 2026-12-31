module

public import LeanFormalizations.Quasicategories.TwistedArrow
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Basic

/-!
# Characterization of the twisted-arrow simplicial set construction

This file collects the basic structural properties of the twisted-arrow construction
`twistedArrowOrdinal` and `twistedArrow`:

- `Sum.Lex.linearOrder` is the unique linear order on `I ⊕ₗ J` restricting to `I` and `J` and
  placing `I` before `J`.
- `twistedArrowOrdinal` is the unique endofunctor of `SimplexCategory` equipped with natural order
  isomorphisms `[d] ⋆ [d]ᵒᵖ ≃o Q [d]`.
- `twistedArrowOrdinal.obj ⦋n⦌ = ⦋2 * n + 1⦌`.
- The vertices of `twistedArrow X` correspond bijectively to the edges of `X`.
- Evaluation of an `n`-simplex of `twistedArrow X` at vertex `i` extracts the edge from `i` to
  `2n + 1 - i` in the underlying `(2n + 1)`-simplex of `X`.
-/

public section

open CategoryTheory Opposite
open LeanFormalizations.Quasicategories (twistedArrow twistedArrowOrdinal)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Quasicategories

/-- The lexicographic sum order `Sum.Lex.linearOrder` is the unique linear order on `I ⊕ₗ J`
restricting to the given linear orders on `I` and `J` and placing `I` before `J`. -/
theorem sumLex_linearOrder_iff (I J : Type v) [LinearOrder I] [LinearOrder J]
    (L : LinearOrder (I ⊕ₗ J)) :
    ((∀ i i' : I, L.le (toLex (Sum.inl i)) (toLex (Sum.inl i')) ↔ i ≤ i') ∧
      (∀ j j' : J, L.le (toLex (Sum.inr j)) (toLex (Sum.inr j')) ↔ j ≤ j') ∧
      ∀ (i : I) (j : J), L.le (toLex (Sum.inl i)) (toLex (Sum.inr j))) ↔
        L = Sum.Lex.linearOrder := by
  constructor
  · rintro ⟨hI, hJ, hIJ⟩
    apply LinearOrder.ext
    intro x y
    rw [← toLex.apply_symm_apply x, ← toLex.apply_symm_apply y]
    rcases toLex.symm x with i | j <;> rcases toLex.symm y with i' | j'
    · simpa using hI i i'
    · exact iff_of_true (hIJ i j') (by simp)
    · exact iff_of_false
        (fun h ↦ Sum.inl_ne_inr (congrArg ofLex (L.le_antisymm _ _ (hIJ i' j) h))) (by simp)
    · simpa using hJ j j'
  · rintro rfl
    exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma fin_orderIso_self_eq {m : ℕ} (φ : Fin m ≃o Fin m) (x : Fin m) : φ x = x := by
  have hle : ∀ (ψ : Fin m ≃o Fin m) (k : ℕ) (hk : k < m), k ≤ (ψ ⟨k, hk⟩).1 := by
    intro ψ k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_contra! hlt
      have h1 := ih (ψ ⟨k, hk⟩).1 hlt (ψ ⟨k, hk⟩).2
      rw [Fin.eta] at h1
      have h2 : (ψ (ψ ⟨k, hk⟩)).1 < (ψ ⟨k, hk⟩).1 :=
        ψ.strictMono (show ψ ⟨k, hk⟩ < ⟨k, hk⟩ from hlt)
      omega
  exact Fin.ext (le_antisymm (by
    have h := hle φ.symm (φ x).1 (φ x).2
    rwa [Fin.eta, OrderIso.symm_apply_apply] at h) (hle φ x.1 x.2))

/-- The canonical order isomorphism identifying the ordered sum `Fin (d.len + 1) ⋆ (Fin (d.len + 1))ᵒᵈ`
with `Fin ((twistedArrowOrdinal.obj d).len + 1)`. -/
def twistedArrowOrdinalOrderIso (d : SimplexCategory) :
    (Fin (d.len + 1) ⊕ₗ (Fin (d.len + 1))ᵒᵈ) ≃o Fin ((twistedArrowOrdinal.obj d).len + 1) where
  toFun x :=
    match ofLex x with
    | Sum.inl i => ⟨i.1, by change i.1 < d.len + d.len + 1 + 1; omega⟩
    | Sum.inr j => ⟨d.len + d.len + 1 - (OrderDual.ofDual j).1,
        by change d.len + d.len + 1 - (OrderDual.ofDual j).1 < d.len + d.len + 1 + 1; omega⟩
  invFun k :=
    if h : k.1 < d.len + 1 then
      toLex (Sum.inl ⟨k.1, h⟩)
    else
      toLex (Sum.inr (OrderDual.toDual ⟨d.len + d.len + 1 - k.1,
        by have hk : k.1 < d.len + d.len + 1 + 1 := k.2; omega⟩))
  left_inv x := by
    rw [← toLex.apply_symm_apply x]
    rcases toLex.symm x with i | j
    · simp only [ofLex_toLex, i.2, ↓reduceDIte, Fin.eta]
    · obtain ⟨i, rfl⟩ := OrderDual.toDual.surjective j
      have hi : i.1 < d.len + 1 := i.2
      have hnot : ¬ (d.len + d.len + 1 - i.1 < d.len + 1) := by omega
      simp only [ofLex_toLex, OrderDual.ofDual_toDual, hnot, ↓reduceDIte]
      congr 1
      apply congrArg (fun a ↦ Sum.inr (OrderDual.toDual a))
      ext
      dsimp
      omega
  right_inv k := by
    have hk : k.1 < d.len + d.len + 1 + 1 := k.2
    by_cases h : k.1 < d.len + 1
    · simp only [h, ↓reduceDIte, ofLex_toLex]
    · simp only [h, ↓reduceDIte, ofLex_toLex, OrderDual.ofDual_toDual]
      ext
      dsimp
      omega
  map_rel_iff' {x y} := by
    rw [← toLex.apply_symm_apply x, ← toLex.apply_symm_apply y]
    rcases toLex.symm x with i | j <;> rcases toLex.symm y with i' | j'
    · simp
    · obtain ⟨i', rfl⟩ := OrderDual.toDual.surjective j'
      have hi : i.1 < d.len + 1 := i.2
      have hi' : i'.1 < d.len + 1 := i'.2
      exact iff_of_true (show i.1 ≤ d.len + d.len + 1 - i'.1 by omega) (by simp)
    · obtain ⟨i, rfl⟩ := OrderDual.toDual.surjective j
      have hi : i.1 < d.len + 1 := i.2
      have hi' : i'.1 < d.len + 1 := i'.2
      exact iff_of_false (show ¬ (d.len + d.len + 1 - i.1 ≤ i'.1) by omega) (by simp)
    · obtain ⟨i, rfl⟩ := OrderDual.toDual.surjective j
      obtain ⟨i', rfl⟩ := OrderDual.toDual.surjective j'
      have hi : i.1 < d.len + 1 := i.2
      have hi' : i'.1 < d.len + 1 := i'.2
      simp only [Fin.le_def, Sum.Lex.toLex_le_toLex, Sum.lex_inr_inr, OrderDual.toDual_le_toDual]
      change d.len + d.len + 1 - i.1 ≤ d.len + d.len + 1 - i'.1 ↔ i'.1 ≤ i.1
      omega

theorem twistedArrowOrdinalOrderIso_inl (d : SimplexCategory) (i : Fin (d.len + 1)) :
    twistedArrowOrdinalOrderIso d (toLex (Sum.inl i)) =
      (AugmentedSimplexCategory.inl' d d).toOrderHom i := by
  ext
  rw [AugmentedSimplexCategory.inl'_eval]
  rfl

theorem twistedArrowOrdinalOrderIso_inr (d : SimplexCategory) (i : Fin (d.len + 1)) :
    twistedArrowOrdinalOrderIso d (toLex (Sum.inr (OrderDual.toDual i))) =
      (AugmentedSimplexCategory.inr' d d).toOrderHom i.rev := by
  ext
  rw [AugmentedSimplexCategory.inr'_eval]
  change d.len + d.len + 1 - i.1 = ((i.rev.natAdd (d.len + 1)).cast _).1
  simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_rev]
  omega

/-- The canonical order isomorphisms `twistedArrowOrdinalOrderIso` intertwine the action of
`f : d ⟶ d'` on the two summands with `twistedArrowOrdinal.map f`. -/
theorem twistedArrowOrdinalOrderIso_naturality (d d' : SimplexCategory) (f : d ⟶ d')
    (i : Fin (d.len + 1)) :
    (twistedArrowOrdinal.map f).toOrderHom (twistedArrowOrdinalOrderIso d (toLex (Sum.inl i))) =
      twistedArrowOrdinalOrderIso d' (toLex (Sum.inl (f.toOrderHom i))) ∧
    (twistedArrowOrdinal.map f).toOrderHom
        (twistedArrowOrdinalOrderIso d (toLex (Sum.inr (OrderDual.toDual i)))) =
      twistedArrowOrdinalOrderIso d' (toLex (Sum.inr (OrderDual.toDual (f.toOrderHom i)))) := by
  constructor
  · rw [twistedArrowOrdinalOrderIso_inl, twistedArrowOrdinalOrderIso_inl]
    have h : AugmentedSimplexCategory.inl' d d ≫ twistedArrowOrdinal.map f =
        f ≫ AugmentedSimplexCategory.inl' d' d' :=
      AugmentedSimplexCategory.inl_comp_tensorHom
        (x₁ := .of d) (y₁ := .of d') (x₂ := .of d) (y₂ := .of d') f (SimplexCategory.rev.map f)
    exact congrArg (fun g : d ⟶ twistedArrowOrdinal.obj d' ↦ g.toOrderHom i) h
  · rw [twistedArrowOrdinalOrderIso_inr, twistedArrowOrdinalOrderIso_inr]
    have h : AugmentedSimplexCategory.inr' d d ≫ twistedArrowOrdinal.map f =
        SimplexCategory.rev.map f ≫ AugmentedSimplexCategory.inr' d' d' :=
      AugmentedSimplexCategory.inr_comp_tensorHom
        (x₁ := .of d) (y₁ := .of d') (x₂ := .of d) (y₂ := .of d') f (SimplexCategory.rev.map f)
    have h' := congrArg (fun g : d ⟶ twistedArrowOrdinal.obj d' ↦ g.toOrderHom i.rev) h
    simpa [SimplexCategory.rev_map_apply, Fin.rev_rev] using h'

/-- `twistedArrowOrdinal` is the unique endofunctor of `SimplexCategory` sending each ordinal `I`
naturally to `I ⋆ Iᵒᵖ`. -/
theorem eq_twistedArrowOrdinal_iff (Q : SimplexCategory ⥤ SimplexCategory) :
    (∃ e : ∀ d : SimplexCategory,
        (Fin (d.len + 1) ⊕ₗ (Fin (d.len + 1))ᵒᵈ) ≃o Fin ((Q.obj d).len + 1),
      ∀ (d d' : SimplexCategory) (f : d ⟶ d') (i : Fin (d.len + 1)),
        (Q.map f).toOrderHom (e d (toLex (Sum.inl i))) =
          e d' (toLex (Sum.inl (f.toOrderHom i))) ∧
        (Q.map f).toOrderHom (e d (toLex (Sum.inr (OrderDual.toDual i)))) =
          e d' (toLex (Sum.inr (OrderDual.toDual (f.toOrderHom i))))) ↔
      Q = twistedArrowOrdinal := by
  constructor
  · rintro ⟨e, he⟩
    have hobj : ∀ d : SimplexCategory, Q.obj d = twistedArrowOrdinal.obj d := by
      intro d
      have hcard := Fintype.card_congr ((e d).symm.trans (twistedArrowOrdinalOrderIso d)).toEquiv
      simp only [Fintype.card_fin] at hcard
      cases hq : Q.obj d with
      | mk m =>
        cases ht : twistedArrowOrdinal.obj d with
        | mk n =>
          simp only [hq, ht, SimplexCategory.len_mk] at hcard
          exact congrArg SimplexCategory.mk (by omega)
    have hval : ∀ (d : SimplexCategory) (x : Fin (d.len + 1) ⊕ₗ (Fin (d.len + 1))ᵒᵈ),
        (e d x).1 = (twistedArrowOrdinalOrderIso d x).1 := by
      intro d x
      let φ : Fin ((twistedArrowOrdinal.obj d).len + 1) ≃o
          Fin ((twistedArrowOrdinal.obj d).len + 1) :=
        ((twistedArrowOrdinalOrderIso d).symm.trans (e d)).trans
          (Fin.castOrderIso (congrArg (fun t ↦ t.len + 1) (hobj d)))
      have hφ := fin_orderIso_self_eq φ (twistedArrowOrdinalOrderIso d x)
      simpa [φ] using congrArg Fin.val hφ
    refine CategoryTheory.Functor.ext hobj fun d d' f ↦ ?_
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    apply Fin.ext
    set x := (e d).symm k
    have hk : k = e d x := ((e d).apply_symm_apply k).symm
    rw [hk]
    have hcast :
        ((eqToHom (hobj d) ≫ twistedArrowOrdinal.map f ≫ eqToHom (hobj d').symm).toOrderHom
          (e d x)).1 =
        ((twistedArrowOrdinal.map f).toOrderHom (twistedArrowOrdinalOrderIso d x)).1 := by
      have harg : Fin.cast (congrArg (fun t ↦ t.len + 1) (hobj d)) (e d x) =
          twistedArrowOrdinalOrderIso d x :=
        Fin.ext (hval d x)
      simp [SimplexCategory.eqToHom_toOrderHom, harg]
    rw [hcast]
    rw [← toLex.apply_symm_apply x]
    rcases toLex.symm x with i | j
    · rw [(he d d' f i).1, (twistedArrowOrdinalOrderIso_naturality d d' f i).1, hval]
    · obtain ⟨i, rfl⟩ := OrderDual.toDual.surjective j
      rw [(he d d' f i).2, (twistedArrowOrdinalOrderIso_naturality d d' f i).2, hval]
  · rintro rfl
    exact ⟨twistedArrowOrdinalOrderIso, twistedArrowOrdinalOrderIso_naturality⟩

/-- On objects, `twistedArrowOrdinal` sends `⦋n⦌` to `⦋2n + 1⦌`. -/
theorem twistedArrowOrdinal_obj (n : ℕ) :
    twistedArrowOrdinal.obj ⦋n⦌ = ⦋2 * n + 1⦌ :=
  congrArg SimplexCategory.mk (by change n + n + 1 = 2 * n + 1; omega)

/-- The vertices of `twistedArrow X` correspond bijectively to the edges of `X`. -/
theorem bijective_twistedArrow_edge (X : SSet.{u}) :
    Function.Bijective (fun f : Σ x y : X _⦋0⦌, SSet.Edge x y ↦
      (f.2.2.edge : (twistedArrow X) _⦋0⦌)) := by
  constructor
  · rintro ⟨x₁, y₁, ⟨e₁, hs₁, ht₁⟩⟩ ⟨x₂, y₂, ⟨e₂, hs₂, ht₂⟩⟩ h
    dsimp at h
    subst h
    subst hs₁
    subst hs₂
    subst ht₁
    subst ht₂
    rfl
  · intro e
    exact ⟨⟨X.map (SimplexCategory.δ 1).op e, X.map (SimplexCategory.δ 0).op e, ⟨e, rfl, rfl⟩⟩,
      rfl⟩

/-- The image of the `i`-th vertex inclusion `⦋0⦌ ⟶ ⦋n⦌` under `twistedArrowOrdinal` is the edge
from `i` to `2n + 1 - i` in `⦋2n + 1⦌`. -/
theorem twistedArrowOrdinal_map_const (n : ℕ) (i : Fin (n + 1)) :
    twistedArrowOrdinal.map (⦋0⦌.const ⦋n⦌ i) =
      SimplexCategory.mkOfLe (n := n + n + 1) ⟨i, by omega⟩ ⟨n + n + 1 - i, by omega⟩
        (Fin.mk_le_mk.2 (by omega)) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  fin_cases k
  · have h0 : (0 : Fin 2) = twistedArrowOrdinalOrderIso ⦋0⦌ (toLex (Sum.inl 0)) := rfl
    change (twistedArrowOrdinal.map (⦋0⦌.const ⦋n⦌ i)).toOrderHom 0 = _
    rw [h0, (twistedArrowOrdinalOrderIso_naturality ⦋0⦌ ⦋n⦌ (⦋0⦌.const ⦋n⦌ i) 0).1]
    rfl
  · have h1 : (1 : Fin 2) =
        twistedArrowOrdinalOrderIso ⦋0⦌ (toLex (Sum.inr (OrderDual.toDual 0))) := rfl
    change (twistedArrowOrdinal.map (⦋0⦌.const ⦋n⦌ i)).toOrderHom 1 = _
    rw [h1, (twistedArrowOrdinalOrderIso_naturality ⦋0⦌ ⦋n⦌ (⦋0⦌.const ⦋n⦌ i) 0).2]
    rfl

/-- Vertex `i` of an `n`-simplex `s` in `twistedArrow X` is the edge of `s` from vertex `i` to
vertex `2n + 1 - i`. -/
theorem twistedArrow_map_const (X : SSet.{u}) (n : ℕ) (s : (twistedArrow X) _⦋n⦌)
    (i : Fin (n + 1)) :
    (twistedArrow X).map (⦋0⦌.const ⦋n⦌ i).op s =
      X.map (SimplexCategory.mkOfLe (n := n + n + 1) ⟨i, by omega⟩ ⟨n + n + 1 - i, by omega⟩
        (Fin.mk_le_mk.2 (by omega))).op s := by
  change X.map (twistedArrowOrdinal.map (⦋0⦌.const ⦋n⦌ i)).op s = _
  rw [twistedArrowOrdinal_map_const]

end HigherAlgebra.Quasicategories
