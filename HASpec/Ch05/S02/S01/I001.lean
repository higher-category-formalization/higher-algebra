module

public import LeanFormalizations.Quasicategories.TwistedArrow

open CategoryTheory Opposite
open LeanFormalizations.Quasicategories (twistedArrow twistedArrowOrdinal)
open scoped Simplicial

universe u v

/-- Higher Algebra, Construction 5.2.1.1 (p. 804). The simplicial set of twisted arrows of `X` has
as `n`-simplices the simplices of `X` of dimension `2n + 1`. The statement compares the library
definitions `twistedArrowOrdinal` and `twistedArrow` with the printed construction.

1. For linearly ordered sets `I` and `J`, Mathlib's order on `I ⊕ₗ J` is the only linear order on
   the disjoint union which restricts to the orders of `I` and `J` and puts `I` before `J`. So
   `I ⊕ₗ J` is the printed `I ⋆ J`, and `Iᵒᵈ` is the printed `Iᵒᵖ`.
2. The simplex category is equivalent to the category of nonempty finite linearly ordered sets, by
   the functor that sends `⦋n⦌` to `{0, ..., n}`.
3. The functor `Q = twistedArrowOrdinal` is the functor `I ↦ I ⋆ Iᵒᵖ`. This means that there are
   isomorphisms of ordered sets from `I ⋆ Iᵒᵖ` to `Q I` which carry the map given by `f` on both
   parts to `Q f`. It is the only functor on the simplex category with this property.
4. The value of `Q` at `⦋n⦌` is `⦋2n + 1⦌`.
5. The simplicial set `twistedArrow X` is the composite of `Q` with `X`.
6. The vertices of `twistedArrow X` are the edges `f : x ⟶ y` of `X`.
7. This describes the printed diagram. Let `s` be an `n`-simplex of `twistedArrow X`. The printed
   `C i` and `D i` are the vertices `i` and `2n + 1 - i` of the simplex `s` of `X`. The vertex `i`
   of `s` in `twistedArrow X` is the edge of `s` from `C i` to `D i`.

The source states 6 and 7 for an ∞-category, but they hold for all simplicial sets. -/
@[expose] public def HASpec.twistedArrows : Prop :=
  (∀ (I J : Type v) [LinearOrder I] [LinearOrder J] (L : LinearOrder (I ⊕ₗ J)),
    ((∀ i i' : I, L.le (toLex (Sum.inl i)) (toLex (Sum.inl i')) ↔ i ≤ i') ∧
      (∀ j j' : J, L.le (toLex (Sum.inr j)) (toLex (Sum.inr j')) ↔ j ≤ j') ∧
      ∀ (i : I) (j : J), L.le (toLex (Sum.inl i)) (toLex (Sum.inr j))) ↔
        L = Sum.Lex.linearOrder) ∧
  SimplexCategory.skeletalFunctor.IsEquivalence ∧
  (∀ Q : SimplexCategory ⥤ SimplexCategory,
    (∃ e : ∀ d : SimplexCategory,
        (Fin (d.len + 1) ⊕ₗ (Fin (d.len + 1))ᵒᵈ) ≃o Fin ((Q.obj d).len + 1),
      ∀ (d d' : SimplexCategory) (f : d ⟶ d') (i : Fin (d.len + 1)),
        (Q.map f).toOrderHom (e d (toLex (Sum.inl i))) =
          e d' (toLex (Sum.inl (f.toOrderHom i))) ∧
        (Q.map f).toOrderHom (e d (toLex (Sum.inr (OrderDual.toDual i)))) =
          e d' (toLex (Sum.inr (OrderDual.toDual (f.toOrderHom i))))) ↔
      Q = twistedArrowOrdinal) ∧
  (∀ n : ℕ, twistedArrowOrdinal.obj ⦋n⦌ = ⦋2 * n + 1⦌) ∧
  ∀ X : SSet.{u},
    twistedArrow X = twistedArrowOrdinal.op ⋙ X ∧
    Function.Bijective (fun f : Σ x y : X _⦋0⦌, SSet.Edge x y ↦
      (f.2.2.edge : (twistedArrow X) _⦋0⦌)) ∧
    ∀ (n : ℕ) (s : (twistedArrow X) _⦋n⦌) (i : Fin (n + 1)),
      (twistedArrow X).map (⦋0⦌.const ⦋n⦌ i).op s =
        X.map (SimplexCategory.mkOfLe (n := n + n + 1) ⟨i, by omega⟩ ⟨n + n + 1 - i, by omega⟩
          (Fin.mk_le_mk.2 (by omega))).op s
