module

public import LeanFormalizations.Quasicategories.TwistedArrow

open CategoryTheory Limits Opposite
open LeanFormalizations.Quasicategories (rightFibrations twistedArrow twistedArrowProjection)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 5.2.1.3 (p. 805). For an ∞-category `X` the canonical map `λ` from
the twisted arrows of `X` to `X × Xᵒᵖ` is a right fibration, and the twisted arrows form an
∞-category.

`twistedArrow X` is the simplicial set of 5.2.1.1. Its `n`-simplices are the simplices of `X` on
the ordered set `[n] ⋆ [n]ᵒᵖ`, which is `{0, ..., 2n + 1}`. The canonical map restricts such a
simplex to the two parts. `Canonical p` says this for a map `p`. The first component of `p s` is the
restriction of `s` along `a : i ↦ i`. The second component is the restriction of `s` along
`b : i ↦ n + 1 + i`. An `n`-simplex of `X.op` is an `n`-simplex of `X` with the reversed operators,
so the vertex `i` of the second component in `X.op` is the vertex `2n + 1 - i` of `s`.

1. For every simplicial set there is exactly one such map, the library's `twistedArrowProjection`.
2. If `X` is an ∞-category, this map is a right fibration. The class `rightFibrations` consists of
   the maps with the right lifting property for the horns `Λ[n, i]` with `0 < i ≤ n`.
3. If `X` is an ∞-category, so is `twistedArrow X`. -/
@[expose] public def HASpec.twistedArrowsRightFibration : Prop :=
  let Canonical {X : SSet.{u}} (p : twistedArrow X ⟶ X ⨯ X.op) : Prop :=
    ∀ (n : ℕ) (a b : ⦋n⦌ ⟶ ⦋n + n + 1⦌),
      (∀ i, (a.toOrderHom i : ℕ) = i) → (∀ i, (b.toOrderHom i : ℕ) = n + 1 + i) →
      ∀ s : (twistedArrow X) _⦋n⦌,
        (p ≫ prod.fst).app (op ⦋n⦌) s = X.map a.op s ∧
        SSet.opObjEquiv ((p ≫ prod.snd).app (op ⦋n⦌) s) = X.map b.op s
  (∀ (X : SSet.{u}) (p : twistedArrow X ⟶ X ⨯ X.op),
    Canonical p ↔ p = twistedArrowProjection X) ∧
  ∀ (X : SSet.{u}) [X.Quasicategory],
    rightFibrations (twistedArrowProjection X) ∧ (twistedArrow X).Quasicategory
