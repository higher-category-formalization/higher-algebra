module

public import HigherToposTheory.Chapter2.InitialFinalObjects
public import LeanFormalizations.Quasicategories.TwistedArrow

open CategoryTheory Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (twistedArrow twistedArrowProjection)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 5.2.1.10 (pp. 807–808). Let `X` be an ∞-category. The pairing
`twistedArrowProjection X` from the twisted arrows of `X` to `X × Xᵒᵖ` is left and right
representable. A twisted arrow is left universal, or right universal, exactly when it is an
equivalence as a morphism of `X`.

`Universal q m` and `Representable q` are the notions of 5.2.1.8, for the first component `q` of the
pairing in the left version and for the second component in the right version. `Universal q m` says
that `m` is a final object of the fiber of `q` through `m`. `Representable q` says that each object
of the target is the image of a universal object.

The vertices of `twistedArrow X` are the edges `e : x ⟶ y` of `X`, as in 5.2.1.1. The edge is an
equivalence when its class in the homotopy category of `X` is an isomorphism. This is the printed
condition (c). -/
@[expose] public def HASpec.twistedArrowsRepresentable : Prop :=
  let Universal {M B : SSet.{u}} (q : M ⟶ B) (m : M _⦋0⦌) : Prop :=
    ∃ z : (pullback q (SSet.const (q.app (op ⦋0⦌) m) : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌,
      (pullback.fst q (SSet.const (q.app (op ⦋0⦌) m) : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌) z = m ∧
        SimplicialMap.IsHFinal z
  let Representable {M B : SSet.{u}} (q : M ⟶ B) : Prop :=
    ∀ b : B _⦋0⦌, ∃ m : M _⦋0⦌, q.app (op ⦋0⦌) m = b ∧ Universal q m
  ∀ (X : SSet.{u}) [X.Quasicategory],
    (Representable (twistedArrowProjection X ≫ prod.fst) ∧
      Representable (twistedArrowProjection X ≫ prod.snd)) ∧
    ∀ (x y : X _⦋0⦌) (e : SSet.Edge x y),
      let m : (twistedArrow X) _⦋0⦌ := e.edge
      List.TFAE [Universal (twistedArrowProjection X ≫ prod.fst) m,
        Universal (twistedArrowProjection X ≫ prod.snd) m,
        IsIso (SSet.HomotopyCategory.homMk e)]
