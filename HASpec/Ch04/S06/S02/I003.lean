module

public import HASpec.Ch04.S06.S02.I001

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HASpec

open BimoduleSpec

/-- Higher Algebra, Definition 4.6.2.3 (September 18, 2017, p. 622).

Let `C` be a monoidal ∞-category which admits geometric realizations and for which the tensor
product `⊗ : C × C ⟶ C` preserves geometric realizations. Let `A, B ∈ Alg(C)`,
`X ∈ _A BMod_B(C)`, `Y ∈ _B BMod_A(C)`, and let `c : B ⟶ Y ⊗_A X` be a morphism in
`_B BMod_B(C)`. The morphism `c` *exhibits `X` as the right dual of `Y`*, or *exhibits `Y` as the
left dual of `X`*, if the equivalent conditions of Proposition 4.6.2.1 are satisfied (encoded via
condition (1) there). (Note: the September 2017 PDF contains minor typographical slips in
Definition 4.6.2.3: omitting "in" before `_B BMod_B(C)` in the sentence defining left
dualizability, and printing `_A BMod_A(C)` instead of `_B BMod_B(C)` and omitting "is" before
"right dualizable" in the sentence defining right dualizability; the well-typed category is
`_B BMod_B(C)` as in Proposition 4.6.2.1.) `X ∈ _A BMod_B(C)` is *left dualizable* if there exist
`Y ∈ _B BMod_A(C)` and `c : B ⟶ Y ⊗_A X` exhibiting `Y` as a left dual of `X`; `Y ∈ _B BMod_A(C)`
is *right dualizable* if there exist `X ∈ _A BMod_B(C)` and `c : B ⟶ Y ⊗_A X` exhibiting `X` as a
right dual of `Y`.

The printed definition makes no assertion. The definition itself is `ExhibitsDuality`,
`IsLeftDualizable` and `IsRightDualizable`. The three clauses below are consequences that this file
adds; they are not part of the printed text. Clause 1 is HA Example 4.6.2.15 (see also
Notation 4.6.2.16), and clause 2 follows from HA Remark 4.6.2.11. The equivalences in clause 2 are not
claimed to be compatible with `c` and `c'`. The added clauses are:
1. Non-vacuity / canonical instance: for every `A ∈ Alg(C)`, the regular `A`-`A`-bimodule `A`
   is both left dualizable and right dualizable.
2. Uniqueness of left and right duals up to equivalence (justifying the definite article "*the*
   left/right dual"): if `c : B ⟶ Y ⊗_A X` and `c' : B ⟶ Y' ⊗_A X` both exhibit left duals of
   `X`, then `Y ≃ Y'` in `_B BMod_A(C)`; dually, if `c : B ⟶ Y ⊗_A X` and `c' : B ⟶ Y ⊗_A X'`
   both exhibit right duals of `Y`, then `X ≃ X'` in `_A BMod_B(C)`.
3. Equivalence invariance: `IsLeftDualizable` and `IsRightDualizable` are invariant under
   equivalences in `_A BMod_B(C)` and `_B BMod_A(C)`, respectively.

In `ExhibitsDuality p X Y regA regB YX w c` the witness `w : TensorWitness p Y X YX` that exhibits
`YX` as `Y ⊗_A X` is a parameter, so the predicate concerns `c` itself and not only `c` up to an
automorphism of `Y ⊗_A X`. For regular bimodules `regA`, `regB` and a fixed witness the predicate
is condition (1) of Proposition 4.6.2.1 by definition, and its equivalence with conditions (2) and
(3) for the same witness is literally the statement of Proposition 4.6.2.1
(`bimoduleDualityEquiv`). It is therefore not repeated here.

The bimodule ∞-category `ABModB p A B` is a strict fibre and is empty unless `A` and `B` have
equal values at `⟨0⟩`, so for other pairs `(A, B)` the statement says nothing. Nothing is lost up
to equivalence, because the fibre of `C⊗` over `⟨0⟩` is contractible. -/
def dualizableBimodules : Prop :=
  ∀ (CTens : SSet.{u}) [CTens.Quasicategory] (p : CTens ⟶ AssocNerve.{u}),
    isOperadCocartesianFibration assocMap p →
    let C := pullback p pt1
    AdmitsGeoReal C →
    (∃ T : C ⊗ C ⟶ C, isBinaryTensor p T ∧ PreservesGeoReal T) →
    -- Clause 1: Regular bimodule A ∈ _A BMod_A(C) is both left and right dualizable
    (∀ (A : (AlgC p) _⦋0⦌) (regA : (ABModB p A A) _⦋0⦌),
      isRegBimod p ((incBMod p A A).app (op ⦋0⦌) regA) A →
      IsLeftDualizable p regA ∧ IsRightDualizable p regA) ∧
    -- Clause 2: Uniqueness of left and right duals up to equivalence
    (∀ (A B : (AlgC p) _⦋0⦌) (X : (ABModB p A B) _⦋0⦌) (Y Y' : (ABModB p B A) _⦋0⦌)
      (regA regA' : (ABModB p A A) _⦋0⦌) (regB regB' : (ABModB p B B) _⦋0⦌)
      (YX Y'X : (ABModB p B B) _⦋0⦌) (w : TensorWitness p Y X YX) (w' : TensorWitness p Y' X Y'X)
      (c : Edge regB YX) (c' : Edge regB' Y'X),
      ExhibitsDuality p X Y regA regB YX w c →
      ExhibitsDuality p X Y' regA' regB' Y'X w' c' →
      ∃ f : Edge Y Y', IsIso (homMk f)) ∧
    (∀ (A B : (AlgC p) _⦋0⦌) (X X' : (ABModB p A B) _⦋0⦌) (Y : (ABModB p B A) _⦋0⦌)
      (regA regA' : (ABModB p A A) _⦋0⦌) (regB regB' : (ABModB p B B) _⦋0⦌)
      (YX YX' : (ABModB p B B) _⦋0⦌) (w : TensorWitness p Y X YX) (w' : TensorWitness p Y X' YX')
      (c : Edge regB YX) (c' : Edge regB' YX'),
      ExhibitsDuality p X Y regA regB YX w c →
      ExhibitsDuality p X' Y regA' regB' YX' w' c' →
      ∃ f : Edge X X', IsIso (homMk f)) ∧
    -- Clause 3: Equivalence invariance of left and right dualizability
    (∀ (A B : (AlgC p) _⦋0⦌) (X X' : (ABModB p A B) _⦋0⦌) (f : Edge X X'),
      IsIso (homMk f) → (IsLeftDualizable p X ↔ IsLeftDualizable p X')) ∧
    (∀ (A B : (AlgC p) _⦋0⦌) (Y Y' : (ABModB p B A) _⦋0⦌) (f : Edge Y Y'),
      IsIso (homMk f) → (IsRightDualizable p Y ↔ IsRightDualizable p Y'))

end HASpec
