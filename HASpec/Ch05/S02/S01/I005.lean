module

public import LeanFormalizations.Quasicategories.LeftRightFibrations

open CategoryTheory Limits
open LeanFormalizations.Quasicategories (rightFibrations)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 5.2.1.5 (p. 807). A pairing consists of ∞-categories `C` and `D` and
a right fibration `p : M ⟶ C × D` of ∞-categories.

`Pairing p` lists the printed conditions. The simplicial sets `C`, `D` and `M` are ∞-categories,
and `p` is a right fibration. The last condition is written out with the two components of `p`, as
in the definition of right fibrations in Higher Topos Theory. Let `0 < i ≤ n + 1`. Given a horn
`Λ[n + 1, i]` in `M` and extensions of its two images to simplices of `C` and `D`, there is a
simplex of `M` which extends the horn and has these two images.

1. `Pairing p` holds exactly when `C` and `D` are ∞-categories and `p` is in the library's class
   `rightFibrations`. In particular it is automatic that `M` is an ∞-category.
2. The target `C × D` of a pairing is an ∞-category. So `p` is a map of ∞-categories. -/
@[expose] public def HASpec.pairingOfCategories : Prop :=
  let Pairing {C D M : SSet.{u}} (p : M ⟶ C ⨯ D) : Prop :=
    C.Quasicategory ∧ D.Quasicategory ∧ M.Quasicategory ∧
    ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i →
      ∀ (h : (Λ[n + 1, i] : SSet.{u}) ⟶ M) (c : Δ[n + 1] ⟶ C) (d : Δ[n + 1] ⟶ D),
        Λ[n + 1, i].ι ≫ c = h ≫ p ≫ prod.fst → Λ[n + 1, i].ι ≫ d = h ≫ p ≫ prod.snd →
          ∃ s : Δ[n + 1] ⟶ M, Λ[n + 1, i].ι ≫ s = h ∧ s ≫ p ≫ prod.fst = c ∧
            s ≫ p ≫ prod.snd = d
  ∀ (C D M : SSet.{u}) (p : M ⟶ C ⨯ D),
    (Pairing p ↔ C.Quasicategory ∧ D.Quasicategory ∧ rightFibrations p) ∧
    (Pairing p → (C ⨯ D).Quasicategory)
