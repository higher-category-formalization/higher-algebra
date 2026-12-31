module

public import HASpec.Ch04.S03.S02.I002

@[expose] public section

open CategoryTheory HigherAlgebra Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (IsCocartesianEdge)
open HASpec.Bimodules
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 4.3.2.5 (p. 542). Let `q : O ⟶ BM⊗` be a fibration of ∞-operads.
Then:
1. The induced map `p : LMod(C_m)⊗ ⟶ RM⊗` is a fibration of ∞-operads (and `LMod(C_m)⊗` is a
   quasicategory).
2. An edge `α` in `LMod(C_m)⊗` is inert if and only if `p(α)` is inert in `RM⊗` and, for every
   object `X ∈ LM` (`X.base = ⟨1⟩`, i.e., `X = a` or `X = m`), the image `α(X)` is inert in `O`.
3. If `q` is a coCartesian fibration of ∞-operads, then `p` is a coCartesian fibration of
   ∞-operads.
4. If `q` is a coCartesian fibration of ∞-operads, then an edge `α` in `LMod(C_m)⊗` is
   `p`-coCartesian if and only if, for every `X ∈ LM`, `α(X)` is `q`-coCartesian in `O`. -/
def leftModuleOperadFibration : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ BM.{u}),
    isOperadFibration bmMap q →
      (∃ (_ : (LModTensor q : SSet.{u}).Quasicategory),
        isOperadFibration rmMap (lModTensorProj q)) ∧
      (∀ α : (Δ[1] : SSet.{u}) ⟶ (LModTensor q : SSet.{u}),
        inertEdge (lModTensorProj q ≫ rmMap) α ↔
          inertEdge rmMap (α ≫ lModTensorProj q) ∧
          ∀ X : LMObj.{u}, X.base = FinitePointed.obj 1 →
            inertEdge (q ≫ bmMap)
              (lift (SSet.const (nerveEquiv.symm X)) α ≫ lModTensorEval q)) ∧
      (isOperadCocartesianFibration bmMap q →
        (∃ (_ : (LModTensor q : SSet.{u}).Quasicategory),
          isOperadCocartesianFibration rmMap (lModTensorProj q)) ∧
        (∀ α : (Δ[1] : SSet.{u}) ⟶ (LModTensor q : SSet.{u}),
          IsCocartesianEdge (lModTensorProj q) α ↔
            ∀ X : LMObj.{u}, X.base = FinitePointed.obj 1 →
              IsCocartesianEdge q
                (lift (SSet.const (nerveEquiv.symm X)) α ≫ lModTensorEval q)))

end HASpec
