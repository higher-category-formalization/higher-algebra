module

public import HigherAlgebra.FinitePointed.Defs
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory HigherAlgebra

universe u

namespace HASpec

/-- Higher Algebra, Notation 2.2.5.1, p. 219. The smash functor multiplies arities and
acts on ordered pairs of ordinary inputs. If either factor lands at the basepoint,
the pair maps to the basepoint. Pointedness already specifies the action on the basepoint.

The source numbers inputs from one. In zero-based coordinates the entry at row `i` and
column `j` has index `j + n * i` in a grid of width `n`. Thus the source and target use
their respective second arities. The transport along `h` compares arrows in the specified
skeletal pointed sets. -/
def lexicographicSmashFunctor : Prop :=
  let pair {m n : ℕ} (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)) :
      ULift.{u} (Fin (m * n)) := ⟨finProdFinEquiv (i.down, j.down)⟩
  ∃ (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity)),
    ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
      (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity)),
      let k := eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom (h M' N')
      k.toFun (some (pair i j)) =
        ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map (pair a))

end HASpec
