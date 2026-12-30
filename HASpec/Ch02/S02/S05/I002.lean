module

public import HigherAlgebra.FinitePointed.Defs
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory HigherAlgebra

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.2.5.2, p. 220. The lexicographic smash of Notation 2.2.5.1
makes finite pointed sets a strict monoidal category. The two ternary functors agree after
rebracketing the input category, and smashing with ⟨1⟩ on either side gives the identity
functor. These are equalities on both objects and arrows.

Its nerve is a simplicial monoid. In each degree multiply two chains pointwise by smash,
with the constant chain at ⟨1⟩ as unit. Every simplicial operator preserves both. -/
def strictSmashSimplicialMonoid : Prop :=
  let pair {m n : ℕ} (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)) :
      ULift.{u} (Fin (m * n)) := ⟨finProdFinEquiv (i.down, j.down)⟩
  ∀ (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity)),
    (∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
      (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity)),
      let k := eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom (h M' N')
      k.toFun (some (pair i j)) =
        ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map (pair a))) →
    let unit := (Functor.const FinitePointed.{u}).obj (FinitePointed.obj.{u} 1)
    let X := FinitePointed.nerve.{u}
    let one (n : SimplexCategoryᵒᵖ) : X.obj n :=
      (Functor.const (Fin (n.unop.len + 1))).obj (FinitePointed.obj 1)
    let mul (n : SimplexCategoryᵒᵖ) (x y : X.obj n) : X.obj n := Functor.prod' x y ⋙ F
    F.prod (𝟭 _) ⋙ F = prod.associator _ _ _ ⋙ (𝟭 _).prod F ⋙ F ∧
      unit.prod' (𝟭 _) ⋙ F = 𝟭 _ ∧ (𝟭 _).prod' unit ⋙ F = 𝟭 _ ∧
      (∀ (n : SimplexCategoryᵒᵖ) (x y z : X.obj n),
        mul n (mul n x y) z = mul n x (mul n y z)) ∧
      (∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n), mul n (one n) x = x ∧ mul n x (one n) = x) ∧
      ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n),
        X.map θ (one m) = one n ∧
        ∀ x y, X.map θ (mul m x y) = mul n (X.map θ x) (X.map θ y)

end HASpec
