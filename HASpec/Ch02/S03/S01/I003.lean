module

public import HigherAlgebra.FinitePointed.Defs
public import LeanFormalizations.Quasicategories.WeakContractibility
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory HigherAlgebra Opposite SSet
open LeanFormalizations.Quasicategories (IsWeaklyContractible rightMappingSpace
  rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Example 2.3.1.3, p. 244. The commutative ∞-operad and E₀ are unital.
The trivial ∞-operad is not. For each color `y`, the operation space from the empty family is
the part of the mapping space from a vertex over ⟨0⟩ to `y` over the unique map ⟨0⟩ → ⟨1⟩.
All choices of the empty sum are tested. As in Definition 2.3.1.1 and Warning 2.3.1.2, this
tests nullary operations. Identities belong to the unary operation spaces.

The three ∞-operads are those of Examples 2.1.1.18–20. The two wide subcategories use,
respectively, at most one and exactly one preimage for each ordinary target element. -/
def unitalOperadExamples : Prop :=
  let nullary : FinitePointed.obj.{u} 0 ⟶ FinitePointed.obj 1 :=
    ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let unital (X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    ∀ (x y : X _⦋0⦌), p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsWeaklyContractible (mapOver x y nullary : SSet.{u})
  let sparse : MorphismProperty FinitePointed.{u} := fun M N f ↦
    ∀ (i : ULift.{u} (Fin N.arity)) (x y : Option (ULift.{u} (Fin M.arity))),
      f.toFun x = some i → f.toFun y = some i → x = y
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let trivialMaps : MorphismProperty FinitePointed.{u} := fun _ _ f ↦ inert f
  unital FinitePointed.nerve (𝟙 _) ∧
    (∃ _ : sparse.IsMultiplicative,
      unital (nerve (WideSubcategory sparse)) (nerveMap (wideSubcategoryInclusion sparse))) ∧
    ∃ _ : trivialMaps.IsMultiplicative,
      ¬ unital (nerve (WideSubcategory trivialMaps))
        (nerveMap (wideSubcategoryInclusion trivialMaps))

end HASpec
