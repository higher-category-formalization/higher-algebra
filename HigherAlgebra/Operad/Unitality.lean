module

public import HigherAlgebra.Operad.MultimorphismSpace
public import LeanFormalizations.Quasicategories.WeakContractibility

/-!
# Unitality of an ∞-operad

An empty sum has no projection data. The independence of multimorphism
spaces under change of sum therefore lets us test unitality with any
single vertex over the zero arity.
-/

open CategoryTheory HigherAlgebra.Quasicategory Opposite SSet
open LeanFormalizations.Quasicategories (IsWeaklyContractible
  isIso_toKanHomotopyCategory_map_iff_of_kan
  isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- Weak contractibility of the space of operations with fixed inputs and
output is independent of the sum chosen to represent the inputs. -/
public theorem IsDirectSum.isWeaklyContractible_multimorphismSpace_iff
    {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
    (h₂ : HasSegalMappingSpaces p) {N : FinitePointed.{u}}
    {z : ULift.{u} (Fin N.arity) → X _⦋0⦌} {s t : X _⦋0⦌}
    {e : ∀ i, Edge s (z i)} {f : ∀ i, Edge t (z i)}
    (hs : IsDirectSum p z s e) (ht : IsDirectSum p z t f) (y : X _⦋0⦌) :
    IsWeaklyContractible (multimorphismSpace p N s y : SSet.{u}) ↔
      IsWeaklyContractible (multimorphismSpace p N t y : SSet.{u}) := by
  obtain ⟨φ, hφ, _⟩ := hs.exists_multimorphismSpace_equivalence h₂ ht y
  exact isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map φ
    ((isIso_toKanHomotopyCategory_map_iff_of_kan φ).mpr hφ)

/-- An empty sum exists. For any such sum, contractibility of its nullary
operation spaces is equivalent to contractibility of the mapping spaces
over the unique map from ⟨0⟩ to ⟨1⟩ for every empty sum and every color. -/
public theorem unitalInfinityOperad (X : SSet.{u}) [X.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) (_ : HasInertLifts p)
    (h₂ : HasSegalMappingSpaces p) (h₃ : HasSegalObjects p) :
    let N := FinitePointed.obj.{u} 0
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    (∃ s, over s N) ∧
    ∀ s, over s N →
      ((∀ y, over y (FinitePointed.obj 1) →
          IsWeaklyContractible (multimorphismSpace p N s y : SSet.{u})) ↔
        ∀ t, over t N → ∀ y, over y (FinitePointed.obj 1) →
          IsWeaklyContractible (mappingSpaceOver p t y (FinitePointed.allToOne N) : SSet.{u})) := by
  intro N over
  let z : ULift.{u} (Fin N.arity) → X _⦋0⦌ := fun i => Fin.elim0 i.down
  obtain ⟨a, _, ha, _⟩ := h₃ N z (fun i => Fin.elim0 i.down)
  refine ⟨⟨a, ha⟩, fun s hs => ⟨?_, ?_⟩⟩
  · intro h t ht y hy
    let e (x : X _⦋0⦌) (i) : Edge x (z i) := Fin.elim0 i.down
    have hsum (x) (hx : over x N) : IsDirectSum p z x (e x) :=
      ⟨hx, fun i => Fin.elim0 i.down⟩
    rw [← multimorphismSpace_eq]
    exact ((hsum s hs).isWeaklyContractible_multimorphismSpace_iff h₂ (hsum t ht) y).mp (h y hy)
  · intro h y hy
    rw [multimorphismSpace_eq]
    exact h s hs y hy

end HigherAlgebra.Operad
