module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.WeakHomotopyEquivalences
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open CategoryTheory HigherAlgebra HigherToposTheory

universe u

namespace HASpec

/-- Higher Algebra, Proposition 5.1.1.4. Let `k ≥ 0`. For every pair of integers `m, n ≥ 0`, the
projection map of topological spaces
`Map_{^t E_k^⊗}(⟨m⟩, ⟨n⟩) → Hom_{Fin_*}(⟨m⟩, ⟨n⟩)`
is `(k - 1)`-connective.

Here `Map_{^t E_k^⊗}(⟨m⟩, ⟨n⟩)` is the hom space of the little `k`-cubes topological category
`^t E_k^⊗` (Definition 5.1.0.2), given as the disjoint union over `α : ⟨m⟩ → ⟨n⟩` in `Fin_*` of
the product over `j ∈ ⟨n⟩°` of the spaces `Rect(□^k × α⁻¹{j}, □^k)` of rectilinear embeddings
(Definition 5.1.0.1). The target `Hom_{Fin_*}(⟨m⟩, ⟨n⟩)` carries the discrete topology.

A continuous map `f : X → Y` of topological spaces is `d`-connective (HTT Definition 6.5.1.10):
vacuously for `d < 0`; surjective on `π₀` for `d = 0`; and for `d ≥ 1`, bijective on `π₀`,
bijective on `π_{j+1}(-, x)` for every `x ∈ X` and `j + 1 < d`, and surjective on `π_d(-, x)`
for every `x ∈ X`. -/
def littleCubesMapConnective : Prop :=
  let Cube (k : ℕ) : Type := Fin k → Set.Ioo (-1 : ℝ) 1
  let Rect (k : ℕ) (S : Type u) : Type u :=
    { c : S → Fin k → ℝ × ℝ //
      (∀ s i, 0 < (c s i).1 ∧ -1 ≤ (c s i).2 - (c s i).1 ∧ (c s i).2 + (c s i).1 ≤ 1) ∧
      Function.Injective (fun q : Cube k × S ↦
        fun i : Fin k ↦ (c q.2 i).1 * (q.1 i).1 + (c q.2 i).2) }
  let fiber {M N : FinitePointed.{u}} (α : M ⟶ N) (j : ULift.{u} (Fin N.arity)) : Type u :=
    { i : ULift.{u} (Fin M.arity) // α.toFun (some i) = some j }
  let MapSpace (k m n : ℕ) : Type u :=
    Σ α : FinitePointed.obj.{u} m ⟶ FinitePointed.obj.{u} n,
      ∀ j : ULift.{u} (Fin n), Rect k (fiber α j)
  let isConnectiveMap (d : ℤ) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) : Prop :=
    if d < 0 then True
    else if d = 0 then Function.Surjective (zerothHomotopyMap f)
    else
      Function.Bijective (zerothHomotopyMap f) ∧
      (∀ (x : X) (j : ℕ), (j : ℤ) + 1 < d → Function.Bijective (homotopyGroupMap f x j)) ∧
      (∀ (x : X) (j : ℕ), (j : ℤ) + 1 = d → Function.Surjective (homotopyGroupMap f x j))
  ∀ (k m n : ℕ),
    let π : C(MapSpace k m n,
        TopCat.discrete.obj (FinitePointed.obj.{u} m ⟶ FinitePointed.obj.{u} n)) :=
      ⟨Sigma.fst, continuous_sigma fun _ ↦ continuous_const⟩
    isConnectiveMap ((k : ℤ) - 1) π

end HASpec
