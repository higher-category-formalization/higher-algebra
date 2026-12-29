module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# The nerve of the ordered set of integers

We fix notation for the vertices and edges of the nerve of the ordered set of integers. A map to
this nerve is determined by the integers at the vertices. A monotone function from the integers to
the integers gives an endomorphism of the nerve, and two monotone functions `v ≤ w` give a homotopy
between the two endomorphisms. -/

public section

open CategoryTheory MonoidalCategory Opposite
open SSet (Edge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

/-- The nerve of the ordered set of integers. -/
abbrev intNerve : SSet.{u} := nerve (ULift.{u} ℤ)

/-- The vertex of the nerve given by an integer. -/
abbrev intVertex (n : ℤ) : intNerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (ULift.up n)

/-- The edge of the nerve given by `m ≤ n`, as a map from `Δ[1]`. -/
abbrev intArrow (m n : ℤ) (h : m ≤ n) : (Δ[1] : SSet.{u}) ⟶ intNerve.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 h)))

/-- The integer at a vertex of the nerve. -/
@[expose] def level (k : intNerve.{u} _⦋0⦌) : ℤ := (k.obj 0).down

/-- The integer at the vertex given by `n` is `n`. -/
@[simp]
theorem level_intVertex (n : ℤ) : level (intVertex.{u} n) = n := rfl

/-- A vertex of the nerve is determined by its integer. -/
@[simp]
theorem intVertex_level (k : intNerve.{u} _⦋0⦌) : intVertex (level k) = k := by
  apply nerve.ext_of_isThin
  funext i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- Two vertices of the nerve with the same integer are equal. -/
theorem intVertex_ext {k l : intNerve.{u} _⦋0⦌} (h : level k = level l) : k = l := by
  rw [← intVertex_level k, h, intVertex_level]

/-- The integers at the vertices increase along edges. -/
theorem level_le {k l : intNerve.{u} _⦋0⦌} (e : Edge k l) : level k ≤ level l :=
  ULift.up_le.1 (leOfHom (nerve.homEquiv e))

/-- A map to the nerve is determined by the integers at the vertices. -/
theorem intNerve_hom_ext {X : SSet.{u}} {f g : X ⟶ intNerve.{u}}
    (h : ∀ x : X _⦋0⦌, level (f.app (op ⦋0⦌) x) = level (g.app (op ⦋0⦌) x)) : f = g :=
  HigherToposTheory.nerve_poset_hom_ext fun x ↦ intVertex_ext (h x)

/-- The edge of the nerve given by `m ≤ n`. -/
@[expose] def intEdge {m n : ℤ} (h : m ≤ n) : Edge (intVertex.{u} m) (intVertex n) :=
  .mk (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 h)))
    (intVertex_ext rfl) (intVertex_ext rfl)

/-- The integers at the two ends of the edge given by `m ≤ n`. -/
theorem level_intArrow {m n : ℤ} (h : m ≤ n) (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    level ((intArrow m n h).app (op ⦋0⦌) x) = if SSet.stdSimplex.obj₀Equiv x = 0 then m else n := by
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  rw [Equiv.apply_symm_apply]
  fin_cases i <;> rfl

/-- The endomorphism of the nerve given by a monotone function. -/
def intMap (v : ℤ → ℤ) (hv : Monotone v) : intNerve.{u} ⟶ intNerve :=
  nerveMap (Monotone.functor (f := fun k : ULift.{u} ℤ ↦ ULift.up (v k.down)) fun _ _ h ↦ hv h)

/-- The endomorphism given by `v` sends the integer `n` to `v n`. -/
@[simp]
theorem level_intMap (v : ℤ → ℤ) (hv : Monotone v) (k : intNerve.{u} _⦋0⦌) :
    level ((intMap v hv).app (op ⦋0⦌) k) = v (level k) := by
  rfl

/-- The endomorphism given by `v` sends the vertex `n` to the vertex `v n`. -/
theorem intMap_app_intVertex (v : ℤ → ℤ) (hv : Monotone v) (n : ℤ) :
    (intMap.{u} v hv).app (op ⦋0⦌) (intVertex n) = intVertex (v n) := by
  rw [← intVertex_level ((intMap v hv).app _ _), level_intMap, level_intVertex]

/-- The endomorphism given by `v` sends the edge `m ≤ n` to the edge `v m ≤ v n`. -/
theorem intArrow_comp_intMap (v : ℤ → ℤ) (hv : Monotone v) {m n : ℤ} (h : m ≤ n) :
    intArrow m n h ≫ intMap.{u} v hv = intArrow (v m) (v n) (hv h) :=
  intNerve_hom_ext fun x ↦ by
    refine (level_intMap v hv _).trans ((congrArg v (level_intArrow h x)).trans ?_)
    rw [level_intArrow]
    split_ifs <;> rfl

/-- Two endomorphisms given by monotone functions `v ≤ w` are joined by a homotopy. -/
noncomputable def intHomotopy (v w : ℤ → ℤ) (hv : Monotone v) (hw : Monotone w)
    (h : ∀ n, v n ≤ w n) :
    SSet.Homotopy (intMap.{u} v hv) (intMap w hw) :=
  HigherToposTheory.nerveNatTransHomotopy { app := fun k ↦ homOfLE (ULift.up_le.2 (h k.down)) }

/-- The identity function gives the identity of the nerve. -/
theorem intMap_id : intMap.{u} id monotone_id = 𝟙 _ :=
  intNerve_hom_ext fun x ↦ level_intMap _ _ x

end HigherAlgebra.Nerve
