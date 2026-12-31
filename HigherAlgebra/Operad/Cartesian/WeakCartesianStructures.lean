module

public import HigherAlgebra.Limits.ProductCones
public import HigherAlgebra.Operad.MonoidObjects
import HigherAlgebra.Quasicategories.LocalizationMorphisms

/-!
# Lax and weak Cartesian structures

Let `p : X ⟶ N(Fin∗)` be an ∞-operad and `D` a quasicategory. A map `π : X ⟶ D` is a lax Cartesian
structure if it sends an object `x` over `N` to the product of the values at the targets of the
coCartesian edges `x ⟶ x i` over the maps `ρ N i`. This is the condition `IsOperadMonoid p π`. We
state it in terms of product cones (`isOperadMonoid_iff_isProductCone`) and in terms of the homotopy
category (`isOperadMonoid_iff_exhibitsProduct`). If `X` is symmetric monoidal, a lax Cartesian
structure is a weak Cartesian structure if it sends coCartesian edges over active maps to `⟨1⟩` to
equivalences (`IsWeakCartesianStructure`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Opposite SSet
open HigherAlgebra.Quasicategories (yonedaEquiv_symm_edge_map)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge nerveEdge
  simplicialLeftConePoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X D : SSet.{u}}

/-- A lax Cartesian structure on a symmetric monoidal quasicategory is a weak Cartesian structure if
it sends coCartesian edges over active maps to `⟨1⟩` to equivalences. -/
def IsWeakCartesianStructure [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) (π : X ⟶ D) :
    Prop :=
  IsOperadMonoid p π ∧ (IsCocartesianFibration p ∧ IsInfinityOperad p) ∧
    ∀ (n : ℕ) (α : FinitePointed.obj n ⟶ FinitePointed.obj 1), α.toFun ⁻¹' {none} = {none} →
      ∀ f : (Δ[1] : SSet.{u}) ⟶ X, f ≫ p = nerveEdge α → IsCocartesianEdge p f →
        IsEquivalenceEdge (f ≫ π)

variable {p : X ⟶ FinitePointed.nerve.{u}} {π : X ⟶ D}

/-- A map `π` is a lax Cartesian structure if and only if it sends every direct sum to a product
cone. -/
private theorem isOperadMonoid_iff_isDirectSum : IsOperadMonoid p π ↔
    ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌)
      (e : ∀ i, Edge x (z i)), IsDirectSum p z x e →
        IsProductCone (π.app (op ⦋0⦌) x) fun i ↦ SSet.yonedaEquiv.symm ((e i).map π).edge := by
  refine ⟨fun h N z x e he ↦ ?_, fun h N z x e he c hc hl ↦ ?_⟩
  · obtain ⟨c, ⟨⟨hc, hl⟩, hπ⟩, -⟩ := h.product he
    exact ⟨c, hc, hl, hπ⟩
  · obtain ⟨g, hg, hg', hπ⟩ := h N z x e he
    have h₁ : simplicialLeftConePoint.app _ ≫ c ≫ π = SSet.const (π.app (op ⦋0⦌) x) := by
      rw [← Category.assoc, hc, SSet.const_comp]
    have h₂ (i) : discreteConeLeg i ≫ c ≫ π = SSet.yonedaEquiv.symm ((e i).map π).edge := by
      rw [← Category.assoc, hl, yonedaEquiv_symm_edge_map]
    obtain rfl := (existsUnique_discreteCone _ _ fun i ↦
      ((e i).map π).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)).unique
        ⟨hg, hg'⟩ ⟨h₁, h₂⟩
    exact hπ

/-- A map `π` is a lax Cartesian structure if and only if it sends every object `x` over `⟨n⟩` to
the product of the values at the targets of the coCartesian edges from `x` over the maps
`ρ ⟨n⟩ i`. -/
theorem isOperadMonoid_iff_isProductCone : IsOperadMonoid p π ↔
    ∀ (n : ℕ) (x : X _⦋0⦌), p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj n) →
      ∀ e : ULift.{u} (Fin n) → ((Δ[1] : SSet.{u}) ⟶ X),
        (∀ i, stdSimplex.δ 1 ≫ e i = SSet.const x ∧
          e i ≫ p = nerveEdge (ρ (FinitePointed.obj n) i) ∧ IsCocartesianEdge p (e i)) →
        IsProductCone (π.app (op ⦋0⦌) x) (fun i ↦ e i ≫ π) := by
  rw [isOperadMonoid_iff_isDirectSum]
  constructor
  · intro h n x hx e he
    let e' (i) : Edge x (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e i)) :=
      Edge.mk (SSet.yonedaEquiv (e i))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, (he i).1, SSet.yonedaEquiv_const])
      (stdSimplex.yonedaEquiv_δ_comp _ _).symm
    have he' (i) : SSet.yonedaEquiv.symm (e' i).edge = e i := Equiv.symm_apply_apply _ _
    have := h (FinitePointed.obj n) _ x e' ⟨hx, fun i ↦
      ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 (by rw [he']; exact (he i).2.1), by
        rw [he']; exact (he i).2.2⟩⟩
    simpa only [yonedaEquiv_symm_edge_map, he'] using this
  · intro h N z x e he
    simp only [yonedaEquiv_symm_edge_map]
    exact h N.arity x he.1 _ fun i ↦ ⟨(e i).δ_one_yonedaEquiv_symm.trans
      (SSet.yonedaEquiv_symm_zero _), (symm_edge_comp_eq_nerveEdge_iff _ _).2 (he.2 i).1,
        (he.2 i).2⟩

/-- Lax Cartesian structures in terms of the homotopy category. -/
theorem isOperadMonoid_iff_exhibitsProduct [D.Quasicategory] : IsOperadMonoid p π ↔
    ∀ (N : FinitePointed.{u}) (x : X _⦋0⦌), p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
      ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge x (z i)),
        (∀ i, IsCocartesianLift p (e i) (ρ N i)) →
          ExhibitsProduct fun i ↦ homMk ((e i).map π) := by
  simp only [isOperadMonoid_iff_isDirectSum, isProductCone_iff_exhibitsProduct]
  exact ⟨fun h N x hx z e he ↦ h N z x e ⟨hx, he⟩, fun h N z x e he ↦ h N x he.1 z e he.2⟩

end HigherAlgebra.Operad
