module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
public import HigherToposTheory.Chapter7.HypercoverFiniteRefinement

/-!
# Cylinders and families of arrows

A cylinder `K ⊗ Δ[1] ⟶ A` is the same as a family of arrows of `A` that is parametrized by `K`. In
HigherToposTheory the family of a cylinder is `rcurry`, and the cylinder of a family is `runcurry`.
The map `rcurry` agrees with `horizontalArrowDiagram`, so the lemmas on that map apply here:
`rcurry_eq_horizontalArrowDiagram`.

The component of a cylinder at a vertex `k` of `K` is its composite with `intervalEdge k`. We give
the endpoints of the components. For a cylinder of cylinders we give the map `exchangeCylinders`
that exchanges the two parameters.
-/

@[expose] public noncomputable section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite
  HigherToposTheory
open HigherToposTheory.HypercoverFiniteRefinement (rcurry rcurry_runcurry runcurry
  runcurry_injective runcurry_rcurry)
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A K : SSet.{u}}

/-- The two names of the family of arrows of a cylinder in HigherToposTheory agree. -/
theorem rcurry_eq_horizontalArrowDiagram (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) :
    rcurry H = horizontalArrowDiagram H :=
  runcurry_injective ((runcurry_rcurry H).trans (uncurry_horizontalArrowDiagram H).symm)

/-- The cylinder of a family of arrows starts at the sources of the arrows. -/
theorem ι₀_runcurry (m : K ⟶ (ihom (Δ[1] : SSet.{u})).obj A) :
    SSet.ι₀ ≫ runcurry m = m ≫ arrowEndpoint A 0 := by
  rw [← horizontalArrowDiagram_endpoint_zero, ← rcurry_eq_horizontalArrowDiagram, rcurry_runcurry]

/-- The cylinder of a family of arrows ends at the targets of the arrows. -/
theorem ι₁_runcurry (m : K ⟶ (ihom (Δ[1] : SSet.{u})).obj A) :
    SSet.ι₁ ≫ runcurry m = m ≫ arrowEndpoint A 1 := by
  rw [← horizontalArrowDiagram_endpoint_one, ← rcurry_eq_horizontalArrowDiagram, rcurry_runcurry]

/-- The arrow of a cylinder at a vertex is the component of the cylinder at this vertex. -/
theorem rcurry_app (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) (k : K _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv _ A).symm ((rcurry H).app (op ⦋0⦌) k) =
      intervalEdge k ≫ H := by
  rw [rcurry, curry_vertex, ← Category.assoc]
  rfl

/-- The endpoints of a component of a cylinder are the values of the ends of the cylinder. -/
theorem app_intervalEdge (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) (k : K _⦋0⦌) (i : Fin 2) :
    (intervalEdge k ≫ H).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
      (lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H).app (op ⦋0⦌) k := by
  refine congrArg (H.app (op ⦋0⦌)) (Prod.ext ?_ ?_)
  · change (SSet.const k : (Δ[1] : SSet.{u}) ⟶ K).app (op ⦋0⦌) _ = k
    simp
  · change _ = (SSet.const _ : K ⟶ (Δ[1] : SSet.{u})).app (op ⦋0⦌) k
    rw [SSet.const_app]
    simp
    rfl

/-- A property of the vertices of `K × Δ¹` can be checked at the two ends. -/
theorem forall_vertex_cylinder {p : (K ⊗ (Δ[1] : SSet.{u})) _⦋0⦌ → Prop}
    (h₀ : ∀ k, p ((SSet.ι₀ : K ⟶ _).app (op ⦋0⦌) k))
    (h₁ : ∀ k, p ((SSet.ι₁ : K ⟶ _).app (op ⦋0⦌) k)) (v) : p v := by
  obtain ⟨k, s⟩ := v
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective s
  fin_cases i
  · exact h₀ k
  · exact h₁ k

/-- The exchange of the two parameters of a cylinder of cylinders. -/
def exchangeCylinders (K : SSet.{u}) :
    (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- A cylinder of families of arrows has equivalences as components if the corresponding cylinder of
cylinders has. -/
theorem isEquivalenceEdge_comp_rcurry [A.Quasicategory] {H : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ A}
    (h : ∀ k, IsEquivalenceEdge (intervalEdge k ≫ H)) (k : K _⦋0⦌) :
    IsEquivalenceEdge (intervalEdge k ≫ rcurry (exchangeCylinders K ≫ H)) := by
  refine (isEquivalenceEdge_iff_pointwise _).2 fun s ↦ ?_
  have := h (k, s)
  rw [rcurry_eq_horizontalArrowDiagram, ← horizontalArrowDiagram_comp,
    ← rcurry_eq_horizontalArrowDiagram, rcurry, uncurry_curry]
  simp only [← Category.assoc] at this ⊢
  exact this

end HigherAlgebra.Quasicategory
