module

public import HigherAlgebra.Operad.TensorFunctor
import HigherAlgebra.Operad.DirectSumSplitting

/-!
# Tensor functors and permutations of the factors

If a symmetry of the source permutes the edges to the factors and fixes the edge to the target, then
a tensor functor remains a tensor functor after the same permutation of its factors
(`IsTensorFunctor.reindex`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Fibrations (IsPushforward)
open HigherAlgebra.Quasicategory (IsEdgeTransport exists_isEdgeTransport)
open HigherToposTheory (IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {O X : SSet.{u}} {p : X ⟶ O} [O.Quasicategory]

/-- Let `k : T ⟶ T` be an edge whose composites with the edges `g j` are the edges `g (e j)` and
whose composite with `f` is `f`. Then a tensor functor for `f` remains a tensor functor after
reindexing its factors along `e`. -/
theorem IsTensorFunctor.reindex (hp : IsCocartesianFibration p) {J : Type u} {T U V : O _⦋0⦌}
    {g : J → Edge T V} {f : Edge T U} (e : J → J) {k : Edge T T}
    (τ : ∀ j, Edge.CompStruct k (g j) (g (e j))) (σ : Edge.CompStruct k f f)
    {G : (∏ᶜ fun _ : J ↦ strictFiber p V) ⟶ strictFiber p U}
    (hG : IsTensorFunctor p (T' := fun _ ↦ V) g f G) :
    IsTensorFunctor p (T' := fun _ ↦ V) g f (Pi.lift (fun j ↦ Pi.π _ (e j)) ≫ G) := by
  obtain ⟨F, L, hF, ⟨H, hL⟩, _⟩ := id hG
  obtain ⟨K, _, hK⟩ := exists_isEdgeTransport hp k
  refine ⟨F, L, hF, ⟨H, hL⟩, ?_⟩
  have hk := IsPushforward.of_isEdgeTransport hK (𝟙 _)
  have h := areHomotopic_of_isTensorFunctor hp hG
    (fun j ↦ hk.of_comp hp (τ j) (.of_isEdgeTransport (hF (e j)).choose_spec (𝟙 _)))
    (hk.of_comp hp σ (.of_isEdgeTransport hL (𝟙 _)))
  simp only [Category.id_comp] at h
  rwa [← Category.assoc, show Pi.lift F ≫ Pi.lift (fun j ↦ Pi.π _ (e j)) = Pi.lift fun j ↦ F (e j)
    from Pi.hom_ext _ _ fun j ↦ by
      rw [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π]]

end HigherAlgebra.Operad
