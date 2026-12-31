module

public import HigherToposTheory.Chapter6.GeometricMorphismDuality

/-!
# Opposites of homotopies

A homotopy from `f` to `g` gives a homotopy from the opposite of `g` to the opposite of `f`. We
allow a change of the source by a map `u : B ⟶ A.op`. The component of the new homotopy at a vertex
`b` is the reversed component of the old one at `u b` (`lift_const_oppositeHomotopy`). If `u` is an
isomorphism, then every homotopy between the opposite maps arises in this way
(`oppositeHomotopy_surjective`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (opEdgeMap)
open SSet (opFunctor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {A B C : SSet.{u}} {f g : A ⟶ C} {f' g' : B ⟶ C.op}

/-- The map from the cylinder on `B` to the opposite of the cylinder on `A`. -/
private def cylinderMap (u : B ⟶ A.op) :
    B ⊗ (Δ[1] : SSet.{u}) ⟶ (A ⊗ (Δ[1] : SSet.{u})).op :=
  (u ⊗ₘ (SSet.stdSimplex.opIso ⦋1⦌).inv) ≫ (opTensorIso A Δ[1]).inv

private theorem ι₀_comp_cylinderMap (u : B ⟶ A.op) :
    SSet.ι₀ ≫ cylinderMap u = u ≫ opFunctor.map SSet.ι₁ := rfl

private theorem ι₁_comp_cylinderMap (u : B ⟶ A.op) :
    SSet.ι₁ ≫ cylinderMap u = u ≫ opFunctor.map SSet.ι₀ := rfl

private theorem isIso_cylinderMap (u : B ⟶ A.op) [IsIso u] : IsIso (cylinderMap u) := by
  unfold cylinderMap
  infer_instance

/-- The opposite of a homotopy from `f` to `g`, with a change of the source by `u`. It goes from
the opposite of `g` to the opposite of `f`. -/
def oppositeHomotopy (u : B ⟶ A.op) (hf : u ≫ opFunctor.map f = f') (hg : u ≫ opFunctor.map g = g')
    (η : SSet.Homotopy f g) : SSet.Homotopy g' f' where
  h := cylinderMap u ≫ opFunctor.map η.h
  h₀ := by
    rw [← Category.assoc, ι₀_comp_cylinderMap, Category.assoc, ← Functor.map_comp, ← hg]
    exact congrArg (fun k ↦ u ≫ opFunctor.map k) η.h₁
  h₁ := by
    rw [← Category.assoc, ι₁_comp_cylinderMap, Category.assoc, ← Functor.map_comp, ← hf]
    exact congrArg (fun k ↦ u ≫ opFunctor.map k) η.h₀
  rel := ((SSet.Subcomplex.isInitialBot (X := B)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

/-- The component of the opposite homotopy at `b` is the reversed component of the homotopy at the
vertex `u b`. -/
theorem lift_const_oppositeHomotopy (u : B ⟶ A.op) (hf : u ≫ opFunctor.map f = f')
    (hg : u ≫ opFunctor.map g = g') (η : SSet.Homotopy f g) {b : B _⦋0⦌} {a : A _⦋0⦌}
    (h : u.app (op ⦋0⦌) b = SSet.opObjEquiv.symm a) :
    lift (SSet.const b) (𝟙 Δ[1]) ≫ (oppositeHomotopy u hf hg η).h =
      opEdgeMap (lift (SSet.const a) (𝟙 Δ[1]) ≫ η.h) := by
  change lift (SSet.const b) (𝟙 Δ[1]) ≫ cylinderMap u ≫ opFunctor.map η.h = _
  rw [cylinderMap, ← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_map,
    SSet.const_comp, h, Category.id_comp, opEdgeMap, Functor.map_comp, ← Category.assoc]
  rfl

/-- If the source is changed by an isomorphism, then every homotopy between the opposite maps is
the opposite of a homotopy. -/
theorem oppositeHomotopy_surjective (u : B ⟶ A.op) [IsIso u] (hf : u ≫ opFunctor.map f = f')
    (hg : u ≫ opFunctor.map g = g') : Function.Surjective (oppositeHomotopy u hf hg) := by
  intro η
  have := isIso_cylinderMap u
  have : opFunctor.{u}.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
  have : opFunctor.{u}.Faithful := SSet.opEquivalence.fullyFaithfulFunctor.faithful
  obtain ⟨h, hh⟩ := opFunctor.map_surjective (inv (cylinderMap u) ≫ η.h)
  have h₀ : SSet.ι₀ ≫ cylinderMap u ≫ opFunctor.map h = g' := by
    rw [hh, IsIso.hom_inv_id_assoc]
    exact η.h₀
  have h₁ : SSet.ι₁ ≫ cylinderMap u ≫ opFunctor.map h = f' := by
    rw [hh, IsIso.hom_inv_id_assoc]
    exact η.h₁
  rw [← Category.assoc, ι₀_comp_cylinderMap, Category.assoc, ← Functor.map_comp, ← hg,
    cancel_epi] at h₀
  rw [← Category.assoc, ι₁_comp_cylinderMap, Category.assoc, ← Functor.map_comp, ← hf,
    cancel_epi] at h₁
  refine ⟨⟨h, opFunctor.map_injective h₁, opFunctor.map_injective h₀,
    ((SSet.Subcomplex.isInitialBot (X := A)).isInitialObj
      (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩, ?_⟩
  have key : cylinderMap u ≫ opFunctor.map h = η.h := by rw [hh, IsIso.hom_inv_id_assoc]
  exact SSet.RelativeMorphism.Homotopy.ext key

end HigherAlgebra.Quasicategories
