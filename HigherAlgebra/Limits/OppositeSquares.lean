module

public import HigherAlgebra.Limits.SquareInvariance
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.OppositeFunctorSimplicialSets
import HigherToposTheory.Chapter5.LocalObjectLimits
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# The opposite of the simplicial set of squares

The squares in `C.op` are the opposites of the squares in `C`. This is an isomorphism of simplicial
sets. It exchanges the vertices 00 and 11 and keeps the vertices 01 and 10.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift lift_fst lift_snd)
open HigherToposTheory.LocalEquivalences (functionSpaceVertexEquiv_symm_app)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

private instance : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor

private instance : PreservesLimits opFunctor.{u} :=
  opEquivalence.toAdjunction.rightAdjoint_preservesLimits

private instance : MonoidalClosedFunctor opFunctor.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor.{u}
    opEquivalence.{u}.toAdjunction

/-- The square is its own opposite. The two directions are interchanged. -/
private noncomputable def shapeOpIso :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ≅ ((Δ[1] : SSet.{u}) ⊗ Δ[1]).op :=
  β_ (Δ[1] : SSet.{u}) Δ[1] ≪≫ squareOpIso.symm

/-- The opposite of the simplicial set of squares in `C` is the simplicial set of squares in the
opposite of `C`. -/
noncomputable def squaresOpIso (C : SSet.{u}) :
    ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).op ≅ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C.op :=
  asIso ((expComparison opFunctor ((Δ[1] : SSet.{u}) ⊗ Δ[1])).app C) ≪≫
    { hom := (pre shapeOpIso.hom).app C.op
      inv := (pre shapeOpIso.inv).app C.op
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl }

variable {C : SSet.{u}}

private theorem uncurry_squaresOpIso_hom :
    uncurry (squaresOpIso C).hom = shapeOpIso.hom ▷ _ ≫
      inv (CartesianMonoidalCategory.prodComparison opFunctor ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _) ≫
        opFunctor.map (uncurry (𝟙 ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C))) := by
  change uncurry ((expComparison opFunctor ((Δ[1] : SSet.{u}) ⊗ Δ[1])).app C ≫
    (pre shapeOpIso.hom).app C.op) = _
  rw [uncurry_pre_app, uncurry_expComparison, uncurry_id_eq_ev]
  rfl

private theorem lift_shapeOpIso (q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) :
    lift (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])) (SSet.const (opObjEquiv.symm q)) ≫ shapeOpIso.hom ▷ _ =
      (shapeOpIso.hom ≫ opFunctor.map (lift (𝟙 _) (SSet.const q))) ≫
        CartesianMonoidalCategory.prodComparison opFunctor ((Δ[1] : SSet.{u}) ⊗ Δ[1])
          ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc, lift_fst,
      Category.assoc, CartesianMonoidalCategory.prodComparison_fst, Category.assoc,
      ← Functor.map_comp, lift_fst, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id _).symm
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd, lift_snd,
      CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl

/-- The isomorphism `squaresOpIso` sends a square to the opposite square. -/
theorem squaresOpIso_hom_app (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (squaresOpIso C).hom.app (op ⦋0⦌) (opObjEquiv.symm (functionSpaceVertexEquiv _ C σ)) =
      functionSpaceVertexEquiv _ C.op (oppositeSquare σ) := by
  let S := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  let q := functionSpaceVertexEquiv S C σ
  have h := functionSpaceVertexEquiv_symm_app (𝟙 ((ihom S).obj C)) q
  rw [NatTrans.id_app, ConcreteCategory.id_apply, Equiv.symm_apply_apply] at h
  rw [← Equiv.symm_apply_eq, functionSpaceVertexEquiv_symm_app, uncurry_squaresOpIso_hom,
    oppositeSquare, h, Functor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq]
  exact lift_shapeOpIso q

private theorem shapeOpIso_hom_app (i j : Fin 2) :
    (shapeOpIso.{u}.hom).app (op ⦋0⦌) (squareShapeVertex i j) =
      opObjEquiv.symm (squareShapeVertex j.rev i.rev) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The vertex `(i, j)` of the opposite square is the vertex `(1 - j, 1 - i)` of the square. -/
theorem squaresOpIso_hom_comp_evalAtVertex (i j : Fin 2) :
    (squaresOpIso C).hom ≫ evalAtVertex (squareShapeVertex i j) C.op =
      opFunctor.map (evalAtVertex (squareShapeVertex j.rev i.rev) C) := by
  have h := comp_evalAtVertex (squareShapeVertex j.rev i.rev)
    (𝟙 ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C))
  rw [Category.id_comp] at h
  rw [comp_evalAtVertex, uncurry_squaresOpIso_hom, h, Functor.map_comp, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp, ← Category.assoc,
      lift_fst, lift_fst, SSet.const_comp, shapeOpIso_hom_app]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
      CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp, lift_snd, lift_snd,
      CategoryTheory.Functor.map_id]

end HigherAlgebra.Limits
