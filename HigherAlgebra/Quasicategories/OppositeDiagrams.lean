module

public import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter5.LocalObjectLimits
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# Opposites of diagrams

Let `K` and `K'` be simplicial sets and let `i` be an isomorphism from `K'` to the opposite of `K`.
A diagram of shape `K` in `C` then gives a diagram of shape `K'` in the opposite of `C`. This is an
isomorphism `oppositeDiagramIso i C` from the opposite of `Fun(K, C)` to `Fun(K', C.op)`. We
describe it on families of diagrams (`uncurry_oppositeDiagramIso`) and on single diagrams
(`functionSpaceVertexEquiv_symm_oppositeDiagramIso`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open SSet (opFunctor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

noncomputable section

variable {K K' : SSet.{u}}

/-- The isomorphism between `K' ⊗ T.op` and the opposite of `K ⊗ T` given by an isomorphism `i` from
`K'` to the opposite of `K`. -/
@[expose] def oppositeProductIso (i : K' ≅ K.op) (T : SSet.{u}) : K' ⊗ T.op ≅ (K ⊗ T).op :=
  whiskerRightIso i T.op ≪≫ (opTensorIso K T).symm

private instance (priority := low) : opFunctor.{u}.IsEquivalence :=
  SSet.opEquivalence.isEquivalence_functor

private instance (priority := low) : Limits.PreservesLimits opFunctor.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits

private instance (priority := low) : MonoidalClosedFunctor opFunctor.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor.{u}
    SSet.opEquivalence.{u}.toAdjunction

/-- The opposite of `Fun(K, C)` is isomorphic to `Fun(K', C.op)` for an isomorphism `i` from `K'` to
the opposite of `K`. A diagram `F` goes to its opposite, composed with `i`. If `i` is the identity,
this is `HigherToposTheory.FiniteLimitCompletion.functionSpaceOpIso`. That isomorphism is not used
here, because its definition is not visible in other files and it is only described on single
diagrams, but we also need families of diagrams (`uncurry_oppositeDiagramIso`). -/
def oppositeDiagramIso (i : K' ≅ K.op) (C : SSet.{u}) :
    ((ihom K).obj C).op ≅ (ihom K').obj C.op :=
  asIso ((expComparison opFunctor K).app C) ≪≫ (internalHom.mapIso i.op).app C.op

/-- The isomorphism `oppositeDiagramIso` sends a family of diagrams with parameters in `T` to the
opposite family. -/
theorem uncurry_oppositeDiagramIso (i : K' ≅ K.op) {C T : SSet.{u}} (f : T ⟶ (ihom K).obj C) :
    uncurry (opFunctor.map f ≫ (oppositeDiagramIso i C).hom) =
      (oppositeProductIso i T).hom ≫ opFunctor.map (uncurry f) := by
  have e : inv (CartesianMonoidalCategory.prodComparison opFunctor K T) = (opTensorIso K T).inv :=
    IsIso.inv_eq_of_hom_inv_id (opTensorIso K T).hom_inv_id
  change uncurry (opFunctor.map f ≫ (expComparison opFunctor K).app C ≫ (pre i.hom).app C.op) =
    (i.hom ▷ T.op ≫ (opTensorIso K T).inv) ≫ _
  rw [← Category.assoc, uncurry_pre_app, uncurry_natural_left, uncurry_expComparison, ← e,
    ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc,
    ← Functor.map_comp, ← uncurry_eq, Category.assoc]

/-- The isomorphism `oppositeDiagramIso` sends a diagram `F` to its opposite, composed with `i`. -/
theorem functionSpaceVertexEquiv_symm_oppositeDiagramIso (i : K' ≅ K.op) {C : SSet.{u}}
    (x : ((ihom K).obj C) _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv K' C.op).symm
        ((oppositeDiagramIso i C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) =
      i.hom ≫ opFunctor.map ((SSet.functionSpaceVertexEquiv K C).symm x) := by
  have h := uncurry_oppositeDiagramIso i (𝟙 ((ihom K).obj C))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  have h' := LocalEquivalences.functionSpaceVertexEquiv_symm_app (𝟙 ((ihom K).obj C)) x
  rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app, h]
  refine Eq.trans ?_ (congrArg (fun k ↦ i.hom ≫ opFunctor.map k) h'.symm)
  rw [Functor.map_comp]
  rfl

end

end HigherAlgebra.Quasicategories
