module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# Function complexes of coCartesian fibrations

Let `p : X ⟶ S` be a coCartesian fibration and let `K` be a simplicial set. Then composition with
`p` is a coCartesian fibration from `Fun(K, X)` to `Fun(K, S)`
(`isCocartesianFibration_ihom_map`). An edge of `Fun(K, X)` is coCartesian if and only if its value
at each vertex of `K` is `p`-coCartesian (`isCocartesianEdge_ihom_map_iff`).

The same statement for Cartesian fibrations is in the library on higher topos theory. We pass to
opposites and use that the opposite of `Fun(K, X)` is `Fun(Kᵒᵖ, Xᵒᵖ)`, compatibly with composition
and with evaluation.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-! ### Opposites -/

private instance : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor

private instance : PreservesLimits SSet.opFunctor.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits

private noncomputable instance : MonoidalClosedFunctor SSet.opFunctor.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts _ SSet.opEquivalence.toAdjunction

/-- The opposite of `Fun(K, X)` is `Fun(Kᵒᵖ, Xᵒᵖ)`. -/
private noncomputable def ihomOpIso (K X : SSet.{u}) :
    ((ihom K).obj X).op ≅ (ihom K.op).obj X.op :=
  asIso ((expComparison SSet.opFunctor K).app X)

private theorem ihomOpIso_naturality (K : SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y) :
    SSet.opFunctor.map ((ihom K).map p) ≫ (ihomOpIso K Y).hom =
      (ihomOpIso K X).hom ≫ (ihom K.op).map (SSet.opFunctor.map p) :=
  (expComparison SSet.opFunctor K).naturality p

/-- The isomorphism `ihomOpIso` is compatible with evaluation at a vertex. -/
private theorem ihomOpIso_evalAtVertex (K X : SSet.{u}) (k : K _⦋0⦌) :
    (ihomOpIso K X).hom ≫ evalAtVertex (opObjEquiv.symm k) X.op =
      SSet.opFunctor.map (evalAtVertex k X) := by
  have hev : uncurry (ihomOpIso K X).hom =
      inv (CartesianMonoidalCategory.prodComparison SSet.opFunctor K ((ihom K).obj X)) ≫
        SSet.opFunctor.map ((ihom.ev K).app X) :=
    uncurry_expComparison _ _ _
  have hk : lift (SSet.const (opObjEquiv.symm k)) (𝟙 ((ihom K).obj X).op) =
      SSet.opFunctor.map (lift (SSet.const k) (𝟙 _)) ≫
        CartesianMonoidalCategory.prodComparison SSet.opFunctor K ((ihom K).obj X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
        ← Functor.map_comp, lift_fst]
      ext d x
      exact opObjEquiv.injective (congrArg (fun f ↦ K.map f k) (Subsingleton.elim _ _))
    · rw [lift_snd, Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
        ← Functor.map_comp, lift_snd]
      exact (SSet.opFunctor.map_id _).symm
  rw [comp_evalAtVertex, hev, hk, Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp]
  rfl

private theorem isPullback_ihomOpIso (K : SSet.{u}) {X S : SSet.{u}} (p : X ⟶ S) :
    IsPullback (ihomOpIso K X).hom (SSet.opFunctor.map ((ihom K).map p))
      ((ihom K.op).map (SSet.opFunctor.map p)) (ihomOpIso K S).hom :=
  IsPullback.of_horiz_isIso ⟨(ihomOpIso_naturality K p).symm⟩

/-! ### CoCartesian edges -/

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- If `p` is a coCartesian fibration, then so is composition with `p` on maps from `K`. -/
theorem isCocartesianFibration_ihom_map (hp : IsCocartesianFibration p) (K : SSet.{u}) :
    IsCocartesianFibration ((ihom K).map p) :=
  isCartesianFibration_of_isPullback (isPullback_ihomOpIso K p)
    (isCartesianFibration_ihom_map (p := SSet.opFunctor.map p) hp K.op)

/-- An edge of `Fun(K, X)` is coCartesian for composition with a coCartesian fibration `p` if and
only if its value at each vertex of `K` is `p`-coCartesian. -/
theorem isCocartesianEdge_ihom_map_iff (hp : IsCocartesianFibration p) (K : SSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj X) :
    IsCocartesianEdge ((ihom K).map p) e ↔
      ∀ k : K _⦋0⦌, IsCocartesianEdge p (e ≫ evalAtVertex k X) := by
  have hp' : IsCartesianFibration (SSet.opFunctor.map p) := hp
  change IsCartesianEdge (SSet.opFunctor.map ((ihom K).map p)) (opEdgeMap e) ↔
    ∀ k : K _⦋0⦌, IsCartesianEdge (SSet.opFunctor.map p) (opEdgeMap (e ≫ evalAtVertex k X))
  rw [IsCartesianFibration.isCartesianEdge_iff_of_isPullback
    (isCartesianFibration_ihom_map hp' K.op) (isPullback_ihomOpIso K p),
    isCartesianEdge_ihom_map_iff hp' K.op, ← opObjEquiv.symm.forall_congr_right]
  refine forall_congr' fun k ↦ ?_
  rw [Category.assoc, ihomOpIso_evalAtVertex, ← opEdgeMap_comp]

end HigherAlgebra.Quasicategory
