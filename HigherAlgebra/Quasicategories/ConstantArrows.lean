module

public import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PresheafProductTopoi
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Mapping spaces between arrows with one constant arrow

Let `C` be a quasicategory. A map from the constant arrow at `x` to an arrow `h` amounts to a map
from `x` to the source of `h`: evaluation at the vertex `0` is an equivalence on the mapping space.
Dually, a map from an arrow `f` to the constant arrow at `y` amounts to a map from the target of `f`
to `y`. The proof uses that the constant arrow is a Kan extension of its value at either vertex.

The library HigherToposTheory has the functor of constant arrows `constantArrowFunctor` and shows
that it is adjoint to the evaluations at both vertices
(`HigherToposTheory.Chapter6.EtalePropositionComplete`). Those statements assert that adjunctions
exist. Here we show that the maps of mapping spaces given by evaluation are equivalences.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory hiding rightMappingSpaceMap rightMappingSpace
  rightMappingSpace_kanComplex

universe u

namespace HigherAlgebra.Quasicategories

variable {C : SSet.{u}} [C.Quasicategory]

/-- The two-element partial order whose opposite has the nerve `Δ[1]`. -/
private abbrev TwoOp : Type u := (ULift.{u} (Fin 2))ᵒᵈ

private def twoOpFunctor : ULift.{u} (Fin 2) ⥤ TwoOp.{u}ᵒᵖ where
  obj i := op (OrderDual.toDual i)
  map f := (homOfLE (OrderDual.toDual_le_toDual.2 (leOfHom f))).op

private def twoOpFunctorInv : TwoOp.{u}ᵒᵖ ⥤ ULift.{u} (Fin 2) where
  obj i := OrderDual.ofDual i.unop
  map f := homOfLE (OrderDual.ofDual_le_ofDual.2 (leOfHom f.unop))

private def stdSimplexIsoNerveTwoOp : (Δ[1] : SSet.{u}) ≅ nerve TwoOp.{u}ᵒᵖ :=
  stdSimplex.isoNerve 1 ≪≫
    { hom := nerveMap twoOpFunctor
      inv := nerveMap twoOpFunctorInv
      hom_inv_id := rfl
      inv_hom_id := rfl }

/-- A full subcategory of the nerve of a partial order with a single vertex receives at most one map
from every simplicial set. -/
private theorem hom_ext_fullSubcategory {P : Type u} [PartialOrder P] {w : P} {K : SSet.{u}}
    (f g : K ⟶ fullSubcategory (nerve Pᵒᵖ) (posetObjProp (· = w))) : f = g := by
  rw [← cancel_mono (fullSubcategory (nerve Pᵒᵖ) (posetObjProp (· = w))).ι]
  ext d x a
  have h (z : (fullSubcategory (nerve Pᵒᵖ) (posetObjProp (· = w)) : SSet.{u}).obj d) :
      posetObjProp (· = w) _ :=
    (mem_fullSubcategory_obj _ _).1 z.2 (SimplexCategory.const ⦋0⦌ d.unop a)
  exact unop_injective (Eq.trans (h (f.app d x)) (Eq.symm (h (g.app d x))))

private theorem isIso_pre_app {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] (C : SSet.{u}) :
    IsIso ((pre f).app C) :=
  ⟨(pre (inv f)).app C, by
    rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id, NatTrans.id_app], by
    rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id, NatTrans.id_app]⟩

/-- Evaluation at a vertex `v` of `Δ[1]` factors through the restriction to a full subcategory with
one vertex. -/
private theorem equivalence_evalAtVertex_of_pre (w : TwoOp.{u}) (v : (Δ[1] : SSet.{u}) _⦋0⦌)
    (hv : stdSimplexIsoNerveTwoOp.hom.app _ v = posetOpVertex w)
    (s t : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (h : HasSimplicialHomotopyInverse (rightMappingSpaceMap
      ((pre (fullSubcategory (nerve TwoOp.{u}ᵒᵖ) (posetObjProp (· = w))).ι).app C)
      (((pre stdSimplexIsoNerveTwoOp.inv).app C).app _ s)
      (((pre stdSimplexIsoNerveTwoOp.inv).app C).app _ t))) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap (evalAtVertex v C) s t) := by
  let i := (fullSubcategory (nerve TwoOp.{u}ᵒᵖ) (posetObjProp (· = w))).ι
  let k : (fullSubcategory (nerve TwoOp.{u}ᵒᵖ) (posetObjProp (· = w)) : SSet.{u}) _⦋0⦌ :=
    ⟨posetOpVertex w, (mem_fullSubcategory_obj_zero _ _).2 rfl⟩
  have : IsIso (evalAtVertex k C) :=
    PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext k hom_ext_fullSubcategory
  have hv' : stdSimplexIsoNerveTwoOp.inv.app _ (posetOpVertex w) = v := by
    rw [← hv]
    exact congrArg (fun f ↦ f.app _ v) stdSimplexIsoNerveTwoOp.hom_inv_id
  have he : evalAtVertex v C = (pre stdSimplexIsoNerveTwoOp.inv).app C ≫ (pre i).app C ≫
      evalAtVertex k C := by
    rw [pre_app_comp_evalAtVertex, pre_app_comp_evalAtVertex]
    exact congrArg (evalAtVertex · C) hv'.symm
  have := isIso_pre_app stdSimplexIsoNerveTwoOp.inv C
  have hi {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) [IsIso f]
      (x y : A _⦋0⦌) :=
    hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso f x y
  rw [he]
  exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp (hi _ _ _)
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp h (hi _ _ _))

/-- Constant diagrams on `Δ[1]` are left Kan extended from the vertex `0`. -/
private theorem isPointwiseLeftKan_const (x : C _⦋0⦌) :
    FullInclusionKanExtension.IsPointwiseLeftKan
      (posetObjProp (· = OrderDual.toDual (ULift.up.{u} (0 : Fin 2))))
      (SSet.const x : nerve TwoOp.{u}ᵒᵖ ⟶ C) := by
  refine (isPointwiseLeftKan_posetObjProp_iff _ _).2 fun u _ ↦ ?_
  rw [SSet.comp_const]
  refine isColimitDiagram_const_of_isWeaklyContractible
    (isWeaklyContractible_nerve_of_isInitial (c := op ⟨OrderDual.toDual (ULift.up 0), ?_, rfl⟩)
      (IsInitial.ofUniqueHom (fun v ↦ (homOfLE (le_of_eq v.unop.2.2)).op) fun _ _ ↦
        Subsingleton.elim _ _)) x
  exact OrderDual.le_toDual.2 (show ULift.up 0 ≤ OrderDual.ofDual u from Fin.zero_le _)

/-- Constant diagrams on `Δ[1]` are right Kan extended from the vertex `1`. -/
private theorem isPointwiseRightKan_const (x : C _⦋0⦌) :
    IsPointwiseRightKan
      (posetObjProp (· = OrderDual.toDual (ULift.up.{u} (1 : Fin 2))))
      (SSet.const x : nerve TwoOp.{u}ᵒᵖ ⟶ C) := by
  refine (isPointwiseRightKan_posetObjProp_iff _ _).2 fun u _ ↦ ?_
  rw [SSet.comp_const]
  refine isLimitDiagram_const_of_isWeaklyContractible
    (isWeaklyContractible_nerve_of_isTerminal (c := op ⟨OrderDual.toDual (ULift.up 1), ?_, rfl⟩)
      (IsTerminal.ofUniqueHom (fun v ↦ (homOfLE v.unop.2.2.ge).op) fun _ _ ↦
        Subsingleton.elim _ _)) x
  exact OrderDual.toDual_le.2 (show OrderDual.ofDual u ≤ ULift.up 1 from Fin.le_last _)

/-- The mapping space from the constant arrow at `x` to an arrow `h` is equivalent, by evaluation at
the vertex `0`, to the mapping space from `x` to the source of `h`. -/
theorem hasSimplicialHomotopyInverse_cylinderMappingFiberMap_evalAtVertex_zero (x : C _⦋0⦌)
    (h : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap
      (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C) (functionSpaceVertexEquiv _ C (SSet.const x))
      h) := by
  rw [← hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap]
  refine equivalence_evalAtVertex_of_pre (OrderDual.toDual (ULift.up 0)) _ ?_ _ _ ?_
  · exact ComposableArrows.ext₀ rfl
  · obtain ⟨h, rfl⟩ := (functionSpaceVertexEquiv _ C).surjective h
    rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre, SSet.comp_const]
    exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_geometric
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
        (CompactGlobalSectionsMate.trivialKanFibrations_rightMappingSpace_pre_of_isPointwiseLeftKan
          _ _ _ (isPointwiseLeftKan_const x)))

/-- The mapping space from an arrow `h` to the constant arrow at `x` is equivalent, by evaluation at
the vertex `1`, to the mapping space from the target of `h` to `x`. -/
theorem hasSimplicialHomotopyInverse_cylinderMappingFiberMap_evalAtVertex_one (x : C _⦋0⦌)
    (h : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap
      (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C) h
      (functionSpaceVertexEquiv _ C (SSet.const x))) := by
  rw [← hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap]
  refine equivalence_evalAtVertex_of_pre (OrderDual.toDual (ULift.up 1)) _ ?_ _ _ ?_
  · exact ComposableArrows.ext₀ rfl
  · obtain ⟨h, rfl⟩ := (functionSpaceVertexEquiv _ C).surjective h
    rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre, SSet.comp_const]
    exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_geometric
      (GroupoidResolution.geometric_rightMappingSpace_pre_of_pointwiseRightKan _ _ _
        (isPointwiseRightKan_const x))

end HigherAlgebra.Quasicategories
