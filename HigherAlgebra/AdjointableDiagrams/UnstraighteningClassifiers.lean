module

public import HigherAlgebra.AdjointableDiagrams.MarkedUnstraightening
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import all HigherToposTheory.Chapter3.MarkedDiagramSimplicialModel
import all HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import all HigherToposTheory.Chapter3.MarkedStraighteningEquivalenceCriterion
import all HigherToposTheory.Chapter6.UniversalColimitsUnconditional
import HigherToposTheory.Chapter3.MarkedCartesianMaps

/-!
# Classifiers of marked unstraightenings

For the Cartesian comparison in HA 4.7.4.17–18 we compute the classifier of each object
of the marked unstraightening nerve comparison. We use the ambient universal Cartesian
fibration of HTT 3.3.2.1. Projective fibrancy gives naturally marked quasicategories at
every object of the index, so the action of the presheaf gives a label in the ambient
opposite of small quasicategories. We express its nerve as a contravariant diagram.
-/

public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory Opposite SSet
open HigherToposTheory.MarkedSimplicialPresheafDiagram
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

noncomputable section

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
  [ModelCategory (MarkedSimplicialPresheafDiagram B)]
  (hFB : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B)

local notation "D" => MarkedSimplicialPresheafDiagram B

private def ambientClassifier (F : D) [IsFibrant F] :
    (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ ambientOppositeCatInfinity.{u} :=
  let h := markedValues_of_projectiveFibrant hFB F
  coherentRealizationAdjunction.homEquiv _ _ (liftLabel φ ≫ ambientLabelOfFibrant F h.1 h.2)

/-- The contravariant diagram given by the lifted action of a projectively fibrant
marked presheaf, restricted along the label of the base. -/
def markedPresheafClassifier (F : D) [IsFibrant F] :
    ((SSet.uliftFunctor.{u + 1, u}).obj S).op ⟶ catInfinity.{u} :=
  opFunctor.map (ambientClassifier φ hFB F ≫ catInfinity.oppositeIso.inv) ≫
    opFunctorCompOpFunctorIso.hom.app catInfinity.{u}

private theorem cartesianClassifier_markedPresheafClassifier (F : D) [IsFibrant F] :
    cartesianClassifier (markedPresheafClassifier φ hFB F) = ambientClassifier φ hFB F := by
  let ψ := ambientClassifier φ hFB F
  have h : opFunctorCompOpFunctorIso.inv.app ((SSet.uliftFunctor.{u + 1, u}).obj S) ≫
      opFunctor.map (opFunctor.map (ψ ≫ catInfinity.oppositeIso.inv)) ≫
      opFunctor.map (opFunctorCompOpFunctorIso.hom.app catInfinity.{u}) =
      ψ ≫ catInfinity.oppositeIso.inv := by
    ext d x
    rfl
  rw [cartesianClassifier, oppositeOfClassifier, markedPresheafClassifier, opFunctor.map_comp,
    ← Category.assoc, ← Category.assoc, Category.assoc (opFunctorCompOpFunctorIso.inv.app _), h,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Marked unstraightening of a projectively fibrant presheaf is classified by its
contravariant diagram for every label of a small base. -/
theorem classifiesCartesianFibration_markedUnstraightening (F : D) [IsFibrant F] :
    ClassifiesCartesianFibration ((coherentMarkedUnstraighteningFunctor φ).obj F).hom.hom
      (cartesianClassifier (markedPresheafClassifier φ hFB F)) := by
  rw [cartesianClassifier_markedPresheafClassifier]
  have h := markedValues_of_projectiveFibrant hFB F
  have hr := rlp_markedAnodyne_unstraightening_of_projectiveFibrant φ hFB F
  have hp := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 hr).1
  let p := ((coherentMarkedUnstraighteningFunctor φ).obj F).hom.hom
  let e : Over.mk ((SSet.uliftFunctor.{u + 1, u}).map p) ≅
      Over.mk (Limits.pullback.snd ambientUniversalProjection.{u}.hom (ambientClassifier φ hFB F)) :=
    liftedUnstraighteningToAmbientPullbackIso F h.1 h.2 φ
  exact ⟨hp, e.hom.left, Over.w e.hom, MarkedSSet.isCartesianEdge_iso_hom e, .of_isIso _⟩

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MarkedSSet.sharpOrdinaryEnrichment sharpDiagramOrdinaryEnrichment
  MarkedSSet.sharpSliceOrdinaryEnrichment

variable [ModelCategory (MarkedSSetOver S)]
  (hCS : cofibrations (MarkedSSetOver S) = MarkedSSet.cofibrationsOver S)
  (hWS : weakEquivalences (MarkedSSetOver S) = MarkedSSet.cartesianEquivalences S)
  (hCB : cofibrations (MarkedSimplicialPresheafDiagram B) = projectiveCofibrations B)
  (hWB : weakEquivalences (MarkedSimplicialPresheafDiagram B) = projectiveWeakEquivalences B)

/-- On vertices the nerve map of marked unstraightening gives the Cartesian fibration
classified by the diagram of the original bifibrant presheaf. -/
theorem classifiesCartesianFibration_bifibrantRightNerveMap_vertex
    (x : (simplicialNerveFunctor.obj
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} D)) _⦋0⦌) :
    ClassifiesCartesianFibration
      (coherentNerveVertexEquiv (@bifibrantSimplicialCategory.{u, u + 1, u, u + 1}
        (MarkedSSetOver S) _ _ (MarkedSSet.sharpSliceOrdinaryEnrichment S).toEnrichedCategory)
        ((bifibrantRightNerveMap
          (isQuillenAdjunction_enriched φ hCS hWS hCB hWB)
          (MarkedSSet.isCofibrant_markedSSetOver S hCS)).app (op ⦋0⦌) x)).down.obj.hom.hom
      (cartesianClassifier (markedPresheafClassifier φ hFB (coherentNerveVertexEquiv
        (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} D) x).down.obj)) := by
  rw [bifibrantRightNerveMap_vertex]
  exact classifiesCartesianFibration_markedUnstraightening φ hFB _

end

end HigherAlgebra.AdjointableDiagrams
