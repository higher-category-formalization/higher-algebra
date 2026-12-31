module

public import HigherAlgebra.AdjointableDiagrams.MarkedUnstraightening
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherAlgebra.DoldKan.EnrichedFunctorEquivalence
import HigherToposTheory.Chapter4.MixedNerveInvariance
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# The two bifibrant diagram nerves for marked straightening

The source of marked unstraightening in HTT 3.2.0.1 has lifted objects and lifted hom
simplicial sets. The projective restriction in the ambient case of corrected HTT 4.2.4.4
starts at the mixed-universe nerve of a full subcategory of strict enriched diagrams.

For HA 4.7.4.17 we compare these sources. We first lower the hom universe, keeping the same
objects. We then apply the enriched comparison on bifibrant objects. The comparison on
vertices is the ordinary marked diagram functor, after removing the object lift.
-/

public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory Opposite
open HigherToposTheory.MarkedSimplicialPresheafDiagram HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.NativeCoherentOpposite (O)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] uliftEnrichment MarkedSSet.sharpOrdinaryEnrichment
  sharpDiagramOrdinaryEnrichment

variable {B : SmallSimplicialCategory.{u}} [ModelCategory MarkedSSet.{u}]
  [ModelCategory (MarkedSimplicialPresheafDiagram B)]
  (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
  (P : ProjectiveModel (O B) MarkedSSet.sharpEnrichedTensors)
  (hFB : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B)
  (hWB : weakEquivalences (MarkedSimplicialPresheafDiagram B) = projectiveWeakEquivalences B)

local notation "D" => MarkedSimplicialPresheafDiagram B

private abbrev liftedPresheaves (B : SmallSimplicialCategory.{u})
    [ModelCategory (MarkedSimplicialPresheafDiagram B)] :=
  ForgetEnrichment SSet.{u} (ULift.{u + 1} (BifibrantObject (MarkedSimplicialPresheafDiagram B)))

include hC hW hFB hWB in
private def onBifibrantDiagrams :
    letI := P.model
    EnrichedFunctor SSet.{u} (liftedPresheaves B) (ForgetEnrichment SSet.{u}
      (bifibrantDiagrams (O B) (⊤ : ObjectProperty MarkedSSet.{u})).FullSubcategory) :=
  letI := P.model
  { obj := fun X ↦ ⟨(markedDiagramComparison B).obj X.down.obj,
      (bifibrant_markedDiagramComparison_iff hC hW P hFB hWB X.down.obj).1 X.down.property⟩
    map := fun X Y ↦ (markedDiagramComparison B).map X.down.obj Y.down.obj
    map_id := fun X ↦ (markedDiagramComparison B).map_id X.down.obj
    map_comp := fun X Y Z ↦ (markedDiagramComparison B).map_comp X.down.obj Y.down.obj Z.down.obj }

include hC hW hFB hWB in
/-- From the lifted nerve used for unstraightening to the nerve used for projective
restriction on the enriched opposite of the index. -/
def markedDiagramComparisonNerve :
    letI := P.model
    simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} D) ⟶
      enrichedNerve (bifibrantDiagrams (O B) (⊤ : ObjectProperty MarkedSSet.{u})).FullSubcategory :=
  letI := P.model
  (simplicialNerveEnrichmentULiftIso.{u, u + 1} (liftedPresheaves B)).hom ≫
    SimplicialNerve.map (onBifibrantDiagrams hC hW P hFB hWB)

/-- The vertex represented by a marked presheaf maps to its original enriched diagram. -/
theorem markedDiagramComparisonNerve_vertex
    (x : (simplicialNerveFunctor.obj
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} D)) _⦋0⦌) :
    letI := P.model
    (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
      (bifibrantDiagrams (O B) (⊤ : ObjectProperty MarkedSSet.{u})).FullSubcategory)
        ((markedDiagramComparisonNerve hC hW P hFB hWB).app (op ⦋0⦌) x)).obj =
      (toEnrichedFunctorDiagram B).obj (coherentNerveVertexEquiv
        (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} D) x).down.obj := by
  let := P.model
  have h := simplicialNerveEnrichmentULiftIso_vertex.{u, u + 1} (liftedPresheaves B) x
  exact (markedDiagramComparison_obj _).trans
    (congrArg (fun X : liftedPresheaves B ↦ (toEnrichedFunctorDiagram B).obj X.down.obj) h)

include hC hW hFB hWB in
private theorem essentiallySurjective_onBifibrantDiagrams :
    letI := P.model
    SimplicialFunctor.IsEssentiallySurjective (onBifibrantDiagrams hC hW P hFB hWB) := by
  let := P.model
  let : ModelCategory (EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u}) := P.model
  apply isEssentiallySurjective_of_iso
  intro Y
  let U := toEnrichedFunctorDiagram B
  let X := U.objPreimage Y.obj
  let e : (markedDiagramComparison B).obj X ≅ Y.obj :=
    eqToIso (markedDiagramComparison_obj X) ≪≫ U.objObjPreimageIso Y.obj
  have : IsCofibrant Y.obj := Y.property.2.1
  have : IsFibrant Y.obj := Y.property.2.2
  have hX := (bifibrant_markedDiagramComparison_iff hC hW P hFB hWB X).2
    ⟨fun _ ↦ trivial, isCofibrant_of_cofibration e.inv, isFibrant_of_fibration e.hom⟩
  let Z : liftedPresheaves B := ULift.up (show BifibrantObject D from ⟨X, hX⟩)
  let A := bifibrantDiagrams (O B) (⊤ : ObjectProperty MarkedSSet.{u})
  let i : ForgetEnrichment.to SSet.{u} ((onBifibrantDiagrams hC hW P hFB hWB).obj Z) ≅
      ForgetEnrichment.to SSet.{u} Y := A.isoMk e
  exact ⟨Z, ⟨(ForgetEnrichment.equivInverse SSet.{u} A.FullSubcategory).mapIso i⟩⟩

open HigherToposTheory.EnrichedFunctorCategory (diagramTensors diagramCotensors)

include hC hW hFB hWB in
/-- For every small simplicial index the comparison is a categorical equivalence.
The model on enriched diagrams can be any projective model for the sharp tensor. -/
theorem markedDiagramComparisonNerve_categoricalEquivalence :
    letI := P.model
    SSet.categoricalEquivalences (markedDiagramComparisonNerve hC hW P hFB hWB) := by
  let := P.model
  let F := onBifibrantDiagrams hC hW P hFB hWB
  let T := ForgetEnrichment SSet.{u}
    (bifibrantDiagrams (O B) (⊤ : ObjectProperty MarkedSSet.{u})).FullSubcategory
  have he (X Y : liftedPresheaves B) : IsIso (F.map X Y) :=
    isIso_markedDiagramComparison_map X.down.obj Y.down.obj
  have ht (X Y : T) : (X ⟶[SSet.{u}] Y).KanComplex := by
    let := X.property.2.1
    let := Y.property.2.2
    exact (diagramTensors (C := O B) MarkedSSet.sharpEnrichedTensors.{u}).kanComplex_hom
      (diagramCotensors (C := O B) MarkedSSet.sharpEnrichedCotensors.{u})
      P.compatible X.obj Y.obj
  have hs (X Y : liftedPresheaves B) : (X ⟶[SSet.{u}] Y).KanComplex := by
    have := ht (F.obj X) (F.obj Y)
    exact LeanFormalizations.Quasicategories.kanComplex_of_iso (F.map X Y)
  have hF : SimplicialFunctor.IsFullyFaithful F := by
    refine (SimplicialFunctor.isFullyFaithful_iff_weakEquivalence F).2 fun X Y ↦ ?_
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    infer_instance
  have h := (SimplicialFunctor.isGeometricEquivalence_iff_simplicialNerve F).1
    ((SimplicialFunctor.isGeometricEquivalence_iff F).2
      ⟨hF, essentiallySurjective_onBifibrantDiagrams hC hW P hFB hWB⟩)
  exact SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_isIso
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} (liftedPresheaves B)).hom)
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 h)

end

end HigherAlgebra.AdjointableDiagrams
