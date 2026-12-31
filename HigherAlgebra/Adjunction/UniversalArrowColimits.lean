module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
import all HigherAlgebra.Adjunction.FreeDiagramLifts
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
import HigherToposTheory.Chapter5.HomotopicCones
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.PresheafRecognition
import all HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint

/-!
# Invertible universal arrows at preserved colimits

In [HA 4.7.3.13 and 4.7.3.16](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=688),
one first finds invertible universal arrows at free objects and lifts a diagram
of such objects. Here we pass from the terms of the lifted diagram to its
colimit, assuming the comparison functor preserves this colimit.

For each target, the comparison on mapping spaces out of the colimit
is an equivalence because the comparisons out of all the terms are.
This gives the corepresentability step without constructing a global adjoint.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Adjunction

variable {K D B : SSet.{u}} [D.Quasicategory] [B.Quasicategory] {U : D ⟶ B}

private theorem geometric_rightMappingSpaceMap_iff_isIso_mapHom (U : D ⟶ B) (x y : D _⦋0⦌) :
    simplicialGeometricWeakEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap U x y) ↔
      IsIso (mapHom U x y) := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    ← isIso_geometricMap_iff, ← isIso_comp_right_iff _ (rightMappingSpaceHomotopyIso _ _).hom,
    rightMappingSpaceHomotopyIso_naturality, isIso_comp_left_iff]

variable {q : simplicialRightCone K ⟶ D}

set_option backward.isDefEq.respectTransparency false in
/-- Suppose that `U` preserves a colimit and each object of the diagram receives,
after applying `U`, an invertible universal arrow. Then every equivalence into
the image of the cone point is universal for `U`. -/
public theorem isUniversalArrow_of_preserved_colimit
    (hq : IsColimitDiagram q) (hU : IsColimitDiagram (q ≫ U))
    (h : ∀ k : K _⦋0⦌, ∃ (b : B _⦋0⦌)
      (α : Edge b (U.app (op ⦋0⦌) ((colimitConeDiagram q).app (op ⦋0⦌) k))),
      IsUniversalArrow U b _ α ∧ IsIso (homMk α))
    {b : B _⦋0⦌} (α : Edge b (U.app (op ⦋0⦌) (colimitConeApex q)))
    (hi : IsIso (homMk α)) : IsUniversalArrow U b (colimitConeApex q) α := by
  intro y
  have hm : IsIso (mapHom U (colimitConeApex q) y) := by
    apply (geometric_rightMappingSpaceMap_iff_isIso_mapHom U _ y).1
    apply geometric_rightMappingSpaceMap_of_colimit U q y hq hU
    intro k
    obtain ⟨_, β, hβ, he⟩ := h k
    exact (geometric_rightMappingSpaceMap_iff_isIso_mapHom U _ y).2
      (isIso_hMap_of_universalEquivalence β hβ he y)
  have h₁ := (isIso_eEdge_iff α).2 hi
  have h₂ := isIso_preHom (eEdge α) (eVertex B (U.app (op ⦋0⦌) y))
  apply (isIso_universalMappingMap_iff_geometric U b (colimitConeApex q) y α).2
  change IsIso (mapHom U (colimitConeApex q) y ≫
    eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge α)
      (eVertex B (U.app (op ⦋0⦌) y)))
  infer_instance

/-- Given a second colimit whose diagram is naturally equivalent to the image
of the first, its specified cone point admits an invertible universal arrow
to the image of the first cone point. -/
public theorem exists_universalArrow_of_colimit
    (hq : IsColimitDiagram q) (hU : IsColimitDiagram (q ≫ U))
    (h : ∀ k : K _⦋0⦌, ∃ (b : B _⦋0⦌)
      (α : Edge b (U.app (op ⦋0⦌) ((colimitConeDiagram q).app (op ⦋0⦌) k))),
      IsUniversalArrow U b _ α ∧ IsIso (homMk α))
    {p : simplicialRightCone K ⟶ B} (hp : IsColimitDiagram p)
    (hb : AreHomotopic (colimitConeDiagram q ≫ U) (colimitConeDiagram p)) :
    ∃ α : Edge (colimitConeApex p) (U.app (op ⦋0⦌) (colimitConeApex q)),
      IsUniversalArrow U (colimitConeApex p) (colimitConeApex q) α ∧ IsIso (homMk α) := by
  have hc : AreHomotopic p (q ≫ U) := hp.areHomotopic hU hb.symm
  obtain ⟨e⟩ : Nonempty (mk (colimitConeApex p) ≅ mk (U.app (op ⦋0⦌) (colimitConeApex q))) :=
    hc.nonempty_iso_app (SSet.yonedaEquiv (simplicialJoinInr K Δ[0]))
  obtain ⟨α, hα⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom e.hom
  have hi : IsIso (homMk α) := (congrArg (fun f ↦ IsIso f) hα).mpr e.isIso_hom
  exact ⟨α, isUniversalArrow_of_preserved_colimit hq hU h α hi, hi⟩

end HigherAlgebra.Adjunction
