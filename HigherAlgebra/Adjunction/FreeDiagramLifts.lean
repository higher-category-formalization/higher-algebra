module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.FullVertexImageFunctor
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.ClassifierDescent
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint

/-!
# Lifting diagrams of free objects

In the comparison argument for [HA 4.7.3.13–16](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=688),
one knows the universal arrows of a comparison functor on free objects first.
If these arrows are equivalences, full faithfulness on the free objects
allows us to lift a whole diagram before constructing a global left adjoint.

The last step transports a specified extension of the underlying diagram
along a monomorphism. In particular it preserves a given splitting up to
equivalence, with literal equality on restriction.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Adjunction

variable {C D B : SSet.{u}} [D.Quasicategory] [B.Quasicategory]
  {F : C ⟶ D} {F' : C ⟶ B} {U : D ⟶ B}

set_option backward.isDefEq.respectTransparency false in
/-- An invertible universal arrow controls maps from its representing object
to every object of the source. -/
private theorem isIso_hMap_of_universalEquivalence {b : B _⦋0⦌} {x : D _⦋0⦌}
    (α : Edge b (U.app (op ⦋0⦌) x)) (hα : IsUniversalArrow U b x α)
    (hi : IsIso (homMk α)) (y : D _⦋0⦌) : IsIso (mapHom U x y) := by
  have h₁ := (isIso_eEdge_iff α).2 hi
  have h₂ := isIso_preHom (eEdge α) (eVertex B (U.app (op ⦋0⦌) y))
  exact (isIso_comp_right_iff (mapHom U x y) (eHomWhiskerRight
    SimplicialGeometricHomotopyCategory (eEdge α) (eVertex B (U.app (op ⦋0⦌) y)))).1
    ((isIso_universalMappingMap_iff_geometric U b x y α).1 (hα y))

/-- If the comparisons from `F' c` to `U (F c)` are universal equivalences,
then the restriction of `U` to the full subcategory on the vertices `F c`
is fully faithful. No compatibility between the chosen comparisons is required. -/
public theorem isFullyFaithful_fullVertexImage_of_universalEquivalences
    (h : ∀ c : C _⦋0⦌, ∃ α : Edge (F'.app (op ⦋0⦌) c) (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) c)),
      IsUniversalArrow U _ _ α ∧ IsIso (homMk α)) :
    SimplicialMap.IsFullyFaithful ((fullVertexImage F).ι ≫ U) := by
  let i := (fullVertexImage F).ι
  have hi : SimplicialMap.IsFullyFaithful i :=
    isFullyFaithful_fullSubcategory_ι (fullVertexImageObjects F)
  refine (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).2
    fun x y ↦ ?_
  change IsIso (mapHom (i ≫ U) x y)
  rw [← mapHom_comp]
  have := isIso_hMap_of_fullyFaithful i hi x y
  have : IsIso (mapHom U (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y)) := by
    obtain ⟨c, hc⟩ := (mem_fullVertexImage_vertex_iff F x.val).1 x.property
    change IsIso (mapHom U x.val y.val)
    rw [← hc]
    obtain ⟨α, hu, he⟩ := h c
    exact isIso_hMap_of_universalEquivalence α hu he _
  infer_instance

/-- Lift a diagram termwise in the essential image of `F'` through `U`.
The lift is a coherent diagram with vertices in the actual image of `F`.
Given a comparison `G ≃ G' ∘ U`, any specified extension of the underlying
diagram along `i` transports to a strict extension for the lift. -/
public theorem exists_lift_of_free_diagram [C.Quasicategory] {G : D ⟶ C} {G' : B ⟶ C}
    (h : ∀ c : C _⦋0⦌, ∃ α : Edge (F'.app (op ⦋0⦌) c) (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) c)),
      IsUniversalArrow U _ _ α ∧ IsIso (homMk α))
    (ht : AreHomotopic G (U ≫ G')) {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    (b : K ⟶ B) (hb : ∀ k, essentialImageProperty F' (mk (b.app (op ⦋0⦌) k)))
    (W : L ⟶ C) (hW : i ≫ W = b ≫ G') :
    ∃ d : K ⟶ D, (∀ k, d.app (op ⦋0⦌) k ∈ Set.range (F.app (op ⦋0⦌))) ∧
      AreHomotopic (d ≫ U) b ∧
      ∃ W' : L ⟶ C, i ≫ W' = d ≫ G ∧ AreHomotopic W W' := by
  let j := (fullVertexImage F).ι ≫ U
  have hm (k) : essentialImageProperty j (mk (b.app (op ⦋0⦌) k)) := by
    obtain ⟨x, ⟨e⟩⟩ := hb k
    let c := HomotopyCategory.objEquiv x
    obtain ⟨α, _, hi⟩ := h c
    let y : (fullVertexImage F : SSet.{u}) _⦋0⦌ :=
      ⟨F.app (op ⦋0⦌) c, (mem_fullVertexImage_vertex_iff F _).2 ⟨c, rfl⟩⟩
    exact ⟨mk y, ⟨(asIso (homMk α)).symm ≪≫ e⟩⟩
  obtain ⟨a, ha⟩ := PresentableAdjointFunctor.exists_homotopic_factor_of_essentialImage b j
    (isFullyFaithful_fullVertexImage_of_universalEquivalences h) hm
  let d := a ≫ (fullVertexImage F).ι
  have hd : AreHomotopic (d ≫ U) b := by
    rw [show d ≫ U = a ≫ j from Category.assoc _ _ _]
    exact ha
  refine ⟨d, fun k ↦ (mem_fullVertexImage_vertex_iff F _).1 (a.app (op ⦋0⦌) k).property, hd, ?_⟩
  apply Quasicategories.exists_areHomotopic_extension i W
  rw [hW]
  refine (hd.symm.comp_right G').trans ?_
  rw [Category.assoc]
  exact ht.symm.comp_left d

end HigherAlgebra.Adjunction
