module

public import HigherAlgebra.MarkedSimplicialSet.ConstantMappingSpace
public import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
import HigherToposTheory.Chapter3.FlatMarkingQuillenEquivalence
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import HigherToposTheory.Chapter6.CartesianSectionColimitComparison
import HigherToposTheory.Chapter6.FiniteLimitCompletionSelectedFibers

/-!
# Mapping spaces of marked simplicial sets into ∞-categories

A map of marked simplicial sets is a weak equivalence in the marked model structure if and only if
it induces weak homotopy equivalences on the mapping spaces into all ∞-categories with marked
equivalences (`absoluteCartesianEquivalences_iff`). These mapping spaces are Kan complexes
(`kanComplex_sharpMap_equivalenceMarking`).

As an application, marking the equivalences of an ∞-category is a weak equivalence
(`absoluteCartesianEquivalences_flatToEquivalenceMarking`).

By definition the weak equivalences are described by mapping spaces of marked simplicial sets over
the point. We compare them with the mapping spaces of marked simplicial sets by the results on
constant objects.
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.SimplicialCategory MonoidalClosed SSet
open HigherToposTheory (IsCartesianFibration MarkedSSet MarkedSSetOver
  simplicialGeometricWeakEquivalences)
open HigherToposTheory.FiniteLimitColimit (homotopyInverse_iff_geometricWeakEquivalence)
open HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherAlgebra

private abbrev vertex : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)

private theorem hv : SSet.const vertex ∈ (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[0])) := trivial

/-- Restriction along `f` in the enrichment is the restriction of marked mapping spaces. -/
private theorem precomp_eq {X X' Y : MarkedOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[0]))}
    (f : X ⟶ X') : precomp f Y = sharpMapOverPrecomp f.hom Y.obj := by
  have h : flatMapOverPrecomp f.hom Y.obj ≫ (flatMapOver X.obj Y.obj).ι ≫
      (ihomSubcomplex X.obj.left Y.obj.left).ι = (flatMapOver X'.obj Y.obj).ι ≫
        (ihomSubcomplex X'.obj.left Y.obj.left).ι ≫
          (pre f.hom.left.hom).app Y.obj.left.obj := by
    have e := congrArg MarkedSSet.Hom.hom (markedMapOverEquiv_comp_precomp f.hom Y.obj (𝟙 _))
    rw [Category.id_comp] at e
    refine uncurry_injective (e.trans ?_)
    exact (uncurry_pre_app _ _ _).symm
  refine (cancel_mono (homInclusion X Y)).1 ((precomp_comp_homInclusion f Y).trans ?_)
  refine Eq.trans ?_ (sharpMapOverPrecomp_ι_assoc f.hom Y.obj _).symm
  exact (Category.assoc _ _ _).trans (congrArg ((sharpMapOver X'.obj Y.obj).ι ≫ ·)
    ((Category.assoc _ _ _).trans h.symm))

/-- Over the point, the Cartesian edges are the equivalences. -/
private theorem natural_eq (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ Δ[0])
    (hp : IsCartesianFibration p) : natural p hp = equivalenceMarking C := by
  obtain rfl := stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from C) p
  have : (naturalQuasicategory C).obj.Quasicategory := ‹_›
  exact eq_equivalenceMarking (naturalQuasicategory C) mem_naturalQuasicategory_marked_iff

private theorem kanComplex_hom (X : MarkedSSet.{u}) (C : SSet.{u}) [C.Quasicategory] :
    ((const hv).obj X ⟶[SSet.{u}] (const hv).obj (equivalenceMarking C)).KanComplex := by
  have hp := HigherToposTheory.MarkedSSet.isCartesianFibration_toPoint C
  have h := rlp_markedAnodyne_naturalHom hp
  have key {N : MarkedSSet.{u}} (hN : N = equivalenceMarking C) (f : N ⟶ sharp.obj Δ[0])
      (hf : markedAnodyne.rlp f) :
      markedAnodyne.rlp ((const hv).obj (equivalenceMarking C)).obj.hom := by
    subst hN
    exact (MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) :
      f = ((const hv).obj (equivalenceMarking C)).obj.hom) ▸ hf
  exact (isGreatest_kanSubcomplex_sharpMapOver _ (key (natural_eq C _ hp) _ h)).1

/-- The mapping space from a marked simplicial set to an ∞-category with marked equivalences is a
Kan complex. -/
theorem kanComplex_sharpMap_equivalenceMarking (X : MarkedSSet.{u}) (C : SSet.{u})
    [C.Quasicategory] : (MarkedSSet.sharpMap X (equivalenceMarking C) : SSet.{u}).KanComplex := by
  have := kanComplex_hom X C
  obtain ⟨i, -⟩ := exists_const_hom_iso hv X ((const hv).obj (equivalenceMarking C))
  exact HigherToposTheory.CartesianSectionComparison.kanComplex_of_iso
    (i ≪≫ markedCoreFunctor.mapIso ((ihom X).mapIso (fiberConstIso hv _))).symm

/-- A map of marked simplicial sets over the point is a weak equivalence if and only if it is a weak
equivalence of marked simplicial sets. -/
private theorem absoluteCartesianEquivalences_left_iff {X X' : MarkedSSetOver (Δ[0] : SSet.{u})}
    (g : X ⟶ X') : absoluteCartesianEquivalences g.left ↔ IsCartesianEquivalence g := by
  have key (Y Y' : MarkedSSet.{u}) (β : Y ⟶ Y') (f g : Y ⟶ sharp.obj Δ[0])
      (f' g' : Y' ⟶ sharp.obj Δ[0]) (h : β ≫ f' = f) (h' : β ≫ g' = g) :
      IsCartesianEquivalence (Over.homMk β h : Over.mk f ⟶ Over.mk f') ↔
        IsCartesianEquivalence (Over.homMk β h' : Over.mk g ⟶ Over.mk g') := by
    obtain rfl := isTerminalSharpPoint.hom_ext f' g'
    subst h h'
    rfl
  exact key X.left X'.left g.left _ _ _ _ (isTerminalSharpPoint.hom_ext _ _) (Over.w g)

/-- A map of marked simplicial sets is a weak equivalence if and only if it induces weak homotopy
equivalences on the mapping spaces into all ∞-categories with marked equivalences. -/
theorem absoluteCartesianEquivalences_iff {X X' : MarkedSSet.{u}} (α : X ⟶ X') :
    absoluteCartesianEquivalences α ↔ ∀ (C : SSet.{u}) [C.Quasicategory],
      simplicialGeometricWeakEquivalences (markedCoreMap ((pre α).app (equivalenceMarking C))) := by
  have h₁ : absoluteCartesianEquivalences α ↔ IsCartesianEquivalence ((const hv).map α).hom :=
    absoluteCartesianEquivalences_left_iff ((const hv).map α).hom
  have h₂ (C : SSet.{u}) [C.Quasicategory] :
      simplicialGeometricWeakEquivalences (markedCoreMap ((pre α).app (equivalenceMarking C))) ↔
        HasSimplicialHomotopyInverse (precomp ((const hv).map α)
          ((const hv).obj (equivalenceMarking C))) := by
    have := kanComplex_hom X C
    have := kanComplex_hom X' C
    rw [homotopyInverse_iff_geometricWeakEquivalence]
    obtain ⟨e⟩ := nonempty_precomp_const_map_iso hv α (fiberConstIso hv (equivalenceMarking C))
    exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff e).symm
  rw [h₁, isCartesianEquivalence_iff_sharpMapOverPrecomp]
  have h₃ {Z : SSet.{u}} (p : Z ⟶ Δ[0]) (hp : IsCartesianFibration p) (_ : Z.Quasicategory) :
      MarkedSSetOver.mk (natural p hp) p = ((const hv).obj (equivalenceMarking Z)).obj := by
    obtain rfl := stdSimplex.isTerminalObj₀.hom_ext (SSet.const vertex) p
    have := natural_eq Z _ hp
    have key {N N' : MarkedSSet.{u}} (h : N = N') (f : N ⟶ sharp.obj Δ[0])
        (f' : N' ⟶ sharp.obj Δ[0]) : Over.mk f = Over.mk f' := by
      subst h
      rw [isTerminalSharpPoint.hom_ext f f']
    exact key this _ _
  refine ⟨fun h C _ ↦ (h₂ C).2 ?_, fun h Z p hp ↦ ?_⟩
  · have hp := HigherToposTheory.MarkedSSet.isCartesianFibration_toPoint C
    have h' := h _ hp
    rw [h₃ _ hp ‹_›] at h'
    exact (precomp_eq _).symm ▸ h'
  · have := hp.innerFibration
    have := quasicategory_of_innerFibration p
    have h' := (h₂ Z).1 (h Z)
    rw [precomp_eq] at h'
    exact (h₃ p hp this).symm ▸ h'

/-- Marking the equivalences of an ∞-category is a weak equivalence of marked simplicial sets. -/
theorem absoluteCartesianEquivalences_flatToEquivalenceMarking (C : SSet.{u}) [C.Quasicategory] :
    absoluteCartesianEquivalences (flatToEquivalenceMarking C) := by
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let p : C ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from C
  have hp : IsCartesianFibration p := HigherToposTheory.MarkedSSet.isCartesianFibration_toPoint C
  have h := (absoluteCartesianEquivalences_left_iff _).2
    ((HigherToposTheory.MarkedSSet.flatOver_mate_iff_of_natural hp (𝟙 (Over.mk p))).2
      (MorphismProperty.id_mem _ _))
  have key {N : MarkedSSet.{u}} (hN : N = equivalenceMarking C) (a : MarkedSSet.flat.obj C ⟶ N)
      (ha : HEq a.hom (𝟙 C)) (h : absoluteCartesianEquivalences a) :
      absoluteCartesianEquivalences (flatToEquivalenceMarking C) := by
    subst hN
    exact (MarkedSSet.hom_ext (eq_of_heq ha) : a = flatToEquivalenceMarking C) ▸ h
  exact key (natural_eq C p hp) _ HEq.rfl h

/-- The two descriptions of the weak equivalences by homotopy equivalences and by weak homotopy
equivalences agree for every marked simplicial set that is isomorphic to an ∞-category with its
equivalences marked. -/
theorem hasSimplicialHomotopyInverse_markedCoreMap_pre_iff {X X' Y : MarkedSSet.{u}} (α : X ⟶ X')
    {C : SSet.{u}} [C.Quasicategory] (i : Y ≅ equivalenceMarking C) :
    HasSimplicialHomotopyInverse (markedCoreMap ((pre α).app Y)) ↔
      simplicialGeometricWeakEquivalences (markedCoreMap ((pre α).app (equivalenceMarking C))) := by
  let e (A : MarkedSSet.{u}) := markedCoreFunctor.mapIso ((ihom A).mapIso i)
  have : (markedCoreFunctor.obj ((ihom X).obj (equivalenceMarking C))).KanComplex :=
    kanComplex_sharpMap_equivalenceMarking X C
  have : (markedCoreFunctor.obj ((ihom X').obj (equivalenceMarking C))).KanComplex :=
    kanComplex_sharpMap_equivalenceMarking X' C
  have : (markedCoreFunctor.obj ((ihom X).obj Y)).KanComplex :=
    HigherToposTheory.CartesianSectionComparison.kanComplex_of_iso (e X)
  have : (markedCoreFunctor.obj ((ihom X').obj Y)).KanComplex :=
    HigherToposTheory.CartesianSectionComparison.kanComplex_of_iso (e X')
  refine (homotopyInverse_iff_geometricWeakEquivalence _).trans
    (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff (Arrow.isoMk (e X') (e X) ?_))
  exact (markedCoreFunctor.map_comp _ _).symm.trans ((congrArg markedCoreFunctor.map
    ((pre α).naturality i.hom)).trans (markedCoreFunctor.map_comp _ _))

end HigherAlgebra
