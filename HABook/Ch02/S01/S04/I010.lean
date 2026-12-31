module

public import HASpec.Ch02.S01.S04.I010
import HigherAlgebra.MarkedSimplicialSet.AbsoluteEquivalences
import HigherAlgebra.MarkedSimplicialSet.BifibrantNerve
import HigherAlgebra.MarkedSimplicialSet.ConstantModel
import HigherAlgebra.Operad.BifibrantPreoperads
import HigherAlgebra.Operad.ConstantPreoperads
import HigherAlgebra.Operad.UnderlyingCategoryAdjoint
import HigherAlgebra.Operad.UnderlyingCategoryUnit
import HigherAlgebra.Operad.UnderlyingMarked

public section

open CategoryTheory HigherAlgebra HigherAlgebra.MarkedOver HigherAlgebra.Operad HomotopicalAlgebra
open HigherAlgebra.Operad.SmallInfinityOperad HigherAlgebra.Quasicategory Limits SSet
open HigherToposTheory (MarkedSSet catInfinity simplicialGeometricWeakEquivalences
  simplicialULiftExpComparison)
open HigherToposTheory.MarkedSSet (markedCoreMap)
open HigherToposTheory.MarkedCartesianExcellentModel
open scoped Simplicial

universe u

namespace HABook

/-- The marked simplicial set `N(Fin∗)` with the inert edges marked. -/
private abbrev base : MarkedSSet.{u} := ⟨FinitePointed.nerve.{u}, inertEdges, const_mem_inertEdges⟩

/-- The fiber product of the marked simplicial set of `p` with the point `⟨1⟩`. -/
private noncomputable abbrev fiberProduct {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) :
    MarkedSSet.{u} :=
  pullback (⟨p, fun he ↦ (naturalPreoperad p).property _ he⟩ :
      (naturalPreoperad p).obj.left ⟶ base)
    (⟨SSet.const vertexOne, fun _ ↦ const_vertexOne_mem⟩ : MarkedSSet.flat.obj Δ[0] ⟶ base)

/-- The fiber products of ∞-operads with the point `⟨1⟩` are the ∞-categories with marked
equivalences. -/
private theorem exists_iso_fiberProduct_iff (Y : MarkedSSet.{u}) :
    (∃ (O : SSet.{u}) (_ : O.Quasicategory) (p : O ⟶ FinitePointed.nerve.{u}),
      IsInfinityOperad p ∧ Nonempty (Y ≅ fiberProduct p)) ↔
        ∃ (C : SSet.{u}) (_ : C.Quasicategory), Nonempty (Y ≅ equivalenceMarking C) := by
  have key {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) :
      Nonempty (fiberObj vertexOne (naturalPreoperad p) ≅ fiberProduct p) := by
    obtain ⟨q, hq⟩ := isPullback_fiber base.{u} vertexOne (naturalPreoperad p)
    exact ⟨hq.isoPullback⟩
  rw [← exists_iso_fiberObj_preoperad_iff]
  exact ⟨fun ⟨O, _, p, hp, ⟨i⟩⟩ ↦ ⟨⟨⟨O, p⟩, ‹_›, hp⟩, (key p).map fun j ↦ i ≪≫ j.symm⟩,
    fun ⟨P, ⟨i⟩⟩ ↦ ⟨P.1.1, P.2.choose, P.1.2, P.2.choose_spec, (key P.1.2).map fun j ↦ i ≪≫ j⟩⟩

/-- The mapping space of two ∞-operads is the largest Kan complex in the ∞-category of maps of
∞-operads. -/
private theorem exists_hom_iso (P Q : SmallInfinityOperad.{u}) :
    ∃ θ : (P ⟶[SSet.{u}] Q) ≅
        (equivalenceCore (mapsOverSubcomplex P.1.2 Q.1.2 (IsOperadMap P.1.2 Q.1.2)) : SSet.{u}),
      θ.hom ≫ (equivalenceCore (mapsOverSubcomplex P.1.2 Q.1.2 (IsOperadMap P.1.2 Q.1.2))).ι ≫
        mapsOverInclusion P.1.2 Q.1.2 (IsOperadMap P.1.2 Q.1.2) =
          homInclusion P.preoperad Q.preoperad :=
  exists_hom_naturalPreoperad_iso P.1.2 Q.isInfinityOperad

/-- The inclusion of the fiber over `⟨1⟩`, given as the counit of the adjunction. -/
private noncomputable abbrev counit (P : SmallInfinityOperad.{u}) : P.underlying.1 ⟶ P.1.1 :=
  ((constFiberAdjunction const_vertexOne_mem).counit.app P.preoperad).hom.left.hom

/-- The counit is the base change of the point `⟨1⟩`. -/
private theorem exists_isPullback_counit (P : SmallInfinityOperad.{u}) :
    ∃ s, IsPullback (counit P) s P.1.2 (SSet.const vertexOne : (Δ[0] : SSet.{u}) ⟶ _) := by
  refine ⟨pullback.snd P.1.2 (SSet.const vertexOne), ?_⟩
  rw [counit, constFiberAdjunction_counit_app]
  exact IsPullback.of_hasPullback P.1.2 (SSet.const vertexOne)

/-- The formula for the functor of underlying ∞-categories in terms of the counit. -/
private theorem underlyingMap_comp_counit (P Q : SmallInfinityOperad.{u}) :
    underlyingMap P Q ≫ catInfinity.homInclusion P.underlying Q.underlying ≫
        (ihom (SSet.uliftFunctor.{u + 1, u}.obj P.underlying.1)).map
          (SSet.uliftFunctor.{u + 1, u}.map (counit Q)) =
      SSet.uliftFunctor.{u + 1, u}.map (homInclusion P.preoperad Q.preoperad) ≫
        simplicialULiftExpComparison.{u, u + 1} P.1.1 Q.1.1 ≫
          (MonoidalClosed.pre (SSet.uliftFunctor.{u + 1, u}.map (counit P))).app
            (SSet.uliftFunctor.{u + 1, u}.obj Q.1.1) := by
  rw [counit, counit, constFiberAdjunction_counit_app, constFiberAdjunction_counit_app]
  exact underlyingMap_comp_homInclusion P Q

/-- Higher Algebra, Remark 2.1.4.10. The slice over the point `⟨1⟩` is the category of marked
simplicial sets, and `slicePoint_iff` identifies the induced model structure with the marked model
structure. The constant objects over `⟨1⟩` and the fibers over `⟨1⟩` are the Quillen adjunction. The
last clauses are the general results on bifibrant objects and on the functor of underlying
∞-categories. -/
theorem operadicSliceModelStructure : HASpec.operadicSliceModelStructure.{u} := by
  obtain ⟨M, hC, hW, -, -, -, hF, -⟩ := exists_modelCategory.{u}
  let := M
  have hC' ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y) :
      Cofibration f ↔ Mono f.hom.left.hom := by
    rw [cofibration_iff, hC]
    rfl
  let := absoluteCartesianModelCategory.{u}
  have h₁ := cofibration_const_map_iff hC'
  have h₂ := weakEquivalence_const_map_iff hW
  have h₃ {X X' : MarkedSSet.{u}} (α : X ⟶ X') : WeakEquivalence α ↔
      ∀ (C : SSet.{u}) [C.Quasicategory], simplicialGeometricWeakEquivalences
        (markedCoreMap ((MonoidalClosed.pre α).app (equivalenceMarking C))) := by
    rw [weakEquivalence_iff, absoluteCartesianModelCategory_weakEquivalences,
      absoluteCartesianEquivalences_iff]
  refine ⟨M, ⟨hC', fun X Y f ↦ (hW f).trans forall_isMarkedOperad_iff⟩,
    isEquivalence_slicePoint const_vertexOne_mem, slicePoint_iff const_vertexOne_mem h₁ h₂,
    fun X X' α ↦ ⟨?_, ?_, ?_⟩, fun Y ↦ ?_, exists_equivalenceMarking_functor,
    fun X ↦ ⟨constIso const_vertexOne_mem X.left
      (hom_eq_const_of_hom_point const_vertexOne_mem X.hom), rfl⟩,
    (fiber vertexOne : MarkedOver inertEdges.{u} ⥤ MarkedSSet.{u}),
    constFiberAdjunction const_vertexOne_mem,
    isQuillenAdjunction_constFiberAdjunction const_vertexOne_mem h₁ h₂,
    isPullback_fiber base.{u} vertexOne, exists_hom_iso,
    isCategoricalEquivalence_bifibrant hC' hF, fun P ↦ (underlying P).2,
    fun P ↦ ⟨fiberObj_preoperad P, exists_isPullback_counit P⟩, underlyingMap,
    eId_comp_underlyingMap, eComp_comp_underlyingMap, underlyingMap_comp_counit,
    exists_isQuasicategoryLeftAdjoint_underlyingFunctor,
    fun L η hη x ↦ ?_⟩
  · rw [cofibration_iff, absoluteCartesianModelCategory_cofibrations, MarkedSSet.cofibrations_iff]
  · refine (h₃ α).trans ⟨fun h O _ p hp ↦ ?_, fun h C _ ↦ ?_⟩
    · obtain ⟨C, _, ⟨i⟩⟩ :=
        (exists_iso_fiberProduct_iff (fiberProduct p)).1 ⟨O, _, p, hp, ⟨Iso.refl _⟩⟩
      exact (hasSimplicialHomotopyInverse_markedCoreMap_pre_iff α i).2 (h C)
    · obtain ⟨O, _, p, hp, ⟨i⟩⟩ :=
        (exists_iso_fiberProduct_iff (equivalenceMarking C)).2 ⟨C, _, ⟨Iso.refl _⟩⟩
      exact (hasSimplicialHomotopyInverse_markedCoreMap_pre_iff α i.symm).1 (h O p hp)
  · exact (h₃ α).trans (forall_congr' fun C ↦ forall_congr' fun _ ↦
      (hasSimplicialHomotopyInverse_markedCoreMap_pre_iff α (Iso.refl _)).symm)
  · exact exists_iso_fiberProduct_iff Y
  · obtain ⟨w, hw, h⟩ := exists_weakEquivalence_of_isUnit η hη x
    exact ⟨w, (hW w).2 hw, h⟩

end HABook
