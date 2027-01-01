module

public import HASpec.Ch01.S04.S03.I006
import HABook.Ch01.S04.S03.I004
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Limits.CompactCoproducts
import HigherAlgebra.Limits.EndofunctorTower
import HigherAlgebra.Limits.PullbackCancellation
import all HigherAlgebra.Limits.TowerColimits
import all HigherAlgebra.Limits.TowerProjection
import all HigherAlgebra.Nerve.AbelianProjectiveObjects
import HigherAlgebra.Pointed.CofiberSequences
import HigherAlgebra.Pointed.LoopFunctor
import HigherAlgebra.Pointed.LoopTower
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.PointedObjects.Free
import all HigherAlgebra.PointedObjects.SiftedLoops
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import all HigherAlgebra.SimplicialSet.LeftConeOnTargets
import HigherAlgebra.Spectra.LoopTower
import HigherAlgebra.Spectra.ShiftedEvaluation
import all HigherAlgebra.Spectra.SphereDetection
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.AdditiveHomotopyCategory
import HigherAlgebra.Stable.CompleteTStructure
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.LoopObjects
import HigherAlgebra.Stable.OrthogonalObjects
import HigherAlgebra.Stable.RightCompleteTStructure
import HigherAlgebra.Stable.ShiftFunctors
import HigherAlgebra.Stable.SuspensionObjects
import HigherAlgebra.Stable.TStructure
import all HigherAlgebra.Stable.TStructureColimits
import HigherAlgebra.Stable.TruncatedConnectiveObjects
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.LeftAnodyneProducts
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import all HigherToposTheory.Chapter5.AccessibleIntersections
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.CoherentHomotopyFibers
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter5.PresentableSpaceCotensors
import HigherToposTheory.Chapter5.PresheafPresentability
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
import HigherToposTheory.Chapter6.ComponentsOfDiagrams
import HigherToposTheory.Chapter6.ConnectedObjects
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.DiscreteEssentialImageLevelShift
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeibnizCotensorConnectivity
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import HigherToposTheory.Chapter6.PointedObjectsFibration
import all HigherToposTheory.Chapter6.PresentableNCategories
import all HigherToposTheory.Chapter6.PresheafMappingContractibility
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.RealizationPrismDegree
import HigherToposTheory.Chapter6.SpacesZeroTruncation
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLeftExact
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import all HigherToposTheory.Chapter6.TruncatedTransformationAccessibility
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
import all HigherToposTheory.Chapter7.ClosedSubtoposLocalization
import HigherToposTheory.Chapter7.EilenbergMacLaneClassification
import all HigherToposTheory.Chapter7.GroupObjectMultiplication
import HigherToposTheory.Chapter7.HomotopyGroupLoopObjects
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.NerveGroupObjects
import all HigherToposTheory.Chapter7.NisnevichToposHypercomplete
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PresentableLeftExactFilteredColimits
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.SpacesPointClasses
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import all LeanFormalizations.Quasicategories.CocartesianSectionEvaluation
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra HigherAlgebra.Stable
open HigherAlgebra.Pointed
open HigherAlgebra.Triangulated
open LeanFormalizations.Quasicategories (IsFinal IsZero leftMappingSpace)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HABook

private noncomputable abbrev Sp : SSet.{u + 1} := spectrumObjects spaces.{u}

private noncomputable abbrev finitePoint : (finiteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)

private def IsFreeZeroSphere (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ f : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1}),
    IsQuasicategoryLeftAdjoint f (pointedObjectsTarget (finiteSpaces.{u} : SSet.{u + 1})) ∧
      Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) finitePoint) ≅ HomotopyCategory.mk s)

private noncomputable abbrev belowNegOne
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ObjectProperty Sp.{u}.HomotopyCategory := fun X ↦
  IsWeaklyContractible
    (spaces.vertexEquiv
      (((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u}).app (op ⦋0⦌)
        (HomotopyCategory.objEquiv X))).obj

private theorem spectraTStructureSetup :
    Sp.{u}.Quasicategory ∧ IsStable Sp.{u} ∧ (∃ s, IsFreeZeroSphere.{u} s) ∧
    ∀ s, IsFreeZeroSphere s →
      (∃! PQ : ObjectProperty Sp.{u}.HomotopyCategory × ObjectProperty Sp.{u}.HomotopyCategory,
        IsTStructure PQ.1 PQ.2 ∧ shift PQ.2 (-1) = belowNegOne s) ∧
      ∀ (P Q : ObjectProperty Sp.{u}.HomotopyCategory),
        IsTStructure P Q → shift Q (-1) = belowNegOne s →
          IsPresentableQuasicategory.{u, u + 1} (fullSubcategory Sp.{u} P : SSet.{u + 1}) := by
  obtain ⟨sphere, h⟩ := spectrumObjectsTStructure.{u}
  obtain ⟨hQuasi, hStable, _, h⟩ := h spaces.{u} isPresentableQuasicategory_spaces.{u}
  refine ⟨hQuasi, hStable, sphere, fun s hs ↦ ?_⟩
  have hBelow :
      (fun X : Sp.{u}.HomotopyCategory ↦
        IsFinal spaces.{u}
          (((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u}).app (op ⦋0⦌)
            (HomotopyCategory.objEquiv X))) = belowNegOne s := by
    funext X
    exact propext (NisnevichToposHypercomplete.isFinal_spaces_iff_isWeaklyContractible _)
  rw [← hBelow]
  exact h s hs

-- The free pointing of the one-point space is its coproduct with the basepoint.
private theorem isZeroSphere_of_isFreeZeroSphere
    {s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌} (hs : IsFreeZeroSphere s) :
    IsZeroSphere s := by
  let : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  obtain ⟨f, hf, ⟨i⟩⟩ := hs
  obtain ⟨z⟩ := nonempty_zeroSphere.{u}
  obtain ⟨ht, -⟩ := z.property
  let S : SSet.{u + 1} := finiteSpaces.{u}
  let marked (v : ULift.{u + 1} Bool → S _⦋0⦌) (h : IsFinal S (v ⟨true⟩)) : Prop :=
    let q := fun a ↦ (SSet.const (v a) : (Δ[0] : SSet.{u + 1}) ⟶ S)
    let leg := simplicialUndercategoryChange (r := q ⟨true⟩) (Sigma.desc q)
      (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨true⟩) (𝟙 S)
      (by rw [Category.comp_id, Sigma.ι_comp_desc])
    ∃ c, IsInfinityColimit (Sigma.desc q) c ∧
      Nonempty (mk s ≅ mk ((leg ≫ finalUndercategoryToPointed h).app (op ⦋0⦌) c))
  let v : ULift.{u + 1} Bool → S _⦋0⦌ := fun a ↦ if a.down then finitePoint else finitePoint
  have hm : marked v ht := by
    obtain ⟨c, hc⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit S).mp
      admitsFiniteColimits_finiteSpaces _
      (Sigma.desc fun a ↦ (SSet.const (v a) : (Δ[0] : SSet.{u + 1}) ⟶ S))
    obtain ⟨j⟩ := HigherAlgebra.PointedObjects.nonempty_iso_leftAdjoint_coproductPointing
      ht hf finitePoint c hc
    exact ⟨c, hc, ⟨i.symm ≪≫ j⟩⟩
  refine ⟨ht, ?_⟩
  change marked (fun _ ↦ finitePoint) ht
  simpa only [v, ite_self] using hm

-- Shifting the test sphere by n is equivalent to shifting the tested spectrum by -n.
private noncomputable def shiftedSphereHomEquiv
    [Sp.{u}.Quasicategory] (hSp : IsStable Sp.{u})
    {σ τ : Sp.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj Sp.{u}}
    (hσ : IsSuspensionSection σ) (hτ : IsLoopSection τ)
    (a x : Sp.{u} _⦋0⦌) (n : ℤ) :
    (mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a) ⟶ mk x) ≃
      (mk a ⟶ mk ((HigherAlgebra.Stable.shiftFunctor σ τ (-n)).app (op ⦋0⦌) x)) := by
  let F := mapHomotopyCategory (HigherAlgebra.Stable.shiftFunctor σ τ (-n))
  have : F.IsEquivalence := hSp.isEquivalence_mapHomotopyCategory_shiftFunctor hσ hτ (-n)
  let e := (hSp.nonempty_mapHomotopyCategory_shiftFunctor_iso hσ hτ n (-n)).some.app (mk a)
  have hz : HigherAlgebra.Stable.shiftFunctor σ τ (n + -n) = 𝟙 Sp.{u} := by
    rw [add_neg_cancel]
    rfl
  let ea : F.obj (mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a)) ≅ mk a :=
    e ≪≫ eqToIso (by rw [hz]; rfl)
  exact (Equiv.ofBijective (fun f ↦ F.map f) ⟨fun _ _ h ↦ F.map_injective h, F.map_surjective⟩).trans
    (Iso.homCongr ea (Iso.refl _))

-- The coconnective shifts have zero intersection, as required by right completeness.
private theorem spectraRightSeparated
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs : IsFreeZeroSphere s)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (ht : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s) (x : Sp.{u} _⦋0⦌)
    (hx : ∀ n : ℤ, shift Q n (mk x)) : IsZero Sp.{u} x := by
  obtain ⟨hQuasi, hSp, -⟩ := spectraTStructureSetup.{u}
  let : Sp.{u}.Quasicategory := hQuasi
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hSp.1 hSp.hasCofiber
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hSp.1 hSp.hasFiber
  let z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x} :=
    ⟨s, isZeroSphere_of_isFreeZeroSphere hs⟩
  obtain ⟨-, L, hL, -, hDetect, -⟩ := exists_sphere_spectrum_detection z hσ hτ
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  apply hDetect x
  intro n
  let y := (HigherAlgebra.Stable.shiftFunctor σ τ (-n)).app (op ⦋0⦌) x
  have hy₀ : shift Q (-1) (mk y) := by
    have hy := hSp.shift_shiftFunctor_app ht.2.1 hσ hτ (hx (n - 1)) (-n)
    rwa [show n - 1 + -n = -1 by omega] at hy
  have hy : IsFinal spaces.{u} ((omegaInfinity spaces.{u} z).app (op ⦋0⦌) y) := by
    rw [hQ] at hy₀
    refine (NisnevichToposHypercomplete.isFinal_spaces_iff_isWeaklyContractible _).2 ?_
    have hObj : HomotopyCategory.objEquiv (mk y) = y :=
      HomotopyCategory.objEquiv.apply_symm_apply y
    change IsWeaklyContractible
      (spaces.vertexEquiv ((omegaInfinity spaces.{u} z).app (op ⦋0⦌)
        (HomotopyCategory.objEquiv (mk y)))).obj at hy₀
    rwa [hObj] at hy₀
  obtain ⟨hTerminal⟩ :=
    ((SimplicialMap.isHFinal_iff_isFinal _).2 hy).isTerminal_homotopyCategory
  let basepoint := spaces.ofKan onePointSpace.{u}
  let e := (shiftedSphereHomEquiv hSp hσ hτ (L.app (op ⦋0⦌) basepoint) x n).trans
    (adj.homEquiv (mk basepoint) (mk y))
  let uHom : Unique (mk basepoint ⟶ mk ((omegaInfinity spaces.{u} z).app (op ⦋0⦌) y)) :=
    ⟨⟨hTerminal.from _⟩, fun f ↦ hTerminal.hom_ext f _⟩
  exact ⟨@Equiv.unique _ _ uHom e⟩

private theorem belowNegOne_iff_shiftedSphereHom [Sp.{u}.Quasicategory] (hSp : IsStable Sp.{u})
    {s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌} (hs : IsZeroSphere s)
    {σ τ : Sp.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj Sp.{u}}
    (hσ : IsSuspensionSection σ) (hτ : IsLoopSection τ)
    {L : spaces.{u} ⟶ Sp.{u}} (hL : IsQuasicategoryLeftAdjoint L (omegaInfinity spaces.{u} ⟨s, hs⟩))
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (ht : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s) (x : Sp.{u} _⦋0⦌) :
    let a := L.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})
    belowNegOne s (mk x) ↔
      ∀ n : ℤ, 0 ≤ n →
        Subsingleton (mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a) ⟶ mk x) := by
  intro a
  let z := spaces.ofKan onePointSpace.{u}
  let R := omegaInfinity spaces.{u} ⟨s, hs⟩
  have key (y : Sp.{u} _⦋0⦌) : belowNegOne s (mk y) ↔
      IsWeaklyContractible (spaces.vertexEquiv (R.app (op ⦋0⦌) y)).obj := by
    have hObj : HomotopyCategory.objEquiv (mk y) = y :=
      HomotopyCategory.objEquiv.apply_symm_apply y
    change IsWeaklyContractible
      (spaces.vertexEquiv (R.app (op ⦋0⦌) (HomotopyCategory.objEquiv (mk y)))).obj ↔ _
    rw [hObj]
  constructor
  · intro hx n hn
    let y := (HigherAlgebra.Stable.shiftFunctor σ τ (-n)).app (op ⦋0⦌) x
    rw [← hQ] at hx
    have hy := hSp.shift_shiftFunctor_app ht.2.1 hσ hτ hx (-n)
    have hy' := ht.shift_right_mono hSp (show -1 + -n ≤ -1 by omega) _ hy
    rw [hQ] at hy'
    have hFin := (NisnevichToposHypercomplete.isFinal_spaces_iff_isWeaklyContractible _).2
      ((key y).1 hy')
    obtain ⟨hTerminal⟩ :=
      ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin).isTerminal_homotopyCategory
    obtain ⟨adj⟩ := hL.nonempty_adjunction
    let e := (shiftedSphereHomEquiv hSp hσ hτ a x n).trans (adj.homEquiv (mk z) (mk y))
    exact ⟨fun f g ↦ e.injective (hTerminal.hom_ext (e f) (e g))⟩
  · intro hx
    let A : ObjectProperty Sp.{u}.HomotopyCategory := fun X ↦
      ∃ n : ℤ, 0 ≤ n ∧ Nonempty (mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a) ≅ X)
    have hA {b c : Sp.{u} _⦋0⦌} (hbc : IsSuspension b c) (hb : A (mk b)) : A (mk c) := by
      obtain ⟨n, hn, ⟨i⟩⟩ := hb
      obtain ⟨shiftIso⟩ := hSp.nonempty_mapHomotopyCategory_shiftFunctor_iso hσ hτ n 1
      have isSusp := isSuspension_of_isSuspensionSquare
        (hσ.isSuspensionSquare ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a))
      obtain ⟨j⟩ := isSusp.nonempty_iso_right hSp hbc i
      have hOne : HigherAlgebra.Stable.shiftFunctor σ τ 1 = suspension σ := by
        rw [HigherAlgebra.Stable.shiftFunctor, HigherAlgebra.Quasicategories.functorZPow_one]
      exact ⟨n + 1, by omega, ⟨shiftIso.symm.app (mk a) ≪≫
        eqToIso (by rw [hOne]; rfl) ≪≫ j⟩⟩
    have ha : A (mk a) := ⟨0, le_rfl, ⟨Iso.refl _⟩⟩
    have hc := hSp.isWeaklyContractible_leftMappingSpace hA ha fun b hb ↦ by
      obtain ⟨n, hn, ⟨i⟩⟩ := hb
      exact ⟨fun f g ↦ (cancel_epi i.hom).1 ((hx n hn).elim _ _)⟩
    have hMap :=
      (ClosedSubtoposLocalization.isWeaklyContractible_leftMappingSpace_iff_of_adjoint
        hL z x).2 hc
    apply (key x).2
    let X := spaces.vertexEquiv (R.app (op ⦋0⦌) x)
    have hObj : spaces.ofKan X = R.app (op ⦋0⦌) x := spaces.ofKan_vertexEquiv _
    change IsWeaklyContractible (leftMappingSpace (spaces.ofKan onePointSpace.{u})
      (R.app (op ⦋0⦌) x)) at hMap
    rw [← hObj] at hMap
    exact (presheaves.contractible_pointedSpaceFiber_iff X).1
      ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences.of_isIso (pointedFiberLeftMappingIso X).hom)).2 hMap)

-- A single test in degree one on the shifted connective class suffices.
-- For the converse, rotate the truncation sequence and detect its last term.
private theorem connective_iff_negativeHom [Sp.{u}.Quasicategory] (hSp : IsStable Sp.{u})
    {σ τ : Sp.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj Sp.{u}}
    (hσ : IsSuspensionSection σ) (hτ : IsLoopSection τ)
    (a : Sp.{u} _⦋0⦌)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (ht : IsTStructure P Q)
    (hDetect : ∀ x : Sp.{u} _⦋0⦌,
      (∀ n : ℤ, Nonempty (Unique (mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a) ⟶
        mk x))) → IsZero Sp.{u} x)
    (hBelow : ∀ x : Sp.{u} _⦋0⦌, shift Q (-1) (mk x) →
      ∀ n : ℤ, 0 ≤ n →
        Subsingleton (mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a) ⟶ mk x))
    (hOne : ∀ y : Sp.{u} _⦋0⦌, shift P 1 (mk y) → Subsingleton (mk a ⟶ mk y))
    (x : Sp.{u} _⦋0⦌) :
    P (mk x) ↔ ∀ n : ℤ, n < 0 →
      Subsingleton (mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a) ⟶ mk x) := by
  have vanishes (y : Sp.{u} _⦋0⦌) (hy : P (mk y)) (n : ℤ) (hn : n < 0) :
      Subsingleton (mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a) ⟶ mk y) := by
    rw [← shift_zero hSp ht.1] at hy
    have h := hOne _ (ht.shift_left_antitone hSp (show 1 ≤ 0 + -n by omega) _
      (hSp.shift_shiftFunctor_app ht.1 hσ hτ hy (-n)))
    let e := shiftedSphereHomEquiv hSp hσ hτ a y n
    exact ⟨fun f g ↦ e.injective (h.elim _ _)⟩
  refine ⟨vanishes x, fun hx ↦ ?_⟩
  obtain ⟨p, q, f, g, hfg, hp, hq⟩ := (ht.isTruncationPair_left hSp).exists_hasFiberSequence x
  obtain ⟨c, k, hgk, hc⟩ := hfg.exists_rotate hSp
  have pc := ht.2.2.2.1.1 _ ((hc.shift_one_iff hSp ht.1).2 hp)
  have hzero : IsZero Sp.{u} q := by
    apply hDetect q
    intro n
    have hsub : Subsingleton
        (mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a) ⟶ mk q) := by
      rcases lt_or_ge n 0 with hn | hn
      · exact hgk.subsingleton_hom (hx n hn) (vanishes c pc n hn)
      · exact hBelow q hq n hn
    obtain ⟨hAdd, -⟩ := hSp.exists_preadditive
    exact ⟨⟨⟨0⟩, fun _ ↦ hsub.elim _ _⟩⟩
  exact ht.1.of_iso (hfg.nonempty_iso_of_isZero_right hzero).some hp

private theorem leftCompleteFromNegativeHom [Sp.{u}.Quasicategory] (hSp : IsStable Sp.{u})
    (hPres : IsPresentableQuasicategory.{u, u + 1} Sp.{u})
    {σ τ : Sp.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj Sp.{u}}
    (hσ : IsSuspensionSection σ) (hτ : IsLoopSection τ)
    (a : Sp.{u} _⦋0⦌)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (ht : IsTStructure P Q)
    (hDetect : ∀ x : Sp.{u} _⦋0⦌,
      (∀ n : ℤ, Nonempty (Unique (mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a) ⟶
        mk x))) → IsZero Sp.{u} x)
    (hConnective : ∀ x : Sp.{u} _⦋0⦌, P (mk x) ↔
      ∀ n : ℤ, n < 0 → Subsingleton (mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a) ⟶
        mk x)) :
    IsLeftComplete Q := by
  refine (ht.isLeftComplete_iff hSp ?_ ?_).2 ?_
  · intro J hJ q
    have : FunctorToTypes.Small.{u} ((SimplicialObject.const (Type (u + 1))).obj J) :=
      fun _ ↦ Countable.toSmall J
    obtain ⟨p, hp, hpLim⟩ := hPres.admitsSmallLimits q
    exact ⟨p, hpLim, hp⟩
  · intro J _ p hp hBase
    let e := HigherAlgebra.SimplicialSet.constIso J
    let c := HigherToposTheory.simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 1})) e.inv) ≫ p
    have hc : IsProductDiagram c := (HigherToposTheory.isLimitDiagram_iff_of_iso e.symm p).1 hp
    have hLeft : simplicialJoinInl _ _ ≫ c = simplicialJoinInl _ _ ≫ p := by
      dsimp only [c]
      rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality,
        Category.id_comp]
    have hRight : simplicialJoinInr _ _ ≫ c = e.inv ≫ simplicialJoinInr _ _ ≫ p := by
      dsimp only [c]
      rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality,
        Category.assoc]
    have hL : P (mk (limitConeApex c)) := by
      refine (hConnective _).2 fun n hn ↦ ⟨fun f g ↦ ?_⟩
      obtain ⟨fan⟩ := hc.nonempty_isLimit_fan
      apply Fan.IsLimit.hom_ext fan
      intro j
      have hBase' : P (mk ((simplicialJoinInr _ _ ≫ c).app (op ⦋0⦌) (discreteVertex j))) := by
        rw [hRight]
        exact (mem_fullSubcategory_obj_zero _ _).1
          (hBase _ ⟨e.inv.app (op ⦋0⦌) (discreteVertex j), rfl⟩)
      exact ((hConnective _).1 hBase' n hn).elim _ _
    apply simplicialJoin_range_le_fullSubcategory P p ?_ hBase
    rw [← hLeft]
    refine range_le_fullSubcategory_of_vertices _ _ fun j ↦ ?_
    have hj : j = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
      stdSimplex.obj₀Equiv.injective (show _ = _ from (Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    subst j
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    exact hL
  · intro x hx
    apply hDetect x
    intro n
    let m := -1 - n
    let F := mapHomotopyCategory (HigherAlgebra.Stable.shiftFunctor σ τ m)
    have : F.IsEquivalence := hSp.isEquivalence_mapHomotopyCategory_shiftFunctor hσ hτ m
    let y := (HigherAlgebra.Stable.shiftFunctor σ τ m).app (op ⦋0⦌) x
    have hy := hSp.shift_shiftFunctor_app ht.1 hσ hτ (hx (-m)) m
    rw [neg_add_cancel, shift_zero hSp ht.1] at hy
    have hSub := (hConnective y).1 hy (-1) (by omega)
    obtain ⟨i⟩ := hSp.nonempty_mapHomotopyCategory_shiftFunctor_iso hσ hτ n m
    let e : F.obj (mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a)) ≅
        mk ((HigherAlgebra.Stable.shiftFunctor σ τ (-1)).app (op ⦋0⦌) a) :=
      i.app (mk a) ≪≫ eqToIso (by rw [show n + m = -1 by dsimp [m]; omega]; rfl)
    obtain ⟨zero, hz⟩ := hSp.1
    obtain ⟨f⟩ := nonempty_edge_of_isZero_right hz
      ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a)
    obtain ⟨g⟩ := nonempty_edge_of_isZero_left hz x
    refine ⟨⟨⟨homMk f ≫ homMk g⟩, fun α ↦ ?_⟩⟩
    apply F.map_injective
    apply (cancel_epi e.inv).1
    exact hSub.elim _ _

-- A connected space has just one homotopy class of points.
private theorem subsingleton_points {x : spaces.{u} _⦋0⦌} (hx : IsConnectedObject x) :
    Subsingleton (mk (spaces.ofKan onePointSpace.{u}) ⟶ mk x) := by
  obtain ⟨y, e, he, hy⟩ := isInfinityTopos_spaces.isConnectedObject_iff_exists.mp hx
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨p, hp⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  obtain ⟨q, hq⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
  rw [← hp, ← hq]
  apply homMk_eq_of_π₀_mk_eq
  exact he.bijective_spacesπ₀_map.injective ((subsingleton_π₀_of_isFinal_spaces hy).elim _ _)

private theorem spectraLeftComplete_of_connected
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs : IsFreeZeroSphere s)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (ht : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s)
    (hOne : ∀ y : Sp.{u} _⦋0⦌, shift P 1 (mk y) → IsConnectedObject
      (((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u}).app (op ⦋0⦌) y)) :
    IsLeftComplete Q := by
  obtain ⟨hQuasi, hSp, -⟩ := spectraTStructureSetup.{u}
  let : Sp.{u}.Quasicategory := hQuasi
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hSp.1 hSp.hasCofiber
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hSp.1 hSp.hasFiber
  let z := isZeroSphere_of_isFreeZeroSphere hs
  obtain ⟨pres, L, hL, -, detect, -⟩ := exists_sphere_spectrum_detection ⟨s, z⟩ hσ hτ
  refine leftCompleteFromNegativeHom hSp pres hσ hτ _ ht detect
    (connective_iff_negativeHom hSp hσ hτ _ ht detect ?_ ?_)
  · intro x hx
    rw [hQ] at hx
    exact (belowNegOne_iff_shiftedSphereHom hSp z hσ hτ hL ht hQ x).mp hx
  · intro y hy
    obtain ⟨adj⟩ := hL.nonempty_adjunction
    let e := adj.homEquiv (mk (spaces.ofKan onePointSpace.{u})) (mk y)
    exact ⟨fun f g ↦ e.injective ((subsingleton_points (hOne y hy)).elim _ _)⟩

-- On a connective object the map to the complementary truncation factors through
-- every object. If evaluation carries that map to a bijection on components and
-- takes some object to a point, the evaluated space must be connected.
private theorem connected_of_orthogonal_projection [Sp.{u}.Quasicategory]
    (hSp : IsStable Sp.{u}) (F : Sp.{u} ⟶ spaces.{u})
    (hF : ∃ w, IsFinal spaces.{u} (F.app (op ⦋0⦌) w))
    {x z : Sp.{u} _⦋0⦌} (h : Subsingleton (mk x ⟶ mk z))
    (f : mk x ⟶ mk z)
    (hf : Function.Bijective (spacesπ₀.map ((mapHomotopyCategory F).map f))) :
    IsConnectedObject (F.app (op ⦋0⦌) x) := by
  obtain ⟨w, hw⟩ := hF
  obtain ⟨o, ho⟩ := hSp.1
  have arrow (a b : Sp.{u} _⦋0⦌) : Nonempty (mk a ⟶ mk b) := by
    obtain ⟨p⟩ := nonempty_edge_of_isZero_right ho a
    obtain ⟨q⟩ := nonempty_edge_of_isZero_left ho b
    exact ⟨homMk p ≫ homMk q⟩
  obtain ⟨a⟩ := arrow x w
  obtain ⟨b⟩ := arrow w z
  obtain ⟨c⟩ := arrow w x
  let G := mapHomotopyCategory F
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (G.map a)
  change Edge (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) w) at e
  apply (isInfinityTopos_spaces.isConnectedObject_iff_bijective hw e).mpr
  intro d hd
  obtain ⟨term⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr hw).isTerminal_homotopyCategory
  constructor
  · intro i j hij
    have hsec : G.map c ≫ homMk e = 𝟙 (mk (F.app (op ⦋0⦌) w)) := term.hom_ext _ _
    have hi := congrArg (fun k => G.map c ≫ k) hij
    dsimp only at hi
    erw [← Category.assoc, ← Category.assoc, hsec, Category.id_comp, Category.id_comp] at hi
    exact hi
  · intro i
    obtain ⟨j, hj⟩ := (bijective_homMk_comp_of_bijective_spacesπ₀_map hf hd).surjective i
    refine ⟨G.map b ≫ j, ?_⟩
    dsimp only at hj
    dsimp only
    erw [he, ← Category.assoc, ← G.map_comp, h.elim (a ≫ b) f]
    exact hj

open HigherAlgebra.Limits.EndofunctorTower

private noncomputable abbrev PtSpc := (pointedObjects spaces.{u} : SSet.{u + 1})

private theorem exists_final_level [Sp.{u}.Quasicategory]
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e) (n : ℕ) :
    ∃ w, IsFinal spaces.{u} ((e ≫ level (loopFunctor t) n ≫ pointedObjectsTarget spaces.{u}).app
      (op ⦋0⦌) w) := by
  let : PtSpc.{u}.Quasicategory := pointedObjects_quasicategory _
  let Y := Functor.ofOpSequence (X := fun _ => PtSpc.{u}) (fun _ => loopFunctor t)
  let : ∀ i, (Y.obj (op i)).Quasicategory := fun _ => inferInstanceAs PtSpc.{u}.Quasicategory
  let : (tower (loopFunctor t)).Quasicategory := HigherAlgebra.Limits.quasicategory_towerHomotopyEqualizer Y
  have lim (K : SSet.{u + 1}) [K.Finite] (p : K ⟶ PtSpc.{u}) :
      ∃ c : simplicialLeftCone K ⟶ PtSpc.{u}, simplicialLeftConeDiagram.app K ≫ c = p ∧
        IsLimitDiagram c := by
    obtain ⟨c, hc, hl, -⟩ := exists_isLimitDiagram_pointedObjects
      ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram _).mp
        isInfinityTopos_spaces.isPresentableQuasicategory.admitsFiniteLimits K) p
    exact ⟨c, hc, hl⟩
  let K : SSet.{u + 1} := (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
  have hi : Limits.IsInitial K := Subcomplex.isInitialBot
  have hp := exists_isZeroObject_pointedObjects isInfinityTopos_spaces.{u}.connectivityAmbient.exists_isFinal
  obtain ⟨exist, detect⟩ := ht.limitDiagrams_loopTower hp (fun p => lim _ p) (lim K)
  obtain ⟨q, _, hq⟩ := exist (hi.to (tower (loopFunctor t)))
  let y := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫ q)
  have hy : IsFinal PtSpc.{u} ((level (loopFunctor t) n).app (op ⦋0⦌) y) := by
    have h : IsLimitDiagram (q ≫ level (loopFunctor t) n) := (detect q).mp hq n
    unfold y
    erw [← SSet.yonedaEquiv_comp, Category.assoc]
    exact (isLimitDiagram_iff_isFinal_of_isInitial hi _).mp h
  let E := mapHomotopyCategory e
  have : E.IsEquivalence := he.isEquivalence_mapHomotopyCategory
  let w := HomotopyCategory.objEquiv (E.objPreimage (mk y))
  refine ⟨w, (isFinal_pointedObjects_iff _).mp ?_⟩
  exact isFinal_of_nonempty_iso hy
    ⟨(mapHomotopyCategory (level (loopFunctor t) n)).mapIso (E.objObjPreimageIso (mk y)).symm⟩

-- The truncation at level k is the (k-1)-truncation, so its zeroth
-- level is final and it induces bijections on components at k > 0.
private theorem successor_connected_of_tower_map
    {s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (hPQ : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s)
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e)
    (h0 : AreHomotopic (e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u})
      ((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u}))
    (n : ℕ) (x : Sp.{u} _⦋0⦌) (hx : P (mk x))
    (z : (tower (loopFunctor t)) _⦋0⦌)
    (hz : IsFinal spaces.{u} ((level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u}).app
      (op ⦋0⦌) z))
    (f : mk (e.app (op ⦋0⦌) x) ⟶ mk z)
    (hf : Function.Bijective (spacesπ₀.map
      ((mapHomotopyCategory (level (loopFunctor t) (n + 1) ≫ pointedObjectsTarget spaces.{u})).map f))) :
    IsConnectedObject ((e ≫ level (loopFunctor t) (n + 1) ≫ pointedObjectsTarget spaces.{u}).app
      (op ⦋0⦌) x) := by
  obtain ⟨hq, hSp, -⟩ := spectraTStructureSetup.{u}
  let : Sp.{u}.Quasicategory := hq
  let : PtSpc.{u}.Quasicategory := pointedObjects_quasicategory _
  let Y := Functor.ofOpSequence (X := fun _ => PtSpc.{u}) (fun _ => loopFunctor t)
  let : ∀ i, (Y.obj (op i)).Quasicategory := fun _ => inferInstanceAs PtSpc.{u}.Quasicategory
  let : (tower (loopFunctor t)).Quasicategory := HigherAlgebra.Limits.quasicategory_towerHomotopyEqualizer Y
  let E := mapHomotopyCategory e
  have : E.IsEquivalence := he.isEquivalence_mapHomotopyCategory
  let y := HomotopyCategory.objEquiv (E.objPreimage (mk z))
  let i : mk z ≅ E.obj (mk y) := (E.objObjPreimageIso (mk z)).symm
  have hy : shift Q (-1) (mk y) := by
    rw [hQ]
    have h' := isFinal_of_nonempty_iso hz
      ⟨(mapHomotopyCategory (level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u})).mapIso i⟩
    have h'' := isFinal_of_nonempty_iso h' (h0.iso_app_zero y)
    exact (NisnevichToposHypercomplete.isFinal_spaces_iff_isWeaklyContractible _).mp h''
  obtain ⟨g, hg⟩ := E.map_surjective (show E.obj (mk x) ⟶ E.obj (mk y) from f ≫ i.hom)
  refine connected_of_orthogonal_projection hSp _ (exists_final_level ht he (n + 1))
    (hPQ.2.2.1 _ _ hx hy) g ?_
  let G := mapHomotopyCategory (level (loopFunctor t) (n + 1) ≫ pointedObjectsTarget spaces.{u})
  rw [HigherAlgebra.Quasicategories.mapHomotopyCategory_comp_eq_comp]
  change Function.Bijective (spacesπ₀.map (G.map (E.map g)))
  rw [hg]
  change Function.Bijective (spacesπ₀.map (G.map (f ≫ i.hom)))
  erw [G.map_comp, spacesπ₀.map_comp]
  have bi : Function.Bijective (spacesπ₀.map (G.map i.hom)) :=
    (isIso_iff_bijective _).mp (inferInstanceAs (IsIso (spacesπ₀.mapIso (G.mapIso i)).hom))
  exact bi.comp hf

private theorem components_of_truncation {a b : spaces.{u} _⦋0⦌}
    (f : Edge a b) {n : ℤ} (hn : 0 ≤ n)
    (hf : IsLocalizationMorphism (truncatedObjectProperty n spaces.{u})
      (SSet.yonedaEquiv.symm f.edge)) : Function.Bijective (spacesπ₀.map (homMk f)) := by
  obtain ⟨c, g, hg⟩ := isInfinityTopos_spaces.exists_isLocalizationMorphism_truncatedObjectProperty_zero b
  obtain ⟨h, hh⟩ := HigherAlgebra.Spectra.exists_edge_mk
    (homMk f ≫ homMk g)
  have hc : IsTruncatedObject 0 c :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ g).mp hg).1
  have hl : IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{u})
      (SSet.yonedaEquiv.symm h.edge) := by
    refine isLocalizationMorphism_zero_of_bijective h hc fun d hd ↦ ?_
    have hcomp := (hf.bijective_homMk_comp (z := d) (hd.mono hn)).comp
      (hg.bijective_homMk_comp (z := d) hd)
    simpa only [hh, Category.assoc, Function.comp_def] using hcomp
  have hb := hl.bijective_spacesπ₀_map
  rw [hh, Functor.map_comp] at hb
  exact (Function.Bijective.of_comp_iff' hg.bijective_spacesπ₀_map _).mp hb

private theorem final_of_pointed_truncation {a b : PtSpc.{u} _⦋0⦌} (f : Edge a b)
    (hf : IsLocalizationMorphism (truncatedObjectProperty (-1) spaces.{u})
      (SSet.yonedaEquiv.symm (f.map (pointedObjectsTarget spaces.{u})).edge)) :
    IsFinal spaces.{u} ((pointedObjectsTarget spaces.{u}).app (op ⦋0⦌) b) := by
  apply isFinal_of_isTruncatedObject_neg_one
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ (f.map
      (pointedObjectsTarget spaces.{u}))).mp hf).1
  apply (nonempty_edge_onePointSpace_iff _).mp
  obtain ⟨e, -⟩ := HigherAlgebra.Spectra.exists_edge_mk
    (HigherAlgebra.Spectra.baseptHom isFinal_onePointSpace b)
  exact ⟨e⟩

-- Prescribing the comparisons on the source is essential here, since the
-- truncation arrow must start at the supplied tower, with its original paths.
private theorem assemble_truncation {Ω : PtSpc.{u} ⟶ PtSpc.{u}}
    (x : (tower Ω) _⦋0⦌)
    (a : ℕ → ((Δ[1] : SSet.{u + 1}) ⟶ PtSpc.{u}))
    (ha : ∀ k, (a k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (level Ω k).app (op ⦋0⦌) x)
    (hl : ∀ k : ℕ, IsLocalizationMorphism (truncatedObjectProperty ((k : ℤ) - 1) spaces.{u})
      (a k ≫ pointedObjectsTarget spaces.{u}))
    (hpath : ∀ k, ∃ p : (Δ[1] : SSet.{u + 1}) ⟶ (ihom SSet.coherentIso.{u + 1}).obj PtSpc.{u},
      p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (path Ω k).app (op ⦋0⦌) x ∧
      p ≫ evalAtVertex SSet.coherentIso.x₀ PtSpc.{u} = a k ∧
      p ≫ evalAtVertex SSet.coherentIso.x₁ PtSpc.{u} = a (k + 1) ≫ Ω) :
    ∃ (z : (tower Ω) _⦋0⦌) (f : Edge x z),
      IsFinal spaces.{u} ((level Ω 0 ≫ pointedObjectsTarget spaces.{u}).app (op ⦋0⦌) z) ∧
      ∀ n : ℕ, Function.Bijective (spacesπ₀.map
        ((mapHomotopyCategory (level Ω (n + 1) ≫ pointedObjectsTarget spaces.{u})).map (homMk f))) := by
  choose p hp hp₀ hp₁ using hpath
  obtain ⟨l, hlev, hcomp⟩ := exists_lift Ω a p hp₀ hp₁
  have start : l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    apply (SSet.yonedaEquiv (X := tower Ω) (n := ⦋0⦌)).symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
    apply HigherAlgebra.Limits.EndofunctorTower.hom_ext
    · intro k
      rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const ((ConcreteCategory.congr_hom (congr_app (hlev k) (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)).trans (ha k))
    · intro k
      rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const ((ConcreteCategory.congr_hom (congr_app (hcomp k) (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)).trans (hp k))
  let z := (tower Ω).δ 0 (SSet.yonedaEquiv l)
  let f : Edge x z := Edge.mk (SSet.yonedaEquiv l) ((HigherAlgebra.Spectra.δ₁_yonedaEquiv l).trans start) rfl
  have loc (k : ℕ) : IsLocalizationMorphism (truncatedObjectProperty ((k : ℤ) - 1) spaces.{u})
      (SSet.yonedaEquiv.symm (f.map (level Ω k ≫ pointedObjectsTarget spaces.{u})).edge) := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change IsLocalizationMorphism _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv l) ≫ _)
    rw [Equiv.symm_apply_apply, ← Category.assoc, hlev]
    exact hl k
  refine ⟨z, f, final_of_pointed_truncation (f.map (level Ω 0)) ?_, fun n ↦ ?_⟩
  · exact loc 0
  · rw [mapHomotopyCategory_map_homMk]
    exact components_of_truncation _ (by omega) (loc (n + 1))

-- Lift the ordinary truncation of the underlying space from the given pointing.
private theorem pointed_truncation (x : PtSpc.{u} _⦋0⦌) (k : ℕ) :
    ∃ a : (Δ[1] : SSet.{u + 1}) ⟶ PtSpc.{u},
      a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
      IsLocalizationMorphism (truncatedObjectProperty ((k : ℤ) - 1) spaces.{u})
        (a ≫ pointedObjectsTarget spaces.{u}) := by
  let U := pointedObjectsTarget spaces.{u}
  have hp := isLeftFibration_pointedObjectsTarget isInfinityTopos_spaces.{u}.connectivityAmbient.exists_isFinal
  obtain ⟨_, f, hf, -⟩ := isInfinityTopos_spaces.exists_isLocalizationMorphism_truncated
    (show -2 ≤ (k : ℤ) - 1 by omega) (U.app (op ⦋0⦌) x)
  obtain ⟨a, ha, hU⟩ := AccessibleIntersections.exists_edge_lift_of_isLeftFibration hp x
    (SSet.yonedaEquiv.symm f.edge) (by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp,
        HigherAlgebra.Spectra.yonedaEquiv_symm_edge_app_zero])
  refine ⟨a, ?_, hU.symm ▸ hf⟩
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at ha
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv ha

section
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (cocartesianEdgeSections cocartesianEdgeSectionSource
  sectionSpaceHomEquiv edgeSectionEvaluation edgeSectionEvaluation_fst_eq_family
  rlp_monomorphisms_cocartesianEdgeSectionSource sectionEdge_vertex)

private theorem transport_along_comparison {C : SSet.{u}} {p : C ⟶ (Δ[1] : SSet.{u})}
    (hp : IsCocartesianFibration p) (r : SSet.coherentIso.{u} ⟶ C)
    (hr : r ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (a b : (Δ[1] : SSet.{u}) ⟶ C)
    (ha : IsCocartesianEdge p a) (hb : IsCocartesianEdge p b)
    (ea : a ≫ p = 𝟙 _) (eb : b ≫ p = 𝟙 _)
    (sa : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = r.app (op ⦋0⦌) SSet.coherentIso.x₀)
    (sb : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = r.app (op ⦋0⦌) SSet.coherentIso.x₁) :
    ∃ d : (Δ[1] : SSet.{u}) ⊗ SSet.coherentIso.{u} ⟶ C,
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ d = r ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ d = a ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ d = b := by
  let I := (Δ[1] : SSet.{u})
  let J := SSet.coherentIso.{u}
  let D := cocartesianEdgeSections p (𝟙 I)
  let q := cocartesianEdgeSectionSource p (𝟙 I)
  let base := pullback.lift r (stdSimplex.isTerminalObj₀.from J)
    (show r ≫ p = stdSimplex.isTerminalObj₀.from J ≫ (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 I) by
      rw [hr, Category.comp_id, stdSimplex.δ_one_eq_const, SSet.comp_const])
  have atPoint (v : J _⦋0⦌) (e : I ⟶ C) (h : IsCocartesianEdge p e) (w : e ≫ p = 𝟙 I)
      (s : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = r.app (op ⦋0⦌) v) :
      ∃ l : (Δ[0] : SSet.{u}) ⟶ D, l ≫ q = SSet.const v ≫ base ∧
        (sectionSpaceHomEquiv p (𝟙 I) Δ[0] (l ≫ D.ι)).val = fst _ _ ≫ e := by
    let m := (sectionSpaceHomEquiv p (𝟙 I) Δ[0]).symm
      ⟨fst _ _ ≫ e, by rw [Category.assoc, w]⟩
    have hm : (sectionSpaceHomEquiv p (𝟙 I) Δ[0] m).val = fst _ _ ≫ e :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hmem : Subcomplex.range m ≤ D := by
      apply LeanFormalizations.Quasicategories.range_le_cocartesianEdgeSections
      intro j
      rw [sectionEdge_vertex, hm, lift_fst_assoc, Category.id_comp]
      exact (isCocartesianEdge_iff_shared _ _).mp h
    refine ⟨Subcomplex.lift m hmem, ?_, by rw [Subcomplex.lift_ι, hm]⟩
    apply pullback.hom_ext
    · unfold q cocartesianEdgeSectionSource base
      rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc,
        edgeSectionEvaluation_fst_eq_family, hm, whiskerRight_fst_assoc, lift_fst_assoc,
        Category.assoc, pullback.lift_fst, stdSimplex.δ_one_eq_const, ← Category.assoc, SSet.comp_const,
        SSet.const_comp, SSet.const_comp, s]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨l, hl, hl'⟩ := atPoint _ a ha ea sa
  obtain ⟨m, hm, hm'⟩ := atPoint _ b hb eb sb
  let i : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ J :=
    coprod.desc (SSet.const SSet.coherentIso.x₀) (SSet.const SSet.coherentIso.x₁)
  have : Mono i := HigherToposTheory.mono_coherentIso_endpoints
  have : HasLiftingProperty i q := rlp_monomorphisms_cocartesianEdgeSectionSource p
    ((isCocartesianFibration_iff_shared _).mp hp) (𝟙 I) i inferInstance
  have sq : CommSq (coprod.desc l m) i q base := by
    constructor
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, ← Category.assoc, coprod.inl_desc, hl]
    · rw [← Category.assoc, coprod.inr_desc, ← Category.assoc, coprod.inr_desc, hm]
  let d := (sectionSpaceHomEquiv p (𝟙 I) J (sq.lift ≫ D.ι)).val
  refine ⟨d, ?_, ?_, ?_⟩
  · have h : (sq.lift ≫ D.ι) ≫ edgeSectionEvaluation p (𝟙 I) 1 ≫ pullback.fst _ _ = r := by
      rw [Category.assoc, ← Category.assoc D.ι]
      change sq.lift ≫ q ≫ pullback.fst _ _ = r
      rw [← Category.assoc, sq.fac_right, pullback.lift_fst]
    rw [edgeSectionEvaluation_fst_eq_family, ← Category.assoc, lift_whiskerRight,
      show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : J ⟶ Δ[0]) ≫ stdSimplex.δ (1 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm 0) by rw [stdSimplex.δ_one_eq_const, SSet.comp_const]] at h
    exact h
  · have h := congrArg (coprod.inl ≫ ·) sq.fac_left
    rw [← Category.assoc, coprod.inl_desc, coprod.inl_desc] at h
    rw [← h, Category.assoc, LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter] at hl'
    have k := congrArg (lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫ ·) hl'
    simpa only [← Category.assoc, lift_whiskerLeft, SSet.comp_const, lift_fst, Category.id_comp] using k
  · have h := congrArg (coprod.inr ≫ ·) sq.fac_left
    rw [← Category.assoc, coprod.inr_desc, coprod.inr_desc] at h
    rw [← h, Category.assoc, LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter] at hm'
    have k := congrArg (lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫ ·) hm'
    simpa only [← Category.assoc, lift_whiskerLeft, SSet.comp_const, lift_fst, Category.id_comp] using k

-- A comparison of sources extends over two chosen localization arrows.
private theorem localization_comparison {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    (hP : ∀ x : C _⦋0⦌, ∃ f : (Δ[1] : SSet.{u}) ⟶ C,
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧ IsLocalizationMorphism P f)
    (r : SSet.coherentIso.{u} ⟶ C) (a b : (Δ[1] : SSet.{u}) ⟶ C)
    (ha : IsLocalizationMorphism P a) (hb : IsLocalizationMorphism P b)
    (sa : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = r.app (op ⦋0⦌) SSet.coherentIso.x₀)
    (sb : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = r.app (op ⦋0⦌) SSet.coherentIso.x₁) :
    ∃ d : (Δ[1] : SSet.{u}) ⊗ SSet.coherentIso.{u} ⟶ C,
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ d = r ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ d = a ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ d = b := by
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let R : SSet.coherentIso.{u} ⟶ localizationCorrespondenceTotal C P :=
    Subcomplex.lift (lift r (SSet.const v)) (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      change stdSimplex.obj₀Equiv v = 1 → _
      intro h
      exact absurd ((Equiv.apply_symm_apply stdSimplex.obj₀Equiv.{u} (0 : Fin 2)).symm.trans h) (by decide))
  have hr : R ≫ localizationCorrespondenceProj C P = SSet.const v := by
    unfold R
    rw [localizationCorrespondenceProj, Subcomplex.lift_ι_assoc, lift_snd]
  have hp := HigherToposTheory.isCocartesianFibration_localizationCorrespondenceProj_of_forall_exists P hP
  have source (e : (Δ[1] : SSet.{u}) ⟶ C) (he : IsLocalizationMorphism P e)
      (j : SSet.coherentIso.{u} _⦋0⦌) (h : e.app (op ⦋0⦌) v = r.app (op ⦋0⦌) j) :
      (liftLocalizationEdge P e he.1).app (op ⦋0⦌) v = R.app (op ⦋0⦌) j := by
    apply Subtype.ext
    exact Prod.ext h rfl
  obtain ⟨d, hd, h₀, h₁⟩ := transport_along_comparison hp R hr _ _
    ((isLocalizationMorphism_iff_isCocartesianEdge P a ha.1).mp ha)
    ((isLocalizationMorphism_iff_isCocartesianEdge P b hb.1).mp hb)
    (liftLocalizationEdge_proj _ _ _) (liftLocalizationEdge_proj _ _ _)
    (source a ha _ sa) (source b hb _ sb)
  refine ⟨d ≫ (localizationCorrespondenceSubcomplex C P).ι ≫ fst _ _, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hd]
    unfold R
    rw [Subcomplex.lift_ι_assoc, lift_fst]
  · rw [← Category.assoc, h₀, liftLocalizationEdge_ι_assoc, lift_fst]
  · rw [← Category.assoc, h₁, liftLocalizationEdge_ι_assoc, lift_fst]

end

section
open CartesianMonoidalCategory

private theorem point_endpoint {D : SSet.{u}} (x : SSet.coherentIso.{u} _⦋0⦌)
    (w : (Δ[1] : SSet.{u}) ⊗ SSet.coherentIso.{u} ⟶ D) (a : (Δ[1] : SSet.{u}) ⟶ D)
    (h : (Δ[1] : SSet.{u}) ◁ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) ≫ w =
      fst _ _ ≫ a) : lift (𝟙 _) (SSet.const x) ≫ w = a := by
  have v := congrArg (lift (𝟙 (Δ[1] : SSet.{u}))
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫ ·) h
  simpa only [← Category.assoc, lift_whiskerLeft, SSet.comp_const, lift_fst, Category.id_comp] using v

private theorem point_lift {C D A J : SSet.{u}} (U : D ⟶ C) (hU : IsLeftFibration U)
    (i : A ⟶ J) [Mono i] (r : J ⟶ D) (g : (Δ[1] : SSet.{u}) ⊗ A ⟶ D)
    (d : (Δ[1] : SSet.{u}) ⊗ J ⟶ C)
    (eq : stdSimplex.δ (1 : Fin 2) ▷ A ≫ g = (Δ[0] : SSet.{u}) ◁ i ≫ snd _ J ≫ r)
    (ge : g ≫ U = (Δ[1] : SSet.{u}) ◁ i ≫ d)
    (je : (snd (Δ[0] : SSet.{u}) J ≫ r) ≫ U = stdSimplex.δ (1 : Fin 2) ▷ J ≫ d) :
    ∃ w : (Δ[1] : SSet.{u}) ⊗ J ⟶ D, (Δ[1] : SSet.{u}) ◁ i ≫ w = g ∧
      stdSimplex.δ (1 : Fin 2) ▷ J ≫ w = snd _ J ≫ r := by
  let O := (Δ[0] : SSet.{u})
  let I := (Δ[1] : SSet.{u})
  let j : O ⟶ I := stdSimplex.δ (1 : Fin 2)
  let pp : pushout (j ▷ A) (O ◁ i) ⟶ I ⊗ J := (Arrow.mk j □ Arrow.mk i).hom
  have : HasLiftingProperty pp U := isLeftAnodyne_pushoutProduct isLeftAnodyne_stdSimplex_δ_one i U hU
  have sq : CommSq (pushout.desc g (snd O J ≫ r) eq) pp U d := by
    constructor
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, ← Category.assoc, show pushout.inl (j ▷ A) (O ◁ i) ≫ pp = I ◁ i from
        pushout.inl_desc _ _ _, ge]
    · rw [pushout.inr_desc_assoc, ← Category.assoc, show pushout.inr (j ▷ A) (O ◁ i) ≫ pp = j ▷ J from
        pushout.inr_desc _ _ _, je]
  have h : I ◁ i ≫ sq.lift = g := by
    rw [← show pushout.inl (j ▷ A) (O ◁ i) ≫ pp = I ◁ i from pushout.inl_desc _ _ _,
      Category.assoc, sq.fac_left, pushout.inl_desc]
  have k : j ▷ J ≫ sq.lift = snd O J ≫ r := by
    rw [← show pushout.inr (j ▷ A) (O ◁ i) ≫ pp = j ▷ J from pushout.inr_desc _ _ _,
      Category.assoc, sq.fac_left, pushout.inr_desc]
  exact ⟨sq.lift, h, k⟩

private theorem point_comparison {C D : SSet.{u}} (U : D ⟶ C) (hU : IsLeftFibration U)
    (r : SSet.coherentIso.{u} ⟶ D) (a b : (Δ[1] : SSet.{u}) ⟶ D)
    (sa : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = r.app (op ⦋0⦌) SSet.coherentIso.x₀)
    (sb : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = r.app (op ⦋0⦌) SSet.coherentIso.x₁)
    (d : (Δ[1] : SSet.{u}) ⊗ SSet.coherentIso.{u} ⟶ C)
    (hd : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ d = r ≫ U)
    (ha : lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ d = a ≫ U)
    (hb : lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ d = b ≫ U) :
    ∃ w : (Δ[1] : SSet.{u}) ⊗ SSet.coherentIso.{u} ⟶ D,
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ w = r ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ w = a ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ w = b := by
  let O := (Δ[0] : SSet.{u})
  let I := (Δ[1] : SSet.{u})
  let J := SSet.coherentIso.{u}
  let A := O ⨿ O
  let i : A ⟶ J := coprod.desc (SSet.const SSet.coherentIso.x₀) (SSet.const SSet.coherentIso.x₁)
  let j : O ⟶ I := stdSimplex.δ (1 : Fin 2)
  have : Mono i := HigherToposTheory.mono_coherentIso_endpoints
  let g : I ⊗ A ⟶ D := uncurry (coprod.desc (curry (fst I O ≫ a)) (curry (fst I O ≫ b)))
  have ga : I ◁ (coprod.inl : O ⟶ A) ≫ g = fst _ _ ≫ a := by
    unfold g
    rw [← uncurry_natural_left, coprod.inl_desc, uncurry_curry]
  have gb : I ◁ (coprod.inr : O ⟶ A) ≫ g = fst _ _ ≫ b := by
    unfold g
    rw [← uncurry_natural_left, coprod.inr_desc, uncurry_curry]
  have ext {K X : SSet.{u}} {f f' : K ⊗ A ⟶ X}
      (h : K ◁ (coprod.inl : O ⟶ A) ≫ f = K ◁ coprod.inl ≫ f')
      (h' : K ◁ (coprod.inr : O ⟶ A) ≫ f = K ◁ coprod.inr ≫ f') : f = f' := by
    apply curry_injective
    apply coprod.hom_ext
    · rw [← curry_natural_left, ← curry_natural_left, h]
    · rw [← curry_natural_left, ← curry_natural_left, h']
  have eq : j ▷ A ≫ g = O ◁ i ≫ snd O J ≫ r := by
    apply ext
    · rw [← Category.assoc, whisker_exchange, Category.assoc, ga, whiskerRight_fst_assoc,
        whiskerLeft_snd_assoc, whiskerLeft_snd_assoc, ← Category.assoc _ i, coprod.inl_desc,
        show j = SSet.const (stdSimplex.obj₀Equiv.symm 0) from stdSimplex.δ_one_eq_const, ← Category.assoc, ← Category.assoc, SSet.comp_const, SSet.comp_const, SSet.const_comp,
        SSet.const_comp, sa]
    · rw [← Category.assoc, whisker_exchange, Category.assoc, gb, whiskerRight_fst_assoc,
        whiskerLeft_snd_assoc, whiskerLeft_snd_assoc, ← Category.assoc _ i, coprod.inr_desc,
        show j = SSet.const (stdSimplex.obj₀Equiv.symm 0) from stdSimplex.δ_one_eq_const, ← Category.assoc, ← Category.assoc, SSet.comp_const, SSet.comp_const, SSet.const_comp,
        SSet.const_comp, sb]
  have ge : g ≫ U = I ◁ i ≫ d := by
    apply ext
    · rw [← Category.assoc, ga, Category.assoc, ← ha, ← Category.assoc,
        ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, coprod.inl_desc]
      congr 1
    · rw [← Category.assoc, gb, Category.assoc, ← hb, ← Category.assoc,
        ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, coprod.inr_desc]
      congr 1
  have je : (snd O J ≫ r) ≫ U = j ▷ J ≫ d := by
    rw [Category.assoc, ← hd, ← Category.assoc]
    congr 1
    unfold j
    rw [stdSimplex.δ_one_eq_const]
    rfl
  obtain ⟨w, h, k⟩ := point_lift U hU i r g d eq ge je
  refine ⟨w, ?_, ?_, ?_⟩
  · have v := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 J) ≫ ·) k
    dsimp only [O, J] at v
    rw [← Category.assoc, lift_whiskerRight, lift_snd_assoc, Category.id_comp] at v
    exact v
  · rw [← h, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, coprod.inl_desc] at ga
    exact point_endpoint _ _ _ ga
  · rw [← h, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, coprod.inr_desc] at gb
    exact point_endpoint _ _ _ gb

open HigherAlgebra.Limits.EndofunctorTower
open HigherAlgebra.Pointed HigherAlgebra.Stable HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open SSet.HomotopyCategory (mk homMk)

private theorem truncation_comparison (k : ℕ)
    (r : ((ihom SSet.coherentIso.{u + 1}).obj PtSpc.{u}) _⦋0⦌)
    (a b : (Δ[1] : SSet.{u + 1}) ⟶ PtSpc.{u})
    (sa : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (evalAtVertex SSet.coherentIso.x₀ PtSpc.{u}).app (op ⦋0⦌) r)
    (sb : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (evalAtVertex SSet.coherentIso.x₁ PtSpc.{u}).app (op ⦋0⦌) r)
    (ha : IsLocalizationMorphism (truncatedObjectProperty ((k : ℤ) - 1) spaces.{u})
      (a ≫ pointedObjectsTarget spaces.{u}))
    (hb : IsLocalizationMorphism (truncatedObjectProperty ((k : ℤ) - 1) spaces.{u})
      (b ≫ pointedObjectsTarget spaces.{u})) :
    ∃ p : (Δ[1] : SSet.{u + 1}) ⟶ (ihom SSet.coherentIso.{u + 1}).obj PtSpc.{u},
      p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = r ∧
      p ≫ evalAtVertex SSet.coherentIso.x₀ PtSpc.{u} = a ∧
      p ≫ evalAtVertex SSet.coherentIso.x₁ PtSpc.{u} = b := by
  obtain ⟨R, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective r
  rw [evalAtVertex_app_functionSpaceVertexEquiv] at sa sb
  let U := pointedObjectsTarget spaces.{u}
  have loc (x : spaces.{u} _⦋0⦌) : ∃ f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u},
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
      IsLocalizationMorphism (truncatedObjectProperty ((k : ℤ) - 1) spaces.{u}) f := by
    obtain ⟨_, f, hf, -⟩ := isInfinityTopos_spaces.exists_isLocalizationMorphism_truncated
      (show -2 ≤ (k : ℤ) - 1 by omega) x
    exact ⟨_, HigherAlgebra.Spectra.yonedaEquiv_symm_edge_app_zero f, hf⟩
  obtain ⟨d, hd, h₀, h₁⟩ := localization_comparison _ loc (R ≫ U) _ _ ha hb
    (congrArg (U.app (op ⦋0⦌)) sa) (congrArg (U.app (op ⦋0⦌)) sb)
  obtain ⟨w, hw, hw₀, hw₁⟩ := point_comparison U
    (isLeftFibration_pointedObjectsTarget isInfinityTopos_spaces.connectivityAmbient.exists_isFinal)
    R a b sa sb d hd h₀ h₁
  refine ⟨curry ((β_ _ _).hom ≫ w), ?_, ?_, ?_⟩
  · rw [PresheafToposCotensors.curry_app_vertex, ← Category.assoc, lift_braiding_hom, hw]
  · rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom, hw₀]
  · rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom, hw₁]

end

section
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.RealizationConnectivity.PrismSupply

private theorem loop_unit_square (k : ℕ)
    (q : (Δ[1] : SSet.{u+1}) ⊗ Δ[1] ⟶ (ihom Δ[1]).obj spaces.{u})
    (hp : IsPullbackSquare q)
    (he : ∀ i : Fin 2, IsPullbackSquare (q ≫ arrowEndpoint spaces.{u} i))
    (hz : ∀ i : Fin 2, IsFinal spaces.{u}
      ((q ≫ arrowEndpoint spaces.{u} i).app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
      IsFinal spaces.{u} ((q ≫ arrowEndpoint spaces.{u} i).app (op ⦋0⦌) (squareShapeVertex 0 1)))
    (h : IsLocalizationMorphism (truncatedObjectProperty (k : ℤ) spaces.{u})
      ((functionSpaceVertexEquiv _ _).symm (q.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    IsLocalizationMorphism (truncatedObjectProperty ((k : ℤ) - 1) spaces.{u})
      ((functionSpaceVertexEquiv _ _).symm (q.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
  rw [← yonedaEquiv_symm_arrowVertexEdge] at h ⊢
  apply (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2
  constructor
  · obtain ⟨ls, _, _, bc, sides⟩ := HigherAlgebra.Limits.exists_isSquareWithSides
      (q ≫ arrowEndpoint spaces.{u} 1)
    have ht : IsTruncatedObject (k : ℤ)
        ((q ≫ arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
      ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).1 h).1
    have hb := isTruncatedMorphism_sub_one_of_isFinal (by omega) (hz 1).2 ht bc
    exact (isTruncatedObject_source_iff_isTruncatedMorphism
      (isTruncatedObject_of_isFinal _ (hz 1).1) ls).2
      (isTruncatedMorphism_left_of_isPullbackSquare (he 1) sides hb)
  · intro z hzt
    apply isInfinityTopos_spaces.connectivityAmbient.isIso_nativePrecomposition
      (n := (k : ℤ) - 1) _ _ hzt
    rw [sub_add_cancel, connectivityDegreeOfInt_natCast]
    obtain ⟨_, _, _, bc, sides⟩ := HigherAlgebra.Limits.exists_isSquareWithSides q
    have hc := isInfinityTopos_spaces.isNConnective_of_isLocalizationMorphism (by omega) h
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, connectivityDegreeOfInt_natCast] at hc
    have iso {x y : spaces.{u} _⦋0⦌} (a : Edge x y) (hx : IsFinal _ x) (hy : IsFinal _ y) :
        IsIso (homMk a) := by
      obtain ⟨s⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hx).isTerminal_homotopyCategory
      obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hy).isTerminal_homotopyCategory
      exact CategoryTheory.Limits.isIso_of_isTerminal s t _
    let H := isInfinityTopos_spaces.connectivityAmbient
    exact H.isNConnective_source_of_isGapConnective
      (H.isGapConnective_left_of_isPullbackSquare hp sides
        (H.isGapConnective_of_isNConnective_succ bc
          (isNConnective_of_isIso _ (iso _ (hz 0).2 (hz 1).2) _) hc))
      (isNConnective_of_isIso _ (iso _ (hz 0).1 (hz 1).1) _)

private theorem loop_truncation
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) (k : ℕ) (a : (Δ[1] : SSet.{u + 1}) ⟶ PtSpc.{u})
    (h : IsLocalizationMorphism (truncatedObjectProperty (k : ℤ) spaces.{u})
      (a ≫ pointedObjectsTarget spaces.{u})) :
    IsLocalizationMorphism (truncatedObjectProperty ((k : ℤ) - 1) spaces.{u})
      ((a ≫ loopFunctor t) ≫ pointedObjectsTarget spaces.{u}) := by
  let U := pointedObjectsTarget spaces.{u}
  let q := swapFamily (a ≫ t) ≫ (ihom _).map U
  have eval (i) : q ≫ evalAtVertex i spaces.{u} =
      (functionSpaceVertexEquiv _ _).symm (t.app (op ⦋0⦌) (a.app (op ⦋0⦌) i)) ≫ U := by
    unfold q
    rw [Category.assoc, evalAtVertex_postcomp, ← Category.assoc, swapFamily_evaluation]
    rfl
  have vert (i j : Fin 2) :
      (functionSpaceVertexEquiv _ _).symm (q.app (op ⦋0⦌) (squareShapeVertex i j)) =
        ((a ≫ t) ≫ evalAtVertex (squareShapeVertex i j) _) ≫ U := by
    unfold q
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, functionSpaceVertexEquiv_symm_postcomp,
      swapFamily_app, Equiv.symm_apply_apply]
  have pb (i) : IsPullbackSquare (q ≫ evalAtVertex i spaces.{u}) := by
    rw [eval]
    exact (isLeftExact_pointedObjectsTarget
      isInfinityTopos_spaces.isPresentableQuasicategory.admitsFiniteLimits).isPullbackSquare_comp _
      ((isLoopSection_iff.mp ht).2 _).2.2
  have r := loop_unit_square k q (isPullbackSquare_functor_of_pointwise pb)
    (fun i => by rw [arrowEndpoint_eq_evalAtVertex]; exact pb _) (fun i => by
      rw [arrowEndpoint_eq_evalAtVertex, eval]
      have hz := (isLoopSection_iff.mp ht).2 (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))
      exact ⟨(isFinal_pointedObjects_iff _).1 hz.1.2, (isFinal_pointedObjects_iff _).1 hz.2.1.2⟩)
    (by rw [vert, Category.assoc a, ht.comp_evalAtVertex_one_one, Category.comp_id]; exact h)
  rw [vert, Category.assoc a] at r
  exact r

end

section
open HigherAlgebra.Limits.EndofunctorTower

private theorem successor_connected
    {s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (hPQ : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s)
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e)
    (h0 : AreHomotopic (e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u})
      ((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u}))
    (n : ℕ) (x : Sp.{u} _⦋0⦌) (hx : P (mk x)) :
    IsConnectedObject ((e ≫ level (loopFunctor t) (n + 1) ≫ pointedObjectsTarget spaces.{u}).app
      (op ⦋0⦌) x) := by
  let y := e.app (op ⦋0⦌) x
  let Ω := loopFunctor t
  choose a ha hl using fun k => pointed_truncation ((level Ω k).app (op ⦋0⦌) y) k
  obtain ⟨z, f, hz, hf⟩ := assemble_truncation y a ha hl (fun k => by
    refine truncation_comparison k _ _ _ ?_ ?_ (hl k) (loop_truncation ht k _ ?_)
    · exact (ha k).trans (ConcreteCategory.congr_hom (congr_app (path_start Ω k) (op ⦋0⦌)) y).symm
    · exact (congrArg (Ω.app (op ⦋0⦌)) (ha (k + 1))).trans
        (ConcreteCategory.congr_hom (congr_app (path_end Ω k) (op ⦋0⦌)) y).symm
    · simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hl (k + 1))
  exact successor_connected_of_tower_map hPQ hQ ht he h0 n x hx z hz (homMk f) (hf n)

end

section
open HigherAlgebra.Limits.EndofunctorTower HigherToposTheory.SliceClassification

private theorem level_lex [Sp.{u}.Quasicategory] (hSp : IsStable Sp.{u})
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e) (n : ℕ) :
    IsLeftExact (e ≫ level (loopFunctor t) n) := by
  let : PtSpc.{u}.Quasicategory := pointedObjects_quasicategory _
  let Y := Functor.ofOpSequence (X := fun _ => PtSpc.{u}) (fun _ => loopFunctor t)
  let : ∀ i, (Y.obj (op i)).Quasicategory := fun _ => inferInstanceAs PtSpc.{u}.Quasicategory
  let : (tower (loopFunctor t)).Quasicategory := HigherAlgebra.Limits.quasicategory_towerHomotopyEqualizer Y
  have lim (K : SSet.{u + 1}) [K.Finite] (p : K ⟶ PtSpc.{u}) :
      ∃ c : simplicialLeftCone K ⟶ PtSpc.{u}, simplicialLeftConeDiagram.app K ≫ c = p ∧
        IsLimitDiagram c := by
    obtain ⟨c, hc, hl, -⟩ := exists_isLimitDiagram_pointedObjects
      ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram _).mp
        isInfinityTopos_spaces.isPresentableQuasicategory.admitsFiniteLimits K) p
    exact ⟨c, hc, hl⟩
  have hp := exists_isZeroObject_pointedObjects isInfinityTopos_spaces.{u}.connectivityAmbient.exists_isFinal
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.mpr (fun _ _ => hSp.exists_isInfinityLimit)) _).mpr
  intro K _ q hq
  rw [← Category.assoc]
  exact ((ht.limitDiagrams_loopTower hp (fun p => lim _ p) (lim K)).2 _).mp
    ((isLimitDiagram_comp_iff_of_isCategoricalEquivalence he q).mpr hq) n

private theorem level_loop_iso {D : SSet.{u}} (f : D ⟶ D) (n : ℕ) (x : (tower f) _⦋0⦌) :
    Nonempty (mk ((level f n).app (op ⦋0⦌) x) ≅
      mk ((level f (n+1) ≫ f).app (op ⦋0⦌) x)) := by
  obtain ⟨r, hr⟩ := (functionSpaceVertexEquiv _ _).surjective ((path f n).app (op ⦋0⦌) x)
  rw [← path_start, ← path_end]
  change Nonempty (mk ((evalAtVertex SSet.coherentIso.x₀ D).app (op ⦋0⦌)
    ((path f n).app (op ⦋0⦌) x)) ≅ mk ((evalAtVertex SSet.coherentIso.x₁ D).app (op ⦋0⦌)
      ((path f n).app (op ⦋0⦌) x)))
  rw [← hr, evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv]
  exact nonempty_iso_of_coherentIso r

private theorem map_loops {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hz : LeanFormalizations.Quasicategories.IsPointed D)
    {F : C ⟶ D} (hf : IsLeftExact F) {τ t} (hτ : IsLoopSection (C := C) τ)
    (ht : IsLoopSection (C := D) t) (x : C _⦋0⦌) :
    Nonempty (mk ((loopFunctor τ ≫ F).app (op ⦋0⦌) x) ≅
      mk ((F ≫ loopFunctor t).app (op ⦋0⦌) x)) := by
  let A := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  let p := (functionSpaceVertexEquiv A C).symm (τ.app (op ⦋0⦌) x)
  let q := (functionSpaceVertexEquiv A D).symm (t.app (op ⦋0⦌) (F.app (op ⦋0⦌) x))
  have hp := (isLoopSection_iff.mp hτ).2 x
  have hq := (isLoopSection_iff.mp ht).2 (F.app (op ⦋0⦌) x)
  obtain ⟨_, ho⟩ := hz
  have z {v} (hv : IsZero C v) : IsZero D (F.app (op ⦋0⦌) v) :=
    isZero_of_isFinal ho (isFinal_app_of_isLeftExact hf hv.2)
  have ep (i j : Fin 2) : p.app (op ⦋0⦌) (squareShapeVertex i j) =
      (τ ≫ evalAtVertex (squareShapeVertex i j) C).app (op ⦋0⦌) x := by
    unfold p
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    rfl
  have eq (i j : Fin 2) : q.app (op ⦋0⦌) (squareShapeVertex i j) =
      (t ≫ evalAtVertex (squareShapeVertex i j) D).app (op ⦋0⦌) (F.app (op ⦋0⦌) x) := by
    unfold q
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    rfl
  have h : IsFiberSequence (p ≫ F) := ⟨z hp.2.1, hf.isPullbackSquare_comp p hp.2.2⟩
  have g : IsFiberSequence q := ⟨hq.2.1, hq.2.2⟩
  have i := h.nonempty_loops_iso g (z hp.1) hq.1 (by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ep, eq, hτ.comp_evalAtVertex_one_one,
      ht.comp_evalAtVertex_one_one]; rfl)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ep, eq] at i
  exact i

private theorem connected_shift_one
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (hT : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s)
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e)
    (h0 : AreHomotopic (e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u})
      ((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u})) :
    ∀ y : Sp.{u} _⦋0⦌, shift P 1 (mk y) → IsConnectedObject
      (((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u}).app (op ⦋0⦌) y) := by
  obtain ⟨hq, hSp, -⟩ := spectraTStructureSetup.{u}
  let : Sp.{u}.Quasicategory := hq
  let : PtSpc.{u}.Quasicategory := pointedObjects_quasicategory _
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hSp.1 hSp.hasFiber
  intro y hy
  have hx := (IsSuspension.shift_one_iff hSp hT.1 (isSuspension_of_isSuspensionSquare
    (hSp.isSuspensionSquare_iff_isLoopSquare.2 (hτ.isLoopSquare y)))).mp hy
  have hc := successor_connected hT hQ ht he h0 0 _ hx
  obtain ⟨i⟩ := map_loops (exists_isZeroObject_pointedObjects
    isInfinityTopos_spaces.connectivityAmbient.exists_isFinal) (level_lex hSp ht he 1) hτ ht y
  obtain ⟨j⟩ := level_loop_iso (loopFunctor t) 0 (e.app (op ⦋0⦌) y)
  obtain ⟨l⟩ := h0.iso_app_zero y
  let a := (mapHomotopyCategory (pointedObjectsTarget spaces.{u})).mapIso (i ≪≫ j.symm) ≪≫ l
  rw [isConnectedObject_iff] at hc ⊢
  exact (PointedGroupEMDefinition.isNConnectiveObject_iff_of_iso a 1).mp hc

private theorem spectraLeftComplete_of_tower
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs : IsFreeZeroSphere s)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (hT : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s)
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e)
    (h0 : AreHomotopic (e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u})
      ((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u})) :
    IsLeftComplete Q :=
  spectraLeftComplete_of_connected s hs hT hQ (connected_shift_one s hT hQ ht he h0)

end

private theorem discrete_evaluation
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs : IsFreeZeroSphere s)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (hT : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s) (y : Sp.{u} _⦋0⦌) (hy : Q (mk y)) :
    IsTruncatedObject 0 (((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u}).app
      (op ⦋0⦌) y) := by
  obtain ⟨hq, hSp, -⟩ := spectraTStructureSetup.{u}
  let : Sp.{u}.Quasicategory := hq
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hSp.1 hSp.hasCofiber
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hSp.1 hSp.hasFiber
  let z := isZeroSphere_of_isFreeZeroSphere hs
  let R := omegaInfinity spaces.{u} ⟨s, z⟩
  obtain ⟨-, L, hL, -⟩ := exists_sphere_spectrum_detection ⟨s, z⟩ hσ hτ
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  change IsTruncatedObject 0 (R.app (op ⦋0⦌) y)
  intro x
  have hx : P (mk (L.app (op ⦋0⦌) x)) := by
    apply ((hT.isTruncationPair_left hSp).left_iff hSp).mpr
    intro b hb
    rw [hQ] at hb
    have hf := (NisnevichToposHypercomplete.isFinal_spaces_iff_isWeaklyContractible _).2 hb
    obtain ⟨term⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hf).isTerminal_homotopyCategory
    exact ⟨fun f g => (adj.homEquiv (mk x) (mk b)).injective (term.hom_ext _ _)⟩
  have hy' : shift Q (↑(0 : ℕ)) (mk y) := by
    rw [Nat.cast_zero, shift_zero hSp hT.2.1]
    exact hy
  have h := (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber _ _ _).2
    (hT.isHomotopyTruncated hSp hx hy')
  have compare {C : SSet.{u+1}} [C.Quasicategory] (a b : C _⦋0⦌) :
      IsHomotopyTruncated 0 (rightMappingSpace a b) ↔
      IsHomotopyTruncated 0 (LeanFormalizations.Quasicategories.rightMappingSpace
        (X := C.op) (SSet.opObjEquiv.symm b) (SSet.opObjEquiv.symm a)) :=
    (isHomotopyTruncated_rightMappingSpace_op_iff a b 0).symm.trans
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso _ _).hom) 0)
  exact (compare _ _).mpr ((isHomotopyTruncated_iff_of_geometricWeakEquivalence
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map
      (η.mappingSpaceComparison x y)).mpr (hη x y)) 0).mp ((compare _ _).mp h))

open HigherAlgebra.Limits.EndofunctorTower

private theorem discrete_loop_final (y : PtSpc.{u} _⦋0⦌)
    (hx : IsTruncatedObject 0 ((pointedObjectsTarget spaces.{u}).app (op ⦋0⦌) y)) :
    IsFinal spaces.{u} ((loopObject spaces.{u}
      isInfinityTopos_spaces.connectivityAmbient.hasZeroTruncationLimits ≫
        pointedObjectsTarget spaces.{u}).app (op ⦋0⦌) y) := by
  let A := isInfinityTopos_spaces.{u}.connectivityAmbient
  let w := (loopObject spaces.{u} A.hasZeroTruncationLimits).app (op ⦋0⦌) y
  let U := pointedObjectsTarget spaces.{u}
  have hw : IsFinal spaces.{u} (U.app (op ⦋0⦌) w) := by
    apply isFinal_of_isTruncatedObject_neg_one
    · exact isTruncatedObject_loopObject_target (hL := A.hasZeroTruncationLimits)
        isInfinityTopos_spaces.isPresentableQuasicategory.admitsFiniteLimits
        (k := -1) (by omega) y (by rw [neg_add_cancel]; exact hx)
    apply (nonempty_edge_onePointSpace_iff _).mp
    obtain ⟨a, -⟩ := HigherAlgebra.Spectra.exists_edge_mk
      (HigherAlgebra.Spectra.baseptHom isFinal_onePointSpace w)
    exact ⟨a⟩
  exact hw

private theorem coconnective_iff_discrete
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs : IsFreeZeroSphere s)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (hT : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s)
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e)
    (h0 : AreHomotopic (e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u})
      ((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u})) (x : Sp.{u} _⦋0⦌) :
    Q (mk x) ↔ IsTruncatedObject 0
      ((e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u}).app (op ⦋0⦌) x) := by
  constructor
  · exact fun hx => (isTruncatedObject_iff_of_iso (h0.iso_app_zero x).some 0).mpr
      (discrete_evaluation s hs hT hQ x hx)
  intro hx
  obtain ⟨hq, hSp, -⟩ := spectraTStructureSetup.{u}
  let : Sp.{u}.Quasicategory := hq
  let : PtSpc.{u}.Quasicategory := pointedObjects_quasicategory _
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hSp.1 hSp.hasFiber
  have h := IsSuspension.shift_one_iff hSp (isClosedUnderIsomorphisms_shift hSp hT.2.1 (-1))
    (isSuspension_of_isSuspensionSquare (hSp.isSuspensionSquare_iff_isLoopSquare.2 (hτ.isLoopSquare x)))
  rw [shift_shift hSp hT.2.1, neg_add_cancel, shift_zero hSp hT.2.1, hQ] at h
  apply h.mpr
  apply (NisnevichToposHypercomplete.isFinal_spaces_iff_isWeaklyContractible _).mp
  let A := isInfinityTopos_spaces.{u}.connectivityAmbient
  let y := (e ≫ level (loopFunctor t) 0).app (op ⦋0⦌) x
  let U := pointedObjectsTarget spaces.{u}
  have hw := discrete_loop_final y hx
  obtain ⟨i⟩ := map_loops (exists_isZeroObject_pointedObjects A.exists_isFinal)
    (level_lex hSp ht he 0) hτ ht x
  obtain ⟨j⟩ := (HigherAlgebra.PointedObjects.loopComparison isInfinityTopos_spaces ht
    A.hasZeroTruncationLimits).iso_app_zero y
  exact isFinal_of_nonempty_iso hw ⟨(mapHomotopyCategory U).mapIso (i ≪≫ j).symm ≪≫
    (h0.iso_app_zero ((loopFunctor τ).app (op ⦋0⦌) x)).some⟩

section
open HigherAlgebra.Limits.EndofunctorTower HigherToposTheory.SliceClassification

private theorem level_shift_iso [Sp.{u}.Quasicategory] (hSp : IsStable Sp.{u})
    {σ τ : Sp.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj Sp.{u}}
    (hσ : IsSuspensionSection σ) (hτ : IsLoopSection τ)
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e)
    (x : Sp.{u} _⦋0⦌) (n : ℕ) :
    Nonempty (mk ((e ≫ level (loopFunctor t) n).app (op ⦋0⦌) x) ≅
      mk ((e ≫ level (loopFunctor t) 0).app (op ⦋0⦌)
        ((HigherAlgebra.Stable.shiftFunctor σ τ (n : ℤ)).app (op ⦋0⦌) x))) := by
  let : PtSpc.{u}.Quasicategory := pointedObjects_quasicategory _
  induction n generalizing x with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih =>
    let y := (suspension σ).app (op ⦋0⦌) x
    let F := e ≫ level (loopFunctor t) (n+1)
    obtain ⟨i⟩ := (hSp.areHomotopic_suspension_comp_loopFunctor hσ hτ).iso_app_zero x
    obtain ⟨j⟩ := map_loops (exists_isZeroObject_pointedObjects
      isInfinityTopos_spaces.connectivityAmbient.exists_isFinal) (level_lex hSp ht he (n+1)) hτ ht y
    obtain ⟨k⟩ := level_loop_iso (loopFunctor t) n (e.app (op ⦋0⦌) y)
    obtain ⟨l⟩ := ih y
    have h := hSp.areHomotopic_shiftFunctor_add hσ hτ 1 n
    rw [show (1 : ℤ) + n = ↑(n+1) by omega,
      show HigherAlgebra.Stable.shiftFunctor σ τ 1 = suspension σ by
        rw [HigherAlgebra.Stable.shiftFunctor, HigherAlgebra.Quasicategories.functorZPow_one]] at h
    exact ⟨(mapHomotopyCategory F).mapIso i.symm ≪≫ j ≪≫ k.symm ≪≫ l ≪≫
      (mapHomotopyCategory (e ≫ level (loopFunctor t) 0)).mapIso (h.iso_app_zero x).some⟩

private theorem connective_of_successor_connected
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs : IsFreeZeroSphere s)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (hT : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s)
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e)
    (h0 : AreHomotopic (e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u})
      ((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u})) (x : Sp.{u} _⦋0⦌)
    (hx : ∀ n : ℕ, IsConnectedObject
      ((e ≫ level (loopFunctor t) (n+1) ≫ pointedObjectsTarget spaces.{u}).app (op ⦋0⦌) x)) :
    P (mk x) := by
  obtain ⟨hq, hSp, -⟩ := spectraTStructureSetup.{u}
  let : Sp.{u}.Quasicategory := hq
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hSp.1 hSp.hasCofiber
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hSp.1 hSp.hasFiber
  let z := isZeroSphere_of_isFreeZeroSphere hs
  obtain ⟨-, L, hL, -, detect, -⟩ := exists_sphere_spectrum_detection ⟨s, z⟩ hσ hτ
  let pt := spaces.ofKan onePointSpace.{u}
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  have one (y : Sp.{u} _⦋0⦌) (hy : shift P 1 (mk y)) :
      Subsingleton (mk (L.app (op ⦋0⦌) pt) ⟶ mk y) := by
    have hc' := connected_shift_one s hT hQ ht he h0 y hy
    exact ⟨fun f g ↦ (adj.homEquiv (mk pt) (mk y)).injective ((subsingleton_points hc').elim _ _)⟩
  apply (connective_iff_negativeHom hSp hσ hτ _ hT detect (fun y hy =>
    (belowNegOne_iff_shiftedSphereHom hSp z hσ hτ hL hT hQ y).mp (hQ ▸ hy)) one x).mpr
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -n = ((m+1 : ℕ) : ℤ) := ⟨(-n-1).toNat, by omega⟩
  let y := (HigherAlgebra.Stable.shiftFunctor σ τ (-n)).app (op ⦋0⦌) x
  have hc := hx m
  have hi := level_shift_iso hSp hσ hτ ht he x (m+1)
  rw [← hm] at hi
  let a := (mapHomotopyCategory (pointedObjectsTarget spaces.{u})).mapIso hi.some ≪≫
    (h0.iso_app_zero y).some
  rw [isConnectedObject_iff] at hc
  have hc' := isConnectedObject_iff.mpr
    ((PointedGroupEMDefinition.isNConnectiveObject_iff_of_iso a 1).mp hc)
  let E := (shiftedSphereHomEquiv hSp hσ hτ (L.app (op ⦋0⦌) pt) x n).trans
    (adj.homEquiv (mk pt) (mk y))
  exact ⟨fun f g ↦ E.injective ((subsingleton_points hc').elim _ _)⟩
end
section
open HigherToposTheory.PointedGroupEMDefinition
open HigherAlgebra.Limits.EndofunctorTower
open LeanFormalizations.Quasicategories (arrowEndpoint)

private theorem em_succ (v : PtSpc.{u} _⦋0⦌)
    (hv : IsConnectedObject ((pointedObjectsTarget spaces.{u}).app (op ⦋0⦌) v)) (m : ℕ)
    (hl : IsPointedEilenbergMacLaneObject m ((loopObject spaces.{u}
      isInfinityTopos_spaces.connectivityAmbient.hasZeroTruncationLimits).app (op ⦋0⦌) v)) :
    IsPointedEilenbergMacLaneObject (m+1) v := by
  let A := isInfinityTopos_spaces.{u}.connectivityAmbient
  have ht := isFinal_of_mem_pointedObjects v.property
  have hg := (A.isEffectiveEpimorphism_pointed_iff_isConnectedObject ht
    (arrowVertexEdge v.val)).mpr hv
  have hW := isCechNerveOf_cechNerveFunctor spaces.{u} A.hasZeroTruncationLimits v.val
  obtain ⟨_, _, sides⟩ := hW.exists_isSquareWithSides_cechSquare_zero
  have h := A.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare ht hg
    (isPullbackSquare_cechSquare hW.1 0) sides m
  suffices H : IsEilenbergMacLaneObject (m+1) (LeanFormalizations.Quasicategories.arrowVertexOfEdge (arrowVertexEdge v.val)) from
    ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff _).mp H).2
  apply h.mpr
  have eq : ((loopObject spaces.{u} A.hasZeroTruncationLimits ≫ pointedObjectsTarget spaces.{u}).app
      (op ⦋0⦌) v) = _ :=
    (congrArg (fun a : PtSpc.{u} _⦋0⦌ => (pointedObjectsTarget spaces.{u}).app (op ⦋0⦌) a)
      (simplicialObjectEvaluation_app PtSpc.{u} 1
        ((loopGroupObject spaces.{u} A.hasZeroTruncationLimits).app (op ⦋0⦌) v).val)).trans
      ((yonedaEquiv_degree_loopGroupObject A.hasZeroTruncationLimits A.admitsFiniteColimits_op v 1).trans
        (yonedaEquiv_degree_cechUnderlyingGroupoid spaces.{u} A.hasZeroTruncationLimits v.val 1))
  rw [← eq]
  exact hl

private theorem heart_levels
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs : IsFreeZeroSphere s)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (hT : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s)
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e)
    (h0 : AreHomotopic (e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u})
      ((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u})) (x : Sp.{u} _⦋0⦌)
    (hx : (P ⊓ Q) (mk x)) (n : ℕ) :
    IsPointedEilenbergMacLaneObject n ((e ≫ level (loopFunctor t) n).app (op ⦋0⦌) x) := by
  let A := isInfinityTopos_spaces.{u}.connectivityAmbient
  induction n with
  | zero =>
    let v := (e ≫ level (loopFunctor t) 0).app (op ⦋0⦌) x
    have hv := (coconnective_iff_discrete s hs hT hQ ht he h0 x).mp hx.2
    have h : IsEilenbergMacLaneObject 0 v.val := A.isEilenbergMacLaneObject_zero_iff.mpr
      ⟨isFinal_of_mem_pointedObjects v.property, hv⟩
    exact (isEilenbergMacLaneObject_iff.mp h).2
  | succ n ih =>
    apply em_succ _ (successor_connected hT hQ ht he h0 n x hx.1)
    obtain ⟨i⟩ := level_loop_iso (loopFunctor t) n (e.app (op ⦋0⦌) x)
    obtain ⟨j⟩ := (HigherAlgebra.PointedObjects.loopComparison isInfinityTopos_spaces ht
      A.hasZeroTruncationLimits).iso_app_zero ((e ≫ level (loopFunctor t) (n+1)).app (op ⦋0⦌) x)
    exact (isPointedEilenbergMacLaneObject_iff_of_iso (i ≪≫ j)).mp ih
end

section
open HigherToposTheory.PointedGroupEMDefinition

private theorem heart_iff_levels
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs : IsFreeZeroSphere s)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (hT : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s)
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e)
    (h0 : AreHomotopic (e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u})
      ((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u})) (x : Sp.{u} _⦋0⦌)
    : (P ⊓ Q) (mk x) ↔ ∀ n : ℕ,
      IsPointedEilenbergMacLaneObject n ((e ≫ level (loopFunctor t) n).app (op ⦋0⦌) x) := by
  refine ⟨fun hx => heart_levels s hs hT hQ ht he h0 x hx, fun hx => ⟨?_, ?_⟩⟩
  · apply connective_of_successor_connected s hs hT hQ ht he h0
    intro n
    have h := (isPointedEilenbergMacLaneObject_iff _).mp (hx (n+1))
    exact isConnectedObject_iff.mpr (h.2.mono
      (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (Nat.le_add_left 1 n))))
  · apply (coconnective_iff_discrete s hs hT hQ ht he h0 x).mpr
    exact ((isPointedEilenbergMacLaneObject_iff _).mp (hx 0)).1

end

section
open HigherAlgebra.Limits.EndofunctorTower
open CartesianMonoidalCategory
private theorem restrict_path {C A : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (p : A ⟶ (ihom SSet.coherentIso.{u}).obj C)
    (a b : A ⟶ (fullSubcategory C P : SSet.{u}))
    (ha : p ≫ evalAtVertex SSet.coherentIso.x₀ C = a ≫ (fullSubcategory C P).ι)
    (hb : p ≫ evalAtVertex SSet.coherentIso.x₁ C = b ≫ (fullSubcategory C P).ι) :
    ∃ q : A ⟶ (ihom SSet.coherentIso.{u}).obj (fullSubcategory C P : SSet.{u}),
      q ≫ (ihom _).map (fullSubcategory C P).ι = p ∧
      q ≫ evalAtVertex SSet.coherentIso.x₀ _ = a ∧ q ≫ evalAtVertex SSet.coherentIso.x₁ _ = b := by
  have h : Subcomplex.range (uncurry p) ≤ fullSubcategory C P := by
    rw [comp_evalAtVertex] at ha hb
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨v,x⟩
    apply (mem_fullSubcategory_obj_zero _ _).mp
    rcases HigherAlgebra.Limits.endpoints v with rfl | rfl
    · exact (ConcreteCategory.congr_hom (congr_app ha (op ⦋0⦌)) x).symm ▸
        (a.app (op ⦋0⦌) x).property
    · exact (ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌)) x).symm ▸
        (b.app (op ⦋0⦌) x).property
  let q := curry (Subcomplex.lift _ h)
  have eq : q ≫ (ihom _).map (fullSubcategory C P).ι = p := by
    apply uncurry_injective
    rw [uncurry_natural_right, show uncurry q = _ from uncurry_curry _, Subcomplex.lift_ι]
  refine ⟨q, eq, ?_, ?_⟩ <;> apply (cancel_mono (fullSubcategory C P).ι).mp
  · rw [Category.assoc, ← evalAtVertex_postcomp, ← Category.assoc, eq, ha]
  · rw [Category.assoc, ← evalAtVertex_postcomp, ← Category.assoc, eq, hb]

private theorem extend_levels {C A B : SSet.{u}} [C.Quasicategory]
    (P : ℕ → ObjectProperty C.HomotopyCategory) (f : C ⟶ C)
    (g : ∀ n : ℕ, (fullSubcategory C (P (n+1)) : SSet.{u}) ⟶ (fullSubcategory C (P n) : SSet.{u}))
    (hg : ∀ n, categoricalEquivalences (g n))
    (eq : ∀ n, g n ≫ (fullSubcategory C (P n)).ι = (fullSubcategory C (P (n+1))).ι ≫ f)
    (i : A ⟶ B) (hi : Mono i) (a : A ⟶ tower f)
    (ha : ∀ n, Subcomplex.range (a ≫ level f n) ≤ fullSubcategory C (P n))
    (b : B ⟶ (fullSubcategory C (P 0) : SSet.{u}))
    (hb : i ≫ b ≫ (fullSubcategory C (P 0)).ι = a ≫ level f 0) :
    ∃ l : B ⟶ tower f, i ≫ l = a ∧ l ≫ level f 0 = b ≫ (fullSubcategory C (P 0)).ι ∧
      ∀ n, Subcomplex.range (l ≫ level f n) ≤ fullSubcategory C (P n) := by
  let D (n : ℕ) := (fullSubcategory C (P n) : SSet.{u})
  let j (n : ℕ) := (fullSubcategory C (P n)).ι
  let x (n : ℕ) : A ⟶ D n := Subcomplex.lift _ (ha n)
  have hx (n : ℕ) : x n ≫ j n = a ≫ level f n := Subcomplex.lift_ι _ _
  choose d hd hs he using fun n => restrict_path (P n) (a ≫ path f n) (x n) (x (n+1) ≫ g n)
    (by rw [Category.assoc, path_start]; exact (hx n).symm)
    (by rw [Category.assoc, path_end, Category.assoc, eq, ← Category.assoc (x _), hx, Category.assoc])
  let Y : ℕᵒᵖ ⥤ SSet.{u} := Functor.ofOpSequence (X := D) g
  have tr (n : ℕ) : Y.map (homOfLE (Nat.le_succ n)).op = g n :=
    Functor.ofOpSequence_map_homOfLE_succ (X := D) g n
  let : ∀ n, (Y.obj (op n)).Quasicategory := fun n => fullSubcategory_quasicategory (P n)
  obtain ⟨y, r, hy, hy', hr, hs', he'⟩ := HigherAlgebra.Limits.extend Y i
    (fun n => HigherAlgebra.Limits.step_trivial (f := Y.map (homOfLE (Nat.le_succ n)).op)
      (by rw [tr]; exact hg n) i hi) x d hs
    (fun n => by unfold HigherAlgebra.Limits.tr; rw [tr]; exact he n) b
    (by apply (cancel_mono (j 0)).mp; erw [Category.assoc, hx]; exact hb)
  obtain ⟨l, hl, hl'⟩ := exists_lift f (fun n => y n ≫ j n)
    (fun n => r n ≫ (ihom _).map (j n))
    (fun n => by
      erw [Category.assoc, evalAtVertex_postcomp, ← Category.assoc]
      exact congrArg (· ≫ j n) (hs' n))
    (fun n => by
      have h := he' n
      unfold HigherAlgebra.Limits.tr HigherAlgebra.Limits.finish at h
      erw [tr] at h
      erw [Category.assoc, evalAtVertex_postcomp, ← Category.assoc, h, Category.assoc,
        show g n ≫ j n = j (n+1) ≫ f from eq n, Category.assoc]; rfl)
  refine ⟨l, HigherAlgebra.Limits.EndofunctorTower.hom_ext (fun n => ?_) (fun n => ?_), by erw [hl, hy]; rfl, fun n => ?_⟩
  · erw [Category.assoc, hl, ← Category.assoc, hy', hx]
  · erw [Category.assoc, hl', ← Category.assoc, hr]; exact hd n
  · erw [hl]
    rintro k _ ⟨u, rfl⟩
    exact ((y n).app k u).property

private noncomputable def towerClass {C : SSet.{u}} (P : ℕ → ObjectProperty C.HomotopyCategory)
    (f : C ⟶ C) : ObjectProperty (tower f).HomotopyCategory :=
  fun x => ∀ n, P n (SSet.HomotopyCategory.mk
    ((level f n).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv x)))

private theorem tail_projection {C : SSet.{u}} [C.Quasicategory]
    (P : ℕ → ObjectProperty C.HomotopyCategory) (f : C ⟶ C)
    (g : ∀ n : ℕ, (fullSubcategory C (P (n+1)) : SSet.{u}) ⟶ (fullSubcategory C (P n) : SSet.{u}))
    (hg : ∀ n, categoricalEquivalences (g n))
    (eq : ∀ n, g n ≫ (fullSubcategory C (P n)).ι = (fullSubcategory C (P (n+1))).ι ≫ f) :
    ∃ p : (fullSubcategory (tower f) (towerClass P f) : SSet.{u}) ⟶
        (fullSubcategory C (P 0) : SSet.{u}), categoricalEquivalences p ∧
      p ≫ (fullSubcategory C (P 0)).ι =
        (fullSubcategory (tower f) (towerClass P f)).ι ≫ level f 0 := by
  let H := fullSubcategory (tower f) (towerClass P f)
  have mem (x : (H : SSet.{u}) _⦋0⦌) (n : ℕ) :
      P n (SSet.HomotopyCategory.mk ((level f n).app (op ⦋0⦌) x.val)) :=
    (mem_fullSubcategory_obj_zero (towerClass P f) _).mp x.property n
  let p := Subcomplex.lift (H.ι ≫ level f 0)
    (range_le_fullSubcategory_of_vertices (P 0) _ (fun x => mem x 0))
  have ep : p ≫ (fullSubcategory C (P 0)).ι = H.ι ≫ level f 0 := Subcomplex.lift_ι _ _
  refine ⟨p, categoricalEquivalence_of_rlp_monomorphisms ?_, ep⟩
  intro A B i hi
  constructor
  intro a b sq
  obtain ⟨l, hl, hl₀, hlP⟩ := extend_levels P f g hg eq i hi (a ≫ H.ι)
    (fun n => range_le_fullSubcategory_of_vertices _ _ (fun x => mem (a.app (op ⦋0⦌) x) n)) b
    (by rw [← Category.assoc, ← sq.w, Category.assoc, ep, Category.assoc])
  have h : Subcomplex.range l ≤ H := by
    apply range_le_fullSubcategory_of_vertices
    intro x n
    exact (mem_fullSubcategory_obj_zero (P n) _).mp (hlP n _ ⟨x, rfl⟩)
  refine ⟨⟨Subcomplex.lift l h, ?_, ?_⟩⟩
  · apply (cancel_mono H.ι).mp
    rw [Category.assoc, Subcomplex.lift_ι, hl]
  · apply (cancel_mono (fullSubcategory C (P 0)).ι).mp
    rw [Category.assoc, ep, Subcomplex.lift_ι_assoc, hl₀]
end
section
open HigherAlgebra.Pointed
open HigherToposTheory.PointedGroupEMDefinition
open HigherToposTheory.SliceClassification

private theorem em_transition_equivalence (n : ℕ) :
    categoricalEquivalences (eilenbergMacLaneLoop
      isInfinityTopos_spaces.{u}.connectivityAmbient (n+2)) := by
  let h := isInfinityTopos_spaces.{u}
  let : HasFiniteProducts (discreteObjectsCategory spaces.{u}) :=
    h.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
  let : CartesianMonoidalCategory (discreteObjectsCategory spaces.{u}) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory spaces.{u}) :=
    BraidedCategory.ofCartesianMonoidalCategory
  have he := (h.isCategoricalEquivalence_eilenbergMacLaneToCommGrp (n+1)).categoricalEquivalences
  rw [eilenbergMacLaneToCommGrp_succ] at he
  exact categoricalEquivalences.of_postcomp _ _
    (h.isCategoricalEquivalence_eilenbergMacLaneToCommGrp n).categoricalEquivalences he

private noncomputable abbrev EM (n : ℕ) :=
  (eilenbergMacLaneObjectsInPointed spaces.{u} n : SSet.{u+1})

private theorem em_transition (n : ℕ)
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) :
    ∃ g : EM.{u} (n+1) ⟶ EM.{u} n,
      g ≫ (eilenbergMacLaneObjectsInPointed spaces.{u} n).ι =
        (eilenbergMacLaneObjectsInPointed spaces.{u} (n+1)).ι ≫ loopFunctor t ∧
      (2 ≤ n → categoricalEquivalences g) := by
  let A := isInfinityTopos_spaces.{u}.connectivityAmbient
  let : PtSpc.{u}.Quasicategory := pointedObjects_quasicategory _
  let E := eilenbergMacLaneObjectsIsoInPointed spaces.{u}
  let j (m : ℕ) := (eilenbergMacLaneObjectsInPointed spaces.{u} m).ι
  let a := (E (n+1)).inv ≫ eilenbergMacLaneLoop A n ≫ (E n).hom
  have ha : a ≫ j n = j (n+1) ≫ loopObject spaces.{u} A.hasZeroTruncationLimits := by
    unfold a E j
    rw [Category.assoc, Category.assoc, eilenbergMacLaneObjectsIsoInPointed_hom_ι]
    change _ ≫ eilenbergMacLaneLoop A n ≫ Subcomplex.homOfLE
      (eilenbergMacLaneObjects_le_pointedObjects n) = _
    rw [eilenbergMacLaneLoop_ι, ← Category.assoc]
    exact congrArg (· ≫ loopObject spaces.{u} A.hasZeroTruncationLimits)
      (eilenbergMacLaneObjectsIsoInPointed_inv_toPointed spaces.{u} (n+1))
  have h : AreHomotopic (j (n+1) ≫ loopFunctor t) (a ≫ j n) := by
    rw [ha]
    exact (HigherAlgebra.PointedObjects.loopComparison isInfinityTopos_spaces ht
      A.hasZeroTruncationLimits).comp_left _
  have range : Subcomplex.range (j (n+1) ≫ loopFunctor t) ≤ eilenbergMacLaneObjectsInPointed spaces.{u} n := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    exact (isPointedEilenbergMacLaneObject_iff_of_iso (h.iso_app_zero x).some).mpr
      ((mem_eilenbergMacLaneObjectsInPointed_obj_zero_iff _).mp (a.app (op ⦋0⦌) x).property)
  let g := Subcomplex.lift _ range
  have eq : g ≫ j n = j (n+1) ≫ loopFunctor t := Subcomplex.lift_ι _ _
  refine ⟨g, eq, fun hn => ?_⟩
  have hh : AreHomotopic g a := areHomotopic_of_comp_fullSubcategory_ι
    (A := eilenbergMacLaneObjectsInPointed spaces.{u} n) ⟨_, rfl⟩ (eq.symm ▸ h)
  let : (EM.{u} n).Quasicategory := fullSubcategory_quasicategory _
  apply (categoricalEquivalences_iff_of_areHomotopic hh).mpr
  have he : categoricalEquivalences (eilenbergMacLaneLoop A n) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2 m]
    exact em_transition_equivalence m
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso _))
end

section
open HigherToposTheory.PointedGroupEMDefinition
open HigherAlgebra.Limits.EndofunctorTower HigherAlgebra.Pointed

private noncomputable abbrev emTail (f : PtSpc.{u} ⟶ PtSpc.{u}) :=
  towerClass (fun n => pointedEilenbergMacLaneProperty spaces.{u} (n+2)) f

private theorem em_tail_projection
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) :
    ∃ p : (fullSubcategory (tower (loopFunctor t)) (emTail (loopFunctor t)) : SSet.{u+1}) ⟶
        (eilenbergMacLaneObjects spaces.{u} 2 : SSet.{u+1}), categoricalEquivalences p ∧
      p ≫ eilenbergMacLaneObjectsToPointed spaces.{u} 2 =
        (fullSubcategory _ (emTail (loopFunctor t))).ι ≫ level (loopFunctor t) 0 := by
  let : PtSpc.{u}.Quasicategory := pointedObjects_quasicategory _
  choose g hg he using fun n => em_transition (n+2) ht
  obtain ⟨p, hp, eq⟩ := tail_projection (fun n => pointedEilenbergMacLaneProperty spaces.{u} (n+2))
    (loopFunctor t) g (fun n => he n (by omega)) hg
  refine ⟨p ≫ (eilenbergMacLaneObjectsIsoInPointed spaces.{u} 2).inv,
    categoricalEquivalences.comp_mem _ _ hp (categoricalEquivalences.of_isIso (eilenbergMacLaneObjectsIsoInPointed spaces.{u} 2).inv), ?_⟩
  erw [Category.assoc, eilenbergMacLaneObjectsIsoInPointed_inv_toPointed]
  exact eq
end

section
open HigherAlgebra.Limits.EndofunctorTower HigherToposTheory.SliceClassification

open HigherToposTheory.PointedGroupEMDefinition
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra HigherAlgebra.Stable
open SSet.HomotopyCategory (mk)

private theorem em_predecessor
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) (x : (tower (loopFunctor t)) _⦋0⦌) (n : ℕ)
    (h : IsPointedEilenbergMacLaneObject (n+1)
      ((level (loopFunctor t) (n+1)).app (op ⦋0⦌) x)) :
    IsPointedEilenbergMacLaneObject n ((level (loopFunctor t) n).app (op ⦋0⦌) x) := by
  obtain ⟨g, eq, -⟩ := em_transition n ht
  let v : EM.{u} (n+1) _⦋0⦌ :=
    ⟨_, (mem_eilenbergMacLaneObjectsInPointed_obj_zero_iff _).mpr h⟩
  apply (isPointedEilenbergMacLaneObject_iff_of_iso (level_loop_iso (loopFunctor t) n x).some).mpr
  have h' := (mem_eilenbergMacLaneObjectsInPointed_obj_zero_iff _).mp
    (g.app (op ⦋0⦌) v).property
  change IsPointedEilenbergMacLaneObject n
    ((g ≫ (eilenbergMacLaneObjectsInPointed spaces.{u} n).ι).app (op ⦋0⦌) v) at h'
  rw [eq] at h'
  exact h'

private theorem heart_level_two
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs : IsFreeZeroSphere s)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (hT : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s)
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e)
    (h0 : AreHomotopic (e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u})
      ((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u})) :
    ∃ F : (fullSubcategory Sp.{u} (P ⊓ Q) : SSet.{u+1}) ⟶
        (eilenbergMacLaneObjects spaces.{u} 2 : SSet.{u+1}), SimplicialMap.IsCategoricalEquivalence F ∧
      F ≫ eilenbergMacLaneObjectsToPointed spaces.{u} 2 =
        (fullSubcategory Sp.{u} (P ⊓ Q)).ι ≫ e ≫ level (loopFunctor t) 2 := by
  let : Sp.{u}.Quasicategory := quasicategory_spectrumObjects _
  let : PtSpc.{u}.Quasicategory := pointedObjects_quasicategory _
  let f := loopFunctor t
  let Y := Functor.ofOpSequence (X := fun _ => PtSpc.{u}) (fun _ => f)
  let : ∀ i, (Y.obj (op i)).Quasicategory := fun _ => inferInstanceAs PtSpc.{u}.Quasicategory
  let : (tower f).Quasicategory := HigherAlgebra.Limits.quasicategory_towerHomotopyEqualizer Y
  obtain ⟨r, hr, hl, -⟩ := exists_shift f
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms] at hr
  have cr := categoricalEquivalence_of_rlp_monomorphisms hr
  let Φ := e ≫ r ≫ r
  have hΦ : categoricalEquivalences Φ :=
    categoricalEquivalences.comp_mem _ _ he.categoricalEquivalences
      (categoricalEquivalences.comp_mem _ _ cr cr)
  have lev (n : ℕ) : Φ ≫ level f n = e ≫ level f (n+2) := by
    unfold Φ
    rw [Category.assoc, Category.assoc, hl, hl]
  have hmem (x : Sp.{u} _⦋0⦌) : (P ⊓ Q) (mk x) ↔ emTail f (mk (Φ.app (op ⦋0⦌) x)) := by
    rw [heart_iff_levels s hs hT hQ ht he h0]
    have h (n : ℕ) := ConcreteCategory.congr_hom (congr_app (lev n) (op ⦋0⦌)) x
    constructor
    · intro ha n
      exact (h n).symm ▸ ha (n+2)
    · intro ha
      have hn (n : ℕ) : IsPointedEilenbergMacLaneObject (n+2)
          ((e ≫ level f (n+2)).app (op ⦋0⦌) x) := (h n) ▸ ha n
      have h1 := em_predecessor ht (e.app (op ⦋0⦌) x) 1 (hn 0)
      rintro (_|_|n)
      · exact em_predecessor ht _ 0 h1
      · exact h1
      · exact hn n
  have iso {x y : (tower f) _⦋0⦌} (i : Nonempty (mk x ≅ mk y)) :
      emTail f (mk x) ↔ emTail f (mk y) :=
    forall_congr' fun n => isPointedEilenbergMacLaneObject_iff_of_iso
      ((mapHomotopyCategory (level f n)).mapIso i.some)
  have h := AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff
    (P ⊓ Q) (emTail f) Φ hΦ hmem iso
  obtain ⟨p, hp, eq⟩ := em_tail_projection ht
  refine ⟨_, (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).mpr (categoricalEquivalences.comp_mem _ _ h hp), ?_⟩
  rw [Category.assoc, eq, Subcomplex.lift_ι_assoc, Category.assoc, lev]
end

section
open HigherAlgebra.Limits.EndofunctorTower HigherToposTheory.SliceClassification

private theorem tower_loop_homotopy
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) (n : ℕ) :
    AreHomotopic (level (loopFunctor t) n)
      (level (loopFunctor t) (n+1) ≫ loopObject spaces.{u}
        isInfinityTopos_spaces.connectivityAmbient.hasZeroTruncationLimits) := by
  let f := loopFunctor t
  have h := nonempty_iso_of_coherentIso (swapFamily (path f n))
  rw [swapFamily_app, swapFamily_app, path_start, path_end] at h
  exact ((areHomotopic_iff_nonempty_iso _ _).mpr h).trans
    ((HigherAlgebra.PointedObjects.loopComparison isInfinityTopos_spaces ht _).comp_left _)

private theorem two_loops
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) :
    AreHomotopic (level (loopFunctor t) 2 ≫ iteratedLoopObject spaces.{u}
      isInfinityTopos_spaces.connectivityAmbient.hasZeroTruncationLimits 2)
      (level (loopFunctor t) 0) := by
  let L := loopObject spaces.{u} isInfinityTopos_spaces.connectivityAmbient.hasZeroTruncationLimits
  have h := ((tower_loop_homotopy ht 1).symm.comp_right L).trans (tower_loop_homotopy ht 0).symm
  change AreHomotopic (level (loopFunctor t) 2 ≫ L ≫ L ≫ 𝟙 _) _
  rw [Category.comp_id, ← Category.assoc]
  exact h
end

private theorem spectraRightComplete
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs : IsFreeZeroSphere s)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (ht : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s) : IsRightComplete P := by
  obtain ⟨hQuasi, hSp, -⟩ := spectraTStructureSetup.{u}
  let : Sp.{u}.Quasicategory := hQuasi
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hSp.1 hSp.hasCofiber
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hSp.1 hSp.hasFiber
  let hSphere := isZeroSphere_of_isFreeZeroSphere hs
  obtain ⟨hPresentable, L, hL, hCompact, -, -⟩ :=
    exists_sphere_spectrum_detection ⟨s, hSphere⟩ hσ hτ
  have hCol : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} Sp.{u} :=
    fun _ hK q ↦ @hPresentable.2 _ hK q
  obtain ⟨hAdd, -⟩ := hSp.exists_preadditive
  let a := L.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})
  have hBelow (x : Sp.{u} _⦋0⦌) := belowNegOne_iff_shiftedSphereHom hSp
    hSphere hσ hτ hL ht hQ x
  refine (ht.isRightComplete_iff hSp ?_ ?_).2 (spectraRightSeparated s hs ht hQ)
  · intro J hJ q
    have : FunctorToTypes.Small.{u} ((SimplicialObject.const (Type (u + 1))).obj J) :=
      fun _ ↦ Countable.toSmall J
    obtain ⟨p, hp, hpCol⟩ := hPresentable.2 q
    exact ⟨p, hpCol, hp⟩
  · intro J hJ
    let K : SSet.{u + 1} := (SimplicialObject.const (Type (u + 1))).obj J
    have hStableBelow : StableUnderColimitsOfShape (belowNegOne s) K := by
      refine (stableUnderColimitsOfShape_iff (X := Sp.{u}) (Q := belowNegOne s) (K := K)).2 ?_
      intro p hp hBase
      change simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ Sp.{u} at p
      let e : K ≅ nerve (Discrete J) := HigherAlgebra.SimplicialSet.constIso J
      let c := simplicialJoinBifunctor.map (Prod.mkHom e.inv (𝟙 (Δ[0] : SSet.{u + 1}))) ≫ p
      have hc : IsCoproductDiagram c := (isColimitDiagram_iff_of_iso e.symm p).1 hp
      have hApex : colimitConeApex c = colimitConeApex p := by
        change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ c) =
          SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ p)
        dsimp only [c]
        rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality,
          Category.id_comp]
      have hOnBase (j : J) : belowNegOne s
          (mk ((colimitConeDiagram c).app (op ⦋0⦌) (discreteVertex j))) := by
        have hEq : colimitConeDiagram c = e.inv ≫ simplicialRightConeDiagram.app K ≫ p := by
          change simplicialJoinInl _ _ ≫ c = _
          dsimp only [c]
          rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality,
            Category.assoc]
          rfl
        rw [hEq]
        exact hBase (e.inv.app (op ⦋0⦌) (discreteVertex j))
      refine (congrArg (fun x : Sp.{u} _⦋0⦌ ↦ belowNegOne s (mk x)) hApex).mp ?_
      apply (hBelow _).2
      intro n hn
      let : Small.{u} J := Countable.toSmall J
      obtain ⟨hCofan⟩ := hc.nonempty_isColimit_cofan
      have hCompactIn := HigherAlgebra.Limits.IsCompactObject.isCompactInCategory hCol (hCompact n)
      have hZero (f : mk ((HigherAlgebra.Stable.shiftFunctor σ τ n).app (op ⦋0⦌) a) ⟶
          mk (colimitConeApex c)) : f = 0 := by
        obtain ⟨T, g, hg⟩ := hCompactIn.exists_finset_sum_eq hCofan f
        rw [hg]
        apply Finset.sum_eq_zero
        intro j _
        have hSub := (hBelow _).1 (hOnBase j) n hn
        rw [hSub.elim (g j) 0, Limits.zero_comp]
      exact ⟨fun f g ↦ (hZero f).trans (hZero g).symm⟩
    have hStableQ : StableUnderColimitsOfShape Q K := by
      have h := stableUnderColimitsOfShape_shift hSp
        (isClosedUnderIsomorphisms_shift hSp ht.2.1 (-1))
        (show StableUnderColimitsOfShape (shift Q (-1)) K from hQ.symm ▸ hStableBelow) 1
      rwa [shift_shift hSp ht.2.1, neg_add_cancel, shift_zero hSp ht.2.1] at h
    intro p hp hBase
    have hApex := stableUnderColimitsOfShape_iff.1 hStableQ p hp fun j ↦
      (mem_fullSubcategory_obj_zero _ _).1 (hBase _ ⟨j, rfl⟩)
    apply simplicialJoin_range_le_fullSubcategory Q p hBase
    apply range_le_fullSubcategory_of_vertices
    intro j
    have hj : j = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    subst j
    change Q (mk (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ p))) at hApex
    have hv : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    rw [← hv, ← SSet.yonedaEquiv_comp, Category.id_comp]
    exact hApex

private noncomputable def discreteComponentMap :
    (nerve (discreteObjectsCategory spaces.{u}) : SSet.{u + 1}) ⟶ spaces.{u} :=
  nerveMap (zeroTruncatedSpacesπ₀.{u} ⋙ AsSmall.up.{u, u + 1, u + 1}) ≫
    HigherAlgebra.nerveAsSmallIso.hom ≫ discreteSpaces.{u}

private theorem discreteGroupNerveComparison [CartesianMonoidalCategory (discreteObjectsCategory spaces.{u})]
    [BraidedCategory (discreteObjectsCategory spaces.{u})] :
    ∃ A : (nerve (CommGrp (discreteObjectsCategory spaces.{u})) : SSet.{u + 1}) ⟶
        nerve AddCommGrpCat.{u},
      SimplicialMap.IsCategoricalEquivalence A ∧
      A ≫ nerveMap (forget AddCommGrpCat.{u}) ≫ discreteSpaces.{u} =
        nerveMap (CommGrp.forget₂Grp _) ≫ nerveGrpForget _ ≫ discreteComponentMap.{u} := by
  let e := zeroTruncatedSpacesπ₀.{u}.asEquivalence
  let : e.functor.Braided := .ofChosenFiniteProducts _
  let : e.inverse.Braided := .ofChosenFiniteProducts _
  let G := (e.mapCommGrp.trans commGrpTypeEquivalenceCommGrp).trans
    commGroupAddCommGroupEquivalence
  let A := nerveMap (G.functor ⋙ AsSmall.up.{u, u + 1, u + 1}) ≫ HigherAlgebra.nerveAsSmallIso.hom
  have : (AsSmall.up.{u, u + 1, u + 1} (C := AddCommGrpCat.{u})).IsEquivalence :=
    AsSmall.equiv.isEquivalence_functor
  have hA := categoricalEquivalences_nerveMap (G.functor ⋙ AsSmall.up.{u, u + 1, u + 1})
  refine ⟨A, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (SSet.categoricalEquivalences.comp_mem _ _ hA (SSet.categoricalEquivalences.of_isIso _)), ?_⟩
  rfl

-- Use the degree-two term of the Eilenberg–Mac Lane tower to read off the group structure.
private theorem degreeTwoEilenbergMacLaneComparison :
    ∃ F : (eilenbergMacLaneObjects spaces.{u} 2 : SSet.{u + 1}) ⟶ nerve AddCommGrpCat.{u},
      SimplicialMap.IsCategoricalEquivalence F ∧
      AreHomotopic (F ≫ nerveMap (forget AddCommGrpCat.{u}) ≫ discreteSpaces.{u})
        (eilenbergMacLaneLoopUnderlying isInfinityTopos_spaces.{u}.connectivityAmbient 2 ≫
          discreteComponentMap.{u}) := by
  let h := isInfinityTopos_spaces.{u}
  let : HasFiniteProducts (discreteObjectsCategory spaces.{u}) :=
    h.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
  let : CartesianMonoidalCategory (discreteObjectsCategory spaces.{u}) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory spaces.{u}) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let e := eilenbergMacLaneToCommGrp h.connectivityAmbient
    (SiteSheafUniversalProperty.giraud h).2.2.2 0
  obtain ⟨A, hA, hForget⟩ := discreteGroupNerveComparison.{u}
  refine ⟨e ≫ A, (h.isCategoricalEquivalence_eilenbergMacLaneToCommGrp 0).comp hA, ?_⟩
  rw [Category.assoc, hForget]
  have hcomp := (areHomotopic_eilenbergMacLaneToCommGrp_forget h.connectivityAmbient
    (SiteSheafUniversalProperty.giraud h).2.2.2 0).comp_right discreteComponentMap.{u}
  rw [Category.assoc, Category.assoc] at hcomp
  exact hcomp

section
open HigherToposTheory.DiscreteEssentialImageLevelShift

private theorem nerve_unit_eq (J : Type u) [SmallCategory J] :
    nerveAdjunction.unit.app (nerve J) = nerveMap (toHomotopyNerve J) := by
  have : IsIso (nerveAdjunction.unit.app (nerve J)) := (isNCategory_one_nerve J).isIso_nerveAdjunction_unit
  have h := unit_comp_nerveMap_ofHomotopyNerve J
  have h' : nerveMap (toHomotopyNerve J) ≫ nerveMap (ofHomotopyNerve J) = 𝟙 (nerve J) :=
    congrArg nerveMap (toHomotopyNerve_comp J)
  have e : nerveMap (ofHomotopyNerve J) = inv (nerveAdjunction.unit.app (nerve J)) := by
    erw [← cancel_epi (nerveAdjunction.unit.app (nerve J)), h, IsIso.hom_inv_id]; rfl
  erw [e] at h h'
  exact (cancel_mono (inv (nerveAdjunction.unit.app (nerve J)))).mp (h.trans h'.symm)

private noncomputable def discrete_components {J : Type (u+1)} [SmallCategory J] (F : J ⥤ Type u)
    (G : nerve J ⟶ (truncatedObjects 0 spaces.{u} : SSet.{u+1}))
    (hg : G ≫ (truncatedObjects 0 spaces.{u}).ι = discreteSpacesDiagram F) :
    (toHomotopyNerve J ⋙ mapHomotopyCategory G) ⋙ zeroTruncatedSpacesπ₀.{u} ≅ 𝟭 J ⋙ F := by
  refine NatIso.ofComponents (fun x => (discreteSpacesDiagramπ₀Equiv hg x).toIso) ?_
  intro x y f
  ext c
  exact discreteSpacesDiagramπ₀Equiv_map hg f c

private theorem nerve_comp_id {J K : Type u} [SmallCategory J] [SmallCategory K]
    (F : J ⥤ K) (G : K ⥤ J) (h : F ⋙ G ≅ 𝟭 J) :
    AreHomotopic (nerveMap F ≫ nerveMap G) (𝟙 (nerve J)) := by
  rw [← show nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G from rfl,
    ← show nerveMap (𝟭 J) = 𝟙 (nerve J) from rfl]
  exact areHomotopic_nerveMap_of_iso h

private theorem nerve_section_of_iso {C : SSet.{u+1}} (G : nerve C.HomotopyCategory ⟶ C)
    (F : C.HomotopyCategory ⥤ Type u) [F.IsEquivalence]
    (i : (toHomotopyNerve C.HomotopyCategory ⋙ mapHomotopyCategory G) ⋙ F ≅ 𝟭 _ ⋙ F) :
    AreHomotopic (G ≫ nerveAdjunction.unit.app C) (𝟙 _) := by
  let J := C.HomotopyCategory
  let E := (Functor.whiskeringRight J J (Type u)).obj F
  let j : toHomotopyNerve J ⋙ mapHomotopyCategory G ≅ 𝟭 J := E.preimageIso i
  have hn : G ≫ nerveAdjunction.unit.app C =
      nerveAdjunction.unit.app (nerve J) ≫ nerveMap (mapHomotopyCategory G) :=
    nerveAdjunction.unit.naturality G
  erw [hn, nerve_unit_eq]
  exact nerve_comp_id (toHomotopyNerve J) (mapHomotopyCategory G) j

private theorem discrete_section :
    ∃ G : nerve (discreteObjectsCategory spaces.{u}) ⟶ (truncatedObjects 0 spaces.{u} : SSet.{u+1}),
      G ≫ (truncatedObjects 0 spaces.{u}).ι = discreteComponentMap.{u} ∧
      AreHomotopic (G ≫ truncatedObjectsZeroToNerve spaces.{u}) (𝟙 _) := by
  let J := discreteObjectsCategory spaces.{u}
  let F : J ⥤ Type u := zeroTruncatedSpacesπ₀.{u}
  let G := nerveMap (F ⋙ AsSmall.up.{u, u + 1, u + 1}) ≫
    HigherAlgebra.nerveAsSmallIso.hom ≫ discreteSpacesToTruncated.{u}
  have eq : G ≫ (truncatedObjects 0 spaces.{u}).ι = discreteComponentMap.{u} := by
    unfold G
    rw [Category.assoc, Category.assoc, discreteSpacesToTruncated_ι]
    rfl
  have hg : G ≫ (truncatedObjects 0 spaces.{u}).ι = discreteSpacesDiagram F := by rw [eq]; rfl
  have : F.IsEquivalence := inferInstanceAs zeroTruncatedSpacesπ₀.{u}.IsEquivalence
  exact ⟨G, eq, nerve_section_of_iso G F (discrete_components F G hg)⟩

private theorem discrete_counit :
    AreHomotopic (truncatedObjectsZeroToNerve spaces.{u} ≫ discreteComponentMap.{u})
      (truncatedObjects 0 spaces.{u}).ι := by
  obtain ⟨G, eq, h⟩ := discrete_section.{u}
  let T := truncatedObjectsZeroToNerve spaces.{u}
  have : AreHomotopic (T ≫ G) (𝟙 _) := by
    let : (nerve (discreteObjectsCategory spaces.{u})).Quasicategory := inferInstance
    refine ColimitCompletion.areHomotopic_of_comp_isFullyFaithful
      (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
        (isCategoricalEquivalence_truncatedObjectsZeroToNerve (C := spaces.{u})).categoricalEquivalences) ?_
    rw [Category.assoc, Category.id_comp]
    simpa only [Category.comp_id] using h.comp_left T
  rw [← eq, ← Category.assoc]
  simpa only [Category.id_comp] using this.comp_right (truncatedObjects 0 spaces.{u}).ι

private theorem em_underlying :
    AreHomotopic (eilenbergMacLaneLoopUnderlying isInfinityTopos_spaces.{u}.connectivityAmbient 2 ≫
        discreteComponentMap.{u})
      (PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed spaces.{u} 2 ≫
        iteratedLoopObject spaces.{u} isInfinityTopos_spaces.connectivityAmbient.hasZeroTruncationLimits 2 ≫
          pointedObjectsTarget spaces.{u}) := by
  let A := isInfinityTopos_spaces.{u}.connectivityAmbient
  rw [← eilenbergMacLaneLoopDiscrete_comp, Category.assoc]
  have h := discrete_counit.comp_left (eilenbergMacLaneLoopDiscrete A 2)
  rw [eilenbergMacLaneLoopDiscrete_ι] at h
  exact h
end

section
open HigherAlgebra.Limits.EndofunctorTower HigherToposTheory.PointedGroupEMDefinition

private theorem heart_comparison
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs : IsFreeZeroSphere s)
    {P Q : ObjectProperty Sp.{u}.HomotopyCategory} (hT : IsTStructure P Q)
    (hQ : shift Q (-1) = belowNegOne s)
    {t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}}
    (ht : IsLoopSection t) {e : Sp.{u} ⟶ tower (loopFunctor t)}
    (he : SimplicialMap.IsCategoricalEquivalence e)
    (h0 : AreHomotopic (e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u})
      ((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u})) :
    ∃ F : (fullSubcategory Sp.{u} (P ⊓ Q) : SSet.{u + 1}) ⟶ nerve AddCommGrpCat.{u},
      SimplicialMap.IsCategoricalEquivalence F ∧
      AreHomotopic (F ≫ nerveMap (forget AddCommGrpCat.{u}) ≫ discreteSpaces.{u})
        ((fullSubcategory Sp.{u} (P ⊓ Q)).ι ≫ (spectrumObjects spaces.{u}).ι ≫
          evalAtVertex s spaces.{u}) := by
  obtain ⟨p, hp, eq⟩ := heart_level_two s hs hT hQ ht he h0
  obtain ⟨F, hF, hForget⟩ := degreeTwoEilenbergMacLaneComparison.{u}
  let i := (fullSubcategory Sp.{u} (P ⊓ Q)).ι
  refine ⟨p ≫ F, hp.comp hF, ?_⟩
  rw [Category.assoc]
  apply ((hForget.trans em_underlying).comp_left p).trans
  rw [← Category.assoc, eq]
  have h := ((two_loops ht).comp_right (pointedObjectsTarget spaces.{u})).comp_left (i ≫ e)
  refine AreHomotopic.trans ?_ (h0.comp_left i)
  simpa only [Category.assoc] using h

-- The comparison must identify the zeroth projection for the very same equivalence.
private theorem spectraTStructure_of_tower
    (compare : ∀ (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌), IsFreeZeroSphere s →
      ∃ t : PtSpc.{u} ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj PtSpc.{u}, IsLoopSection t ∧
        ∃ e : Sp.{u} ⟶ tower (loopFunctor t), SimplicialMap.IsCategoricalEquivalence e ∧
          AreHomotopic (e ≫ level (loopFunctor t) 0 ≫ pointedObjectsTarget spaces.{u})
            ((spectrumObjects spaces.{u}).ι ≫ evalAtVertex s spaces.{u})) :
    HASpec.spectraTStructure.{u} := by
  unfold HASpec.spectraTStructure
  intro vertex fiber cofiber stable suspension specShift tStructure Z point arrow diagram
    isTower completion canonical leftComplete opposite isCotower cocompletion cocanonical
    rightComplete pt isZeroSphere sp
  obtain ⟨hq, hSt, hz, hs'⟩ := spectraTStructureSetup.{u}
  refine ⟨hq, hSt, hz, fun s hs ↦ ⟨(hs' s hs).1, fun P Q hT hQ ↦ ?_⟩⟩
  change IsPresentableQuasicategory.{u, u + 1} (fullSubcategory Sp.{u} P : SSet.{u + 1}) ∧
    IsLeftComplete Q ∧ IsRightComplete P ∧ _
  obtain ⟨t, ht, e, he, h0⟩ := compare s hs
  refine ⟨(hs' s hs).2 P Q hT hQ, spectraLeftComplete_of_tower s hs hT hQ ht he h0,
    spectraRightComplete s hs hT hQ, ?_⟩
  simpa only [Category.assoc] using heart_comparison s hs hT hQ ht he h0
end

/-- The presentable, left and right complete t-structure on spectra and its heart. -/
public theorem spectraTStructure : HASpec.spectraTStructure.{u} := by
  apply spectraTStructure_of_tower
  intro s hs
  obtain ⟨⟨t, ht⟩, comparison⟩ := spectrumObjects_pointedLoopTower
    isInfinityTopos_spaces.isPresentableQuasicategory.admitsFiniteLimits
    ⟨s, isZeroSphere_of_isFreeZeroSphere hs⟩
  obtain ⟨e, he, h0⟩ := comparison t ht
  refine ⟨t, ht, e, he, ?_⟩
  rw [h0]
  exact AreHomotopic.refl _

end HABook
