module

import all HABook.Ch01.S04.S03.I006
import HigherAlgebra.Spectra.LoopTower
public import HASpec.Ch01.S04.S03.I009
import HigherAlgebra.Limits.EndofunctorTower
import HigherAlgebra.PointedObjects.SiftedLoops
import HigherAlgebra.Stable.TStructure
import HigherToposTheory.Chapter6.UniversalColimits
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Limits.TowerColimits
import HigherAlgebra.Limits.TowerProjection
import HigherAlgebra.PointedObjects.Free
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.HeartFunctors
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter6.PointedObjectsFibration
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter7.InfinityToposPoints

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Spectra
open HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HA6122

noncomputable section

private abbrev S := spaces.{u}
private abbrev Sp : SSet.{u + 1} := spectrumObjects S.{u}
private abbrev D : SSet.{u + 1} := pointedObjects S.{u}
private abbrev square := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]

private theorem colimitAtZero {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hK : IsSifted K) {t : D.{u} ⟶ (ihom square.{u}).obj D.{u}} (ht : IsLoopSection t)
    {c : simplicialRightCone K ⟶ EndofunctorTower.tower (loopFunctor t)} (hc : IsColimitDiagram c)
    (hpos : ∀ (n : ℕ) (k : K _⦋0⦌), IsConnectedObject
      ((simplicialRightConeDiagram.app K ≫ c ≫ EndofunctorTower.level (loopFunctor t) (n + 1) ≫
        pointedObjectsTarget S.{u}).app (op ⦋0⦌) k)) :
    IsColimitDiagram (K := K)
      (c ≫ EndofunctorTower.level (loopFunctor t) 0 ≫ pointedObjectsTarget S.{u}) := by
  let Ω := loopFunctor t
  let Y : ℕᵒᵖ ⥤ SSet.{u + 1} := Functor.ofOpSequence (X := fun _ => D.{u}) (fun _ => Ω)
  let : D.{u}.Quasicategory := pointedObjects_quasicategory _
  let : ∀ n, (Y.obj (op n)).Quasicategory := fun _ => inferInstanceAs D.{u}.Quasicategory
  let : (AmbientTower.towerHomotopyEqualizer Y).Quasicategory := quasicategory_towerHomotopyEqualizer Y
  have hS := isInfinityTopos_spaces.{u}
  have hf := isLeftFibration_pointedObjectsTarget hS.connectivityAmbient.exists_isFinal
  have hl (n : ℕ) (p : K ⟶ Y.obj (op n)) :
      ∃ d : simplicialRightCone K ⟶ Y.obj (op n),
        simplicialRightConeDiagram.app K ≫ d = p ∧ IsColimitDiagram d := by
    change ∃ d : simplicialRightCone K ⟶ D.{u},
      simplicialRightConeDiagram.app K ≫ d = p ∧ IsColimitDiagram d
    obtain ⟨d, he, hd⟩ := hS.isPresentableQuasicategory.2 (p ≫ pointedObjectsTarget S.{u})
    obtain ⟨d', he', _, hd'⟩ :=
      exists_colimitDiagram_lift_of_isLeftFibration _ hf hK.isWeaklyContractible p d he hd
    exact ⟨d', he', hd'⟩
  obtain ⟨_, detect⟩ := colimitDiagrams_towerHomotopyEqualizer (K := K) Y
    (simplicialRightConeDiagram.app K ≫ c) hl (fun n d he hd => by
      have hmap : Y.map (homOfLE (Nat.le_succ n)).op = Ω :=
        Functor.ofOpSequence_map_homOfLE_succ (X := fun _ => D.{u}) (fun _ => Ω) n
      rw [hmap]
      refine HigherAlgebra.PointedObjects.isColimitDiagram_comp_loopFunctor hS hK ht hd fun k => ?_
      change simplicialRightConeDiagram.app K ≫ d =
        (simplicialRightConeDiagram.app K ≫ c) ≫ EndofunctorTower.level Ω (n + 1) at he
      change IsConnectedObject
        (((simplicialRightConeDiagram.app K ≫ d) ≫ pointedObjectsTarget S.{u}).app (op ⦋0⦌) k)
      have hcomp :
          (simplicialRightConeDiagram.app K ≫ d) ≫ pointedObjectsTarget S.{u} =
            simplicialRightConeDiagram.app K ≫ c ≫ EndofunctorTower.level Ω (n + 1) ≫
              pointedObjectsTarget S.{u} := by
        exact (congrArg (fun f : K ⟶ D.{u} => f ≫ pointedObjectsTarget S.{u}) he).trans
          ((Category.assoc (simplicialRightConeDiagram.app K ≫ c) (EndofunctorTower.level Ω (n + 1))
            (pointedObjectsTarget S.{u})).trans (Category.assoc (simplicialRightConeDiagram.app K) c _))
      exact hcomp.symm ▸ hpos n k)
  have h0 : IsColimitDiagram (c ≫ EndofunctorTower.level Ω 0) := by
    exact (detect c rfl).1 hc 0
  have hu := (isColimitDiagram_iff_comp_of_isLeftFibration (K := K) _ hf
    hK.isWeaklyContractible (c ≫ EndofunctorTower.level Ω 0)).1 h0
  have assoc := Category.assoc c (EndofunctorTower.level Ω 0) (pointedObjectsTarget S.{u})
  exact assoc ▸ hu


private abbrev evaluation (s0 : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) : Sp.{u} ⟶ S.{u} :=
  (spectrumObjects S.{u}).ι ≫ evalAtVertex s0 S.{u}

/-- HA 1.4.3.9. The positive levels of a connective spectrum are connected,
so the loop transitions preserve the projected sifted colimit. Evaluate at
level zero and forget the pointing. -/
public theorem _root_.HABook.omegaInfinityPreservesSiftedColimits :
    HASpec.omegaInfinityPreservesSiftedColimits.{u} := by
  unfold HASpec.omegaInfinityPreservesSiftedColimits
  dsimp only
  constructor
  · let : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
    let : (pointedFiniteSpaces.{u} : SSet.{u + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
    obtain ⟨f, hf⟩ := HigherAlgebra.PointedObjects.exists_leftAdjoint_pointedObjectsTarget
      exists_isFinal_finiteSpaces.{u} admitsFiniteColimits_finiteSpaces
    exact ⟨f.app (op ⦋0⦌) HABook.finitePoint, f, hf, ⟨Iso.refl _⟩⟩
  intro s0 hs0 P Q hT hQ K _ hK q hq
  change IsTStructure P Q at hT
  change shift Q (-1) = HABook.belowNegOne s0 at hQ
  change IsColimitDiagram (K := K) (q ≫ (fullSubcategory Sp.{u} P).ι ≫ evaluation s0)
  have ambient := isInfinityTopos_spaces.{u}.connectivityAmbient
  have hlim := (LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram
    S.{u}).mpr (fun J _ p => ambient.exists_isLimitDiagram J p)
  obtain ⟨⟨t, ht⟩, compare⟩ := spectrumObjects_pointedLoopTower hlim
    ⟨s0, HABook.isZeroSphere_of_isFreeZeroSphere hs0⟩
  obtain ⟨e, he, h0⟩ := compare t ht
  change e ≫ EndofunctorTower.level (loopFunctor t) 0 ≫ pointedObjectsTarget S.{u} =
    evaluation s0 at h0
  have hpos := HABook.successor_connected hT hQ ht he
    (show AreHomotopic _ (evaluation s0) from by rw [h0]; exact AreHomotopic.refl _)
  let ι := (fullSubcategory Sp.{u} P).ι
  let a := q ≫ ι
  let Ω := loopFunctor t
  let Y : ℕᵒᵖ ⥤ SSet.{u + 1} := Functor.ofOpSequence (X := fun _ => D.{u}) (fun _ => Ω)
  let : Sp.{u}.Quasicategory := quasicategory_spectrumObjects _
  let : D.{u}.Quasicategory := pointedObjects_quasicategory _
  let : ∀ n, (Y.obj (op n)).Quasicategory := fun _ => inferInstanceAs D.{u}.Quasicategory
  let : (EndofunctorTower.tower Ω).Quasicategory := quasicategory_towerHomotopyEqualizer Y
  have stable : IsStable Sp.{u} := isStable_spectrumObjects ambient.exists_isFinal
    (fun p => ambient.exists_isLimitDiagram _ p)
  have ha : IsColimitDiagram (K := K) a :=
    ((hT.isTruncationPair_left stable).isColimitDiagram_comp_ι_iff stable q).2 hq
  have hc : IsColimitDiagram (K := K) (a ≫ e) :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence (K := K) he a).2 ha
  have hu := colimitAtZero hK ht (K := K) hc (fun n k => by
    have hx : P (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ a).app (op ⦋0⦌) k)) := by
      exact (mem_fullSubcategory_obj_zero _ _).1
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k).property
    have hcomp : simplicialRightConeDiagram.app K ≫ (a ≫ e) ≫
        EndofunctorTower.level Ω (n + 1) ≫ pointedObjectsTarget S.{u} =
        (simplicialRightConeDiagram.app K ≫ a) ≫
          e ≫ EndofunctorTower.level Ω (n + 1) ≫ pointedObjectsTarget S.{u} := by
      simp only [Category.assoc]
    change IsConnectedObject ((simplicialRightConeDiagram.app K ≫ (a ≫ e) ≫
      EndofunctorTower.level Ω (n + 1) ≫ pointedObjectsTarget S.{u}).app (op ⦋0⦌) k)
    exact hcomp.symm ▸ hpos n _ hx)
  have eq := (Category.assoc a e (EndofunctorTower.level Ω 0 ≫ pointedObjectsTarget S.{u})).trans
    (congrArg (fun f : Sp.{u} ⟶ S.{u} => a ≫ f) h0)
  have result : IsColimitDiagram (K := K) (a ≫ evaluation s0) := eq ▸ hu
  exact result

end

end HA6122
