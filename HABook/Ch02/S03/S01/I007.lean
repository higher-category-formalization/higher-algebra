module

public import HASpec.Ch02.S03.S01.I007
import HigherAlgebra.Operad.PointedOperadTensorUnit

open CategoryTheory HigherAlgebra HigherAlgebra.Operad SSet
open HigherToposTheory.MarkedSSet (sharpSliceEnrichment_whiskerRight)
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 2.3.1.7, p. 245, with Hub erratum #4442. -/
public theorem HABook.pointedOperadTensorUnit : HASpec.pointedOperadTensorUnit.{u} := by
  refine ⟨inferInstanceAs FinitePointed.atMostOnePreimage.{u}.IsMultiplicative,
    isInfinityOperad_atMostOnePreimage, ?_⟩
  intro F h ha
  obtain rfl := FinitePointed.smashFunctor_eq F h ha
  obtain ⟨hL, hR⟩ := simplicialGeometricWeakEquivalences_precomp_pointedUnit.{u}
  refine ⟨pointedPreoperad.property, (smashPreoperad pointedPreoperad pointedPreoperad).property,
    ⟨(ObjectProperty.ι _).mapIso pointedLeftUnitIso,
      (ObjectProperty.ι _).mapIso pointedRightUnitIso,
      pointedLeftUnitIso_hom_left_hom, pointedRightUnitIso_hom_left_hom⟩,
    ⟨(pointPreoperad 1).property,
      (smashPreoperad (pointPreoperad 1) pointedPreoperad).property,
      (smashPreoperad pointedPreoperad (pointPreoperad 1)).property,
      (pointIncl 1).hom, (pointedLeftIncl 1).hom, (pointedRightIncl 1).hom,
      rfl, rfl, rfl,
      fun O _ p hp ↦ by
        have h' := hL (naturalPreoperad p) (isMarkedOperad_naturalPreoperad hp)
        have heq : HigherAlgebra.SimplicialCategory.precomp (pointedLeftIncl 1)
            (naturalPreoperad p) =
            HigherToposTheory.MarkedSSet.sharpMapOverPrecomp (pointedLeftIncl 1).hom
              (naturalPreoperad p).obj :=
          sharpSliceEnrichment_whiskerRight (pointedLeftIncl 1).hom (naturalPreoperad p).obj
        rw [heq] at h'
        exact h',
      fun O _ p hp ↦ by
        have h' := hR (naturalPreoperad p) (isMarkedOperad_naturalPreoperad hp)
        have heq : HigherAlgebra.SimplicialCategory.precomp (pointedRightIncl 1)
            (naturalPreoperad p) =
            HigherToposTheory.MarkedSSet.sharpMapOverPrecomp (pointedRightIncl 1).hom
              (naturalPreoperad p).obj :=
          sharpSliceEnrichment_whiskerRight (pointedRightIncl 1).hom (naturalPreoperad p).obj
        rw [heq] at h'
        exact h'⟩,
    isInfinityOperad_pointZero,
    nonempty_hom_pointedLeft_zero, nonempty_hom_pointedRight_zero,
    isEmpty_hom_pointedPreoperad_zero, isEmpty_hom_pointedSquare_zero,
    ⟨(pointPreoperad 0).property,
      (smashPreoperad (pointPreoperad 0) pointedPreoperad).property,
      (smashPreoperad pointedPreoperad (pointPreoperad 0)).property,
      (pointIncl 0).hom, (pointedLeftIncl 0).hom, (pointedRightIncl 0).hom,
      rfl, rfl, rfl,
      fun hweak ↦ not_weak_pointedLeftIncl_zero
        (hweak (Δ[0] : SSet.{u}) (pointPreoperad.{u} 0).obj.hom.hom isInfinityOperad_pointZero),
      fun hweak ↦ not_weak_pointedRightIncl_zero
        (hweak (Δ[0] : SSet.{u}) (pointPreoperad.{u} 0).obj.hom.hom isInfinityOperad_pointZero)⟩⟩
