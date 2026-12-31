module

public import HASpec.Ch05.S02.S01.I011
import all HigherToposTheory.Chapter4.WeakExponentialLimit.TwistedYonedaClassification
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter6.StronglySaturatedReflections

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories (twistedArrowProjection)
open MonoidalClosed (curry)
open scoped Simplicial

universe u

namespace HABook

private abbrev L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}

private noncomputable def oppositeBaseIso (X : SSet.{u}) :
    (X ⨯ X.op).op ≅ X.op ⊗ X :=
  SSet.opFunctor.mapIso ((tensorLeftIsoProd X).app X.op).symm ≪≫
    (Functor.Monoidal.μIso SSet.opFunctor X X.op).symm ≪≫
    tensorIso (Iso.refl X.op) (SSet.opFunctorCompOpFunctorIso.app X)

private theorem oppositeBaseIso_hom (X : SSet.{u}) :
    (oppositeBaseIso X).hom = reverseEndBase X := by
  have hfst : ((tensorLeftIsoProd X).app X.op).inv ≫ fst X X.op = prod.fst :=
    IsLimit.conePointUniqueUpToIso_inv_comp
      (tensorProductIsBinaryProduct X X.op) (limit.isLimit _) ⟨.left⟩
  have hsnd : ((tensorLeftIsoProd X).app X.op).inv ≫ snd X X.op = prod.snd :=
    IsLimit.conePointUniqueUpToIso_inv_comp
      (tensorProductIsBinaryProduct X X.op) (limit.isLimit _) ⟨.right⟩
  apply CartesianMonoidalCategory.hom_ext
  · simp only [oppositeBaseIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      tensorIso_hom, Iso.refl_hom, Category.assoc, tensorHom_fst, Category.comp_id,
      Functor.Monoidal.μIso_inv, Functor.OplaxMonoidal.δ_fst, reverseEndBase, lift_fst]
    rw [← Functor.map_comp, hfst]
  · simp only [oppositeBaseIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      tensorIso_hom, Iso.refl_hom, Category.assoc, tensorHom_snd, Functor.Monoidal.μIso_inv,
      Functor.OplaxMonoidal.δ_snd_assoc,
      reverseEndBase, lift_snd]
    rw [← Functor.map_comp_assoc, hsnd]

private noncomputable def liftedOppositeBaseIso (X : SSet.{u}) :
    L.obj (X ⨯ X.op).op ≅ L.obj X.op ⊗ L.obj X :=
  L.mapIso (oppositeBaseIso X) ≪≫ (Functor.Monoidal.μIso L X.op X).symm

private theorem liftedOppositeBaseIso_hom_μ (X : SSet.{u}) :
    (liftedOppositeBaseIso X).hom ≫ Functor.LaxMonoidal.μ L X.op X =
      L.map (reverseEndBase X) := by
  let comparison := Functor.Monoidal.μIso L X.op X
  change (L.map (oppositeBaseIso X).hom ≫ comparison.inv) ≫ comparison.hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, oppositeBaseIso_hom]

/-- Higher Algebra, Proposition 5.2.1.11. The classifier of the twisted-arrow projection
curries to the Yoneda embedding. The converse uses invariance of the pointed-spaces
pullback under homotopy of its classifying map. -/
theorem twistedArrowsYoneda : HASpec.twistedArrowsYoneda.{u} := by
  intro X _ χ
  let e := liftedOppositeBaseIso X
  let μ := Functor.LaxMonoidal.μ L X.op X
  let χ₀ := printedYonedaMap X
  have hχ₀ : LeftFibrationCovariantZigzag
      (Over.mk (L.map (SSet.opFunctor.map (twistedArrowProjection X))))
      (Over.mk (pullback.snd pointedSpacesProjection (L.map (reverseEndBase X) ≫ χ₀))) :=
    twistedProjection_classifiedByPrintedYoneda X
  change LeftFibrationCovariantZigzag
      (Over.mk (L.map (SSet.opFunctor.map (twistedArrowProjection X))))
      (Over.mk (pullback.snd pointedSpacesProjection (L.map (reverseEndBase X) ≫ χ))) ↔
    AreHomotopic (curry (μ ≫ χ)) (curry (μ ≫ χ₀))
  have hmap : ∀ f : L.obj (X.op ⊗ X) ⟶ spaces.{u},
      e.hom ≫ (μ ≫ f) = L.map (reverseEndBase X) ≫ f := by
    intro f
    rw [← Category.assoc, liftedOppositeBaseIso_hom_μ]
  constructor
  · intro hχ
    have h := areHomotopic_of_leftFibrationCovariantZigzag
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hχ) hχ₀)
    rw [← hmap χ, ← hmap χ₀] at h
    apply (areHomotopic_curry_iff _ _).2
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using
      h.comp_left e.inv
  · intro h
    have h' := ((areHomotopic_curry_iff _ _).1 h).symm.comp_left e.hom
    rw [hmap χ₀, hmap χ] at h'
    exact Relation.EqvGen.trans _ _ _ hχ₀ (pointedSpacesPullback_zigzag_of_areHomotopic h')

end HABook
