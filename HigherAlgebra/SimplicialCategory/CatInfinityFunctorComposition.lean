module

public import HigherToposTheory.Chapter3.CatInfinity
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import HigherAlgebra.SimplicialSet.InternalHomLift
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Composition with a functor in the simplicial category of ∞-categories

A functor `f : C ⟶ D` of small ∞-categories is a morphism `functorHom f` of the simplicial category
of ∞-categories. This file describes composition with it on mapping spaces. If `f` is a categorical
fibration, then composition with it is a Kan fibration (`fibration_eHomWhiskerLeft_functorHom`).
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (SmallQuasicategory catInfinity catInfinitySimplicial
  simplicialULiftExpComparison)
open HigherAlgebra.InternalHom LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.SimplicialCategory

noncomputable section

private abbrev L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}

/-- A small ∞-category as an object of the ordinary category of ∞-categories. -/
abbrev quasicategoryObj (C : SmallQuasicategory.{u}) :
    ForgetEnrichment SSet.{u + 1} catInfinitySimplicial.{u} := C

/-- A functor of small ∞-categories as a morphism of the simplicial category of ∞-categories. -/
@[expose]
def functorHom {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    quasicategoryObj C ⟶ quasicategoryObj D :=
  (eHomEquiv SSet.{u + 1}).symm (catInfinity.homPointEquiv C D f)

/-- The point of the mapping space that belongs to the morphism `functorHom f`. -/
theorem eHomEquiv_functorHom {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    eHomEquiv SSet.{u + 1} (functorHom f) = catInfinity.homPointEquiv C D f :=
  Equiv.apply_symm_apply _ _

/-- `functorHom` is compatible with composition. -/
theorem functorHom_comp {C D E : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) (g : D.1 ⟶ E.1) :
    functorHom (C := C) (D := E) (f ≫ g) = functorHom f ≫ functorHom g := by
  apply (eHomEquiv SSet.{u + 1}).injective
  rw [eHomEquiv_functorHom, eHomEquiv_comp, eHomEquiv_functorHom, eHomEquiv_functorHom]
  exact catInfinity.homPointEquiv_comp f g

/-- Every morphism between small ∞-categories comes from a functor. -/
theorem functorHom_surjective {C D : SmallQuasicategory.{u}}
    (f : quasicategoryObj C ⟶ quasicategoryObj D) : ∃ g, functorHom g = f :=
  ⟨(catInfinity.homPointEquiv C D).symm (eHomEquiv SSet.{u + 1} f),
    (eHomEquiv SSet.{u + 1}).injective ((eHomEquiv_functorHom _).trans
      ((catInfinity.homPointEquiv C D).apply_symm_apply _))⟩

/-- Composition with `f` is composition with `f` on the simplicial sets of all maps. -/
theorem eHomWhiskerLeft_functorHom_homInclusion (A : SmallQuasicategory.{u})
    {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    eHomWhiskerLeft SSet.{u + 1} (quasicategoryObj A) (functorHom f) ≫
        catInfinity.homInclusion A D =
      catInfinity.homInclusion A C ≫
        (ihom (catInfinity.lift A)).map (SSet.uliftFunctor.{u + 1, u}.map f) := by
  change ((ρ_ _).inv ≫ _ ◁ catInfinity.homPointEquiv C D f ≫ eComp SSet.{u + 1} A C D) ≫ _ = _
  rw [Category.assoc, Category.assoc, catInfinity.eComp_homInclusion, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, catInfinity.homPointEquiv_homInclusion,
    tensorHom_def, Category.assoc, whiskerLeft_curry'_comp, MonoidalCategory.whiskerRight_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Restriction along `f` is restriction along `f` on the simplicial sets of all maps. -/
theorem eHomWhiskerRight_functorHom_homInclusion {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1)
    (A : SmallQuasicategory.{u}) :
    eHomWhiskerRight SSet.{u + 1} (functorHom f) (quasicategoryObj A) ≫
        catInfinity.homInclusion C A =
      catInfinity.homInclusion D A ≫
        (pre (SSet.uliftFunctor.{u + 1, u}.map f)).app (catInfinity.lift A) := by
  change ((λ_ _).inv ≫ catInfinity.homPointEquiv C D f ▷ _ ≫ eComp SSet.{u + 1} C D A) ≫ _ = _
  rw [Category.assoc, Category.assoc, catInfinity.eComp_homInclusion,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, catInfinity.homPointEquiv_homInclusion,
    Category.id_comp, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
    curry'_whiskerRight_comp, Iso.inv_hom_id_assoc]

/-- Maps between two objects agree if they agree after composition with a monomorphism, where both
objects are given up to isomorphism. -/
private theorem eq_of_inclusions {M N M' N' F G : SSet.{u}} (eM : M ≅ M') (eN : N ≅ N')
    {k : M ⟶ N} {k' : M' ⟶ N'} {a : M' ⟶ F} {b : N' ⟶ G} {r : F ⟶ G} {i : M ⟶ F} {j : N ⟶ G}
    [Mono j] (hi : eM.hom ≫ a = i) (hj : eN.hom ≫ b = j) (h : k ≫ j = i ≫ r)
    (h' : a ≫ r = k' ≫ b) : k = eM.hom ≫ k' ≫ eN.inv := by
  rw [← cancel_mono j, h, ← hi, ← hj]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h']

private theorem fibration_of_iso {M N M' N' : SSet.{u}} (eM : M ≅ M') (eN : N ≅ N')
    (k : M' ⟶ N') [Fibration k] : Fibration (eM.hom ≫ k ≫ eN.inv) := inferInstance

/-- Composition with `f` as a map of the largest Kan complexes in the ∞-categories of functors. -/
theorem eHomWhiskerLeft_functorHom_eq (A : SmallQuasicategory.{u})
    {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    eHomWhiskerLeft SSet.{u + 1} (quasicategoryObj A) (functorHom f) =
      (catInfinity.homIsoULiftEquivalenceCore A C).hom ≫
        SSet.uliftFunctor.{u + 1, u}.map (equivalenceCoreMap ((ihom A.1).map f)) ≫
          (catInfinity.homIsoULiftEquivalenceCore A D).inv := by
  refine eq_of_inclusions (catInfinity.homIsoULiftEquivalenceCore A C)
    (catInfinity.homIsoULiftEquivalenceCore A D)
    (catInfinity.homIsoULiftEquivalenceCore_hom_comp A C)
    (catInfinity.homIsoULiftEquivalenceCore_hom_comp A D)
    (eHomWhiskerLeft_functorHom_homInclusion A f) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (simplicialULiftExpComparison_ihom_map.{u, u + 1} A.1 f)).symm.trans ?_)
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, equivalenceCoreMap_ι]

/-- Restriction along `f` as a map of the largest Kan complexes in the ∞-categories of functors. -/
theorem eHomWhiskerRight_functorHom_eq {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1)
    (A : SmallQuasicategory.{u}) :
    eHomWhiskerRight SSet.{u + 1} (functorHom f) (quasicategoryObj A) =
      (catInfinity.homIsoULiftEquivalenceCore D A).hom ≫
        SSet.uliftFunctor.{u + 1, u}.map (equivalenceCoreMap ((pre f).app A.1)) ≫
          (catInfinity.homIsoULiftEquivalenceCore C A).inv := by
  refine eq_of_inclusions (catInfinity.homIsoULiftEquivalenceCore D A)
    (catInfinity.homIsoULiftEquivalenceCore C A)
    (catInfinity.homIsoULiftEquivalenceCore_hom_comp D A)
    (catInfinity.homIsoULiftEquivalenceCore_hom_comp C A)
    (eHomWhiskerRight_functorHom_homInclusion f A) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (HigherToposTheory.simplicialULiftExpComparison_pre.{u, u + 1} f A.1)).symm.trans ?_)
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, equivalenceCoreMap_ι]

/-- If `f` is a categorical fibration, then composition with `f` is a Kan fibration on mapping
spaces. -/
theorem fibration_eHomWhiskerLeft_functorHom (A : SmallQuasicategory.{u})
    {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) (hf : SSet.categoricalFibrations f) :
    Fibration (eHomWhiskerLeft SSet.{u + 1} (quasicategoryObj A) (functorHom f)) := by
  have := D.2
  have h : quasicategoryIsofibrations ((ihom A.1).map f) :=
    quasicategoryIsofibrations_leibnizCotensor
      ((categoricalFibrations_iff_quasicategoryIsofibrations f).1 hf)
      (Functor.PullbackObjObj.ofIsInitial internalHom (Limits.initial.to A.1) f
        Limits.initialIsInitial)
  have := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _ h
  have := HigherToposTheory.SplitUniverseQuillen.fibration_ulift.{u, u + 1}
    (equivalenceCoreMap ((ihom A.1).map f))
  rw [eHomWhiskerLeft_functorHom_eq]
  exact fibration_of_iso _ _ _

end

end HigherAlgebra.SimplicialCategory
