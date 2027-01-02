module

public import HigherAlgebra.Operad.GeneralizedRightAdjoint.GeneralizedOperadCategory
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import HigherAlgebra.Operad.GeneralizedRightAdjoint.ProductMappingSpace
import HigherAlgebra.SimplicialCategory.NerveAdjunction
import HigherAlgebra.SimplicialSet.InternalHomUniverseLift
import HigherToposTheory.Chapter1.GeometricRealizationUniverse

/-!
# The fiber over `⟨0⟩` and products with `N(Fin∗)`

The functor that sends an ∞-category `C` to the generalized ∞-operad `C × N(Fin∗)` is right adjoint
to the functor that sends a generalized ∞-operad `P` to its fiber `P₀` over `⟨0⟩`
(`SmallGeneralizedOperad.isQuasicategoryLeftAdjoint_zeroFiberFunctor`), and it is fully faithful
(`SmallGeneralizedOperad.isFullyFaithful_prodFunctor`).

The counit is the projection from the fiber of `C × N(Fin∗)` over `⟨0⟩` to `C`. It is an
isomorphism, so the right adjoint is fully faithful.

The counit gives a map from the mapping space of `P` and `C × N(Fin∗)` to the mapping space of `P₀`
and `C`. A point of the first space is a functor `P ⟶ C` that sends inert edges to equivalences, and
the map restricts this functor to `P₀`. This is a weak homotopy equivalence because the inclusion of
`P₀` into `P`, with the inert edges marked, is a weak equivalence of marked simplicial sets. So we
have an adjunction.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.InternalHom HigherAlgebra.MarkedOver
open HigherAlgebra.Quasicategory HigherAlgebra.SimplicialCategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsQuasicategoryLeftAdjoint SmallQuasicategory catInfinity
  catInfinitySimplicial simplicialCounitMate simplicialGeometricWeakEquivalences
  simplicialNerveFunctor simplicialULiftExpComparison)
open HigherToposTheory.SimplicialMap (IsFullyFaithful)
open scoped Simplicial

universe u

-- The simplicial sets of maps are the internal homs, and not another enrichment.
attribute [local instance high] MonoidalClosed.enrichedCategorySelf

namespace HigherAlgebra.Operad.SmallGeneralizedOperad

noncomputable section

/-- The projection from the fiber of `C × N(Fin∗)` over `⟨0⟩` to `C`. -/
private abbrev counitMap (C : SmallQuasicategory.{u}) : (zeroFiber (prodNerve C)).1 ⟶ C.1 :=
  fiberι vertexZero (preoperad (prodNerve C)) ≫ fst C.1 FinitePointed.nerve.{u}

private theorem isIso_counitMap (C : SmallQuasicategory.{u}) : IsIso (counitMap C) := by
  let P := preoperad (prodNerve C)
  have h₀ : lift (𝟙 C.1) (SSet.const vertexZero) ≫ P.obj.hom.hom = SSet.const vertexZero :=
    lift_snd _ _
  let g : C.1 ⟶ (fiberObj vertexZero P).obj := fiberLift P (lift (𝟙 C.1) (SSet.const vertexZero)) h₀
  have hg : g ≫ fiberι vertexZero P = lift (𝟙 C.1) (SSet.const vertexZero) :=
    fiberLift_comp_fiberι P _ h₀
  refine ⟨g, ?_, ?_⟩
  · refine (cancel_mono (fiberι vertexZero P)).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (counitMap C ≫ ·) hg).trans ?_)
    have h₁ : counitMap C ≫ SSet.const vertexZero = fiberι vertexZero P ≫ snd _ _ :=
      (SSet.comp_const _ _).trans (fiberι_comp vertexZero P).symm
    refine Eq.trans ?_ (Category.id_comp _).symm
    apply CartesianMonoidalCategory.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (counitMap C ≫ ·) (lift_fst _ _)).trans
        (Category.comp_id _))
    · exact (Category.assoc _ _ _).trans ((congrArg (counitMap C ≫ ·) (lift_snd _ _)).trans h₁)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) hg).trans (lift_fst _ _))

/-- The counit as a point of the mapping space. -/
private abbrev counitPoint (C : catInfinitySimplicial.{u}) :
    𝟙_ SSet.{u + 1} ⟶ ((zeroFiber (prodNerve C) : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] C) :=
  catInfinity.homPointEquiv (zeroFiber (prodNerve C)) C (counitMap C)

private theorem counitPoint_map (C : catInfinitySimplicial.{u}) :
    counitPoint C ≫ (catInfinityRealization.{u}).map (zeroFiber (prodNerve C)) C =
      curry' (zeroFiberInclusion (prodNerve C) ≫ prodProjection C) :=
  (catInfinity.homPointEquiv_homInclusion _).trans (congrArg curry' (Functor.map_comp _ _ _))

private theorem mono_realization_map (C D : SmallQuasicategory.{u}) :
    Mono ((catInfinityRealization.{u}).map C D) :=
  inferInstanceAs (Mono (catInfinity.homInclusion C D))

/-- The counit is a simplicial natural transformation. -/
private def counit : GradedNatTrans (𝟙_ (Center SSet.{u + 1}))
    (prodFunctor.{u} ≫ zeroFiberFunctor.{u}) (𝟙 catInfinitySimplicial.{u}) where
  app := counitPoint
  naturality C D := by
    have hk := formula_comp (catInfinityRealization.{u}) (realization.{u}) prodProjection prodMap
      prodMap_formula (catInfinityRealization.{u}) zeroFiberInclusion zeroFiberMap
      zeroFiberMap_formula
    have := mono_realization_map (zeroFiber (prodNerve C)) D
    have h := naturality_of_formula (catInfinityRealization.{u})
      (F := fun C ↦ zeroFiber (prodNerve C))
      (fun C ↦ zeroFiberInclusion (prodNerve C) ≫ prodProjection C)
      (fun C D ↦ prodMap C D ≫ zeroFiberMap (prodNerve C) (prodNerve D)) hk counitPoint
      counitPoint_map C D
    exact (Category.assoc _ _ _).trans h

private theorem postcompose_realization_map (A : catInfinitySimplicial.{u})
    {B C : catInfinitySimplicial.{u}} (e : 𝟙_ SSet.{u + 1} ⟶ (B ⟶[SSet.{u + 1}] C))
    {f : (catInfinityRealization.{u}).obj B ⟶ (catInfinityRealization.{u}).obj C}
    (he : e ≫ (catInfinityRealization.{u}).map B C = curry' f) :
    HigherToposTheory.enrichedHomPostcompose A e ≫ (catInfinityRealization.{u}).map A C =
      (catInfinityRealization.{u}).map A B ≫
        (ihom ((catInfinityRealization.{u}).obj A)).map f := by
  have h := tensorHom_comp_eComp_map (catInfinityRealization.{u}) (𝟙 (A ⟶[SSet.{u + 1}] B)) e he
  rw [Category.id_comp, id_tensorHom] at h
  rw [HigherToposTheory.enrichedHomPostcompose_formula, Category.assoc, Category.assoc, h,
    Iso.inv_hom_id_assoc]

/-- The map from the mapping space of `P` and `C × N(Fin∗)` to the mapping space of `P₀` and `C`,
followed by the inclusion into the simplicial set of maps. -/
private theorem counitMate_comp_homInclusion (P : simplicialCategory.{u})
    (C : catInfinitySimplicial.{u}) :
    simplicialCounitMate zeroFiberFunctor.{u} prodFunctor.{u} P (counitPoint C) ≫
        (catInfinityRealization.{u}).map (zeroFiber P) C =
      ((realization.{u}).map P (prodNerve C) ≫
        (ihom ((realization.{u}).obj P)).map (prodProjection C)) ≫
          (pre (zeroFiberInclusion P)).app ((catInfinityRealization.{u}).obj C) := by
  have h₁ := postcompose_realization_map (zeroFiber P) _ (counitPoint_map C)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  rw [Functor.map_comp]
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    (((reassoc_of% zeroFiberMap_formula P (prodNerve C)) _).trans ?_)
  exact (congrArg (_ ≫ ·) ((pre (zeroFiberInclusion P)).naturality _).symm).trans
    (Category.assoc _ _ _).symm

/-- The map from the mapping space of `P` and `C × N(Fin∗)` to the mapping space of `P₀` and `C` is
a weak homotopy equivalence. -/
private theorem simplicialGeometricWeakEquivalences_counitMate (P : simplicialCategory.{u})
    (C : catInfinitySimplicial.{u}) :
    simplicialGeometricWeakEquivalences
      (simplicialCounitMate zeroFiberFunctor.{u} prodFunctor.{u} P (counitPoint C)) := by
  have := quasicategory_smallQuasicategory C
  have : P.1.1.Quasicategory := P.2.choose
  obtain ⟨κ, hκ, h⟩ := exists_hom_prod_to_core (preoperad P)
    (fun a ha ↦ (mem_marked_fiberObj_naturalPreoperad_iff (FinitePointed.obj 0) a).1 ha)
    (HasInertLifts.absoluteCartesianEquivalences_fiberι (isGeneralizedOperad P).1) C.1
  have h₁ : simplicialCounitMate zeroFiberFunctor.{u} prodFunctor.{u} P (counitPoint C) =
      SSet.uliftFunctor.{u + 1, u}.map κ ≫
        (catInfinity.homIsoULiftEquivalenceCore (zeroFiber P) C).inv := by
    have := mono_realization_map (zeroFiber P) C
    refine (cancel_mono ((catInfinityRealization.{u}).map (zeroFiber P) C)).1
      ((counitMate_comp_homInclusion P C).trans (Eq.symm ?_))
    refine (catInfinity_lift_comp_homInclusion (zeroFiber P) C κ).trans ?_
    refine (congrArg (SSet.uliftFunctor.{u + 1, u}.map · ≫
      simplicialULiftExpComparison.{u, u + 1} (zeroFiber P).1 C.1) h).trans ?_
    refine (uliftFunctor_map_comp_pre _ (fiberι vertexZero (preoperad P))).trans ?_
    exact congrArg (· ≫ (pre (zeroFiberInclusion P)).app ((catInfinityRealization.{u}).obj C))
      (uliftFunctor_map_comp_ihom_map _ (fst C.1 FinitePointed.nerve.{u}))
  rw [h₁]
  exact MorphismProperty.comp_mem _ _ _
    ((HigherToposTheory.simplicialGeometricWeakEquivalences_ulift_iff κ).2 hκ)
    (MorphismProperty.of_isIso _ _)

private theorem homOf_homPointEquiv_comp {C D E : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1)
    (g : D.1 ⟶ E.1) :
    ForgetEnrichment.homOf SSet.{u + 1} (catInfinity.homPointEquiv C E (f ≫ g)) =
      ForgetEnrichment.homOf SSet.{u + 1} (catInfinity.homPointEquiv C D f) ≫
        ForgetEnrichment.homOf SSet.{u + 1} (catInfinity.homPointEquiv D E g) :=
  (congrArg (ForgetEnrichment.homOf SSet.{u + 1}) (catInfinity.homPointEquiv_comp f g)).trans
    (ForgetEnrichment.homOf_comp _ _ _)

private theorem homOf_homPointEquiv_id (C : SmallQuasicategory.{u}) :
    ForgetEnrichment.homOf SSet.{u + 1} (catInfinity.homPointEquiv C C (𝟙 C.1)) =
      𝟙 (ForgetEnrichment.of SSet.{u + 1} C) :=
  (congrArg (ForgetEnrichment.homOf SSet.{u + 1}) (catInfinity.homPointEquiv_id C)).trans
    (ForgetEnrichment.homOf_eId _ _)

/-- Precomposition with an isomorphism of ∞-categories is an isomorphism of mapping spaces. -/
private theorem isIso_eHomWhiskerRight_homPointEquiv {C D : SmallQuasicategory.{u}}
    (f : C.1 ⟶ D.1) [IsIso f] (E : ForgetEnrichment SSet.{u + 1} SmallQuasicategory.{u}) :
    IsIso (eHomWhiskerRight SSet.{u + 1}
      (ForgetEnrichment.homOf SSet.{u + 1} (catInfinity.homPointEquiv C D f)) E) :=
  ⟨eHomWhiskerRight SSet.{u + 1}
      (ForgetEnrichment.homOf SSet.{u + 1} (catInfinity.homPointEquiv D C (inv f))) E,
    by rw [← eHomWhiskerRight_comp, ← homOf_homPointEquiv_comp, IsIso.inv_hom_id,
      homOf_homPointEquiv_id, eHomWhiskerRight_id],
    by rw [← eHomWhiskerRight_comp, ← homOf_homPointEquiv_comp, IsIso.hom_inv_id,
      homOf_homPointEquiv_id, eHomWhiskerRight_id]⟩

/-- Precomposition with the counit is a weak homotopy equivalence, because the counit is an
isomorphism. -/
private theorem simplicialGeometricWeakEquivalences_precomp
    (C D : catInfinitySimplicial.{u}) : simplicialGeometricWeakEquivalences
      (eHomWhiskerRight SSet.{u + 1} (ForgetEnrichment.homOf SSet.{u + 1} (counitPoint C))
        (ForgetEnrichment.of SSet.{u + 1} D)) := by
  have := isIso_counitMap C
  exact @MorphismProperty.of_isIso _ _ simplicialGeometricWeakEquivalences _ _ _ _ _
    (isIso_eHomWhiskerRight_homPointEquiv (counitMap C) (ForgetEnrichment.of SSet.{u + 1} D))

/-- The functor that sends a generalized ∞-operad to its fiber over `⟨0⟩` is left adjoint to the
functor that sends an ∞-category `C` to `C × N(Fin∗)`. -/
theorem isQuasicategoryLeftAdjoint_zeroFiberFunctor :
    IsQuasicategoryLeftAdjoint (simplicialNerveFunctor.map zeroFiberFunctor.{u})
      (simplicialNerveFunctor.map prodFunctor.{u}) :=
  isQuasicategoryLeftAdjoint_of_counit counit.{u} kanComplex_hom catInfinity.kanComplex_hom
    simplicialGeometricWeakEquivalences_counitMate

/-- The functor that sends an ∞-category `C` to the generalized ∞-operad `C × N(Fin∗)` is fully
faithful. -/
theorem isFullyFaithful_prodFunctor :
    IsFullyFaithful (simplicialNerveFunctor.map prodFunctor.{u}) :=
  isFullyFaithful_of_counit counit.{u} kanComplex_hom catInfinity.kanComplex_hom
    simplicialGeometricWeakEquivalences_counitMate simplicialGeometricWeakEquivalences_precomp

/-- The functor that sends an ∞-category `C` to the generalized ∞-operad `C × N(Fin∗)` is a fully
faithful right adjoint to the functor that sends a generalized ∞-operad to its fiber over `⟨0⟩`. -/
theorem isFullyFaithful_prodFunctor_and_isQuasicategoryLeftAdjoint :
    IsFullyFaithful (simplicialNerveFunctor.map prodFunctor.{u}) ∧
      IsQuasicategoryLeftAdjoint (simplicialNerveFunctor.map zeroFiberFunctor.{u})
        (simplicialNerveFunctor.map prodFunctor.{u}) :=
  ⟨isFullyFaithful_prodFunctor, isQuasicategoryLeftAdjoint_zeroFiberFunctor⟩

end

end HigherAlgebra.Operad.SmallGeneralizedOperad
