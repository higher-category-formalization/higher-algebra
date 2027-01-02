module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import HigherToposTheory.Chapter4.NerveFunctorInvariance
import HigherToposTheory.Chapter6.FiniteLimitCompletionSelectedFibers
-- The collage construction behind the adjunction of coherent nerves is private in this file. The
-- lemmas `cylinder_over`, `collage_kan`, `nativeEdge_cartesian_iff`,
-- `nerve_quasicategory_of_locallyKan`, `coherentSourceInclusion_comp_product` and
-- `coherentTargetInclusion_comp_product` are used below.
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction

/-!
# Adjunctions of coherent nerves from weak simplicial adjunctions

Let `F : C ⟶ D` and `G : D ⟶ C` be simplicial functors between simplicial categories whose mapping
spaces are Kan complexes, and let `ε : F G ⟶ 𝟙` be a simplicial natural transformation. For objects
`c` of `C` and `d` of `D` it gives the comparison map `simplicialCounitMate F G c (ε.app d)` from
the mapping space of `c` and `G d` to the mapping space of `F c` and `d`.

If all comparison maps are weak homotopy equivalences, then the coherent nerve of `F` is left
adjoint to the coherent nerve of `G` (`isQuasicategoryLeftAdjoint_of_counit`). If in addition
precomposition with every `ε.app d` is a weak homotopy equivalence, then the coherent nerve of `G`
is fully faithful (`isFullyFaithful_of_counit`).

The library `HigherToposTheory` has the first result for simplicial adjunctions, where the
comparison maps are isomorphisms. The proof is the same. The coherent nerve of the collage of `F` is
a correspondence, `F` is associated to it, and `ε` gives a cylinder that exhibits `G` as associated
to it from the other side. The edges of this cylinder are Cartesian because the comparison maps are
homotopy equivalences.
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory.FiniteLimitColimit (homotopyInverse_iff_geometricWeakEquivalence)
open LeanFormalizations.Quasicategories.SimplicialEnrichedCollage (source target mixedEdge)
open HigherToposTheory.SimplicialMap (IsFullyFaithful)
open LeanFormalizations.Quasicategories hiding IsCartesianEdge
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialCategory

noncomputable section

local notation "N" => simplicialNerveFunctor

variable {C D : SmallSimplicialCategory.{u}} {F : C ⟶ D} {G : D ⟶ C}
  (ε : GradedNatTrans (𝟙_ (Center SSet.{u})) (G ≫ F) (𝟙 D))

set_option backward.isDefEq.respectTransparency false in
/-- The counit as a transformation between the two inclusions of `D` into the collage of `F`. -/
private def bridgeTransform :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (G ≫ collageSource F) (𝟙 D ≫ collageTarget F) where
  app d := ε.app d
  naturality d d' := by
    change _ ≫ ((G.map d d' ≫ 𝟙 _) ⊗ₘ ε.app d') ≫
        (F.map (G.obj d) (G.obj d') ▷ _) ≫ eComp SSet.{u} _ _ _ =
      (ε.app d ⊗ₘ (𝟙 _ ≫ 𝟙 _)) ≫ eComp SSet.{u} _ _ _
    rw [Category.comp_id, Category.comp_id, tensorHom_comp_whiskerRight_assoc]
    exact ε.naturality d d'

private abbrev counitCollageMap : simplicialCollage (𝟙 D) ⟶ simplicialCollage F :=
  SimplicialEnrichedCollage.desc (𝟙 D) (G ≫ collageSource F) (collageTarget F) (bridgeTransform ε)

/-- The cylinder in the coherent nerve of the collage given by the counit. -/
private def counitCylinder : (N).obj D ⊗ (Δ[1] : SSet.{u}) ⟶ (N).obj (simplicialCollage F) :=
  (coherentIdentityCollageIso D).inv ≫ (N).map (counitCollageMap ε)

private theorem counitCylinder_over :
    counitCylinder ε ≫ coherentCollageProjection F = snd _ _ := by
  unfold counitCylinder
  rw [Category.assoc]
  exact cylinder_over F (counitCollageMap ε) (by rintro (a | a) <;> rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem counitCylinder_source :
    coherentCylinderEndpoint ((N).obj D) 0 ≫ counitCylinder ε =
      (N).map G ≫ (N).map (collageSource F) := by
  rw [← coherentSourceInclusion_comp_product, counitCylinder, Category.assoc,
    Iso.hom_inv_id_assoc, ← (N).map_comp, ← (N).map_comp]
  exact congrArg (N).map (SimplicialEnrichedCollage.sourceInclusion_comp_desc ..)

set_option backward.isDefEq.respectTransparency false in
private theorem counitCylinder_target :
    coherentCylinderEndpoint ((N).obj D) 1 ≫ counitCylinder ε = (N).map (collageTarget F) := by
  rw [← coherentTargetInclusion_comp_product, counitCylinder, Category.assoc,
    Iso.hom_inv_id_assoc, ← (N).map_comp]
  exact congrArg (N).map (SimplicialEnrichedCollage.targetInclusion_comp_desc ..)

/-- The counit at `d` as a point of a mapping space of the collage. -/
private abbrev counitPoint (d : D) :
    𝟙_ SSet.{u} ⟶ (source F (G.obj d) ⟶[SSet.{u}] target F d) :=
  ε.app d

set_option backward.isDefEq.respectTransparency false in
private theorem counitCylinder_vertical (d : D) :
    IntervalCorrespondence.intervalEdge ((coherentNerveVertexEquiv D).symm d) ≫
        counitCylinder ε =
      (coherentNerveEdgeOfPoint (C := simplicialCollage F) (counitPoint ε d)).val := by
  have h := coherentCollageCylinder_vertical (𝟙 D) d
  change IntervalCorrespondence.intervalEdge _ ≫
    ((coherentIdentityCollageIso D).inv ≫ (N).map (collageMap (𝟙 D))) = _ at h
  have hi : collageMap (𝟙 D) = 𝟙 (simplicialCollage (𝟙 D)) := by
    refine EnrichedFunctor.ext _ (by rintro (d | d) <;> rfl) ?_
    rintro (d | d) (d' | d') <;> apply Category.comp_id
  rw [hi, (N).map_id, Category.comp_id] at h
  rw [counitCylinder, ← Category.assoc, h]
  change ((coherentCollageBridge (𝟙 D) d).map (counitCollageMap ε)).val = _
  apply congrArg Subtype.val
  apply (coherentNerveEdgeEquiv _ _).injective
  rw [coherentNerveEdgeEquiv_naturality, coherentNerveEdgeEquiv_coherentCollageBridge,
    coherentNerveEdgeOfPoint_eq]
  change _ = (coherentNerveEdgeEquiv (C := simplicialCollage F) (source F (G.obj d)) (target F d))
    ((coherentNerveEdgeEquiv (C := simplicialCollage F) (source F (G.obj d)) (target F d)).symm
      (SSet.unitHomEquiv _ (counitPoint ε d)))
  rw [Equiv.apply_symm_apply]
  change SSet.unitHomEquiv _ (mixedEdge (𝟙 D) d ≫ (counitCollageMap ε).map _ _) =
    SSet.unitHomEquiv _ (counitPoint ε d)
  exact congrArg (SSet.unitHomEquiv _) (SimplicialEnrichedCollage.mixedEdge_desc ..)

set_option backward.isDefEq.respectTransparency false in
private theorem postcompose_counitPoint (c : C) (d : D) :
    simplicialCorrespondencePostcompose (M := simplicialCollage F) (source F c) (counitPoint ε d) =
      simplicialCounitMate F G c (ε.app d) := by
  rw [simplicialCorrespondencePostcompose_formula, simplicialCounitMate,
    enrichedHomPostcompose_formula]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison map at `G d` sends the image of a morphism under `G` to its precomposition with
the counit. -/
private theorem map_comp_simplicialCounitMate (d d' : D) :
    G.map d d' ≫ simplicialCounitMate F G (G.obj d) (ε.app d') =
      eHomWhiskerRight SSet.{u} (ForgetEnrichment.homOf SSet.{u} (ε.app d))
        (ForgetEnrichment.of SSet.{u} d') := by
  rw [simplicialCounitMate, enrichedHomPostcompose_formula]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (fun k ↦ k.app n (PUnit.unit, x)) (ε.naturality d d')

variable (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
  (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
  (h : ∀ c d, simplicialGeometricWeakEquivalences (simplicialCounitMate F G c (ε.app d)))

include hC hD h

private theorem isCartesianEdge_counitPoint (d : D) :
    IsCartesianEdge (coherentCollageProjection F)
      (coherentNerveEdgeOfPoint (C := simplicialCollage F) (counitPoint ε d)).val := by
  apply (nativeEdge_cartesian_iff (enrichedCollageProjection F) (collage_kan F hC hD) rfl rfl _).2
  rintro (c | d') hc
  · change HasSimplicialHomotopyInverse
      (simplicialCorrespondencePostcompose (M := simplicialCollage F) (source F c) _)
    rw [postcompose_counitPoint]
    exact (@homotopyInverse_iff_geometricWeakEquivalence _ _ (hC c (G.obj d)) (hD (F.obj c) d) _).2
      (h c d)
  · exact ((by decide : (1 : Fin 2) ≠ 0) hc).elim

/-- **Weak simplicial adjunctions.** Let `F : C ⟶ D` and `G : D ⟶ C` be simplicial functors between
simplicial categories whose mapping spaces are Kan complexes, and let `ε : F G ⟶ 𝟙` be a simplicial
natural transformation. If `ε` induces weak homotopy equivalences from the mapping spaces of `c` and
`G d` to the mapping spaces of `F c` and `d`, then the coherent nerve of `F` is left adjoint to the
coherent nerve of `G`. -/
theorem isQuasicategoryLeftAdjoint_of_counit :
    IsQuasicategoryLeftAdjoint ((N).map F) ((N).map G) := by
  have hM := collage_kan F hC hD
  have hF := coherentCollage_isAssociatedLeft hC hD F
  have : InnerFibration (coherentCollageCorrespondence F).projection :=
    simplicialCorrespondenceProjection_innerFibration (enrichedCollageProjection F) hM
  refine ⟨{ toIntervalCorrespondence := coherentCollageCorrespondence F
            sourceQuasicategory := nerve_quasicategory_of_locallyKan C hC
            targetQuasicategory := nerve_quasicategory_of_locallyKan D hD
            cartesian := ?_
            cocartesian :=
              (coherentCollageCorrespondence F).isCocartesianFibration_of_associatedLeft hF }, hF,
    ⟨counitCylinder ε, counitCylinder_over ε, ?_, ?_⟩, fun y ↦ ?_⟩
  · apply (isCartesianFibration_simplicialCorrespondenceProjection_iff
      (enrichedCollageProjection F) hM).2
    rintro (c | d) hd
    · exact (Fin.zero_ne_one hd).elim
    · exact ⟨source F (G.obj d), rfl, counitPoint ε d,
        (nativeEdge_cartesian_iff (enrichedCollageProjection F) hM rfl rfl _).1
          (isCartesianEdge_counitPoint ε hC hD h d)⟩
  · rw [coherentCollageCorrespondence_sourceInclusion]
    exact counitCylinder_source ε
  · rw [coherentCollageCorrespondence_targetInclusion]
    exact counitCylinder_target ε
  · obtain ⟨d, rfl⟩ := (coherentNerveVertexEquiv D).symm.surjective y
    change IsCartesianEdge (coherentCollageProjection F) (IntervalCorrespondence.intervalEdge
      ((coherentNerveVertexEquiv D).symm d) ≫ counitCylinder ε)
    rw [counitCylinder_vertical]
    exact isCartesianEdge_counitPoint ε hC hD h d

/-- **Fully faithful right adjoints.** In the situation of `isQuasicategoryLeftAdjoint_of_counit`,
assume also that precomposition with every `ε.app d` is a weak homotopy equivalence. Then the
coherent nerve of `G` is fully faithful. -/
theorem isFullyFaithful_of_counit (h' : ∀ d d' : D, simplicialGeometricWeakEquivalences
      (eHomWhiskerRight SSet.{u} (ForgetEnrichment.homOf SSet.{u} (ε.app d))
        (ForgetEnrichment.of SSet.{u} d'))) : IsFullyFaithful ((N).map G) := by
  refine (SimplicialFunctor.isFullyFaithful_iff_coherentNerve G).1 fun d d' ↦ ?_
  let Q := simplicialGeometricWeakEquivalences.{u}.Q
  have h₁ : IsIso (Q.map (simplicialCounitMate F G (G.obj d) (ε.app d'))) :=
    Localization.inverts Q _ _ (h (G.obj d) d')
  have h₂ := Localization.inverts Q _ _ (h' d d')
  have h₃ : IsIso (Q.map (G.map d d') ≫ Q.map (simplicialCounitMate F G (G.obj d) (ε.app d'))) :=
    ((congrArg Q.map (map_comp_simplicialCounitMate ε d d')).symm.trans (Q.map_comp _ _)) ▸ h₂
  exact IsIso.of_isIso_comp_right _ (Q.map (simplicialCounitMate F G (G.obj d) (ε.app d')))

end

end HigherAlgebra.SimplicialCategory
