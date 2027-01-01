module

public import HigherAlgebra.ModelCategory.SimplicialResolutionFibrations
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.HomotopyColimitOpposite
import HigherAlgebra.ModelCategory.MappingDiagramFibrancy
import HigherAlgebra.ModelCategory.SimplicialResolutionDetection
import HigherToposTheory.Chapter1.HomotopyLeftKanExtension
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherToposTheory.Chapter4.ModelCategoryDerivedCones
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Homotopy colimits and the mapping spaces of simplicial resolutions

Let `A` be a combinatorial model category with a functorial simplicial resolution `T`, and let `c`
be a cocone on a small diagram of cofibrant objects, with a cofibrant point. We show that `c` is a
homotopy colimit if and only if the mapping spaces to the resolution of each cofibrant object carry
the resolution of `c` to a homotopy limit (`SimplicialResolution.isHomotopyColimit_iff`).

Replace the diagram by a projectively cofibrant one. Then the simplicial sets of maps to the
resolution of `y` form an injectively fibrant diagram, and its limit is the simplicial set of maps
from the colimit. So the condition says that the comparison map of `c` induces a weak homotopy
equivalence on the simplicial sets of maps to each resolution, and such maps are the weak
equivalences between cofibrant objects.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite
open HigherToposTheory
open scoped Simplicial

universe w u

namespace HigherAlgebra

attribute [local instance] kanQuillenModelCategory

variable {A : Type u} [SmallCategory A] [ModelCategory A] {I : Type w} [SmallCategory I]

/-- The values of a projectively cofibrant diagram are cofibrant. -/
private theorem isCofibrant_obj_of_isProjectivelyCofibrant [HasProducts.{w} A] {F : I ⥤ A}
    (hF : IsProjectivelyCofibrant F) (i : I) : IsCofibrant (F.obj i) := by
  refine (isCofibrant_iff _).2 ((cofibration_iff _).2 ?_)
  rw [← trivialFibrations_llp]
  intro X Y p hp
  have h := ((evaluationAdjunctionLeft A i).hasLiftingProperty_iff
    ((Functor.isInitialConst I initialIsInitial).to F) p).2 (hF _ ?_)
  · have e : initial.to (F.obj i) = ((Functor.isInitialConst I initialIsInitial).to F).app i :=
      initial.hom_ext _ _
    exact e ▸ h
  · have hp' (k : I) : trivialFibrations A (((evaluationRightAdjoint A i).map p).app k) := by
      rw [← cofibrations_rlp]
      intro U V j hj
      change HasLiftingProperty j (Limits.Pi.lift (fun g : k ⟶ i ↦ Limits.Pi.π _ g ≫ p))
      have : HasLiftingProperty j p := hasLiftingProperty_of_wfs _ _ hj hp
      have hProduct : Limits.Pi.lift (fun g : k ⟶ i ↦ Limits.Pi.π _ g ≫ p) =
          Limits.Pi.map (fun _ : k ⟶ i ↦ p) := by
        apply Limits.Pi.hom_ext
        intro g
        simp
      have : ∀ _ : k ⟶ i, HasLiftingProperty j p := fun _ ↦ this
      rw [hProduct]
      infer_instance
    exact ⟨fun k ↦ (hp' k).1, fun k ↦ (hp' k).2⟩

/-- An injectively fibrant replacement tests whether a cone of simplicial sets is a homotopy
limit. -/
private theorem isHomotopyLimit_iff_comparison {J : Type u} [SmallCategory J] {G : J ⥤ SSet.{u}}
    (c : Cone G) (R : InjectiveFibrantReplacement G) :
    IsHomotopyLimit c ↔ simplicialGeometricWeakEquivalences (R.comparison c) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  rw [isHomotopyLimit_iff_of_injectiveReplacement (I := SSet.modelCategoryQuillen.I)
    (G := SSet.modelCategoryQuillen.J)
    (by rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq,
      cofibrations_rlp])
    SSet.modelCategoryQuillen.fibrations_eq.symm c R, weakEquivalence_iff]
  rfl

namespace SimplicialResolution

variable (T : SimplicialResolution A) [IsLocallyPresentable.{w} A] [UnivLE.{w, u}]

section Comparison

variable [HasLimitsOfSize.{w, w} A] {F : I ⥤ A} (hF : ∀ i, IsCofibrant (F.obj i))
  (R : ProjectiveCofibrantReplacement F) {J : Type u} [SmallCategory J] (E : J ≌ I) (c : Cocone F)

/-- The diagram of mapping spaces to the resolution of `y`, with its injectively fibrant
replacement. -/
private noncomputable def replacement {G G' : MorphismProperty A} [IsSmall.{w} G] [IsSmall.{w} G']
    (hG : G.rlp = trivialFibrations A) (hG' : G'.rlp = fibrations A) (y : A) :
    InjectiveFibrantReplacement (((E.functor ⋙ F) ⋙ T.obj).op ⋙
      (eHomFunctor SSet.{u} (SimplicialObject A)).flip.obj (T.obj.obj y)) where
  diagram := E.op.functor ⋙ R.diagram.op ⋙ mapsTo (T.obj.obj y)
  hom := Functor.whiskerLeft (E.functor ⋙ F).op (T.homToMapsTo (T.obj.obj y)) ≫
    Functor.whiskerLeft E.op.functor (Functor.whiskerRight (NatTrans.op R.hom)
      (mapsTo (T.obj.obj y)))
  weakEquivalence j := by
    have := hF (E.functor.obj j.unop)
    have := isCofibrant_obj_of_isProjectivelyCofibrant R.cofibrant (E.functor.obj j.unop)
    have : WeakEquivalence (R.hom.app (E.functor.obj j.unop)) := ⟨R.weakEquivalence _⟩
    have hW : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    exact hW.comp_mem _ _
      (T.simplicialGeometricWeakEquivalences_homToMapsTo_app (T.isInjectivelyFibrant y) _)
      (simplicialGeometricWeakEquivalences_mapsTo_map (R.hom.app (E.functor.obj j.unop))
        (T.isInjectivelyFibrant y))
  fibrant := (isInjectivelyFibrant_mapsTo hG hG' (fun _ _ i hi ↦ kanFibrations_mapsTo_map.{w}
    (T.isInjectivelyFibrant y) (T.unit.app y) (fun n ↦ (T.trivialCofibrations_unit y n).2) i hi)
      R.cofibrant).whiskerLeft_equivalence E.op

variable [HasColimitsOfSize.{w, w} A]

include hF in
/-- The comparison map of a cone of mapping spaces is the map on the simplicial sets of maps that
belongs to the comparison map of the cocone. -/
private theorem isHomotopyLimit_mapCone_iff {G G' : MorphismProperty A} [IsSmall.{w} G]
    [IsSmall.{w} G'] (hG : G.rlp = trivialFibrations A) (hG' : G'.rlp = fibrations A) (y : A) :
    IsHomotopyLimit (((eHomFunctor SSet.{u} (SimplicialObject A)).flip.obj (T.obj.obj y)).mapCone
        (T.obj.mapCocone (c.whisker E.functor)).op) ↔
      simplicialGeometricWeakEquivalences ((mapsTo (T.obj.obj y)).map (R.comparison c).op) := by
  have hW : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let S := replacement T hF R E hG hG' y
  let Q := mapsTo (T.obj.obj y)
  let hc : IsColimit ((colimit.cocone R.diagram).whisker E.functor) :=
    (Functor.Final.isColimitWhiskerEquiv E.functor _).symm (colimit.isColimit _)
  have : PreservesLimitsOfSize.{u, u} Q := comp_preservesLimits _ _
  let hL : IsLimit (Q.mapCone ((colimit.cocone R.diagram).whisker E.functor).op) :=
    isLimitOfPreserves Q hc.op
  let e : limit S.diagram ≅ Q.obj (op (colimit R.diagram)) :=
    (limit.isLimit S.diagram).conePointUniqueUpToIso hL
  have he : S.comparison (((eHomFunctor SSet.{u} (SimplicialObject A)).flip.obj
      (T.obj.obj y)).mapCone (T.obj.mapCocone (c.whisker E.functor)).op) ≫ e.hom =
      (T.homToMapsTo (T.obj.obj y)).app (op c.pt) ≫ Q.map (R.comparison c).op := by
    refine hL.hom_ext fun j ↦ ?_
    have h₁ : e.hom ≫ (Q.mapCone ((colimit.cocone R.diagram).whisker E.functor).op).π.app j =
        limit.π S.diagram j := (limit.isLimit S.diagram).conePointUniqueUpToIso_hom_comp hL j
    have h₂ : Q.map (R.comparison c).op ≫
        (Q.mapCone ((colimit.cocone R.diagram).whisker E.functor).op).π.app j =
          Q.map (c.ι.app (E.functor.obj j.unop)).op ≫
            Q.map (R.hom.app (E.functor.obj j.unop)).op := by
      refine (Q.map_comp _ _).symm.trans (Eq.trans ?_ (Q.map_comp _ _))
      exact congrArg (fun f ↦ Q.map (Quiver.Hom.op f)) (R.ι_comparison c (E.functor.obj j.unop))
    rw [Category.assoc, Category.assoc, h₁, h₂]
    refine (limit.lift_π _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _)
      ((T.homToMapsTo (T.obj.obj y)).naturality (c.ι.app (E.functor.obj j.unop)).op))
    exact (Category.assoc _ _ _).symm
  have hκ := T.simplicialGeometricWeakEquivalences_homToMapsTo_app (T.isInjectivelyFibrant y)
    (op c.pt)
  have hmem : simplicialGeometricWeakEquivalences e.hom :=
    simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance
  rw [isHomotopyLimit_iff_comparison _ S]
  constructor
  · exact fun h ↦ hW.of_precomp _ _ hκ (he ▸ hW.comp_mem _ _ h hmem)
  · exact fun h ↦ hW.of_postcomp _ _ hmem (he ▸ hW.comp_mem _ _ hκ h)

end Comparison

/-- Let `F` be a small diagram of cofibrant objects in a combinatorial model category, with a cocone
`c` whose point is cofibrant. Then `c` is a homotopy colimit if and only if, for each cofibrant
object `y`, the mapping spaces to the resolution of `y` carry the resolution of `c` to a homotopy
limit. The index category may be replaced by an equivalent one. -/
theorem isHomotopyColimit_iff (hA : IsCombinatorialModelCategory.{w} A) {F : I ⥤ A}
    (hF : ∀ i, IsCofibrant (F.obj i)) (c : Cocone F) [IsCofibrant c.pt] {J : Type u}
    [SmallCategory J] (E : J ≌ I) :
    IsHomotopyColimit c ↔ ∀ y : A, IsCofibrant y → IsHomotopyLimit
      (((eHomFunctor SSet.{u} (SimplicialObject A)).flip.obj (T.obj.obj y)).mapCone
        (T.obj.mapCocone (c.whisker E.functor)).op) := by
  obtain ⟨G, G', _, _, -, -, hG, hG'⟩ := hA.exists_generators
  have := hasLimitsOfSize_of_isLocallyPresentable (C := A)
  obtain ⟨R⟩ := exists_projectiveCofibrantReplacement hG hG' F
  rw [isHomotopyColimit_iff_of_projectiveReplacement hG hG' c R]
  simp_rw [isHomotopyLimit_mapCone_iff T hF R E c hG hG']
  have : IsCofibrant (colimit R.diagram) := by
    let := projectiveDiagramModelCategory I A G G' hG hG'
    obtain ⟨hf, hw, hc⟩ := projectiveDiagramModelCategory_classes (J := I) G G' hG hG'
    have := (isProjectivelyCofibrant_iff_isCofibrant hc R.diagram).1 R.cofibrant
    exact (isQuillenAdjunction_colimConst_projective hf hw).isCofibrant_obj R.diagram
  exact ⟨fun _ y _ ↦ simplicialGeometricWeakEquivalences_mapsTo_map _ (T.isInjectivelyFibrant y),
    fun h ↦ T.weakEquivalence_of_mapsTo.{w} _ (h _ inferInstance) (h _ inferInstance)⟩

end SimplicialResolution

end HigherAlgebra
