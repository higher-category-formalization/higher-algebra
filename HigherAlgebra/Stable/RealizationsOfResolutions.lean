module
public import HigherAlgebra.Stable.ConnectiveResolutions
public import HigherToposTheory.Chapter6.OriginalHemisphereSpacesExactness
import HigherAlgebra.Limits.EquivalencesOnMaps
import HigherAlgebra.Limits.InfinityConnectiveEdges
import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter6.CechNerveExistence
import HigherToposTheory.Chapter6.CechNerveZeroTruncation
import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import HigherToposTheory.Chapter6.CotopologicalLocalizations
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.NToposCechInduction
import HigherToposTheory.Chapter6.OriginalHemispherePresheafExactness
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.ToposShape.ProSpaces
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# Left exact functors to spaces that preserve realizations of connective objects

Let `C` be a stable ∞-category with a t-structure `(P, Q)`, and let `T` be a left exact functor from
`C` to spaces. We assume that for each fiber sequence `a ⟶ x ⟶ b` with `a` in `P` each point of
`T b` lifts to `T x`. Then `T` preserves the geometric realization of each simplicial object with
values in `P`. An example is the functor of maps out of an object that has only one map to each
object of `P[1]`.

For the proof, let `Y` be a resolution in `P`, and let `κ : Z ⟶ T Y` be the map from the geometric
realization of the simplicial object `(T Yₙ)`. We factor `κ` in the ∞-topos of augmented simplicial
spaces into a connective map and a truncated map `p`. The map `p` is an isomorphism in the degrees
`n ≥ 0`, so composition with it is an equivalence on the maps out of each geometric realization. The
object `T Y` is the colimit of the Čech nerve of the map from its shift, whose terms have the same
form, and the shift is a geometric realization. By induction on the truncation degree, composition
with `p` is an equivalence on the maps out of `T Y` as well. So `p` has a section, and `κ` is
∞-connective. In the ∞-topos of augmented simplicial spaces each ∞-connective map is an isomorphism.
-/

public section

open CategoryTheory Limits Opposite
open HigherToposTheory hiding rightMappingSpace_kanComplex rightMappingSpaceMap
  rightMappingSpace
open HigherToposTheory.RelativeHomotopyBoundary HigherToposTheory.LeftExactInfinityCategories
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory MonoidalClosed
open HigherAlgebra.Quasicategories HigherAlgebra.Limits
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

private theorem small_augmentedSimplicialObjectIndex :
    FunctorToTypes.Small.{u} augmentedSimplicialObjectIndex.{u + 1} := fun d ↦
  small_of_injective.{u} (β := ComposableArrows AugmentedSimplexCategoryᵒᵖ d.unop.len)
    (f := fun z : ComposableArrows (AsSmall.{u + 1} AugmentedSimplexCategory)ᵒᵖ d.unop.len ↦
      z ⋙ AsSmall.down.op) fun _ _ h ↦ congrArg (· ⋙ AsSmall.up.op) h

variable {C : SSet.{u + 1}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- A functor `T` to spaces such that, for each fiber sequence `a ⟶ x ⟶ b` with `a` in `P`, each
point of `T b` lifts to `T x`. -/
@[expose] def LiftsPoints (P : ObjectProperty C.HomotopyCategory) (T : C ⟶ spaces.{u}) : Prop :=
  ∀ ⦃a x b : C _⦋0⦌⦄ (f : Edge a x) (g : Edge x b), HasFiberSequence f g → P (mk a) →
    PointSurjective (g.map T)

private local instance (K : SSet.{u + 1}) :
    ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _

private local instance (K : SSet.{u + 1}) : (functorSimplicialSet K spaces.{u}).Quasicategory :=
  functorSimplicialSet_quasicategory _ _

private abbrev post (T : C ⟶ spaces.{u}) :
    (ihom augmentedSimplicialObjectIndex.{u + 1}).obj C ⟶
      functorSimplicialSet augmentedSimplicialObjectIndex.{u + 1} spaces.{u} :=
  (ihom augmentedSimplicialObjectIndex.{u + 1}).map T

omit [C.Quasicategory] in
private theorem pointSurjective_map_of_eq {X : SSet.{u + 1}} {F G : X ⟶ spaces.{u}} (h : F = G)
    {x y : X _⦋0⦌} (e : Edge x y) (he : PointSurjective (e.map F)) : PointSurjective (e.map G) :=
  h ▸ he

private theorem isSimplicialResolution_cech (hC : IsStable C) (h : IsTStructure P Q)
    {T : C ⟶ spaces.{u}} (hT : IsLeftExact T) (hT' : LiftsPoints P T)
    {Y : AugmentedSimplicialObjectIn C}
    (hY : IsResolutionIn P (SSet.functionSpaceVertexEquiv _ C Y))
    {W : AugmentedSimplicialObjectIn ((ihom augmentedSimplicialObjectIndex.{u + 1}).obj C)}
    (hW : IsCechNerveOf W (shiftEdge Y)) : IsSimplicialResolution (W ≫ post T) := by
  have hD := IsStable.functorCategory augmentedSimplicialObjectIndex.{u + 1} hC
  have hev (s : augmentedSimplicialObjectIndex.{u + 1} _⦋0⦌) :
      IsLeftExact (evalAtVertex s C ≫ T) :=
    isLeftExact_comp ((preservesFiniteLimits_iff_isLeftExact hD).1
      ((preservesFiniteLimits_iff_isExact hD hC).2 (isExact_evalAtVertex hC s))) hT
  have hW' : IsCechNerveOf (W ≫ post T) ((shiftEdge Y).map (post T)) := by
    refine ⟨(isCechNerve_functorSpaces_iff _).2 fun s ↦ ?_, congrArg ((post T).app (op ⦋1⦌)) hW.2⟩
    exact (congrArg IsCechNerve ((Category.assoc W _ _).trans
      (congrArg (W ≫ ·) (ihom_map_comp_evalAtVertex s T)))).mpr (hW.comp_of_isLeftExact (hev s)).1
  refine hW'.isEffectiveEpimorphism_iff.1 (isEffectiveEpimorphism_functorSpaces_of_pointSurjective _
    fun s ↦ ?_)
  obtain ⟨F, f, hf⟩ := hD.exists_hasFiberSequence_left (shiftEdge Y)
  exact pointSurjective_map_of_eq (ihom_map_comp_evalAtVertex s T).symm _
    (hT' _ _ (hf.map (isExact_evalAtVertex hC s)) ((hY.fiber hC h hf).prop s))

/-- Evaluation at a vertex preserves connectivity. -/
private theorem isNConnective_map_evalAtVertex {S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S]
    (s : S _⦋0⦌) {x y : (functorSimplicialSet S spaces.{u}) _⦋0⦌} {f : Edge x y} (m : ℕ)
    (hf : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (f.map (evalAtVertex s spaces.{u})) :=
  (isInfinityTopos_functorSimplicialSet_of_small
    isInfinityTopos_spaces.{u}).connectivityAmbient.isNConnective_map_of_isLeftExact
      isInfinityTopos_spaces.{u}.connectivityAmbient (isLeftExact_evalAtVertex_spaces S s)
      (fun _ _ _ hf ↦ hf.map_evalAtVertex s) m hf

private theorem isIso_homMk_of_isNConnective_top {S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S]
    {x y : (functorSimplicialSet S spaces.{u}) _⦋0⦌} {f : Edge x y} (hf : IsNConnective ⊤ f) :
    IsIso (homMk f) :=
  (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff f).2 fun s ↦
    IsNConnective.isIso_homMk_spaces (isNConnective_top_iff.2 fun m ↦
      isNConnective_map_evalAtVertex s m (isNConnective_top_iff.1 hf m))

/-- If a composite `p ∘ l` is an isomorphism at a vertex, where `l` is `(n + 1)`-connective and `p`
is `n`-truncated, then `p` is an isomorphism at this vertex. -/
private theorem isIso_map_evalAtVertex_right {S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S]
    (s : S _⦋0⦌) {x y z : (functorSimplicialSet S spaces.{u}) _⦋0⦌} {l : Edge x y} {p : Edge y z}
    {f : Edge x z} (hlp : homMk l ≫ homMk p = homMk f) {n : ℤ} (hn : -1 ≤ n)
    (hl : IsNConnective (connectivityDegreeOfInt (n + 1)) l) (hp : IsTruncatedMorphism n p)
    (hf : IsIso (homMk (f.map (evalAtVertex s spaces.{u})))) :
    IsIso (homMk (p.map (evalAtVertex s spaces.{u}))) := by
  have hS := isInfinityTopos_spaces.{u}.connectivityAmbient
  obtain ⟨m, hm⟩ : ∃ m : ℕ, connectivityDegreeOfInt (n + 1) =
      ((m : WithTop ℕ) : WithBot (WithTop ℕ)) :=
    ⟨(n + 1).toNat, by rw [← connectivityDegreeOfInt_natCast, Int.toNat_of_nonneg (by omega)]⟩
  have hl' : IsNConnective (connectivityDegreeOfInt (n + 1))
      (l.map (evalAtVertex s spaces.{u})) := by
    rw [hm] at hl ⊢
    exact isNConnective_map_evalAtVertex s m hl
  refine hS.isIso_homMk_of_isNConnective_of_isTruncatedMorphism (n := n) ?_
    ((isTruncatedMorphism_functorSpaces_iff_forall (by omega) p).1 hp s)
  refine (hS.isNConnective_iff_comp ?_ hl').2 (isNConnective_of_isIso _ hf _)
  exact ((SSet.mapHomotopyCategory (evalAtVertex s spaces.{u})).map_comp _ _).symm.trans
    (congrArg (SSet.mapHomotopyCategory (evalAtVertex s spaces.{u})).map hlp)

private abbrev IsConeResolution
    (V : (functorSimplicialSet augmentedSimplicialObjectIndex.{u + 1} spaces.{u}) _⦋0⦌) : Prop :=
  IsColimitDiagram (simplicialObjectAugmentationIso.{u + 1}.hom ≫
    (SSet.functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u + 1} spaces.{u}).symm V)

omit [C.Quasicategory] in
private theorem post_app (T : C ⟶ spaces.{u}) (Y : AugmentedSimplicialObjectIn C) :
    (post T).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ C Y) =
      SSet.functionSpaceVertexEquiv _ spaces.{u} (Y ≫ T) :=
  SSet.functionSpaceVertexEquiv_post Y T

private theorem exists_cone_post (hC : IsStable C) (h : IsTStructure P Q)
    {T : C ⟶ spaces.{u}} (hT : IsLeftExact T) (hT' : LiftsPoints P T)
    {Y : AugmentedSimplicialObjectIn C}
    (hY : IsResolutionIn P (SSet.functionSpaceVertexEquiv _ C Y)) :
    ∃ (K : SSet.{u + 1}) (g : simplicialRightCone K ⟶
        functorSimplicialSet augmentedSimplicialObjectIndex.{u + 1} spaces.{u}) (k₀ : K _⦋0⦌),
      IsColimitDiagram g ∧
        colimitConeApex g = (post T).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ C Y) ∧
        (∀ k, ∃ E, IsResolutionIn P E ∧ (post T).app (op ⦋0⦌) E = coneValue g k) ∧
          IsConeResolution (coneValue g k₀) ∧ ∀ k, Nonempty (Edge k k₀) := by
  obtain ⟨W, hW⟩ := exists_isCechNerveOf_of_cospanLimits
    (IsStable.functorCategory augmentedSimplicialObjectIndex.{u + 1} hC).exists_isInfinityLimit
    (shiftEdge Y)
  obtain ⟨g, k₀, hg, hga, hgv, hg₀, hk₀⟩ :=
    (isSimplicialResolution_cech hC h hT hT' hY hW).exists_cone
  refine ⟨_, g, k₀, hg, hga.trans (congrArg ((post T).app (op ⦋0⦌)) hW.augmentation), fun k ↦ ?_,
    ?_, hk₀⟩
  · obtain ⟨n, hn⟩ := hgv k
    exact ⟨_, hY.of_isCechNerveOf hC h hW n, hn.symm⟩
  · have hz : coneValue g k₀ =
        SSet.functionSpaceVertexEquiv _ spaces.{u} (AugmentedSimplicialObjectIn.decalage (Y ≫ T)) :=
      hg₀.trans ((congrArg ((post T).app (op ⦋0⦌)) hW.app_vertex_zero).trans (post_app T _))
    rw [hz]
    unfold IsConeResolution
    rw [Equiv.symm_apply_apply, ← augmentedSimplicialObjectConeEquiv_apply]
    exact (AugmentedSimplicialObjectIn.isGeometricRealization_decalage (Y ≫ T)).2

/-- Let `T` be a left exact functor from a stable quasicategory with a t-structure `(P, Q)` to
spaces. Suppose that for each fiber sequence `a ⟶ x ⟶ b` with `a` in `P` each point of `T b` lifts
to `T x`. Then `T` preserves the geometric realizations of resolutions in `P`. -/
theorem IsResolutionIn.isSimplicialResolution_comp (hC : IsStable C) (h : IsTStructure P Q)
    {T : C ⟶ spaces.{u}} (hT : IsLeftExact T) (hT' : LiftsPoints P T)
    {Y : AugmentedSimplicialObjectIn C}
    (hY : IsResolutionIn P (SSet.functionSpaceVertexEquiv _ C Y)) :
    IsSimplicialResolution (Y ≫ T) := by
  have := small_augmentedSimplicialObjectIndex.{u}
  have : (simplexCategoryNerve.{u + 1}).Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{u + 1} SimplexCategory)).Quasicategory
  have : (simplexCategoryNerve.{u + 1}).op.Quasicategory := quasicategory_op
  have hX := isInfinityTopos_functorSimplicialSet_of_small
    (K := augmentedSimplicialObjectIndex.{u + 1}) isInfinityTopos_spaces.{u}
  obtain ⟨Z, κ, hZ, hκ⟩ := exists_colimit_comparison simplicialObjectAugmentationIso.{u + 1}.hom
    (fun d ↦ ToposShape.admitsSmallColimits_spaces d) ((post T).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv _ C Y))
  have htop : IsNConnective ⊤ κ := by
    refine isNConnective_top_of_exists_section hX κ fun n x l p hn hlp hl hp ↦ ?_
    have hp' := fun k ↦ isIso_map_evalAtVertex_right _ hlp hn hl hp (hκ k)
    have hpZ (V) (hV : IsConeResolution V) : IsEquivalenceOnMaps V p :=
      isEquivalenceOnMaps_of_isColimitDiagram _ hV p hp'
    have hpV : IsEquivalenceOnMaps ((post T).app (op ⦋0⦌)
        (SSet.functionSpaceVertexEquiv _ C Y)) p := by
      refine isEquivalenceOnMaps_of_colimits
        (fun V ↦ ∃ E, IsResolutionIn P E ∧ (post T).app (op ⦋0⦌) E = V) IsConeResolution
          (isCartesianFibration_arrowTarget_iff_cospanLimits.1
            hX.connectivityAmbient.isCartesianFibration) ?_ (n + 2).toNat p ?_ hpZ _ ⟨_, hY, rfl⟩
      · rintro _ ⟨E, hE, rfl⟩
        obtain ⟨E, rfl⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective E
        exact exists_cone_post hC h hT hT' hE
      · rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel_right]
    obtain ⟨s, hs⟩ := hpV.bijective.2 (𝟙 _)
    refine ⟨s, hs, (hpZ Z hZ).bijective.1 ?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans
      ((Category.comp_id _).trans hlp.symm))
  have hi := isIso_homMk_of_isNConnective_top htop
  obtain ⟨Z, rfl⟩ := (SSet.functionSpaceVertexEquiv _ spaces.{u}).surjective Z
  rw [Equiv.symm_apply_apply, ← augmentedSimplicialObjectConeEquiv_apply] at hZ
  refine IsSimplicialResolution.of_areHomotopic (V := Z) hZ ?_
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, ← post_app]
  exact ⟨asIso (homMk κ)⟩

end HigherAlgebra.Stable
