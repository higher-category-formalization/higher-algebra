module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.Cofibrations
public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.FlatSimplexMaps
public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.IntermediatePattern
public import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyne
public import HigherAlgebra.Quasicategory.DiscreteCommaLimits
public import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import HigherAlgebra.Fibrations.CocartesianSections
import HigherAlgebra.Fibrations.EdgeHomotopies
import HigherAlgebra.Fibrations.OuterHornFace
import HigherAlgebra.Quasicategory.DiscreteCone
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitBoundary
import HigherAlgebra.Quasicategory.RelativeLimitFinality
import HigherAlgebra.Quasicategory.RelativeLimitRestriction
import HigherAlgebra.SimplicialSet.StandardSimplexVertices
import HigherToposTheory.Chapter1.SimplicialJoinEdges
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.CovariantModelStructure
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.OvercategoryOuterHornExtension
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.ProductSimplexTests
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.SectionHomotopies
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter3.LeftConeCartesianRestriction
import HigherToposTheory.Chapter3.MappingRightFibration
import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.PointwiseKanExtensionPositiveSuccessor
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.OvercategoryRelativeLeftFibration
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.Limits.Comma

-- Use the private marking, triangle, and interval lemmas from the existing proofs.
import all HigherAlgebra.Localization.CocartesianFibration
import all HigherAlgebra.MarkedSimplicialSet.PatternBaseChange
import all HigherAlgebra.MarkedSimplicialSet.PatternLifting
import all HigherAlgebra.Quasicategory.FinalContraction
-- The sharp right anodyne pullback lemma is private.
import all HigherToposTheory.Chapter3.MarkedAnodyneLeftBaseChange
-- The relative Kan extension argument uses the private joined-cell calculations,
-- the degenerate successor step, and the vertex and cone comparisons under opposition.
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter4.PointwiseKanExtensionAssembly
import all HigherToposTheory.Chapter4.PointwiseKanExtensionFiltration
import all HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import all HigherToposTheory.Chapter4.RelativeInitialProductBoundary
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
-- Use the private cylinder endpoint family, skeletal lifting test, and cut
-- decomposition of simplices of a join.
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import all LeanFormalizations.Quasicategories.ProductBoundaryFirstVertex
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import all LeanFormalizations.Quasicategories.SimplicialJoinRecognition

/-!
# Quillen adjunctions for marked correspondences

For a correspondence `C ← K → C'` as in HA B.4.2, the composite of pullback
and postcomposition is left Quillen. The main theorem is
`isQuillenAdjunction_correspondence`. The proof reduces the assertion to
preservation of fibrant objects by the explicit right adjoint. Pullback
to `K` supplies `IntermediateFiberedData` by B.2.9. We verify the six
conditions of B.0.19 for the marked pushforward to `C`.

* For inner fibrancy, the simplex test of HTT 3.2.2.8 gives the passage from
  products of standard simplices to arbitrary prisms in B.3.14. Adjunction
  reduces the inner anodyne case to the prism inclusions of HTT 2.3.2.1.
* For edges and triangles, interval extension produces the marked lifts.
  A deformation of the pullback of a first outer horn detects the
  coCartesian edges needed in B.4.11.
* For the cones, a coCartesian section through an apex object determines
  a left anodyne map into the outgoing comma category. This gives the
  pointwise extensions of B.4.12(2). To prove B.4.12(1), we adapt the
  pointwise Kan extension filtration of HTT 4.3.2.13 to keep the joined
  boundary fixed. Together these give the two hypotheses of the section
  criterion of B.0.26.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory SSet MonoidalCategory
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd whiskerLeft_fst
  whiskerLeft_snd whiskerRight_fst whiskerRight_snd)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

noncomputable section

/-! ### Flat base change and inner fibrancy -/

private theorem isPullback_product_fst {K L : SSet.{u}} (v : L ⟶ K) (D : SSet.{u}) :
    IsPullback (v ▷ D) (fst L D) (fst K D) v := by
  apply IsPullback.mk' (whiskerRight_fst v D)
  · intro U f g h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · exact h₂
    · simpa only [Category.assoc, whiskerRight_snd] using congrArg (· ≫ snd K D) h₁
  · intro U f g h
    refine ⟨lift g (f ≫ snd K D), ?_, lift_fst _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, h]
    · rw [Category.assoc, whiskerRight_snd, lift_snd]

private theorem isPullback_product_snd (K : SSet.{u}) {A B : SSet.{u}} (i : A ⟶ B) :
    IsPullback (K ◁ i) (snd K A) (snd K B) i := by
  apply IsPullback.mk' (whiskerLeft_snd K i)
  · intro U f g h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, whiskerLeft_fst] using congrArg (· ≫ fst K B) h₁
    · exact h₂
  · intro U f g h
    refine ⟨lift (f ≫ fst K B) g, ?_, lift_snd _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd, h]

/-- Pulling back the middle horn in the second coordinate gives a categorical equivalence. -/
private theorem categoricalEquivalences_prismSide {X Y K : SSet.{u}}
    (q : Y ⟶ K ⊗ Δ[2]) (hq : innerFibrations q) (hflat : IsFlat q)
    {r : X ⟶ Y} {s : X ⟶ Λ[2, 1]}
    (sq : IsPullback r s (q ≫ snd K Δ[2]) (horn 2 1).ι) :
    categoricalEquivalences r := by
  let b := q ≫ fst K Δ[2]
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences r).1
  apply categoricalEquivalence_of_baseChangeMap_simplex_tests r b
  intro n v
  let p : pullback b v ⟶ Δ[n] ⊗ Δ[2] :=
    lift (pullback.snd b v) (pullback.fst b v ≫ q ≫ snd K Δ[2])
  have pb : IsPullback (pullback.fst b v) p q (v ▷ Δ[2]) := by
    refine IsPullback.of_bot ?_ ?_ (isPullback_product_fst v Δ[2])
    · rw [show p ≫ fst Δ[n] Δ[2] = pullback.snd b v from lift_fst _ _]
      exact IsPullback.of_hasPullback b v
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, whiskerRight_fst, ← Category.assoc p,
          show p ≫ fst Δ[n] Δ[2] = pullback.snd b v from lift_fst _ _]
        exact pullback.condition
      · rw [Category.assoc, Category.assoc, whiskerRight_snd]
        exact (lift_snd _ _).symm
  have h := isFlat_comp_prod_snd_stdSimplex p (innerFibrations.of_isPullback pb hq)
    (hflat.of_isPullback pb)
  have he := (isFlatOverTriangle_id_iff_pullback_fst _).1 (h (𝟙 _))
  have outer := (isPullback_baseChangeMap (r := r) (q := b) rfl v).flip.paste_vert sq
  rw [← show p ≫ snd Δ[n] Δ[2] = pullback.fst b v ≫ q ≫ snd K Δ[2] from lift_snd _ _] at outer
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  rw [← outer.isoPullback_hom_fst]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) he

private theorem categoricalEquivalences_overPullback_prismSide {X C K : SSet.{u}}
    (π : X ⟶ C) (hπ : innerFibrations π) (hflat : IsFlat π)
    {u : K ⊗ Λ[2, 1] ⟶ C} {v : K ⊗ Δ[2] ⟶ C} (f : Over.mk u ⟶ Over.mk v)
    (hf : f.left = K ◁ (horn 2 1).ι) :
    categoricalEquivalences ((Over.pullback π).map f).left := by
  have hsq : IsPullback ((Over.pullback π).map f).left (pullback.fst u π)
      (pullback.fst v π) f.left := isPullback_overPullbackMap π f
  rw [hf] at hsq
  have pb := (IsPullback.of_hasPullback v π).flip
  exact categoricalEquivalences_prismSide _ (innerFibrations.of_isPullback pb hπ)
    (hflat.of_isPullback pb) (hsq.paste_vert (isPullback_product_snd K _))

/-- The relative prism test follows from the two absolute prism tests by cobase
change along a monomorphism and cancellation. -/
private theorem categoricalEquivalences_innerPrism {X C : SSet.{u}}
    (π : X ⟶ C) (hπ : innerFibrations π) (hflat : IsFlat π)
    (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ C) :
    categoricalEquivalences ((Over.pullback π).map
      (Over.homMk (innerPrism n).ι rfl : Over.mk ((innerPrism n).ι ≫ σ) ⟶ Over.mk σ)).left := by
  let S := boundary.{u} n
  let T := horn.{u} 2 1
  let i : Over.mk ((innerPrism n).ι ≫ σ) ⟶ Over.mk σ := Over.homMk (innerPrism n).ι rfl
  let a := Subcomplex.unionProd.ι₁ S T
  let b := Subcomplex.unionProd.ι₂ S T
  let j : Over.mk (a ≫ i.left ≫ σ) ⟶ Over.mk ((innerPrism n).ι ≫ σ) := Over.homMk a rfl
  let k : Over.mk (b ≫ i.left ≫ σ) ⟶ Over.mk ((innerPrism n).ι ≫ σ) := Over.homMk b rfl
  let f : Over.mk ((S.ι ▷ (T : SSet.{u})) ≫ a ≫ i.left ≫ σ) ⟶ Over.mk (a ≫ i.left ≫ σ) :=
    Over.homMk (S.ι ▷ (T : SSet.{u})) rfl
  let g : Over.mk ((S.ι ▷ (T : SSet.{u})) ≫ a ≫ i.left ≫ σ) ⟶ Over.mk (b ≫ i.left ≫ σ) :=
    Over.homMk ((S : SSet.{u}) ◁ T.ι) (by
      simp only [Over.mk_hom, ← Category.assoc]
      rw [(Subcomplex.unionProd.isPushout S T).w])
  have po : IsPushout f g j k := by
    apply IsPushout.of_map_of_faithful (Over.forget C)
    exact Subcomplex.unionProd.isPushout S T
  let F := Over.pullback π ⋙ Over.forget X
  let : (Over.pullback π).IsLeftAdjoint := ⟨_, ⟨ssetPullbackPushforwardAdj π⟩⟩
  have : Mono f.left := (MorphismProperty.monomorphisms SSet.{u}).of_isPullback
    (isPullback_product_fst S.ι (T : SSet.{u})).flip (inferInstance : Mono S.ι)
  have : Mono f := Over.mono_of_mono_left f
  have : Mono (F.map f) := Over.mono_left_of_mono ((Over.pullback π).map f)
  have hj : categoricalEquivalences (F.map j) :=
    categoricalEquivalences_of_isPushout_of_mono (po.map F).flip
      (categoricalEquivalences_overPullback_prismSide π hπ hflat g rfl)
  apply categoricalEquivalences.of_precomp (F.map j) (F.map i) hj
  rw [← F.map_comp]
  exact categoricalEquivalences_overPullback_prismSide π hπ hflat (j ≫ i)
    (Subcomplex.unionProd.ι₁_ι S T)

/-- Pushing a categorical fibration along a flat inner fibration produces an inner fibration. -/
theorem innerFibrations_ssetPushforward_of_isFlat {X C : SSet.{u}}
    (π : X ⟶ C) (hπ : innerFibrations π) (hflat : IsFlat π)
    {A B : Over X} (f : A ⟶ B) (hf : categoricalFibrations f.left) :
    innerFibrations ((ssetPushforward π).map f).left := by
  rw [← innerFibration_iff, innerFibration_iff_innerPrism]
  intro n
  apply hasLiftingProperty_left_of_forall_over
  intro σ
  let i : Over.mk ((innerPrism n).ι ≫ σ) ⟶ Over.mk σ := Over.homMk (innerPrism n).ι rfl
  apply ((ssetPullbackPushforwardAdj π).hasLiftingProperty_iff i f).1
  have : Mono i.left := inferInstanceAs (Mono (innerPrism n).ι)
  have : Mono i := Over.mono_of_mono_left i
  have : HasLiftingProperty ((Over.pullback π).map i).left f.left :=
    hf _ ⟨Over.mono_left_of_mono _, categoricalEquivalences_innerPrism π hπ hflat n σ⟩
  exact HasLiftingProperty.over _ _

/-- HA B.3.14. Pullback along a flat inner fibration takes inner anodyne maps
to categorical equivalences. -/
theorem categoricalEquivalences_overPullback_of_innerAnodyne_of_isFlat {X C : SSet.{u}}
    (π : X ⟶ C) (hπ : innerFibrations π) (hflat : IsFlat π)
    {A B : Over C} (i : A ⟶ B) (hi : innerAnodyneExtensions i.left) :
    categoricalEquivalences ((Over.pullback π).map i).left := by
  let := joyalModelCategory.{u}
  rw [← joyalModelCategory_classes.{u}.2.1]
  apply trivialCofibrations_sub_weakEquivalences
  rw [← fibrations_llp, joyalModelCategory_classes.{u}.2.2]
  intro U V p hp
  apply hasLiftingProperty_overPullback_of_pushforward π i p
  intro v
  exact hi _ (innerFibrations_ssetPushforward_of_isFlat π hπ hflat _
    (categoricalFibrations.of_isPullback (IsPullback.of_hasPullback p v) hp))

/-- HA B.3.15. Factor first the map to the base and then the comparison
by inner anodyne maps, leaving a pullback comparison of quasicategories. -/
theorem categoricalEquivalences_overPullback_of_isFlat {X C : SSet.{u}} [C.Quasicategory]
    (π : X ⟶ C) (hπ : categoricalFibrations π) (hflat : IsFlat π)
    {A B : Over C} (i : A ⟶ B) (hi : categoricalEquivalences i.left) :
    categoricalEquivalences ((Over.pullback π).map i).left := by
  have hπ' := categoricalFibrations_le_quasicategoryIsofibrations _ hπ
  have hp := (innerFibration_iff _).1 ((quasicategoryIsofibrations_iff _).1 hπ').1
  let F := Over.pullback π ⋙ Over.forget X
  obtain ⟨B', j, q, hjq, hj, hq⟩ := exists_innerAnodyne_innerFibration_factorization B.hom
  let j' : B ⟶ Over.mk q := Over.homMk j hjq
  have hFj : categoricalEquivalences (F.map j') :=
    categoricalEquivalences_overPullback_of_innerAnodyne_of_isFlat π hp hflat j' hj
  apply categoricalEquivalences.of_postcomp (F.map i) (F.map j') hFj
  rw [← F.map_comp]
  obtain ⟨A', k, r, hkr, hk, hr⟩ := exists_innerAnodyne_innerFibration_factorization (i.left ≫ j)
  let k' : A ⟶ Over.mk (r ≫ q) :=
    Over.homMk k (by
      change k ≫ r ≫ q = A.hom
      rw [← Category.assoc, hkr, Category.assoc, hjq, Over.w])
  let r' : Over.mk (r ≫ q) ⟶ Over.mk q := Over.homMk r rfl
  have heq : i ≫ j' = k' ≫ r' := Over.OverMorphism.ext hkr.symm
  rw [heq, F.map_comp]
  apply categoricalEquivalences.comp_mem
  · exact categoricalEquivalences_overPullback_of_innerAnodyne_of_isFlat π hp hflat k' hk
  have hrc : categoricalEquivalences r := by
    apply categoricalEquivalences.of_precomp k r
      (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hk).categoricalEquivalences
    rw [hkr]
    exact categoricalEquivalences.comp_mem _ _ hi
      (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hj).categoricalEquivalences
  have : InnerFibration q := (innerFibration_iff _).2 hq
  have : B'.Quasicategory := quasicategory_of_innerFibration q
  have : InnerFibration r := (innerFibration_iff _).2 hr
  have : A'.Quasicategory := quasicategory_of_innerFibration r
  refine categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback (r ≫ q) π)
    (IsPullback.of_hasPullback q π) hπ' hπ' ?_ ?_ hrc
    (categoricalEquivalences.id_mem C) (categoricalEquivalences.id_mem X) ?_ ?_
  · exact Category.comp_id _
  · simp
  · simp [F, r', Over.pullback_map_left]
  · simp [F, r', Over.pullback_map_left]

/-- HA B.4.5. Simplicial pushforward along a flat categorical fibration
between quasicategories preserves categorical fibrations. -/
theorem categoricalFibrations_ssetPushforward_of_isFlat {X C : SSet.{u}} [C.Quasicategory]
    (π : X ⟶ C) (hπ : categoricalFibrations π) (hflat : IsFlat π)
    {A B : Over X} (f : A ⟶ B) (hf : categoricalFibrations f.left) :
    categoricalFibrations ((ssetPushforward π).map f).left := by
  intro U V i hi
  apply hasLiftingProperty_left_of_forall_over
  intro v
  let j : Over.mk (i ≫ v) ⟶ Over.mk v := Over.homMk i rfl
  apply ((ssetPullbackPushforwardAdj π).hasLiftingProperty_iff j f).1
  have : Mono j.left := hi.1
  have : Mono j := Over.mono_of_mono_left j
  have : HasLiftingProperty ((Over.pullback π).map j).left f.left :=
    hf _ ⟨Over.mono_left_of_mono _, categoricalEquivalences_overPullback_of_isFlat π hπ hflat j hi.2⟩
  exact HasLiftingProperty.over _ _

/-- Object form of B.4.5, using preservation of terminal objects by the right adjoint. -/
theorem categoricalFibrations_ssetPushforwardProj {X C : SSet.{u}} [C.Quasicategory]
    (π : X ⟶ C) (hπ : categoricalFibrations π) (hflat : IsFlat π)
    (A : Over X) (hA : categoricalFibrations A.hom) :
    categoricalFibrations (ssetPushforwardProj π A) := by
  let : (ssetPushforward π).IsRightAdjoint := ⟨_, ⟨ssetPullbackPushforwardAdj π⟩⟩
  let e := ((Over.mkIdTerminal (X := X)).isTerminalObj (ssetPushforward π)).uniqueUpToIso
    (Over.mkIdTerminal (X := C))
  let f : A ⟶ Over.mk (𝟙 X) := Over.homMk A.hom (Category.comp_id _)
  have hf := categoricalFibrations_ssetPushforward_of_isFlat π hπ hflat f hA
  have hg : categoricalFibrations e.hom.left :=
    categoricalFibrations.of_isIso ((Over.forget C).map e.hom)
  have hw := Over.w ((ssetPushforward π).map f ≫ e.hom)
  change (((ssetPushforward π).map f).left ≫ e.hom.left) ≫ 𝟙 C = ssetPushforwardProj π A at hw
  have h : ((ssetPushforward π).map f).left ≫ e.hom.left = ssetPushforwardProj π A :=
    (Category.comp_id _).symm.trans hw
  exact h ▸ categoricalFibrations.comp_mem _ _ hf hg

/-- The underlying simplicial set of the marked pushforward is the full subcomplex
on the vertices which preserve marked edges in the fiber. -/
theorem markedPushforwardSubcomplex_eq_fullSubcategory
    {K C : HigherToposTheory.MarkedSSet.{u}} (π : K ⟶ C) (A : Over K) :
    markedPushforwardSubcomplex π A =
      fullSubcategory (ssetPushforwardObj π.hom (Over.mk A.hom.hom))
        (fun v ↦ IsMarkedPushforwardSimplex π A (n := ⦋0⦌) (SSet.HomotopyCategory.objEquiv v)) := by
  ext d x
  constructor
  · intro hx v
    exact IsMarkedPushforwardSimplex.restrict v hx
  · intro hx i e he hmark
    have hi : IsMarkedPushforwardSimplex π A
        (x.restrict (SimplexCategory.const ⦋0⦌ d.unop i)) :=
      hx (SimplexCategory.const ⦋0⦌ d.unop i)
    refine hi 0 e ?_ hmark
    change C.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      (C.obj.map (SimplexCategory.const ⦋0⦌ d.unop i).op x.base) = _
    rw [← sset_map_comp_apply, ← op_comp]
    exact he

/-- The first fibrancy condition for the marked pushforward in B.4.1. -/
theorem innerFibrations_markedPushforward {K C : HigherToposTheory.MarkedSSet.{u}}
    [C.obj.Quasicategory] (π : K ⟶ C) (hπ : categoricalFibrations π.hom) (hflat : IsFlat π.hom)
    (A : Over K) (hA : categoricalFibrations A.hom.hom) :
    innerFibrations (markedPushforwardProj π A).hom := by
  have hq := categoricalFibrations_ssetPushforwardProj π.hom hπ hflat (Over.mk A.hom.hom) hA
  have hi := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _ hq)).1
  refine innerFibrations.comp_mem (markedPushforwardSubcomplex π A).ι _ ?_
    ((innerFibration_iff _).1 hi)
  rw [markedPushforwardSubcomplex_eq_fullSubcategory]
  exact (innerFibration_iff _).1 (innerFibration_fullSubcategory_ι _)

/-! ### Markings and transport along an interval -/

/-- Condition (7) applied to a triangle with constant first edge. -/
theorem marked_of_locallyCartesian {C K : MarkedSSet.{u}} [C.obj.Quasicategory] (π : K ⟶ C)
    (h7 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      IsLocallyCartesianEdge π.hom (stdSimplex.δ 0 ≫ σ) →
      (stdSimplex.δ 0 ≫ σ) ≫ π.hom ∈ C.marked →
      IsEquivalenceEdge ((stdSimplex.δ 2 ≫ σ) ≫ π.hom) →
      (stdSimplex.δ 2 ≫ σ ∈ K.marked ↔ stdSimplex.δ 1 ≫ σ ∈ K.marked))
    {e : (Δ[1] : SSet.{u}) ⟶ K.obj} (he : IsLocallyCartesianEdge π.hom e)
    (hm : e ≫ π.hom ∈ C.marked) : e ∈ K.marked := by
  have h := h7 (stdSimplex.σ 0 ≫ e)
  rw [← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp,
    ← Category.assoc (stdSimplex.δ 2), stdSimplex_δ_two_comp_σ_zero,
    ← Category.assoc (stdSimplex.δ 1), stdSimplex_δ_one_comp_σ_zero, Category.id_comp,
    stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.const_comp, SSet.const_comp] at h
  exact (h he hm (isEquivalenceEdge_const _)).1 (K.const_mem _)

/-- Condition (8) applied to a triangle with constant last edge. -/
theorem marked_of_cocartesian_over_cone {C K : MarkedSSet.{u}} (π : K ⟶ C)
    {B : SSet.{u}} [B.Quasicategory] (d : B ⟶ C.obj)
    (h8 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ pullback π.hom d,
      IsCocartesianEdge (pullback.snd π.hom d) (stdSimplex.δ 2 ≫ σ) →
      IsEquivalenceEdge ((stdSimplex.δ 0 ≫ σ) ≫ pullback.snd π.hom d) →
      ((stdSimplex.δ 0 ≫ σ) ≫ pullback.fst π.hom d ∈ K.marked ↔
        (stdSimplex.δ 1 ≫ σ) ≫ pullback.fst π.hom d ∈ K.marked))
    {e : (Δ[1] : SSet.{u}) ⟶ pullback π.hom d}
    (he : IsCocartesianEdge (pullback.snd π.hom d) e) :
    e ≫ pullback.fst π.hom d ∈ K.marked := by
  have h := h8 (stdSimplex.σ 1 ≫ e)
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
  have h₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ.{u} (0 : Fin 2) :=
    stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl
  have hx : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ e =
      SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
    rw [← Category.assoc, h₀, Category.assoc, stdSimplex.δ_zero_eq_const,
      SSet.const_comp, SSet.comp_const]
  rw [← Category.assoc, h₂, Category.id_comp, hx, SSet.const_comp, SSet.const_comp,
    ← Category.assoc (stdSimplex.δ 1), h₁, Category.id_comp] at h
  exact (h he (isEquivalenceEdge_const _)).1 (K.const_mem _)

/-- A triangle over an interval tests preservation of the marks on its last and long
edges whenever the first edge is carried to a mark. -/
private theorem marked_last_iff_long_over {C K : MarkedSSet.{u}}
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} (π : K ⟶ C)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ C.obj.degenerate 2 → σ ∈ T)
    {X : MarkedSSetOver K.obj} (hX : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T} X)
    {e : (Δ[1] : SSet.{u}) ⟶ C.obj} {Y : SSet.{u}}
    {b : Y ⟶ K.obj} {p : Y ⟶ Δ[1]} (sq : IsPullback b p π.hom e)
    {F : Y ⟶ X.left.obj} (hF : F ≫ X.hom.hom = b) (τ : (Δ[2] : SSet.{u}) ⟶ Y)
    (hm : ∀ i : Fin 3, (stdSimplex.δ i ≫ τ) ≫ b ∈ K.marked)
    (h₂ : (stdSimplex.δ 2 ≫ τ) ≫ F ∈ X.left.marked) :
    (stdSimplex.δ 0 ≫ τ) ≫ F ∈ X.left.marked ↔ (stdSimplex.δ 1 ≫ τ) ≫ F ∈ X.left.marked := by
  simp only [Category.assoc] at h₂ ⊢
  refine HigherAlgebra.marked_last_iff_long hX (τ ≫ F) ?_ ?_ h₂
  · change ((τ ≫ F) ≫ X.hom.hom) ≫ π.hom ∈ T
    rw [Category.assoc τ F, hF, Category.assoc, sq.w, ← Category.assoc]
    exact HigherAlgebra.comp_mem_of_edge hT e _
  · rw [Category.assoc, hF]
    exact HigherAlgebra.marked_of_sides (X := K) (τ ≫ b) (fun i ↦ by
      rw [← Category.assoc]
      exact hm i)

/-- The marking propagation in the proof of HA B.4.1. A section over the inverse
image of a marked edge preserves all marks if it preserves the marks over the
initial vertex and sends Cartesian lifts of the edge to marked edges. -/
theorem marked_of_cartesian_on_initial {C K : MarkedSSet.{u}} [C.obj.Quasicategory]
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} (π : K ⟶ C)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ C.obj.degenerate 2 → σ ∈ T)
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      stdSimplex.δ 2 ≫ σ ∈ K.marked → stdSimplex.δ 0 ≫ σ ∈ K.marked →
        stdSimplex.δ 1 ≫ σ ∈ K.marked)
    (h7 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      IsLocallyCartesianEdge π.hom (stdSimplex.δ 0 ≫ σ) →
      (stdSimplex.δ 0 ≫ σ) ≫ π.hom ∈ C.marked →
      IsEquivalenceEdge ((stdSimplex.δ 2 ≫ σ) ≫ π.hom) →
      (stdSimplex.δ 2 ≫ σ ∈ K.marked ↔ stdSimplex.δ 1 ≫ σ ∈ K.marked))
    {X : MarkedSSetOver K.obj} (hX : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T} X)
    {e : (Δ[1] : SSet.{u}) ⟶ C.obj} (he : e ∈ C.marked) {Y : SSet.{u}}
    {b : Y ⟶ K.obj} {p : Y ⟶ Δ[1]} (sq : IsPullback b p π.hom e)
    (hp : IsCartesianFibration p) {F : Y ⟶ X.left.obj} (hF : F ≫ X.hom.hom = b)
    (hzero : ∀ a : (Δ[1] : SSet.{u}) ⟶ Y,
      a ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm 0) →
      a ≫ b ∈ K.marked → a ≫ F ∈ X.left.marked)
    (hcart : ∀ a : (Δ[1] : SSet.{u}) ⟶ Y, a ≫ p = 𝟙 _ →
      IsCartesianEdge p a → a ≫ F ∈ X.left.marked)
    (a : (Δ[1] : SSet.{u}) ⟶ Y) (ha : a ≫ b ∈ K.marked) : a ≫ F ∈ X.left.marked := by
  have hLift (y : (Δ[0] : SSet.{u}) ⟶ Y) (hy : y ≫ p = stdSimplex.δ 0 ≫ 𝟙 Δ[1]) :
      ∃ c : Δ[1] ⟶ Y, stdSimplex.δ 0 ≫ c = y ∧ c ≫ p = 𝟙 _ ∧
        IsCartesianEdge p c ∧ c ≫ b ∈ K.marked ∧ c ≫ F ∈ X.left.marked := by
    obtain ⟨c, hc, hcp, hcc⟩ := hp.2 _ y hy
    have hl := (isLocallyCartesianEdge_iff_of_isPullback sq c).1 hcc.isLocallyCartesianEdge
    have hce : (c ≫ b) ≫ π.hom = e := by
      rw [Category.assoc, sq.w, ← Category.assoc, hcp, Category.id_comp]
    exact ⟨c, hc, hcp, hcc, marked_of_locallyCartesian π h7 hl (hce.symm ▸ he), hcart c hcp hcc⟩
  -- Factor a crossing edge as an initial-fiber edge followed by a Cartesian edge.
  have hcross (d : (Δ[1] : SSet.{u}) ⟶ Y) (hd : d ≫ b ∈ K.marked) (hdp : d ≫ p = 𝟙 _) :
      d ≫ F ∈ X.left.marked := by
    obtain ⟨c, hc, hcp, hcc, hcb, hcF⟩ :=
      hLift (stdSimplex.δ 0 ≫ d) (by rw [Category.assoc, hdp])
    obtain ⟨τ, h₀, h₁, hτ⟩ := hcc.exists_triangle d hc.symm (stdSimplex.σ 0)
      (by rw [stdSimplex_δ_zero_comp_σ_zero, hcp]) (by rw [stdSimplex_δ_one_comp_σ_zero, hdp])
    have h₂p : (stdSimplex.δ (2 : Fin 3) ≫ τ) ≫ p =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [Category.assoc, hτ, stdSimplex_δ_two_comp_σ_zero,
        stdSimplex.δ_one_eq_const, SSet.comp_const]
    have h₂b : (stdSimplex.δ (2 : Fin 3) ≫ τ) ≫ b ∈ K.marked := by
      have h := h7 (τ ≫ b)
      simp only [← Category.assoc, h₀, h₁] at h
      apply (h ((isLocallyCartesianEdge_iff_of_isPullback sq c).1 hcc.isLocallyCartesianEdge)
        (by rw [Category.assoc, sq.w, ← Category.assoc, hcp, Category.id_comp]; exact he) ?_).2 hd
      rw [Category.assoc _ b, sq.w, ← Category.assoc, h₂p, SSet.const_comp]
      exact isEquivalenceEdge_const _
    have hm : ∀ i : Fin 3, (stdSimplex.δ i ≫ τ) ≫ b ∈ K.marked := by
      intro i
      fin_cases i
      · exact h₀.symm ▸ hcb
      · exact h₁.symm ▸ hd
      · exact h₂b
    have h := marked_last_iff_long_over π hT hX sq hF τ hm (hzero _ h₂p h₂b)
    rw [h₀, h₁] at h
    exact h.1 hcF
  rcases endomorphism_stdSimplex_one (a ≫ p) with hap | ⟨x, hap⟩
  · exact hcross a ha hap
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  · exact hzero a hap ha
  -- Precompose a last-fiber edge with a Cartesian lift and cancel the marked first edge.
  obtain ⟨c, hc, hcp, _, hcb, hcF⟩ := hLift (stdSimplex.δ 1 ≫ a) (by
    rw [Category.assoc, hap, SSet.comp_const, Category.comp_id, stdSimplex.δ_zero_eq_const]
    rfl)
  have : InnerFibration p := hp.innerFibration
  obtain ⟨τ, h₂, h₀, hτ⟩ := HigherAlgebra.Localization.exists_triangle_of_innerFibration
    p hc (stdSimplex.σ 1)
    (by rw [hcp]; exact stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2)))
    (by
      have h₀ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ.{u} (0 : Fin 2) :=
        stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl
      rw [hap, h₀, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rfl)
  have h₁p : (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ p = 𝟙 _ := by
    rw [Category.assoc, hτ]
    exact stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
  have h₁b : (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ b ∈ K.marked := by
    rw [Category.assoc]
    apply hcomp
    · rw [← Category.assoc, h₂]; exact hcb
    · rw [← Category.assoc, h₀]; exact ha
  have hm : ∀ i : Fin 3, (stdSimplex.δ i ≫ τ) ≫ b ∈ K.marked := by
    intro i
    fin_cases i
    · exact h₀.symm ▸ ha
    · exact h₁b
    · exact h₂.symm ▸ hcb
  have h := marked_last_iff_long_over π hT hX sq hF τ hm (by rw [h₂]; exact hcF)
  rw [h₀] at h
  exact h.2 (hcross _ h₁b h₁p)

/-- A section of the simplicial pushforward lifts to a marked section exactly when
its transpose preserves the intersection marking on the pullback. The source
marking can vary without changing the underlying transpose. -/
theorem markedPushforwardTranspose_iff {C K A : MarkedSSet.{u}} (π : K ⟶ C)
    (X : Over K) (a : A ⟶ C)
    (F : (Over.pullback π.hom).obj (Over.mk a.hom) ⟶ Over.mk X.hom.hom) :
    (∃ f : A ⟶ markedPushforwardObj π X,
      f.hom ≫ (markedPushforwardSubcomplex π X).ι =
        (ssetPushforwardHomEquiv π.hom (Over.mk a.hom) (Over.mk X.hom.hom) F).left) ↔
    (∀ u : (Δ[1] : SSet.{u}) ⟶ pullback a.hom π.hom,
      u ≫ pullback.fst a.hom π.hom ∈ A.marked →
      u ≫ pullback.snd a.hom π.hom ∈ K.marked → u ≫ F.left ∈ X.left.marked) := by
  let E := ssetPushforwardHomEquiv π.hom (Over.mk a.hom) (Over.mk X.hom.hom)
  let i := markedPullbackUnderlyingIso a π
  constructor
  · rintro ⟨f, hf⟩ u hu₁ hu₂
    let g : Over.mk a ⟶ (markedPushforward π).obj X :=
      Over.homMk f (by
        apply MarkedSSet.hom_ext
        change f.hom ≫ (markedPushforwardSubcomplex π X).ι ≫
          ssetPushforwardProj π.hom (Over.mk X.hom.hom) = a.hom
        erw [← Category.assoc, hf]
        exact Over.w (E F))
    have hg : forgetPushforwardHom g = E F := Over.OverMorphism.ext hf
    have hm : u ≫ i.inv ∈ (pullback a π).marked := by
      rw [MarkedSSet.mem_marked_iff_of_isPullback (IsPullback.of_hasPullback a π),
        Category.assoc, Category.assoc, markedPullbackUnderlyingIso_inv_fst,
        markedPullbackUnderlyingIso_inv_snd]
      exact ⟨hu₁, hu₂⟩
    have h := (markedPushforwardInvFun π (Over.mk a) X g).left.map_mem hm
    change (u ≫ i.inv) ≫ i.hom ≫ (E.symm (forgetPushforwardHom g)).left ∈ X.left.marked at h
    rwa [hg, Equiv.symm_apply_apply, Category.assoc, Iso.inv_hom_id_assoc] at h
  · intro h
    let f : pullback a π ⟶ X.left :=
      ⟨i.hom ≫ F.left, fun {u} hu ↦ by
        rw [MarkedSSet.mem_marked_iff_of_isPullback (IsPullback.of_hasPullback a π)] at hu
        rw [← Category.assoc]
        exact h _ (by rw [Category.assoc, markedPullbackUnderlyingIso_hom_fst]; exact hu.1)
          (by rw [Category.assoc, markedPullbackUnderlyingIso_hom_snd]; exact hu.2)⟩
    let g : (Over.pullback π).obj (Over.mk a) ⟶ X :=
      Over.homMk f (by
        apply MarkedSSet.hom_ext
        change (i.hom ≫ F.left) ≫ X.hom.hom = (pullback.snd a π).hom
        rw [Category.assoc, show F.left ≫ X.hom.hom = pullback.snd a.hom π.hom from Over.w F,
          markedPullbackUnderlyingIso_hom_snd])
    have hg : forgetPullbackHom g = F :=
      Over.OverMorphism.ext (Iso.inv_hom_id_assoc i F.left)
    refine ⟨(markedPushforwardToFun π (Over.mk a) X g).left, ?_⟩
    exact (Subcomplex.lift_ι (markedPushforwardToSSet g) (markedPushforwardToSSet_range g)).trans
      (congrArg (fun k ↦ (E k).left) hg)

/-- Restrict the transpose to the initial fiber. A marked source vertex is
enough to control all marked vertical edges there. -/
private theorem markedPushforwardTranspose_initial {C K : MarkedSSet.{u}} (π : K ⟶ C)
    (X : Over K) (e : (Δ[1] : SSet.{u}) ⟶ C.obj)
    (F : (Over.pullback π.hom).obj (Over.mk e) ⟶ Over.mk X.hom.hom)
    (x : (Δ[0] : SSet.{u}) ⟶ (markedPushforwardObj π X).obj)
    (hx : x ≫ (markedPushforwardSubcomplex π X).ι = stdSimplex.δ 1 ≫
      (ssetPushforwardHomEquiv π.hom (Over.mk e) (Over.mk X.hom.hom) F).left)
    (u : (Δ[1] : SSet.{u}) ⟶ pullback e π.hom)
    (hu : u ≫ pullback.fst e π.hom = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (hm : u ≫ pullback.snd e π.hom ∈ K.marked) : u ≫ F.left ∈ X.left.marked := by
  let a : MarkedSSet.sharp.obj (Δ[0] : SSet.{u}) ⟶ C :=
    ⟨stdSimplex.δ 1 ≫ e, fun {d} _ ↦ C.comp_vertex_mem d _⟩
  let j : Over.mk a.hom ⟶ Over.mk e := Over.homMk (stdSimplex.δ 1) rfl
  let G := (Over.pullback π.hom).map j ≫ F
  have hnat : ssetPushforwardHomEquiv π.hom (Over.mk a.hom) (Over.mk X.hom.hom) G =
      j ≫ ssetPushforwardHomEquiv π.hom (Over.mk e) (Over.mk X.hom.hom) F := by
    have h := (ssetPullbackPushforwardAdj π.hom).homEquiv_naturality_left j F
    unfold ssetPullbackPushforwardAdj at h
    rw [Adjunction.mkOfHomEquiv_homEquiv] at h
    exact h
  have hx' : x ≫ (markedPushforwardSubcomplex π X).ι =
      (ssetPushforwardHomEquiv π.hom (Over.mk a.hom) (Over.mk X.hom.hom) G).left := by
    rw [hnat]
    exact hx
  let t : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have ht : t ≫ stdSimplex.δ (1 : Fin 2) = u ≫ pullback.fst e π.hom := by
    rw [hu, stdSimplex.δ_one_eq_const, SSet.comp_const]
  let v : (Δ[1] : SSet.{u}) ⟶ pullback a.hom π.hom :=
    pullback.lift t (u ≫ pullback.snd e π.hom) (by
      change t ≫ stdSimplex.δ 1 ≫ e = _
      rw [← Category.assoc, ht, Category.assoc, pullback.condition, Category.assoc])
  have hv : v ≫ ((Over.pullback π.hom).map j).left = u := by
    apply pullback.hom_ext
    · simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst]
      change v ≫ pullback.fst a.hom π.hom ≫ stdSimplex.δ 1 = _
      rw [← Category.assoc, pullback.lift_fst, ht]
      rfl
    · simp [Over.pullback_map_left, v, j]
  have hg := (markedPushforwardTranspose_iff π X a G).1
    ⟨⟨x, fun {d} _ ↦ (markedPushforwardObj π X).comp_vertex_mem d x⟩, hx'⟩ v trivial
      (by rw [pullback.lift_snd]; exact hm)
  change v ≫ ((Over.pullback π.hom).map j).left ≫ F.left ∈ X.left.marked at hg
  rwa [← Category.assoc, hv] at hg

/-- For a section over a marked edge with source in the marked pushforward,
the transpose is a marked edge precisely when the section sends Cartesian
lifts of the base edge to marked edges. The target vertex then belongs to the
marked pushforward as well. -/
theorem markedPushforwardEdge_iff_cartesian {C K : MarkedSSet.{u}} [C.obj.Quasicategory]
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} (π : K ⟶ C)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ C.obj.degenerate 2 → σ ∈ T)
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      stdSimplex.δ 2 ≫ σ ∈ K.marked → stdSimplex.δ 0 ≫ σ ∈ K.marked →
        stdSimplex.δ 1 ≫ σ ∈ K.marked)
    (h7 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      IsLocallyCartesianEdge π.hom (stdSimplex.δ 0 ≫ σ) →
      (stdSimplex.δ 0 ≫ σ) ≫ π.hom ∈ C.marked →
      IsEquivalenceEdge ((stdSimplex.δ 2 ≫ σ) ≫ π.hom) →
      (stdSimplex.δ 2 ≫ σ ∈ K.marked ↔ stdSimplex.δ 1 ≫ σ ∈ K.marked))
    (X : Over K) (hX : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T}
      (MarkedSSetOver.mk X.left X.hom.hom))
    {e : (Δ[1] : SSet.{u}) ⟶ C.obj} (he : e ∈ C.marked)
    (hp : IsCartesianFibration (pullback.snd π.hom e))
    (F : (Over.pullback π.hom).obj (Over.mk e) ⟶ Over.mk X.hom.hom)
    (x : (Δ[0] : SSet.{u}) ⟶ (markedPushforwardObj π X).obj)
    (hx : x ≫ (markedPushforwardSubcomplex π X).ι = stdSimplex.δ 1 ≫
      (ssetPushforwardHomEquiv π.hom (Over.mk e) (Over.mk X.hom.hom) F).left) :
    (∃ f ∈ (markedPushforwardObj π X).marked,
      f ≫ (markedPushforwardSubcomplex π X).ι =
        (ssetPushforwardHomEquiv π.hom (Over.mk e) (Over.mk X.hom.hom) F).left) ↔
    (∀ a : (Δ[1] : SSet.{u}) ⟶ pullback e π.hom, a ≫ pullback.fst e π.hom = 𝟙 _ →
      IsCartesianEdge (pullback.fst e π.hom) a → a ≫ F.left ∈ X.left.marked) := by
  let e' : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⟶ C :=
    ⟨e, fun {a} _ ↦ by
      rcases endomorphism_stdSimplex_one a with rfl | ⟨v, rfl⟩
      · rwa [Category.id_comp]
      · exact C.const_comp_mem v e⟩
  have pb := (IsPullback.of_hasPullback e π.hom).flip
  constructor
  · rintro ⟨f, hf, hf'⟩ a ha hc
    have hfm : ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[1], a ≫ f ∈ (markedPushforwardObj π X).marked := by
      intro t
      rcases endomorphism_stdSimplex_one t with rfl | ⟨v, rfl⟩
      · rwa [Category.id_comp]
      · exact (markedPushforwardObj π X).const_comp_mem v f
    refine (markedPushforwardTranspose_iff π X e' F).1 ⟨⟨f, fun {a} _ ↦ hfm a⟩, hf'⟩ a trivial ?_
    apply marked_of_locallyCartesian π h7
    · exact (isLocallyCartesianEdge_iff_of_isPullback pb a).1 hc.isLocallyCartesianEdge
    · change (a ≫ pullback.snd e π.hom) ≫ π.hom ∈ C.marked
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, ha, Category.id_comp]
      exact he
  · intro hcart
    have hp' : IsCartesianFibration (pullback.fst e π.hom) := by
      have sq : IsPullback (pullbackSymmetry e π.hom).hom (pullback.fst e π.hom)
          (pullback.snd π.hom e) (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by simp⟩
      exact isCartesianFibration_of_isPullback sq hp
    obtain ⟨g, hg⟩ := (markedPushforwardTranspose_iff π X e' F).2 (fun a _ ha ↦
      marked_of_cartesian_on_initial π hT hcomp h7 hX he pb hp' (F := F.left) (Over.w F)
        (markedPushforwardTranspose_initial π X e F x hx) hcart a ha)
    refine ⟨g.hom, ?_, hg⟩
    have h : 𝟙 (Δ[1] : SSet.{u}) ≫ g.hom ∈ (markedPushforwardObj π X).marked :=
      g.map_mem trivial
    rwa [Category.id_comp] at h

/-! ### Extending sections over the interval -/

open HigherToposTheory.MarkedSSet
open HigherAlgebra.Quasicategory (exists_lift_horn_of_isCocartesianEdgeOver
  isCocartesianFibration_pullback_snd_iff isCocartesianEdgeOver_id_iff)

/-- The opposite of the sharp right anodyne base change theorem in HTT.
We use its marked anodyne conclusion before passing to absolute equivalences. -/
theorem leftMarkedAnodyne_of_pullback_sharp
    {A B : SSet.{u}} {i : A ⟶ B} (hi : LeanFormalizations.Quasicategories.leftAnodyneExtensions i)
    {V Y : MarkedSSet.{u}} {p : Y ⟶ sharp.obj B} (hp : markedAnodyne.rlp p)
    {a : V ⟶ sharp.obj A} {j : V ⟶ Y} (sq : IsPullback a j (sharp.map i) p) :
    leftMarkedAnodyne j := by
  let O := oppositeFunctor.{u}
  let : O.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  let r := O.map p ≫ (sharpOppositeIso B).hom
  have pb : IsPullback (O.map a ≫ (sharpOppositeIso A).hom) (O.map j)
      (sharp.map (SSet.opFunctor.map i)) r := by
    apply (sq.map O).of_iso (Iso.refl _) (sharpOppositeIso A) (Iso.refl _) (sharpOppositeIso B)
    · exact (Category.id_comp _).symm
    · simp
    · apply MarkedSSet.hom_ext
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      erw [Category.comp_id]
    · exact (Category.id_comp _).symm
  have hr : markedAnodyne.rlp (O.map r) := by
    have e : Arrow.mk (O.map (O.map p)) ≅ Arrow.mk p :=
      Arrow.isoMk (opOpIso Y) (opOpIso (sharp.obj B))
        (oppositeFunctorCompIso.hom.naturality p).symm
    dsimp only [r]
    rw [O.map_comp]
    exact markedAnodyne.rlp.comp_mem _ _ ((markedAnodyne.rlp.arrow_iso_iff e).2 hp)
      (markedAnodyne.rlp.of_isIso _)
  exact markedAnodyne_of_pullback_sharp_rightAnodyne
    ((LeanFormalizations.Quasicategories.leftAnodyneExtensions_iff_op_rightAnodyneExtensions
      i).1 hi) hr pb

/-- When every triangle is chosen, the pattern marking is exactly the lifting
condition against left marked anodyne maps. -/
theorem leftMarkedAnodyne_rlp_of_hasCocartesianMarking {V Y : MarkedSSet.{u}} (p : V ⟶ Y)
    (hp : HasCocartesianMarking Y.marked Set.univ (MarkedSSetOver.mk V p.hom)) :
    leftMarkedAnodyne.rlp p := by
  have : InnerFibration p.hom := hp.1
  refine (leftMarkedAnodyne_rlp_iff p).2 ⟨this, fun e ↦ ⟨fun he ↦ ⟨p.map_mem he, ?_⟩, ?_⟩, ?_⟩
  · refine (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2 fun n d c sq hd ↦ ?_
    let i := LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} n
    have hi : i ≫ (horn (0 + n + 2) 0).ι = stdSimplex.δ 2 ≫ stdSimplexOuterTriangle (0 + n) := by
      dsimp only [i]
      rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro k
      fin_cases k <;> rfl
    obtain ⟨l, hl, hl'⟩ := exists_lift_horn_of_isCocartesianEdgeOver sq.w hi
      (hp.2.2.2 _ (show i ≫ d ∈ V.marked from hd.symm ▸ he) _ trivial (by
        change (i ≫ d) ≫ p.hom = _
        rw [Category.assoc, sq.w, ← Category.assoc, hi, Category.assoc]))
    exact CommSq.HasLift.mk' ⟨l, hl, hl'⟩
  · rintro ⟨hm, hc⟩
    exact (hp.2.2.1 e).2 ⟨hm, (isCocartesianEdgeOver_id_iff _ _).2 hc.isLocallyCocartesianEdge⟩
  · intro x e he hx
    obtain ⟨g, hg, hg', hc⟩ :=
      (isCocartesianFibration_pullback_snd_iff p.hom e).1 (hp.2.1 e he) x hx.symm
    exact ⟨g, (hp.2.2.1 g).2 ⟨hg' ▸ he, (isCocartesianEdgeOver_id_iff _ _).2 hc⟩, hg, hg'⟩

/-- Extend from the initial fiber of a Cartesian fibration over an interval, carrying
Cartesian edges to marks. Here the section on the initial fiber already preserves
the marking induced from the middle term of the correspondence. -/
theorem exists_cartesian_marked_interval_section {C K : MarkedSSet.{u}}
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} (π : K ⟶ C)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ C.obj.degenerate 2 → σ ∈ T)
    (X : Over K) (hX : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T}
      (MarkedSSetOver.mk X.left X.hom.hom))
    {Y V : SSet.{u}} {p : Y ⟶ Δ[1]} {j : V ⟶ Y} {p₀ : V ⟶ Δ[0]}
    (hp : IsCartesianFibration p) (pb : IsPullback j p₀ p (stdSimplex.δ 1))
    (b : Y ⟶ K.obj) {e : (Δ[1] : SSet.{u}) ⟶ C.obj} (hb : b ≫ π.hom = p ≫ e)
    (hm : ∀ a, IsCartesianEdge p a → a ≫ b ∈ K.marked)
    (F₀ : V ⟶ X.left.obj) (hF₀ : F₀ ≫ X.hom.hom = j ≫ b)
    (hm₀ : ∀ a : (Δ[1] : SSet.{u}) ⟶ V, a ≫ j ≫ b ∈ K.marked → a ≫ F₀ ∈ X.left.marked) :
    ∃ F : Y ⟶ X.left.obj, j ≫ F = F₀ ∧ F ≫ X.hom.hom = b ∧
      ∀ a, IsCartesianEdge p a → a ≫ F ∈ X.left.marked := by
  let B : natural p hp ⟶ K := ⟨b, fun {a} ha ↦ hm a ha⟩
  let i := naturalBaseChangeMap pb hp
  have hi : leftMarkedAnodyne i := leftMarkedAnodyne_of_pullback_sharp
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 isLeftAnodyne_stdSimplex_δ_one)
    (rlp_markedAnodyne_naturalHom hp) (isPullback_naturalHom_of_isPullback pb hp).flip
  let f : natural p₀ (isCartesianFibration_of_isPullback pb hp) ⟶ X.left :=
    ⟨F₀, fun {a} ha ↦ hm₀ a ((i ≫ B).map_mem ha)⟩
  have hf : f ≫ X.hom = i ≫ B := MarkedSSet.hom_ext hF₀
  let q := pullback.snd X.hom B
  have hq : leftMarkedAnodyne.rlp q := by
    apply leftMarkedAnodyne_rlp_of_hasCocartesianMarking
    apply HigherAlgebra.MarkedOver.marking (IsPullback.of_hasPullback X.hom B) _ hX
    intro σ _
    change (σ ≫ b) ≫ π.hom ∈ T
    erw [Category.assoc, hb, ← Category.assoc]
    exact HigherAlgebra.comp_mem_of_edge hT e _
  have sq : CommSq (pullback.lift f i hf) i q (𝟙 _) :=
    ⟨(pullback.lift_snd _ _ _).trans (Category.comp_id _).symm⟩
  have : HasLiftingProperty i q := hq i hi
  let G := sq.lift ≫ pullback.fst X.hom B
  have hg : i ≫ G = f := by
    dsimp only [G]
    rw [← Category.assoc, sq.fac_left, pullback.lift_fst]
  have hg' : G ≫ X.hom = B := by
    dsimp only [G]
    rw [Category.assoc, pullback.condition, ← Category.assoc, sq.fac_right, Category.id_comp]
  exact ⟨G.hom, congrArg MarkedSSet.Hom.hom hg, congrArg MarkedSSet.Hom.hom hg',
    fun _ ha ↦ G.map_mem ha⟩

/-- In B.4.1, every marked edge has a marked lift with prescribed initial
vertex. The natural marking on the interval correspondence allows us to
extend by the sharp endpoint lifting property before propagating the marks. -/
theorem exists_markedPushforward_lift {C K : MarkedSSet.{u}} [C.obj.Quasicategory]
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} (π : K ⟶ C)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ C.obj.degenerate 2 → σ ∈ T)
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      stdSimplex.δ 2 ≫ σ ∈ K.marked → stdSimplex.δ 0 ≫ σ ∈ K.marked →
        stdSimplex.δ 1 ≫ σ ∈ K.marked)
    (h7 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      IsLocallyCartesianEdge π.hom (stdSimplex.δ 0 ≫ σ) →
      (stdSimplex.δ 0 ≫ σ) ≫ π.hom ∈ C.marked →
      IsEquivalenceEdge ((stdSimplex.δ 2 ≫ σ) ≫ π.hom) →
      (stdSimplex.δ 2 ≫ σ ∈ K.marked ↔ stdSimplex.δ 1 ≫ σ ∈ K.marked))
    (X : Over K) (hX : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T}
      (MarkedSSetOver.mk X.left X.hom.hom))
    {e : (Δ[1] : SSet.{u}) ⟶ C.obj} (he : e ∈ C.marked)
    (hp : IsCartesianFibration (pullback.snd π.hom e))
    (x : (Δ[0] : SSet.{u}) ⟶ (markedPushforwardObj π X).obj)
    (hx : x ≫ (markedPushforwardProj π X).hom = stdSimplex.δ 1 ≫ e) :
    ∃ f ∈ (markedPushforwardObj π X).marked,
      stdSimplex.δ 1 ≫ f = x ∧ f ≫ (markedPushforwardProj π X).hom = e := by
  let v := stdSimplex.δ (1 : Fin 2) ≫ e
  let j : Over.mk v ⟶ Over.mk e := Over.homMk (stdSimplex.δ 1) rfl
  let i := ((Over.pullback π.hom).map j).left
  let p := pullback.fst e π.hom
  let b := pullback.snd e π.hom
  let p₀ := pullback.fst v π.hom
  let b₀ := pullback.snd v π.hom
  have pb : IsPullback i p₀ p (stdSimplex.δ 1) := isPullback_overPullbackMap π.hom j
  have hib : i ≫ b = b₀ := Over.w ((Over.pullback π.hom).map j)
  have hp' : IsCartesianFibration p := by
    have sq : IsPullback (pullbackSymmetry e π.hom).hom p (pullback.snd π.hom e) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp [p]⟩
    exact isCartesianFibration_of_isPullback sq hp
  have hm : ∀ a, IsCartesianEdge p a → a ≫ b ∈ K.marked := by
    intro a ha
    apply marked_of_locallyCartesian π h7
    · exact (isLocallyCartesianEdge_iff_of_isPullback
        (IsPullback.of_hasPullback e π.hom).flip a).1 ha.isLocallyCartesianEdge
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      rcases endomorphism_stdSimplex_one (a ≫ p) with ha | ⟨z, ha⟩
      · rw [ha, Category.id_comp]; exact he
      · rw [ha]; exact C.const_comp_mem z _
  let E₀ := ssetPushforwardHomEquiv π.hom (Over.mk v) (Over.mk X.hom.hom)
  let E := ssetPushforwardHomEquiv π.hom (Over.mk e) (Over.mk X.hom.hom)
  let x₀ : Over.mk v ⟶ (ssetPushforward π.hom).obj (Over.mk X.hom.hom) :=
    Over.homMk (x ≫ (markedPushforwardSubcomplex π X).ι)
      ((Category.assoc _ _ _).trans hx)
  let F₀ := E₀.symm x₀
  have hF₀ : F₀.left ≫ X.hom.hom = i ≫ b := (Over.w F₀).trans hib.symm
  have hm₀ : ∀ a : (Δ[1] : SSet.{u}) ⟶ pullback v π.hom,
      a ≫ i ≫ b ∈ K.marked → a ≫ F₀.left ∈ X.left.marked := by
    let v' : sharp.obj (Δ[0] : SSet.{u}) ⟶ C := ⟨v, fun {d} _ ↦ C.comp_vertex_mem d _⟩
    intro a ha
    rw [hib] at ha
    refine (markedPushforwardTranspose_iff π X v' F₀).1
      ⟨⟨x, fun {d} _ ↦ (markedPushforwardObj π X).comp_vertex_mem d x⟩, ?_⟩ a trivial ha
    exact congrArg Over.Hom.left (E₀.apply_symm_apply x₀).symm
  obtain ⟨f, hf, hfb, hfc⟩ := exists_cartesian_marked_interval_section π hT X hX hp' pb b
    (e := e) (pullback.condition.symm) hm F₀.left hF₀ hm₀
  let F : (Over.pullback π.hom).obj (Over.mk e) ⟶ Over.mk X.hom.hom := Over.homMk f hfb
  have hF : (Over.pullback π.hom).map j ≫ F = F₀ := Over.OverMorphism.ext hf
  have hnat : j ≫ E F = x₀ := by
    have h := (ssetPullbackPushforwardAdj π.hom).homEquiv_naturality_left j F
    unfold ssetPullbackPushforwardAdj at h
    rw [Adjunction.mkOfHomEquiv_homEquiv] at h
    exact h.symm.trans ((congrArg E₀ hF).trans (E₀.apply_symm_apply x₀))
  have hx' : x ≫ (markedPushforwardSubcomplex π X).ι = stdSimplex.δ 1 ≫ (E F).left :=
    congrArg Over.Hom.left hnat.symm
  obtain ⟨g, hg, hg'⟩ := (markedPushforwardEdge_iff_cartesian π hT hcomp h7 X hX he hp F x hx').2
    (fun a _ hc ↦ hfc a hc)
  refine ⟨g, hg, ?_, ?_⟩
  · apply (cancel_mono (markedPushforwardSubcomplex π X).ι).1
    erw [Category.assoc, hg', hx']
    rfl
  · change g ≫ (markedPushforwardSubcomplex π X).ι ≫
      ssetPushforwardProj π.hom (Over.mk X.hom.hom) = e
    erw [← Category.assoc, hg']
    exact Over.w (E F)

/-! ### Deformation over a first outer horn -/

open Opposite
open HigherAlgebra.Fibrations (exists_cartesian_homotopy exists_cocartesian_homotopy)

/-- A locally Cartesian edge over the first edge of a simplex is Cartesian.
Any test simplex ending in this edge factors through it. -/
private theorem isCartesianEdge_firstEdge {n : ℕ} {Y : SSet.{u}}
    {p : Y ⟶ Δ[n + 2]} {e : (Δ[1] : SSet.{u}) ⟶ Y}
    (he : e ≫ p = stdSimplexInitialEdge (n + 1)) (hc : IsLocallyCartesianEdge p e) :
    IsCartesianEdge p e := by
  refine isCartesianEdge_of_isLocallyCartesianEdge_of_factor p e ?_ hc
  intro m c hw
  rw [he] at hw ⊢
  let r : ⦋n + 2⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom
    ⟨fun k ↦ if k = 0 then 0 else 1, fun j k hjk ↦ by
      dsimp only
      split_ifs with hj hk hk
      · exact le_rfl
      · exact Fin.zero_le _
      · exact (hj (le_antisymm (hjk.trans hk.le) (Fin.zero_le _))).elim
      · exact le_rfl⟩
  let R : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map r
  have hs : stdSimplexInitialEdge (n + 1) ≫ R = 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro t
    fin_cases t
    · rfl
    · change (if (1 : Fin (n + 3)) = 0 then (0 : Fin 2) else 1) = 1
      simp
  refine ⟨c ≫ R, ?_, by rw [← Category.assoc, hw, hs]⟩
  have hl : SSet.yonedaEquiv c (Fin.last (0 + m + 2)) = 1 := by
    rw [stdSimplexLastEdge_eq] at hw
    have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[n + 2] ↦ SSet.yonedaEquiv f 1) hw
    rw [HigherAlgebra.SimplicialSet.yonedaEquiv_apply, HigherAlgebra.SimplicialSet.yonedaEquiv_apply]
      at h
    rw [HigherAlgebra.SimplicialSet.yonedaEquiv_apply]
    exact h
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro t
  rw [Category.assoc, SSet.yonedaEquiv_comp]
  let j := SSet.yonedaEquiv c t
  have hj : j ≤ 1 := (stdSimplex.monotone_apply (SSet.yonedaEquiv c) (Fin.le_last t)).trans hl.le
  have hj' : j = 0 ∨ j = 1 := by
    rw [Fin.le_def] at hj
    simp only [Fin.val_one] at hj
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  change (SimplexCategory.mkOfLe (0 : Fin (n + 3)) 1 (Fin.zero_le _)).toOrderHom
    (if j = 0 then 0 else 1) = j
  rcases hj' with hj' | hj'
  · rw [hj', ite_eq_left rfl]; rfl
  · rw [hj', ite_eq_right (Ne.symm Fin.zero_ne_one)]; rfl

/-- Move level one down to level zero at the initial time, fixing the other levels. -/
private def retreatVertex (n : ℕ) : Fin (n + 3) × Fin 2 →o Fin (n + 3) where
  toFun x := if x.1 = 1 ∧ x.2 = 0 then 0 else x.1
  monotone' x y h := by
    obtain ⟨h₁, h₂⟩ := Prod.le_def.1 h
    dsimp only
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Fin.zero_le _
    · obtain ⟨hy, ht⟩ := hy
      have hx₂ := le_antisymm (h₂.trans ht.le) (Fin.zero_le _)
      have hx₁ : x.1 ≤ 1 := h₁.trans hy.le
      have hne : x.1 ≠ 1 := fun h ↦ hx ⟨h, hx₂⟩
      exact Fin.le_def.2 (by
        have hlt := Fin.lt_def.1 (lt_of_le_of_ne hx₁ hne)
        simp only [Fin.val_one] at hlt
        exact Nat.le_of_lt_succ hlt)
    · exact h₁

private def retreatHomotopy (n : ℕ) : (Δ[n + 2] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 2] where
  app m := ↾fun x ↦ stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ((retreatVertex n).comp
      ((stdSimplex.asOrderHom x.1).prod (stdSimplex.asOrderHom x.2))))

/-- Deform the preimage of the whole simplex into the preimage of the horn.
Only vertices over level one move, and their tracks are Cartesian. -/
private theorem exists_firstHorn_deformation {n : ℕ} {Y : SSet.{u}} (p : Y ⟶ Δ[n + 2])
    [InnerFibration p]
    (hp : ∀ y : (Δ[0] : SSet.{u}) ⟶ Y, y ≫ p = stdSimplex.δ 0 ≫ stdSimplexInitialEdge (n + 1) →
      ∃ e : (Δ[1] : SSet.{u}) ⟶ Y, stdSimplex.δ 0 ≫ e = y ∧
        e ≫ p = stdSimplexInitialEdge (n + 1) ∧ IsLocallyCartesianEdge p e) :
    let A := (horn (n + 2) 0).preimage p
    ∃ H : Y ⊗ Δ[1] ⟶ Y, ι₁ ≫ H = 𝟙 _ ∧
      Subcomplex.range (ι₀ ≫ H) ≤ A ∧ Subcomplex.range (A.ι ▷ _ ≫ H) ≤ A ∧
      ∀ v : Y _⦋0⦌, let d := lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H
        (∃ w, d = SSet.const w) ∨
          (IsCartesianEdge p d ∧ d ≫ p = stdSimplexInitialEdge (n + 1)) := by
  let A := (horn (n + 2) 0).preimage p
  let B := (stdSimplex.face ({1}ᶜ : Finset (Fin (n + 3)))).preimage p
  let ρ := retreatHomotopy.{u} n
  let b := p ▷ (Δ[1] : SSet.{u}) ≫ ρ
  have : (Δ[n + 2] : SSet.{u}).Quasicategory := HigherToposTheory.quasicategory_stdSimplex _
  have hb (m : ℕ) (x : Y _⦋m⦌) (t : (Δ[1] : SSet.{u}) _⦋m⦌) (k : Fin (m + 1)) :
      b.app (op ⦋m⦌) (x, t) k =
        if p.app _ x k = 1 ∧ t k = 0 then 0 else p.app _ x k := rfl
  have hb₁ : ι₁ ≫ b = 𝟙 Y ≫ p := by
    rw [Category.id_comp]
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ m =>
    apply SSet.stdSimplex.ext
    intro k
    exact ite_eq_right (fun h ↦ (Ne.symm Fin.zero_ne_one) h.2)
  have hB : (fst (B : SSet.{u}) Δ[1] ≫ B.ι) ≫ p = B.ι ▷ _ ≫ b := by
    ext ⟨m⟩ ⟨⟨x,hx⟩,t⟩
    induction m using SimplexCategory.rec with | _ m =>
    apply SSet.stdSimplex.ext
    intro k
    have hm := (stdSimplex.mem_face_iff _ _).1 hx k
    rw [Finset.mem_compl, Finset.mem_singleton] at hm
    exact (ite_eq_right (fun h ↦ hm h.1)).symm
  have hbv (v : Y _⦋0⦌) (hv : v ∉ B.obj _) :
      lift (SSet.const v) (𝟙 _) ≫ b = stdSimplexInitialEdge (n + 1) := by
    have h₁ : p.app _ v = stdSimplex.obj₀Equiv.symm 1 := by
      apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]
      by_contra h
      apply hv
      change p.app _ v ∈ (stdSimplex.face ({1}ᶜ : Finset (Fin (n + 3)))).obj (op ⦋0⦌)
      rw [stdSimplex.mem_face_iff]
      intro k
      rw [Finset.mem_compl, Finset.mem_singleton, Fin.fin_one_eq_zero k]
      exact h
    dsimp only [b]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, h₁]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro t
    fin_cases t <;> rfl
  obtain ⟨H, h₁, hB', hproj, htracks⟩ := exists_cartesian_homotopy (p := p) B (𝟙 Y)
    (fst _ _ ≫ B.ι) b (by rw [Category.comp_id, ← Category.assoc]; rfl) hb₁.symm hB
    (fun _ _ _ v _ ↦ by
      rw [← Category.assoc, lift_fst, SSet.const_comp]
      exact isPCartesianEdge_const p _)
    (fun v hv ↦ by
      obtain ⟨e, he, he', hc⟩ := hp (ptMap v) (by
        have ht : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
            ptMap v ≫ ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, ι₁_fst, Category.comp_id]
          · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₁_snd, SSet.comp_const,
              stdSimplex.δ_zero_eq_const]
        rw [← hbv v hv, ← Category.assoc, ht, Category.assoc, hb₁, Category.id_comp])
      refine ⟨e, ?_, he'.trans (hbv v hv).symm, isCartesianEdge_firstEdge he' hc⟩
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at he
      have h := congrArg SSet.yonedaEquiv he
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
      exact h)
  refine ⟨H, h₁, ?_, ?_, ?_⟩
  · rintro ⟨m⟩ _ ⟨x, rfl⟩
    induction m using SimplexCategory.rec with | _ m =>
    refine (mem_horn_iff_notMem_range _ _).2 ⟨1, (Ne.symm Fin.zero_ne_one), ?_⟩
    rintro ⟨k, hk⟩
    change (H ≫ p).app (op ⦋m⦌) (ι₀.app _ x) k = 1 at hk
    rw [hproj] at hk
    change (if p.app _ x k = 1 ∧ (0 : Fin 2) = 0 then 0 else p.app _ x k) = 1 at hk
    split_ifs at hk with h
    · exact Fin.zero_ne_one hk
    · exact h ⟨hk, rfl⟩
  · rintro ⟨m⟩ _ ⟨⟨⟨x, hx⟩, t⟩, rfl⟩
    induction m using SimplexCategory.rec with | _ m =>
    obtain ⟨l, hl, hl'⟩ := (mem_horn_iff_notMem_range _ _).1 hx
    refine (mem_horn_iff_notMem_range _ _).2 ⟨l, hl, ?_⟩
    rintro ⟨k, hk⟩
    change (H ≫ p).app (op ⦋m⦌) (x, t) k = l at hk
    rw [hproj, hb] at hk
    split_ifs at hk
    · exact hl hk.symm
    · exact hl' ⟨k, hk⟩
  · intro v
    by_cases hv : v ∈ B.obj _
    · let w : (B : SSet.{u}) _⦋0⦌ := ⟨v, hv⟩
      have h := congrArg (lift (SSet.const w) (𝟙 _) ≫ ·) hB'
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp,
        ← Category.assoc, lift_fst, SSet.const_comp] at h
      exact .inl ⟨v, h⟩
    · exact .inr ⟨htracks v hv, by rw [Category.assoc, hproj]; exact hbv v hv⟩

/-- Lift a section from the preimage of the outer horn when it sends Cartesian
lifts of the first edge to coCartesian edges. The deformation returns from
level zero to level one along these edges. -/
theorem exists_lift_firstHorn_preimage {n : ℕ} {Y V : SSet.{u}} (p : Y ⟶ Δ[n + 2])
    [InnerFibration p]
    (hp : ∀ y : (Δ[0] : SSet.{u}) ⟶ Y, y ≫ p = stdSimplex.δ 0 ≫ stdSimplexInitialEdge (n + 1) →
      ∃ e : (Δ[1] : SSet.{u}) ⟶ Y, stdSimplex.δ 0 ≫ e = y ∧
        e ≫ p = stdSimplexInitialEdge (n + 1) ∧ IsLocallyCartesianEdge p e)
    (q : V ⟶ Y) [InnerFibration q]
    (g : ((horn (n + 2) 0).preimage p : SSet.{u}) ⟶ V)
    (hg : g ≫ q = ((horn (n + 2) 0).preimage p).ι)
    (hc : ∀ d : (Δ[1] : SSet.{u}) ⟶ ((horn (n + 2) 0).preimage p : SSet.{u}),
      IsCartesianEdge p (d ≫ ((horn (n + 2) 0).preimage p).ι) →
      (d ≫ ((horn (n + 2) 0).preimage p).ι) ≫ p = stdSimplexInitialEdge (n + 1) →
      IsCocartesianEdge q (d ≫ g)) :
    ∃ f : Y ⟶ V, ((horn (n + 2) 0).preimage p).ι ≫ f = g ∧ f ≫ q = 𝟙 _ := by
  let A := (horn (n + 2) 0).preimage p
  have : (Δ[n + 2] : SSet.{u}).Quasicategory := HigherToposTheory.quasicategory_stdSimplex _
  have : Y.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨H, h₁, h₀, hA, htracks⟩ := exists_firstHorn_deformation p hp
  let r := A.lift _ h₀
  let k := A.lift _ hA
  have hk₀ : ι₀ ≫ k = A.ι ≫ r := by
    rw [← cancel_mono A.ι, Category.assoc, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι,
      ι₀_comp_assoc]
  have hk₁ : ι₁ ≫ k = 𝟙 _ := by
    rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, h₁,
      Category.comp_id, Category.id_comp]
  obtain ⟨G, -, hG, hq, -⟩ := exists_cocartesian_homotopy (p := q) A (r ≫ g) (k ≫ g) H
    (by rw [← Category.assoc, ← Category.assoc, hk₀])
    (by rw [Category.assoc, hg]; exact Subcomplex.lift_ι _ _)
    (by rw [Category.assoc, hg]; exact Subcomplex.lift_ι _ _)
    (fun v ↦ by
      let d := lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ k
      have hd : d ≫ A.ι = lift (SSet.const v.1) (𝟙 _) ≫ H := by
        dsimp only [d]
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
          CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
        rfl
      rw [← Category.assoc]
      rcases htracks v.1 with ⟨w, hw⟩ | ⟨hdc, hdp⟩
      · have hd' : d = SSet.const v := by
          have h : w = v.1 := by
            have h' := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) hw
            have ht : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const v.1) (𝟙 (Δ[1] : SSet.{u})) =
                ptMap v.1 ≫ ι₁ := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, ι₁_fst, Category.comp_id]
              · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₁_snd,
                  SSet.comp_const, stdSimplex.δ_zero_eq_const]
            rw [← Category.assoc, ht, Category.assoc, h₁, Category.comp_id, SSet.comp_const] at h'
            have hz := congrArg SSet.yonedaEquiv h'.symm
            rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hz
          rw [← cancel_mono A.ι, hd, hw, h, SSet.const_comp]
          rfl
        change IsCocartesianEdge q (d ≫ g)
        rw [hd', SSet.const_comp]
        exact (isCocartesianEdge_iff_shared _ _).2
          (LeanFormalizations.Quasicategories.isCocartesianEdge_const q _)
      · exact hc d (hd.symm ▸ hdc) (by rw [hd]; exact hdp))
    (fun v hv ↦ (hv (by
      change p.app _ v ∈ (horn (n + 2) 0).obj _
      rw [horn_obj_zero]
      trivial)).elim)
  refine ⟨ι₁ ≫ G, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hG, ← Category.assoc, hk₁, Category.id_comp]
  · rw [Category.assoc, hq, h₁]

open HigherAlgebra.Quasicategory (IsCocartesianEdgeOver isCocartesianEdgeOver_fst_snd_iff)

/-- The marked edge condition extends along any map carrying triangles
into the chosen set. Use the empty family of diagrams for this test. -/
private theorem isCocartesianEdgeOver_marked {K : MarkedSSet.{u}}
    {T : Set ((Δ[2] : SSet.{u}) ⟶ K.obj)}
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ K.obj.degenerate 2 → σ ∈ T)
    {X : MarkedSSetOver K.obj} (hX : HasCocartesianMarking K.marked T X)
    {Y : SSet.{u}} {b : Y ⟶ K.obj} (hb : ∀ τ, τ ≫ b ∈ T)
    {a : (Δ[1] : SSet.{u}) ⟶ X.left.obj} (ha : a ∈ X.left.marked)
    {d : (Δ[1] : SSet.{u}) ⟶ Y} (hw : a ≫ X.hom.hom = d ≫ b) :
    IsCocartesianEdgeOver X.hom.hom b a d := by
  let D : PEmpty.{1} → SSet.{u} := fun i ↦ i.elim
  let f : ∀ i, simplicialLeftCone (D i) ⟶ K.obj := fun i ↦ i.elim
  have hpat : IsCategoricalPattern K.obj K.marked T D f := by
    refine ⟨fun e he ↦ ?_, hT, fun i ↦ i.elim⟩
    obtain ⟨x, rfl⟩ := (isDegenerateEdge_iff_mem_degenerate e).2 he
    exact K.const_mem x
  have h := hasPatternLifts_of_hasCocartesianMarking hpat hX (fun i ↦ i.elim) (fun i ↦ i.elim)
  exact h.isCocartesianEdgeOver hb ha hw

/-- The Cartesian lift hypothesis on the first edge gives the tracks for
the deformation in every simplex over the base. -/
private theorem cartesianLift_firstEdge {n : ℕ} {K C Y : SSet.{u}}
    {π : K ⟶ C} {σ : (Δ[n + 2] : SSet.{u}) ⟶ C}
    {p : Y ⟶ Δ[n + 2]} {b : Y ⟶ K} (pb : IsPullback b p π σ)
    (hp : IsCartesianFibration (pullback.snd π (stdSimplexInitialEdge (n + 1) ≫ σ)))
    (y : (Δ[0] : SSet.{u}) ⟶ Y)
    (hy : y ≫ p = stdSimplex.δ 0 ≫ stdSimplexInitialEdge (n + 1)) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ Y, stdSimplex.δ 0 ≫ e = y ∧
      e ≫ p = stdSimplexInitialEdge (n + 1) ∧ IsLocallyCartesianEdge p e := by
  let i := stdSimplexInitialEdge.{u} (n + 1)
  let v := i ≫ σ
  let z : (Δ[0] : SSet.{u}) ⟶ pullback π v :=
    pullback.lift (y ≫ b) (stdSimplex.δ 0) (by
      dsimp only [v, i]
      rw [Category.assoc, pb.w, ← Category.assoc, hy, Category.assoc])
  obtain ⟨g, hg, hg', hc⟩ := hp.2 (𝟙 _) z (by rw [pullback.lift_snd, Category.comp_id])
  let f := g ≫ pullback.fst π v
  have hf : f ≫ π = i ≫ σ := by
    dsimp only [f, v, i]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hg', Category.id_comp]
  let e := pb.lift f i hf
  have heb : e ≫ b = f := pb.lift_fst _ _ _
  refine ⟨e, ?_, pb.lift_snd _ _ _, ?_⟩
  · apply pb.hom_ext
    · rw [Category.assoc, heb]
      dsimp only [f, v, i]
      rw [← Category.assoc, hg, pullback.lift_fst]
    · rw [Category.assoc, pb.lift_snd, hy]
  · rw [isLocallyCartesianEdge_iff_of_isPullback pb, heb]
    exact (isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback π v) g).1
      hc.isLocallyCartesianEdge

/-- Transposed first outer horn problem for a marked correspondence. -/
theorem exists_lift_firstHorn_pullback {n : ℕ} {C K : MarkedSSet.{u}}
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} (π : K ⟶ C) (hπ : innerFibrations π.hom)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ C.obj.degenerate 2 → σ ∈ T)
    {X : MarkedSSetOver K.obj} (hX : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T} X)
    {σ : (Δ[n + 2] : SSet.{u}) ⟶ C.obj} (hσ : ∀ τ, τ ≫ σ ∈ T)
    (hp : IsCartesianFibration (pullback.snd π.hom (stdSimplexInitialEdge (n + 1) ≫ σ)))
    {Y A : SSet.{u}} {p : Y ⟶ Δ[n + 2]} {b : Y ⟶ K.obj} (pb : IsPullback b p π.hom σ)
    {j : A ⟶ Y} {t : A ⟶ Λ[n + 2, 0]} (pa : IsPullback j t p (horn (n + 2) 0).ι)
    (g : A ⟶ X.left.obj) (hg : g ≫ X.hom.hom = j ≫ b)
    (hc : ∀ a : (Δ[1] : SSet.{u}) ⟶ A, IsCartesianEdge p (a ≫ j) →
      (a ≫ j) ≫ p = stdSimplexInitialEdge (n + 1) → a ≫ g ∈ X.left.marked) :
    ∃ f : Y ⟶ X.left.obj, j ≫ f = g ∧ f ≫ X.hom.hom = b := by
  have : InnerFibration p := (innerFibration_iff _).2 (innerFibrations.of_isPullback pb hπ)
  let q := pullback.snd X.hom.hom b
  have : InnerFibration q := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback X.hom.hom b) ((innerFibration_iff _).1 hX.1))
  let B := (horn (n + 2) 0).preimage p
  let iso : (B : SSet.{u}) ≅ A :=
    IsPullback.isoIsPullback _ _ (isPullback_subcomplex_preimage (horn (n + 2) 0) p) pa
  have hj : iso.hom ≫ j = B.ι := IsPullback.isoIsPullback_hom_fst _ _ _ _
  let G := pullback.lift g j hg
  have hG : (iso.hom ≫ G) ≫ q = B.ι := by rw [Category.assoc, pullback.lift_snd, hj]
  obtain ⟨L, hl, hl'⟩ := exists_lift_firstHorn_preimage p (cartesianLift_firstEdge pb hp)
    q (iso.hom ≫ G) hG (by
      intro d hd hd'
      rw [← isCocartesianEdgeOver_fst_snd_iff]
      refine isCocartesianEdgeOver_marked (K := K) ?_ hX ?_ ?_ ?_
      · intro τ hτ
        apply hT
        rw [SSet.yonedaEquiv_comp]
        exact SSet.degenerate_app_apply hτ π.hom
      · intro τ
        change (τ ≫ b) ≫ π.hom ∈ T
        rw [Category.assoc, pb.w, ← Category.assoc]
        exact hσ _
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc]
        exact hc (d ≫ iso.hom) (by rw [Category.assoc, hj]; exact hd)
          (by rw [Category.assoc d, hj]; exact hd')
      · simp only [Category.assoc, pullback.condition])
  refine ⟨L ≫ pullback.fst _ _, ?_, ?_⟩
  · apply (cancel_epi iso.hom).1
    rw [← Category.assoc, hj, ← Category.assoc, hl, Category.assoc, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hl', Category.id_comp]

/-- A first outer horn whose first edge is marked admits a filler whenever
all triangles of its base simplex belong to the pattern. -/
theorem exists_lift_markedPushforward {n : ℕ} {C K : MarkedSSet.{u}} [C.obj.Quasicategory]
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} (π : K ⟶ C) (hπ : innerFibrations π.hom)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ C.obj.degenerate 2 → σ ∈ T)
    (h7 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      IsLocallyCartesianEdge π.hom (stdSimplex.δ 0 ≫ σ) →
      (stdSimplex.δ 0 ≫ σ) ≫ π.hom ∈ C.marked →
      IsEquivalenceEdge ((stdSimplex.δ 2 ≫ σ) ≫ π.hom) →
      (stdSimplex.δ 2 ≫ σ ∈ K.marked ↔ stdSimplex.δ 1 ≫ σ ∈ K.marked))
    (h4 : ∀ e ∈ C.marked, IsCartesianFibration (pullback.snd π.hom e))
    (X : Over K) (hX : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T}
      (MarkedSSetOver.mk X.left X.hom.hom))
    {σ : (Δ[n + 2] : SSet.{u}) ⟶ C.obj} (hσ : ∀ τ, τ ≫ σ ∈ T)
    {g : (Λ[n + 2, 0] : SSet.{u}) ⟶ (markedPushforwardObj π X).obj}
    (hg : g ≫ (markedPushforwardProj π X).hom = (horn (n + 2) 0).ι ≫ σ)
    {u : (Δ[1] : SSet.{u}) ⟶ Λ[n + 2, 0]}
    (hu : u ≫ (horn (n + 2) 0).ι = stdSimplexInitialEdge (n + 1))
    (hgu : u ≫ g ∈ (markedPushforwardObj π X).marked) :
    ∃ l, (horn (n + 2) 0).ι ≫ l = g ∧ l ≫ (markedPushforwardProj π X).hom = σ := by
  let H := horn.{u} (n + 2) 0
  let v := H.ι ≫ σ
  let P := (markedPushforwardSubcomplex π X).ι
  let Q := ssetPushforwardProj π.hom (Over.mk X.hom.hom)
  have he : stdSimplexInitialEdge (n + 1) ≫ σ ∈ C.marked := by
    have h : (u ≫ g) ≫ (markedPushforwardProj π X).hom ∈ C.marked :=
      (markedPushforwardProj π X).map_mem hgu
    rwa [Category.assoc, hg, ← Category.assoc, hu] at h
  let i : Over.mk v ⟶ Over.mk σ := Over.homMk H.ι rfl
  let j := ((Over.pullback π.hom).map i).left
  let b := pullback.snd σ π.hom
  let p := pullback.fst σ π.hom
  let b₀ := pullback.snd v π.hom
  let p₀ := pullback.fst v π.hom
  have pb := (IsPullback.of_hasPullback σ π.hom).flip
  have pa : IsPullback j p₀ p H.ι := isPullback_overPullbackMap π.hom i
  have hj : j ≫ b = b₀ := Over.w ((Over.pullback π.hom).map i)
  let E₀ := ssetPushforwardHomEquiv π.hom (Over.mk v) (Over.mk X.hom.hom)
  let E := ssetPushforwardHomEquiv π.hom (Over.mk σ) (Over.mk X.hom.hom)
  let g₀ : Over.mk v ⟶ (ssetPushforward π.hom).obj (Over.mk X.hom.hom) :=
    Over.homMk (g ≫ P) ((Category.assoc _ _ _).trans hg)
  let G := E₀.symm g₀
  have hG : G.left ≫ X.hom.hom = j ≫ b := (Over.w G).trans hj.symm
  have hm : ∀ a : (Δ[1] : SSet.{u}) ⟶ pullback v π.hom,
      IsCartesianEdge p (a ≫ j) → (a ≫ j) ≫ p = stdSimplexInitialEdge (n + 1) →
      a ≫ G.left ∈ X.left.marked := by
    intro a hc ha
    let A := ofEdges (H : SSet.{u}) {u}
    let v' : A ⟶ C := ofEdgesLift {u} C v (by
      rintro _ rfl
      dsimp only [v, H]
      rw [← Category.assoc, hu]
      exact he)
    let g' : A ⟶ markedPushforwardObj π X :=
      ofEdgesLift {u} (markedPushforwardObj π X) g (by rintro _ rfl; exact hgu)
    refine (markedPushforwardTranspose_iff π X v' G).1
      ⟨g', congrArg Over.Hom.left (E₀.apply_symm_apply g₀).symm⟩ a ?_ ?_
    · have ht : a ≫ p₀ = u := by
        apply (cancel_mono H.ι).1
        rw [Category.assoc, ← pa.w, ← Category.assoc, ha]
        exact hu.symm
      exact Or.inl ht
    · change a ≫ b₀ ∈ K.marked
      rw [← hj, ← Category.assoc]
      apply marked_of_locallyCartesian π h7
      · exact (isLocallyCartesianEdge_iff_of_isPullback pb _).1 hc.isLocallyCartesianEdge
      · rw [Category.assoc, pb.w, ← Category.assoc, ha]
        exact he
  obtain ⟨l, hl, hl'⟩ := exists_lift_firstHorn_pullback π hπ hT hX hσ (h4 _ he) pb pa G.left hG hm
  let L : (Over.pullback π.hom).obj (Over.mk σ) ⟶ Over.mk X.hom.hom := Over.homMk l hl'
  have hL : (Over.pullback π.hom).map i ≫ L = G := Over.OverMorphism.ext hl
  have hnat : i ≫ E L = g₀ := by
    have h := (ssetPullbackPushforwardAdj π.hom).homEquiv_naturality_left i L
    unfold ssetPullbackPushforwardAdj at h
    rw [Adjunction.mkOfHomEquiv_homEquiv] at h
    exact h.symm.trans ((congrArg E₀ hL).trans (E₀.apply_symm_apply g₀))
  let m : (Δ[n + 2] : SSet.{u}) ⟶ ssetPushforwardObj π.hom (Over.mk X.hom.hom) := (E L).left
  have hm₀ : H.ι ≫ m = g ≫ P := congrArg Over.Hom.left hnat
  have hr : Subcomplex.range m ≤ markedPushforwardSubcomplex π X := by
    rw [markedPushforwardSubcomplex_eq_fullSubcategory]
    apply range_le_fullSubcategory_of_vertices
    intro x
    let y : (H : SSet.{u}) _⦋0⦌ := ⟨x, by rw [horn_obj_zero]; trivial⟩
    have h := ConcreteCategory.congr_hom (congr_app hm₀ (op ⦋0⦌)) y
    change m.app _ x = (g.app _ y).val at h
    rw [h]
    exact (g.app _ y).property
  let l' := Subcomplex.lift m hr
  have hw : l' ≫ P = m := Subcomplex.lift_ι _ _
  refine ⟨l', ?_, ?_⟩
  · apply (cancel_mono P).1
    erw [Category.assoc, hw, hm₀]
    rfl
  · change l' ≫ P ≫ Q = σ
    rw [← Category.assoc, hw]
    exact Over.w (E L)

/-- Over every collection of chosen triangles a marked pushforward edge is
coCartesian. In particular this applies to an edge and to any chosen triangle. -/
theorem isCocartesianEdgeOver_markedPushforward {C K : MarkedSSet.{u}} [C.obj.Quasicategory]
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} (π : K ⟶ C) (hπ : innerFibrations π.hom)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ C.obj.degenerate 2 → σ ∈ T)
    (h7 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      IsLocallyCartesianEdge π.hom (stdSimplex.δ 0 ≫ σ) →
      (stdSimplex.δ 0 ≫ σ) ≫ π.hom ∈ C.marked →
      IsEquivalenceEdge ((stdSimplex.δ 2 ≫ σ) ≫ π.hom) →
      (stdSimplex.δ 2 ≫ σ ∈ K.marked ↔ stdSimplex.δ 1 ≫ σ ∈ K.marked))
    (h4 : ∀ e ∈ C.marked, IsCartesianFibration (pullback.snd π.hom e))
    (X : Over K) (hX : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T}
      (MarkedSSetOver.mk X.left X.hom.hom))
    {B : SSet.{u}} {b : B ⟶ C.obj} (hb : ∀ τ, τ ≫ b ∈ T)
    {a : (Δ[1] : SSet.{u}) ⟶ (markedPushforwardObj π X).obj}
    (ha : a ∈ (markedPushforwardObj π X).marked)
    {k : (Δ[1] : SSet.{u}) ⟶ B} (hw : a ≫ (markedPushforwardProj π X).hom = k ≫ b) :
    IsCocartesianEdgeOver (markedPushforwardProj π X).hom b a k := by
  let p := (markedPushforwardProj π X).hom
  refine ⟨hw, (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2 fun n d c sq hd ↦ ?_⟩
  let i := LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} n
  have hi : i ≫ (horn (0 + n + 2) 0).ι = stdSimplexInitialEdge (0 + n + 1) := by
    dsimp only [i]
    rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
  have h₁ : (d ≫ pullback.fst p b) ≫ p = (horn (0 + n + 2) 0).ι ≫ c ≫ b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, sq.w, Category.assoc]
  have h₂ : i ≫ d ≫ pullback.fst p b ∈ (markedPushforwardObj π X).marked := by
    erw [← Category.assoc, hd, pullback.lift_fst]
    exact ha
  obtain ⟨l, hl, hl'⟩ := exists_lift_markedPushforward π hπ hT h7 h4 X hX
    (σ := c ≫ b) (fun τ ↦ by rw [← Category.assoc]; exact hb _) h₁ hi h₂
  refine CommSq.HasLift.mk' ⟨pullback.lift l c hl', ?_, pullback.lift_snd _ _ _⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    exact hl
  · rw [Category.assoc, pullback.lift_snd]
    exact sq.w.symm

/-! ### Recognition of the marked edges -/

/-- Evaluation on the total space of the correspondence, obtained by transposing
the inclusion of the full subcomplex. -/
def markedPushforwardEvaluation {K C : MarkedSSet.{u}} (π : K ⟶ C) (X : Over K) :
    (Over.pullback π.hom).obj (Over.mk (markedPushforwardProj π X).hom) ⟶ Over.mk X.hom.hom :=
  (ssetPushforwardHomEquiv π.hom _ _).symm
    (Over.homMk (markedPushforwardSubcomplex π X).ι rfl)

/-- Testing the edge marking by evaluating against all compatible marked edges
of the middle term. -/
theorem mem_markedPushforward_iff_evaluation {K C : MarkedSSet.{u}}
    (π : K ⟶ C) (X : Over K) (a : (Δ[1] : SSet.{u}) ⟶ (markedPushforwardObj π X).obj) :
    let q := (markedPushforwardProj π X).hom
    a ∈ (markedPushforwardObj π X).marked ↔
      a ≫ q ∈ C.marked ∧ ∀ u : (Δ[1] : SSet.{u}) ⟶ pullback q π.hom,
        u ≫ pullback.fst q π.hom = a → u ≫ pullback.snd q π.hom ∈ K.marked →
        u ≫ (markedPushforwardEvaluation π X).left ∈ X.left.marked := by
  let W := markedPushforwardObj π X
  let q := (markedPushforwardProj π X).hom
  let ev := markedPushforwardEvaluation π X
  let E := ssetPushforwardHomEquiv π.hom (Over.mk q) (Over.mk X.hom.hom)
  have hE : E ev = Over.homMk (markedPushforwardSubcomplex π X).ι rfl :=
    E.apply_symm_apply _
  have h := (markedPushforwardTranspose_iff π X (markedPushforwardProj π X) ev).1
    ⟨𝟙 W, (Category.id_comp _).trans (congrArg Over.Hom.left hE.symm)⟩
  constructor
  · exact fun ha ↦ ⟨(markedPushforwardProj π X).map_mem ha, fun u hu ↦ h u (hu.symm ▸ ha)⟩
  · rintro ⟨hb, hc⟩
    let b : ofEdges (Δ[1] : SSet.{u}) {𝟙 _} ⟶ C := ofEdgesLift _ _ (a ≫ q) (by
      rintro _ rfl
      rwa [Category.id_comp])
    let j : Over.mk b.hom ⟶ Over.mk q := Over.homMk a rfl
    let i := ((Over.pullback π.hom).map j).left
    let F := (Over.pullback π.hom).map j ≫ ev
    have hi : i ≫ pullback.fst q π.hom = pullback.fst b.hom π.hom ≫ a :=
      (isPullback_overPullbackMap π.hom j).w
    have hi' : i ≫ pullback.snd q π.hom = pullback.snd b.hom π.hom :=
      Over.w ((Over.pullback π.hom).map j)
    obtain ⟨g, hg⟩ := (markedPushforwardTranspose_iff π X b F).2 (by
      intro z hz hz'
      have hk : (z ≫ i) ≫ pullback.snd q π.hom ∈ K.marked := by
        rw [Category.assoc, hi']; exact hz'
      change z ≫ i ≫ ev.left ∈ X.left.marked
      rw [← Category.assoc]
      rcases hz with hz | ⟨v, hz⟩
      · change z ≫ pullback.fst b.hom π.hom = 𝟙 _ at hz
        exact hc _ (by rw [Category.assoc, hi, ← Category.assoc, hz, Category.id_comp]) hk
      · apply h _ _ hk
        change (z ≫ i) ≫ pullback.fst q π.hom ∈ W.marked
        rw [Category.assoc, hi, ← Category.assoc, ← hz]
        exact W.const_comp_mem v a)
    have hnat := (ssetPullbackPushforwardAdj π.hom).homEquiv_naturality_left j ev
    unfold ssetPullbackPushforwardAdj at hnat
    rw [Adjunction.mkOfHomEquiv_homEquiv] at hnat
    have heq : g.hom = a := by
      apply (cancel_mono (markedPushforwardSubcomplex π X).ι).1
      exact hg.trans (congrArg Over.Hom.left (hnat.trans (congrArg (j ≫ ·) hE)))
    have hga : 𝟙 (Δ[1] : SSet.{u}) ≫ g.hom ∈ W.marked := g.map_mem (.inl rfl)
    rwa [Category.id_comp, heq] at hga

/-- A locally coCartesian vertical edge becomes an equivalence in the fiber,
and therefore maps to an equivalence under any functor. -/
private theorem equivalence_of_vertical_cocartesian {Y B : SSet.{u}} [B.Quasicategory]
    (q : Y ⟶ B) [InnerFibration q] {d : (Δ[1] : SSet.{u}) ⟶ Y}
    (hd : IsLocallyCocartesianEdge q d) {x : B _⦋0⦌} (hx : d ≫ q = SSet.const x) :
    IsEquivalenceEdge d := by
  let v : (Δ[0] : SSet.{u}) ⟶ B := SSet.const x
  let p := pullback.snd q v
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : InnerFibration p := inferInstanceAs (InnerFibration (pullback.snd q v))
  have : (pullback q v).Quasicategory := quasicategory_of_innerFibration p
  have : Y.Quasicategory := quasicategory_of_innerFibration q
  have hp : IsCocartesianFibration p := (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ stdSimplex.isTerminalObj₀)
  have w : d ≫ q = stdSimplex.σ 0 ≫ v := by rw [hx, SSet.comp_const]
  obtain ⟨w', hc⟩ := IsCocartesianEdgeOver.of_isLocallyCocartesianEdge hp w hd
  have hi := (isEquivalenceEdge_iff_nonempty_invStruct _).2
    ((isCocartesianEdge_iff_invStruct_of_kanBase p (pullback.lift _ _ w')).1 hc)
  have hm : IsEquivalenceEdge (pullback.lift _ _ w' ≫ pullback.fst q v) :=
    (equivalenceMarkingMap (pullback.fst q v)).map_mem hi
  rwa [pullback.lift_fst] at hm

/-- Compose a marked lift with a vertical locally coCartesian edge.
Evaluation pairs the triangle with a degeneracy of a marked middle edge.
The last edge of the resulting triangle lies over a constant and is invertible. -/
private theorem markedPushforward_long {C K : MarkedSSet.{u}} [K.obj.Quasicategory]
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} (π : K ⟶ C)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ C.obj.degenerate 2 → σ ∈ T)
    (X : Over K) (hX : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T}
      (MarkedSSetOver.mk X.left X.hom.hom))
    (hq : InnerFibration (markedPushforwardProj π X).hom)
    (θ : (Δ[2] : SSet.{u}) ⟶ (markedPushforwardObj π X).obj)
    (h₂ : stdSimplex.δ 2 ≫ θ ∈ (markedPushforwardObj π X).marked)
    (h₀ : IsLocallyCocartesianEdge (markedPushforwardProj π X).hom (stdSimplex.δ 0 ≫ θ))
    (hθ : θ ≫ (markedPushforwardProj π X).hom =
      stdSimplex.σ 1 ≫ (stdSimplex.δ 1 ≫ θ) ≫ (markedPushforwardProj π X).hom)
    (hm : (stdSimplex.δ 1 ≫ θ) ≫ (markedPushforwardProj π X).hom ∈ C.marked) :
    stdSimplex.δ 1 ≫ θ ∈ (markedPushforwardObj π X).marked := by
  let q := (markedPushforwardProj π X).hom
  let P := pullback.fst q π.hom
  let Q := pullback.snd q π.hom
  let ev : pullback q π.hom ⟶ X.left.obj := (markedPushforwardEvaluation π X).left
  have hev : ev ≫ X.hom.hom = Q := Over.w (markedPushforwardEvaluation π X)
  have : InnerFibration q := hq
  have : InnerFibration Q := inferInstanceAs (InnerFibration (pullback.snd q π.hom))
  have : (pullback q π.hom).Quasicategory := quasicategory_of_innerFibration Q
  have : InnerFibration X.hom.hom := hX.1
  have : X.left.obj.Quasicategory := quasicategory_of_innerFibration X.hom.hom
  refine (mem_markedPushforward_iff_evaluation π X _).2 ⟨hm, ?_⟩
  intro u hu hk
  let k := u ≫ Q
  have hw : θ ≫ q = (stdSimplex.σ 1 ≫ k) ≫ π.hom := by
    dsimp only [k, Q, q]
    rw [hθ, Category.assoc (stdSimplex.σ 1), Category.assoc u, ← pullback.condition, ← Category.assoc u, hu]
  let τ := pullback.lift θ (stdSimplex.σ 1 ≫ k) hw
  have hP : τ ≫ P = θ := pullback.lift_fst _ _ _
  have hQ : τ ≫ Q = stdSimplex.σ 1 ≫ k := pullback.lift_snd _ _ _
  have d₀ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ.{u} (0 : Fin 2) :=
    stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl
  have d₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
  have d₂ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
  have w₀ : (stdSimplex.δ 0 ≫ τ) ≫ Q = SSet.const (k.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
    rw [Category.assoc, hQ, ← Category.assoc, d₀, Category.assoc,
      stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.comp_const]
  have w₁ : stdSimplex.δ 1 ≫ τ = u := by
    apply pullback.hom_ext
    · rw [Category.assoc, hP, hu]
    · rw [Category.assoc, hQ, ← Category.assoc, d₁, Category.id_comp]
  have w₂ : (stdSimplex.δ 2 ≫ τ) ≫ Q = k := by
    rw [Category.assoc, hQ, ← Category.assoc, d₂, Category.id_comp]
  have m₂ : (stdSimplex.δ 2 ≫ τ) ≫ ev ∈ X.left.marked :=
    ((mem_markedPushforward_iff_evaluation π X _).1 h₂).2 _ (by rw [Category.assoc, hP])
      (w₂.symm ▸ hk)
  have hl : IsLocallyCocartesianEdge Q (stdSimplex.δ 0 ≫ τ) :=
    (isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback q π.hom) _).2
      (by rw [Category.assoc, hP]; exact h₀)
  have hi : IsEquivalenceEdge ((stdSimplex.δ 0 ≫ τ) ≫ ev) :=
    (equivalenceMarkingMap ev).map_mem (equivalence_of_vertical_cocartesian Q hl w₀)
  have m₀ : (stdSimplex.δ 0 ≫ τ) ≫ ev ∈ X.left.marked := by
    refine (hX.2.2.1 _).2 ⟨?_, (isCocartesianEdgeOver_id_iff _ _).2
      (IsCocartesianEdge.isLocallyCocartesianEdge ?_)⟩
    · change ((stdSimplex.δ 0 ≫ τ) ≫ ev) ≫ X.hom.hom ∈ K.marked
      rw [Category.assoc _ ev, hev, w₀]
      exact K.const_mem _
    · exact (isCocartesianEdge_iff_shared X.hom.hom _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct X.hom.hom _
          ((isEquivalenceEdge_iff_nonempty_invStruct _).1 hi))
  have mt : ((τ ≫ ev) ≫ X.hom.hom) ≫ π.hom ∈ T := by
    rw [Category.assoc τ ev, hev, hQ, Category.assoc]
    exact HigherAlgebra.comp_mem_of_edge hT _ _
  have mall : ∀ d : (Δ[1] : SSet.{u}) ⟶ Δ[2], d ≫ (τ ≫ ev) ≫ X.hom.hom ∈ K.marked := by
    intro d
    rw [Category.assoc τ ev, hev, hQ, ← Category.assoc]
    rcases endomorphism_stdSimplex_one (d ≫ stdSimplex.σ 1) with h | ⟨v, h⟩
    · rw [h, Category.id_comp]; exact hk
    · rw [h]; exact K.const_comp_mem v _
  rw [Category.assoc] at m₀ m₂
  have h := (HigherAlgebra.marked_last_iff_long hX (τ ≫ ev) mt mall m₂).1 m₀
  rw [← Category.assoc, w₁] at h
  exact h

/-- The first four fibrancy conditions of HA B.4.1 for the marked pushforward.
A lift with the right marking exists by interval extension. Outer horn lifting
recognizes the marked edges as locally coCartesian. For the reverse implication
compare a given lift with a marked one by a vertical equivalence. -/
theorem hasCocartesianMarking_markedPushforward {C K : MarkedSSet.{u}} [C.obj.Quasicategory]
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} (π : K ⟶ C)
    (hπ : categoricalFibrations π.hom) (hflat : IsFlat π.hom)
    (h4 : ∀ e ∈ C.marked, IsCartesianFibration (pullback.snd π.hom e))
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ C.obj.degenerate 2 → σ ∈ T)
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      stdSimplex.δ 2 ≫ σ ∈ K.marked → stdSimplex.δ 0 ≫ σ ∈ K.marked →
        stdSimplex.δ 1 ≫ σ ∈ K.marked)
    (h7 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      IsLocallyCartesianEdge π.hom (stdSimplex.δ 0 ≫ σ) →
      (stdSimplex.δ 0 ≫ σ) ≫ π.hom ∈ C.marked →
      IsEquivalenceEdge ((stdSimplex.δ 2 ≫ σ) ≫ π.hom) →
      (stdSimplex.δ 2 ≫ σ ∈ K.marked ↔ stdSimplex.δ 1 ≫ σ ∈ K.marked))
    (X : Over K) (hX : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T}
      (MarkedSSetOver.mk X.left X.hom.hom))
    (hcat : categoricalFibrations X.hom.hom) :
    HasCocartesianMarking C.marked T
      (MarkedSSetOver.mk (markedPushforwardObj π X) (markedPushforwardProj π X).hom) := by
  let W := markedPushforwardObj π X
  let q := (markedPushforwardProj π X).hom
  have hπ' := (innerFibration_iff _).1 ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _ hπ)).1
  have : InnerFibration π.hom := (innerFibration_iff _).2 hπ'
  have : K.obj.Quasicategory := quasicategory_of_innerFibration π.hom
  have hq : InnerFibration q := (innerFibration_iff _).2
    (innerFibrations_markedPushforward π hπ hflat X hcat)
  have hlocal (a : (Δ[1] : SSet.{u}) ⟶ W.obj) (ha : a ∈ W.marked) :
      IsLocallyCocartesianEdge q a :=
    (isCocartesianEdgeOver_id_iff q a).1
      (isCocartesianEdgeOver_markedPushforward π hπ' hT h7 h4 X hX
        (HigherAlgebra.comp_mem_of_edge hT _) ha (Category.id_comp _).symm)
  refine ⟨hq, ?_, ?_, ?_⟩
  · intro e he
    apply (isCocartesianFibration_pullback_snd_iff q e).2
    intro x hx
    obtain ⟨a, ha, h₁, h₂⟩ := exists_markedPushforward_lift π hT hcomp h7 X hX he (h4 e he) x hx
    exact ⟨a, h₁, h₂, hlocal a ha⟩
  · intro a
    change a ∈ W.marked ↔ a ≫ q ∈ C.marked ∧ IsCocartesianEdgeOver q (a ≫ q) a (𝟙 _)
    rw [isCocartesianEdgeOver_id_iff]
    refine ⟨fun ha ↦ ⟨(markedPushforwardProj π X).map_mem ha, hlocal a ha⟩, ?_⟩
    rintro ⟨he, hl⟩
    obtain ⟨a', ha', h₁, h₂⟩ := exists_markedPushforward_lift π hT hcomp h7 X hX he
      (h4 _ he) (stdSimplex.δ 1 ≫ a) (Category.assoc _ _ _)
    let b := stdSimplex.σ (1 : Fin 2) ≫ a ≫ q
    have hb : ∀ τ, τ ≫ b ∈ T :=
      HigherAlgebra.comp_mem_of_mem hT (HigherAlgebra.comp_mem_of_edge hT _ _)
    have d₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
      stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
    have d₂ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
      stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
    have hc := isCocartesianEdgeOver_markedPushforward π hπ' hT h7 h4 X hX hb ha'
      (k := stdSimplex.δ 2) (by dsimp only [b]; rw [h₂, reassoc_of% d₂])
    obtain ⟨θ, ht₂, ht₁, ht⟩ := HigherAlgebra.exists_triangle (f := q) (d := a) hc h₁
      (by dsimp only [b]; rw [reassoc_of% d₁])
    have hθ : IsCocartesianEdgeOver q (θ ≫ q) (stdSimplex.δ 2 ≫ θ) (stdSimplex.δ 2) := by
      rw [ht, ht₂]
      exact hc
    have ht₀ := (HigherAlgebra.isLocallyCocartesianEdge_triangle_iff θ hθ).2 (ht₁.symm ▸ hl)
    rw [← ht₁]
    exact markedPushforward_long π hT X hX hq θ (ht₂.symm ▸ ha') ht₀
      (by rw [ht₁]; exact ht) (by rw [ht₁]; exact he)
  · intro a ha σ hσ hw
    exact isCocartesianEdgeOver_markedPushforward π hπ' hT h7 h4 X hX
      (HigherAlgebra.comp_mem_of_mem hT hσ) ha hw

/-! ### Limit classifiers and strict extension of marked sections -/

open HigherAlgebra.Quasicategory (IsClassifiedByLimitDiagram
  isLimitDiagram_iff_categoricalEquivalences_cocartesianSectionsOpRestriction
  categoricalEquivalences_cocartesianSectionsOpRestriction
  isRelativeLimitDiagram_of_isPullback exists_section_of_categoricalEquivalences)

section Cones

variable {C B D : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ C)}
  {T : Set ((Δ[2] : SSet.{u}) ⟶ C)} {X : MarkedSSetOver C}

private theorem marked_sections_pullback_iff (hX : HasCocartesianMarking MS T X)
    {d : B ⟶ C} (h₁ : ∀ e, e ≫ d ∈ MS) (h₂ : ∀ σ, σ ≫ d ∈ T)
    (s : D ⟶ pullback X.hom.hom d) :
    (∀ e, e ≫ s ≫ pullback.fst X.hom.hom d ∈ X.left.marked) ↔
    ∀ e, IsCocartesianEdge (pullback.snd X.hom.hom d) (e ≫ s) := by
  refine forall_congr' fun e ↦ ?_
  have h := hX.isCocartesianFibration_pullback_snd d h₁ h₂
  rw [← isCocartesianEdgeOver_fst_snd_iff, ← Category.assoc, hX.marked_eq]
  refine ⟨fun he ↦ .of_isLocallyCocartesianEdge h ?_ he.2,
    fun he ↦ ⟨?_, he.isLocallyCocartesianEdge⟩⟩
  · simp only [Category.assoc, pullback.condition]
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact h₁ _

/-- The section criterion of HA B.0.26, used here in the direction which constructs
the classifier. The last pattern condition and extension of marked sections
together imply the penultimate pattern condition. -/
theorem isClassifiedByLimitDiagram_of_marked_extensions
    (hX : HasCocartesianMarking MS T X)
    {d : simplicialLeftCone D ⟶ C} (h₁ : ∀ e, e ≫ d ∈ MS) (h₂ : ∀ σ, σ ≫ d ∈ T)
    (hL : CocartesianSectionsAreLimits X.hom.hom d)
    (he : ∀ t : D ⟶ X.left.obj, t ≫ X.hom.hom = simplicialLeftConeDiagram.app D ≫ d →
      (∀ e, e ≫ t ∈ X.left.marked) → ∃ s, s ≫ X.hom.hom = d ∧
        simplicialLeftConeDiagram.app D ≫ s = t ∧ ∀ e, e ≫ s ∈ X.left.marked) :
    IsClassifiedByLimitDiagram (pullback.snd X.hom.hom d) := by
  have : InnerFibration X.hom.hom := hX.1
  obtain ⟨χ, hχ⟩ := HigherToposTheory.exists_classifiesCocartesianFibration
    (hX.isCocartesianFibration_pullback_snd d h₁ h₂)
  refine ⟨(uliftLeftConeIso.{u, u + 1} D).inv ≫ χ, by rw [Iso.hom_inv_id_assoc]; exact hχ,
    (isLimitDiagram_iff_categoricalEquivalences_cocartesianSectionsOpRestriction hχ).2
      (categoricalEquivalences_cocartesianSectionsOpRestriction hχ.2.1 ?_ ?_)⟩
  · intro s hs hc
    refine isRelativeLimitDiagram_of_isPullback (IsPullback.of_hasPullback _ _) (hL _ ?_ ?_)
    · rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
    · intro e
      have hv := (isCocartesianEdgeOver_fst_snd_iff _ _ _).2 (hc e)
      rwa [Category.assoc, Category.assoc, hs, Category.comp_id] at hv
  · intro t ht hc
    obtain ⟨s, hs, hst, hm⟩ := he (t ≫ pullback.fst _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ht])
      ((marked_sections_pullback_iff hX h₁ h₂ t).2 hc)
    let l := pullback.lift s (𝟙 _) (hs.trans (Category.id_comp _).symm)
    have hl : l ≫ pullback.fst X.hom.hom d = s := pullback.lift_fst _ _ _
    have hl' : l ≫ pullback.snd X.hom.hom d = 𝟙 _ := pullback.lift_snd _ _ _
    refine ⟨l, hl', ?_, (marked_sections_pullback_iff hX h₁ h₂ l).1 (by rw [hl]; exact hm)⟩
    apply pullback.hom_ext
    · rw [Category.assoc, hl, hst]
    · rw [Category.assoc, hl', ht, Category.comp_id]

open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing

private theorem marked_endpoint_of_vertical (hX : HasCocartesianMarking MS T X)
    {d : B ⟶ C} (h₁ : ∀ e, e ≫ d ∈ MS) (h₂ : ∀ σ, σ ≫ d ∈ T)
    (H : B ⊗ Δ[1] ⟶ X.left.obj) (hH : H ≫ X.hom.hom = fst _ _ ≫ d)
    (hv : ∀ v : B _⦋0⦌, IsCocartesianEdge X.hom.hom (lift (SSet.const v) (𝟙 _) ≫ H))
    (h₀ : ∀ e, e ≫ ι₀ ≫ H ∈ X.left.marked) :
    ∀ e, e ≫ ι₁ ≫ H ∈ X.left.marked := by
  intro e
  let square := (e ▷ Δ[1]) ≫ H
  have vert (i : Fin 2) : leftCylinderEndpoint i Δ[1] ≫ square ∈ X.left.marked := by
    have w : leftCylinderEndpoint i Δ[1] ≫ (e ▷ Δ[1]) =
        lift (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm i))) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.const_comp]
    dsimp only [square]
    rw [← Category.assoc, w, hX.marked_eq]
    refine ⟨?_, (hv _).isLocallyCocartesianEdge⟩
    rw [Category.assoc, hH, ← Category.assoc]
    exact h₁ _
  have side (σ : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
      (h : stdSimplex.δ 2 ≫ σ ≫ square ∈ X.left.marked) :=
    HigherAlgebra.marked_last_iff_long hX (σ ≫ square)
      (by
        simp only [square, Category.assoc, hH]
        simpa only [Category.assoc] using h₂ (σ ≫ e ▷ _ ≫ fst _ _))
      (fun k ↦ by
        simp only [square, Category.assoc, hH]
        simpa only [Category.assoc] using h₁ (k ≫ σ ≫ e ▷ _ ≫ fst _ _)) h
  have h : stdSimplex.δ 1 ≫ triangle10 ≫ square = stdSimplex.δ 1 ≫ triangle01 ≫ square := by
    rw [← Category.assoc, δ₁_triangle10, ← Category.assoc _ triangle01, δ₁_triangle01]
  have hg := glue_unique _ _ h square rfl rfl
  have lo := side triangle10 (by
    rw [← horizontal0_glue _ _ h, ← hg]
    simpa only [square, ι₀_comp_assoc] using h₀ e)
  have hi := side triangle01 (by rw [← vertical0_glue _ _ h, ← hg]; exact vert 0)
  rw [← vertical1_glue _ _ h, ← hg, h] at lo
  rw [← horizontal1_glue _ _ h, ← hg] at hi
  simpa only [square, ι₁_comp_assoc] using hi.2 (lo.1 (vert 1))

private theorem exists_marked_extension_of_homotopy [C.Quasicategory]
    (hX : HasCocartesianMarking MS T X)
    {d : B ⟶ C} (h₁ : ∀ e, e ≫ d ∈ MS) (h₂ : ∀ σ, σ ≫ d ∈ T)
    (i : D ⟶ B) [Mono i] (s : B ⟶ X.left.obj) (hs : s ≫ X.hom.hom = d)
    (hm : ∀ e, e ≫ s ∈ X.left.marked)
    (φ : D ⊗ Δ[1] ⟶ X.left.obj) (hφ : φ ≫ X.hom.hom = fst _ _ ≫ i ≫ d)
    (h₀ : ι₀ ≫ φ = i ≫ s)
    (hv : ∀ v : D _⦋0⦌, IsCocartesianEdge X.hom.hom (lift (SSet.const v) (𝟙 _) ≫ φ)) :
    ∃ l, l ≫ X.hom.hom = d ∧ i ≫ l = ι₁ ≫ φ ∧ ∀ e, e ≫ l ∈ X.left.marked := by
  have : InnerFibration X.hom.hom := hX.1
  let A := Subcomplex.range i
  let r := inv (Subcomplex.toRange i)
  have hr : r ≫ i = A.ι := by rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  obtain ⟨H, hH₀, hA, hH, hV⟩ :=
    exists_cocartesian_homotopy (p := X.hom.hom) A s (r ▷ _ ≫ φ) (fst _ _ ≫ d)
      (by rw [ι₀_comp_assoc, h₀, ← Category.assoc, hr])
      (by rw [hs, ι₀_fst_assoc])
      (by rw [Category.assoc, hφ, ← Category.assoc, whiskerRight_fst, Category.assoc,
        ← Category.assoc r, hr, CartesianMonoidalCategory.whiskerRight_fst_assoc])
      (fun v ↦ by
        rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
        exact hv _)
      (fun v _ ↦ by
        refine ⟨SSet.const (s.app _ v), const_app_zero_vertex _ _, ?_,
          (isCocartesianEdge_iff_shared _ _).2
            (LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _)⟩
        rw [← SSet.const_comp, Category.assoc, hs, ← Category.assoc, lift_fst])
  refine ⟨ι₁ ≫ H, by rw [Category.assoc, hH, ι₁_fst_assoc], ?_,
    marked_endpoint_of_vertical hX h₁ h₂ H hH hV (by rw [hH₀]; exact hm)⟩
  have w : A.ι ≫ ι₁ ≫ H = r ≫ ι₁ ≫ φ := by rw [← ι₁_comp_assoc, hA, ι₁_comp_assoc]
  rw [← Subcomplex.toRange_ι i, Category.assoc, w, ← Category.assoc,
    IsIso.hom_inv_id, Category.id_comp]

/-- A limit classifier on the input supplies strict extensions of the marked
sections. First lift the section up to equivalence, then extend the equivalence
through the ambient inner fibration to enforce the specified restriction. -/
theorem extends_marked_sections_of_classified [C.Quasicategory]
    (hX : HasCocartesianMarking MS T X)
    {d : simplicialLeftCone D ⟶ C} (h₁ : ∀ e, e ≫ d ∈ MS) (h₂ : ∀ σ, σ ≫ d ∈ T)
    (h : IsClassifiedByLimitDiagram (pullback.snd X.hom.hom d))
    (t : D ⟶ X.left.obj) (ht : t ≫ X.hom.hom = simplicialLeftConeDiagram.app D ≫ d)
    (hm : ∀ e, e ≫ t ∈ X.left.marked) :
    ∃ s, s ≫ X.hom.hom = d ∧ simplicialLeftConeDiagram.app D ≫ s = t ∧
      ∀ e, e ≫ s ∈ X.left.marked := by
  have : InnerFibration X.hom.hom := hX.1
  let i := simplicialLeftConeDiagram.app D
  have : Mono i := HigherAlgebra.Quasicategory.mono_simplicialLeftConeDiagram D
  let f := pullback.fst X.hom.hom d
  let q := pullback.snd X.hom.hom d
  let t' := pullback.lift t i ht
  have htf : t' ≫ f = t := pullback.lift_fst _ _ _
  have htq : t' ≫ q = i := pullback.lift_snd _ _ _
  have w : f ≫ X.hom.hom = q ≫ d := pullback.condition
  obtain ⟨χ, hχ, hl⟩ := h
  have hc := (isLimitDiagram_iff_categoricalEquivalences_cocartesianSectionsOpRestriction hχ).1
    (by
      have hdiag : (uliftLeftConeIso.{u, u + 1} D).inv ≫
          ((uliftLeftConeIso.{u, u + 1} D).hom ≫ χ) = χ :=
        (uliftLeftConeIso D).inv_hom_id_assoc χ
      exact (iff_of_eq (congrArg IsLimitDiagram hdiag)).2 hl)
  obtain ⟨s, φ, hs, hs', hφ, h₀, h₁', hv⟩ :=
    exists_section_of_categoricalEquivalences hχ.2.1 (𝟙 _) i hc
      (htq.trans (Category.comp_id i).symm)
      ((marked_sections_pullback_iff hX h₁ h₂ t').1 (by
        change ∀ e, e ≫ t' ≫ f ∈ X.left.marked
        rw [htf]
        exact hm))
  have hsf : (s ≫ f) ≫ X.hom.hom = d := by
    rw [Category.assoc, w, ← Category.assoc, hs, Category.id_comp]
  have hφf : (φ ≫ f) ≫ X.hom.hom = fst _ _ ≫ i ≫ d := by
    rw [Category.assoc, w, ← Category.assoc, hφ, Category.comp_id, Category.assoc]
  have hφ₀ : ι₀ ≫ φ ≫ f = i ≫ s ≫ f := by rw [← Category.assoc, h₀, Category.assoc]
  have hφ₁ : ι₁ ≫ φ ≫ f = t := by rw [← Category.assoc, h₁', htf]
  rw [← hφ₁]
  refine exists_marked_extension_of_homotopy hX h₁ h₂ i _ hsf
    ((marked_sections_pullback_iff hX h₁ h₂ s).2 hs') _ hφf hφ₀ fun v ↦ ?_
  apply (isCocartesianEdge_iff_shared _ _).2
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct
  refine ⟨((hv v).some.map f).ofEq ?_⟩
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

end Cones

/-! ### Comparing sections with comma categories -/

open LeanFormalizations.Quasicategories (boundaryOneFamily boundaryEndpointSimplex
  boundaryOneFamily_app_endpoint hasLift_of_firstVertices_of_cells)

/-- A section through relatively initial vertices is left anodyne. Fill the
cylinder relative to the section and both ends. Each missing simplex begins
at the initial end, where the specified vertices are relatively initial. -/
theorem isLeftAnodyne_of_section_relativeInitial {B E : SSet.{u}} (q : E ⟶ B) (s : B ⟶ E)
    (hs : s ≫ q = 𝟙 _) (h : ∀ b : B _⦋0⦌, IsRelativeInitialVertex q (s.app _ b)) :
    IsLeftAnodyne s := by
  let A := Subcomplex.range s
  let I := boundary.{u} 1
  let U := A.unionProd I
  let f := q ≫ s
  let u := boundaryOneFamily f (𝟙 E)
  let v := fst (A : SSet.{u}) (Δ[1] : SSet.{u}) ≫ A.ι
  have hsf : s ≫ f = s := by rw [show f = q ≫ s from rfl, ← Category.assoc, hs, Category.id_comp]
  have hf : A.ι ≫ f = A.ι := by
    rw [← cancel_epi (Subcomplex.toRange s), ← Category.assoc,
      Subcomplex.toRange_ι, hsf]
  have huv : A.ι ▷ _ ≫ u = _ ◁ I.ι ≫ v := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, t⟩
    change (if (stdSimplex.asOrderHom t.1) 0 = 0 then f.app d (A.ι.app d a)
      else A.ι.app d a) = A.ι.app d a
    split
    · exact ConcreteCategory.congr_hom (congr_app hf d) a
    · rfl
  let po := Subcomplex.unionProd.isPushout A I
  let w := po.desc u v huv
  have hw : Subcomplex.unionProd.ι₁ A I ≫ w = u := po.inl_desc _ _ _
  have hw' : Subcomplex.unionProd.ι₂ A I ≫ w = v := po.inr_desc _ _ _
  have sq : CommSq w U.ι q (fst _ _ ≫ q) := by
    constructor
    apply po.hom_ext
    · rw [← Category.assoc, hw, Subcomplex.unionProd.ι₁_ι_assoc,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      have hq : f ≫ q = q := by rw [show f = q ≫ s from rfl, Category.assoc, hs, Category.comp_id]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨a, t⟩
      change q.app d (if (stdSimplex.asOrderHom t.1) 0 = 0 then f.app d a else a) = q.app d a
      split
      · exact ConcreteCategory.congr_hom (congr_app hq d) a
      · rfl
    · rw [← Category.assoc, hw', Subcomplex.unionProd.ι₂_ι_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
      exact Category.assoc _ _ _
  have hl : sq.HasLift := by
    refine hasLift_of_firstVertices_of_cells sq (IsRelativeInitialVertex q) ?_ ?_
      (fun d _ _ t ht ↦ (isRelativeInitialVertex_iff_boundary q _).1 ht d t rfl)
    · intro a
      have ha : a.2 ∈ I.obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 1 (by decide)]
        trivial
      exact ⟨⟨a, (Subcomplex.mem_unionProd_iff _ _ a).2 (Or.inl ha)⟩, rfl⟩
    · intro d c
      have ht : Function.Surjective (stdSimplex.asOrderHom c.simplex.2) := by
        by_contra hn
        exact c.notMem ⟨⟨_, (Subcomplex.mem_unionProd_iff _ _ c.simplex).2 (Or.inl hn)⟩, rfl⟩
      let x := c.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      let t : (∂Δ[1] : SSet.{u}) _⦋0⦌ := boundaryEndpointSimplex 0
      let a : (E ⊗ (I : SSet.{u})) _⦋0⦌ := (x.1, t)
      refine ⟨(Subcomplex.unionProd.ι₁ A I).app _ a, ?_, ?_⟩
      · refine (ConcreteCategory.congr_hom (congr_app (Subcomplex.unionProd.ι₁_ι A I) _) a).trans ?_
        change (x.1, t.1) = (x.1, x.2)
        refine Prod.ext rfl ?_
        change t.1 = ((SSet.yonedaEquiv.symm c.simplex).app _
          (stdSimplex.obj₀Equiv.symm 0)).2
        rw [show stdSimplex.obj₀Equiv.symm 0 =
          stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ 0) from rfl,
          SSet.yonedaEquiv_symm_app_objEquiv_symm]
        apply SSet.stdSimplex.ext
        intro i
        fin_cases i
        exact (HigherToposTheory.first_eq_zero_of_surjective _ ht).symm
      · rw [← NatTrans.comp_app_apply, hw]
        exact h (q.app _ x.1)
  have hEnd : E ◁ I.ι ≫ sq.lift = u := by
    rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, sq.fac_left, hw]
  have endpt (i : Fin 2) :
      lift (𝟙 E) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ sq.lift =
        if i = 0 then f else 𝟙 E := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    let pair : (E ⊗ (I : SSet.{u})).obj d := (a, boundaryEndpointSimplex i)
    exact (ConcreteCategory.congr_hom (congr_app hEnd d) pair).trans
      (boundaryOneFamily_app_endpoint f (𝟙 E) i a)
  refine isLeftAnodyne_of_section_fixedHomotopy q s hs sq.lift (endpt 0) (endpt 1) ?_
  have hfix : A.ι ▷ _ ≫ sq.lift = v := by
    rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, sq.fac_left, hw']
  rw [← Subcomplex.toRange_ι s, MonoidalCategory.comp_whiskerRight, Category.assoc, hfix]
  exact CartesianMonoidalCategory.whiskerRight_fst_assoc _ _ _

open HigherToposTheory.PointwiseKanExtension (rightCommaLink IsRelativeLimitDiagram)
open HigherAlgebra.Quasicategory (rightCommaCone rightCommaTarget rightCommaLink_hom_ext
  point_comp_map_rightCommaCone diagram_rightCommaCone exists_map_comp_rightCommaCone
  isRelativeLimitDiagram_iff_of_leftAnodyneExtensions exists_leftCone_extension)
open LeanFormalizations.Quasicategories (boundaryFirstVertex prefixPointJoinBoundaryIso
  prefixPointJoinBoundaryIso_hom_ι prefixPointJoinStdIso)

section Comma

variable {B D S : SSet.{u}} {T : ObjectProperty B.HomotopyCategory} {x : B _⦋0⦌}

/-- Relative version of the outer-horn calculation for coCartesian reflections.
Over a cone in the base, a coCartesian outgoing edge is relatively initial
in the comma category of arrows to the diagram. -/
theorem isRelativeInitialVertex_rightCommaLink
    (r : B ⟶ S) (u : simplicialLeftCone D ⟶ S)
    [Mono (simplicialLeftConeDiagram.app D ≫ u)]
    (m : rightCommaLink T x ⟶ D)
    (hm : rightCommaCone T x ≫ r = simplicialLeftConeFunctor.map m ≫ u)
    (v : (rightCommaLink T x) _⦋0⦌)
    (hc : IsCocartesianEdge r ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm v) ≫ rightCommaCone T x)) :
    IsRelativeInitialVertex m v := by
  rw [isRelativeInitialVertex_iff_boundary]
  intro n f b sq hf
  obtain ⟨k, rfl⟩ : ∃ k, n = 0 + k := ⟨n, (Nat.zero_add n).symm⟩
  let φ := simplicialLeftConeFunctor.map f ≫ rightCommaCone T x
  let ψ := simplicialLeftConeFunctor.map b ≫ u
  let i := (boundary (0 + k + 1)).ι
  have hw : φ ≫ r = simplicialLeftConeFunctor.map i ≫ ψ := by
    dsimp only [φ, ψ, i]
    rw [Category.assoc, hm, ← Functor.map_comp_assoc, sq.w, Functor.map_comp_assoc]
  let e : simplicialLeftCone (∂Δ[0 + k + 1] : SSet.{u}) ≅ (Λ[0 + k + 2, 0] : SSet.{u}) :=
    prefixPointJoinBoundaryIso (0 + k + 1)
  let e' : simplicialLeftCone (Δ[0 + k + 1] : SSet.{u}) ≅ Δ[0 + k + 2] :=
    prefixPointJoinStdIso (0 + k + 1)
  have he : e.hom ≫ (horn (0 + k + 2) 0).ι = simplicialLeftConeFunctor.map i ≫ e'.hom :=
    prefixPointJoinBoundaryIso_hom_ι _
  have lifting : CommSq (e.inv ≫ φ) (horn (0 + k + 2) 0).ι r (e'.inv ≫ ψ) := ⟨by
    rw [← cancel_epi e.hom, reassoc_of% he, Iso.hom_inv_id_assoc, Category.assoc,
      Iso.hom_inv_id_assoc, hw]⟩
  have hv : SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + k)) ≫ f = SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_comp, hf]
  have edge : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge k ≫ e.inv ≫ φ =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm v) ≫ rightCommaCone T x := by
    have h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} k =
        HigherToposTheory.firstOuterHornInitialEdge k := by
      rw [← cancel_mono (horn (0 + k + 2) 0).ι, HigherToposTheory.firstOuterHornInitialEdge_ι]
      exact LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι k
    rw [h, ← boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso]
    change (boundaryConeInitialEdge k ≫ e.hom) ≫ e.inv ≫ φ = _
    refine (Category.assoc _ _ _).trans
      ((congrArg (boundaryConeInitialEdge k ≫ ·) (e.hom_inv_id_assoc φ)).trans ?_)
    refine (Category.assoc _ _ _).trans
      (congrArg ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ ·) ?_)
    exact (Functor.map_comp_assoc simplicialLeftConeFunctor _ _ _).symm.trans
      (congrArg (simplicialLeftConeFunctor.map · ≫ rightCommaCone T x) hv)
  have := (isCocartesianEdge_iff_hasLift_firstOuterHorn r _).1 hc k lifting edge
  let c := e'.hom ≫ lifting.lift
  have h₁ : simplicialLeftConeFunctor.map i ≫ c = φ := by
    rw [← Category.assoc, ← he, Category.assoc, lifting.fac_left, Iso.hom_inv_id_assoc]
  have h₂ : c ≫ r = ψ := by rw [Category.assoc, lifting.fac_right, Iso.hom_inv_id_assoc]
  let a := simplicialLeftConeDiagram.app _ ≫ c
  have ha : i ≫ a = f ≫ rightCommaTarget T x ≫ (fullSubcategory B T).ι := by
    dsimp only [a]
    refine (simplicialLeftConeDiagram.naturality_assoc i c).trans ?_
    rw [h₁]
    dsimp only [φ]
    rw [← simplicialLeftConeDiagram.naturality_assoc, diagram_rightCommaCone]
    rfl
  have hr : Subcomplex.range a ≤ fullSubcategory B T := by
    apply range_le_fullSubcategory_of_vertices
    intro y
    let y' : (∂Δ[0 + k + 1] : SSet.{u}) _⦋0⦌ :=
      ⟨y, by rw [boundary_obj_eq_univ 0 _ (Nat.succ_pos _)]; trivial⟩
    change T (HomotopyCategory.mk ((i ≫ a).app _ y'))
    rw [ha]
    exact (mem_fullSubcategory_obj_zero _ _).1 ((f ≫ rightCommaTarget T x).app _ y').2
  obtain ⟨t, ht, -⟩ := exists_map_comp_rightCommaCone (T := T) (x := x)
    c (Subcomplex.lift a hr) (by
      rw [← point_comp_map_rightCommaCone f]
      change _ = _ ≫ φ
      rw [← h₁, ← simplicialLeftConePoint.naturality_assoc]
      exact (Category.id_comp _).symm) (Subcomplex.lift_ι _ _).symm
  refine CommSq.HasLift.mk' ⟨t, rightCommaLink_hom_ext ?_, ?_⟩
  · rw [Functor.map_comp, Category.assoc, ht]
    exact h₁
  · have hw' : simplicialLeftConeFunctor.map (t ≫ m) ≫ u = simplicialLeftConeFunctor.map b ≫ u := by
      rw [Functor.map_comp_assoc, ← hm, ← Category.assoc, ht]
      exact h₂
    apply (cancel_mono (simplicialLeftConeDiagram.app D ≫ u)).1
    exact (simplicialLeftConeDiagram.naturality_assoc (t ≫ m) u).trans
      ((congrArg (simplicialLeftConeDiagram.app _ ≫ ·) hw').trans
        (simplicialLeftConeDiagram.naturality_assoc b u).symm)

/-- A lift of the cone at `x` along coCartesian legs induces a left anodyne
map into the comma category, provided its projection is the tautological cone.
This identifies the smaller diagram on which the relative limit can be tested. -/
theorem isLeftAnodyne_rightCommaLink
    (r : B ⟶ S) (u : simplicialLeftCone D ⟶ S)
    [Mono (simplicialLeftConeDiagram.app D ≫ u)]
    (m : rightCommaLink T x ⟶ D)
    (hm : rightCommaCone T x ≫ r = simplicialLeftConeFunctor.map m ≫ u)
    (s : simplicialLeftCone D ⟶ B) (hs : s ≫ r = u)
    (hx : simplicialLeftConePoint.app D ≫ s = SSet.const x)
    (ht : Subcomplex.range (simplicialLeftConeDiagram.app D ≫ s) ≤ fullSubcategory B T)
    (hc : ∀ d : (Δ[0] : SSet.{u}) ⟶ D, IsCocartesianEdge r
      ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        simplicialLeftConeFunctor.map d ≫ s)) :
    ∃ j : D ⟶ rightCommaLink T x, simplicialLeftConeFunctor.map j ≫ rightCommaCone T x = s ∧
      IsLeftAnodyne j := by
  obtain ⟨j, hj, -⟩ := exists_map_comp_rightCommaCone s (Subcomplex.lift _ ht) hx
    (Subcomplex.lift_ι _ _).symm
  have hju : simplicialLeftConeFunctor.map (j ≫ m) ≫ u = u := by
    rw [Functor.map_comp_assoc, ← hm, ← Category.assoc, hj, hs]
  have hjm : j ≫ m = 𝟙 D := by
    apply (cancel_mono (simplicialLeftConeDiagram.app D ≫ u)).1
    rw [Category.id_comp]
    exact (simplicialLeftConeDiagram.naturality_assoc (j ≫ m) u).trans
      (congrArg (simplicialLeftConeDiagram.app _ ≫ ·) hju)
  refine ⟨j, hj, isLeftAnodyne_of_section_relativeInitial m j hjm fun d ↦
    isRelativeInitialVertex_rightCommaLink r u m hm _ ?_⟩
  rw [← SSet.yonedaEquiv_symm_comp]
  exact (congrArg (fun k ↦ IsCocartesianEdge r
    ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ k))
    ((Functor.map_comp_assoc simplicialLeftConeFunctor _ _ _).trans
      (congrArg (simplicialLeftConeFunctor.map _ ≫ ·) hj))).mpr (hc _)

end Comma

section Join

open scoped CategoryTheory.Prod
open LeanFormalizations.Quasicategories (color color_ext pure_left pure_right
  stdSimplex_hom_ext_on_vertices inl_color inr_color endpoint)

variable {B D L R : SSet.{u}}

/-- A map of joins respecting the two blocks is determined by its two restrictions.
The color map reads the cut of a simplex. -/
private theorem simplicialJoin_map_of_restrictions
    {f : simplicialJoin B D ⟶ simplicialJoin L R} {a : B ⟶ L} {b : D ⟶ R}
    (h₁ : simplicialJoinInl B D ≫ f = a ≫ simplicialJoinInl L R)
    (h₂ : simplicialJoinInr B D ≫ f = b ≫ simplicialJoinInr L R) :
    f = simplicialJoinBifunctor.map (a ×ₘ b) := by
  let g := simplicialJoinBifunctor.map (a ×ₘ b)
  have hl : simplicialJoinInl B D ≫ f = simplicialJoinInl B D ≫ g :=
    h₁.trans (simplicialJoinInl_naturality _ _).symm
  have hr : simplicialJoinInr B D ≫ f = simplicialJoinInr B D ≫ g :=
    h₂.trans (simplicialJoinInr_naturality _ _).symm
  refine color_ext f g ?_ ?_
  · apply stdSimplex_hom_ext_on_vertices
    intro x
    rcases simplicialJoin_vertex_mem_range B D x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ConcreteCategory.congr_hom (congr_app ((reassoc_of% hl) (color L R)) _) y
    · exact ConcreteCategory.congr_hom (congr_app ((reassoc_of% hr) (color L R)) _) y
  · intro k t i ht
    have hcol : g ≫ color L R = color B D :=
      LeanFormalizations.Quasicategories.simplicialJoinColor_naturality a b
    erw [hcol] at ht
    fin_cases i
    · obtain ⟨l, rfl⟩ := pure_left t ht
      exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) hl).trans (Category.assoc _ _ _).symm)
    · obtain ⟨l, rfl⟩ := pure_right t ht
      exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) hr).trans (Category.assoc _ _ _).symm)

/-- The objects over the second factor of a join. -/
def joinRightProperty (p : B ⟶ simplicialJoin L R) :
    ObjectProperty B.HomotopyCategory :=
  fun x ↦ (p ≫ LeanFormalizations.Quasicategories.simplicialJoinColor L R).app _
    (HomotopyCategory.objEquiv x) = stdSimplex.obj₀Equiv.symm 1

/-- The composite lands in the right factor exactly when each vertex does. -/
theorem range_joinRightProperty_iff (p : B ⟶ simplicialJoin L R) (f : D ⟶ B) :
    Subcomplex.range f ≤ fullSubcategory B (joinRightProperty p) ↔
      ∃ g : D ⟶ R, f ≫ p = g ≫ simplicialJoinInr L R := by
  constructor
  · intro h
    apply pure_right
    apply stdSimplex_hom_ext_on_vertices
    intro d
    have hd := (mem_fullSubcategory_obj_zero _ _).1 (h _ ⟨d, rfl⟩)
    exact hd.trans (const_app_zero_vertex _ _).symm
  · rintro ⟨g, hg⟩
    apply range_le_fullSubcategory_of_vertices
    intro d
    change ((f ≫ p) ≫ color L R).app (op ⦋0⦌) d = stdSimplex.obj₀Equiv.symm 1
    have hw : (f ≫ p) ≫ color L R = endpoint D 1 := by
      rw [hg]
      exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (inr_color L R)).trans (SSet.comp_const _ _))
    exact (ConcreteCategory.congr_hom (congr_app hw _) d).trans (const_app_zero_vertex _ _)

/-- Every vertex outside the right factor comes from the left factor. -/
theorem exists_joinLeft_of_not_joinRightProperty
    (p : B ⟶ simplicialJoin L R) {x : B _⦋0⦌}
    (hx : ¬ joinRightProperty p (HomotopyCategory.mk x)) :
    ∃ a : (Δ[0] : SSet.{u}) ⟶ L, SSet.const x ≫ p = a ≫ simplicialJoinInl L R := by
  rcases simplicialJoin_vertex_mem_range L R (p.app _ x) with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨SSet.const v, by rw [SSet.const_comp, SSet.const_comp, hv]⟩
  · apply (hx _).elim
    change (color L R).app _ (p.app _ x) = stdSimplex.obj₀Equiv.symm 1
    rw [← hv]
    exact (ConcreteCategory.congr_hom (congr_app (inr_color L R) _) v).trans
      (const_app_zero_vertex _ _)

/-- The comma category for the right factor of a join can be tested on a
lift of the cone whose legs are coCartesian. -/
theorem isLeftAnodyne_comma_join
    (p : B ⟶ simplicialJoin L R) (a : (Δ[0] : SSet.{u}) ⟶ L)
    (s : simplicialLeftCone R ⟶ B)
    (hs : s ≫ p = simplicialJoinBifunctor.map (a ×ₘ 𝟙 R))
    {x : B _⦋0⦌} (hx : simplicialLeftConePoint.app R ≫ s = SSet.const x)
    (hc : ∀ d : (Δ[0] : SSet.{u}) ⟶ R, IsCocartesianEdge p
      ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        simplicialLeftConeFunctor.map d ≫ s)) :
    ∃ j : R ⟶ rightCommaLink (joinRightProperty p) x,
      simplicialLeftConeFunctor.map j ≫ rightCommaCone (joinRightProperty p) x = s ∧
      IsLeftAnodyne j := by
  let T := joinRightProperty p
  let u := simplicialJoinBifunctor.map (a ×ₘ 𝟙 R)
  have h₁ : simplicialLeftConePoint.app R ≫ u = a ≫ simplicialJoinInl L R :=
    simplicialJoinInl_naturality _ _
  have h₂ : simplicialLeftConeDiagram.app R ≫ u = 𝟙 R ≫ simplicialJoinInr L R :=
    simplicialJoinInr_naturality _ _
  have : Mono (simplicialLeftConeDiagram.app R ≫ u) := by
    rw [h₂, Category.id_comp]
    exact LeanFormalizations.Quasicategories.mono_inr _ _
  let v := rightCommaCone T x
  have hr : Subcomplex.range (simplicialLeftConeDiagram.app _ ≫ v) ≤ fullSubcategory B T := by
    rw [show simplicialLeftConeDiagram.app _ ≫ v = _ from diagram_rightCommaCone T x]
    rintro d _ ⟨y, rfl⟩
    exact ((rightCommaTarget T x).app _ y).property
  obtain ⟨m, hm⟩ := (range_joinRightProperty_iff p _).1 hr
  have hm' : v ≫ p = simplicialJoinBifunctor.map (a ×ₘ m) := by
    apply simplicialJoin_map_of_restrictions
    · change simplicialLeftConePoint.app _ ≫ rightCommaCone T x ≫ p = _
      rw [← Category.assoc, HigherAlgebra.Quasicategory.point_rightCommaCone, ← hx,
        Category.assoc, hs]
      exact h₁
    · exact (Category.assoc _ _ _).symm.trans hm
  have w : v ≫ p = simplicialLeftConeFunctor.map m ≫ u := by
    rw [hm']
    change _ = simplicialJoinBifunctor.map (𝟙 _ ×ₘ m) ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 R)
    rw [← Functor.map_comp]
    exact congrArg _ (Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm)
  refine isLeftAnodyne_rightCommaLink p u m w s hs hx ?_ hc
  exact (range_joinRightProperty_iff p _).2
    ⟨𝟙 _, (Category.assoc _ _ _).trans ((congrArg (simplicialLeftConeDiagram.app R ≫ ·) hs).trans h₂)⟩

end Join

open scoped CategoryTheory.Prod
open LeanFormalizations.Quasicategories (leftAnodyneExtensions)

/-- Joining a left anodyne map on the right with a fixed simplicial set
again gives a left anodyne map. -/
theorem leftAnodyneExtensions_simplicialJoinFixedRight {A B : SSet.{u}}
    (j : A ⟶ B) (hj : leftAnodyneExtensions j) (D : SSet.{u}) :
    leftAnodyneExtensions ((simplicialJoinFixedRight D).map j) := by
  let k : (⊥_ SSet.{u}) ⟶ D := initial.to D
  have : Mono k := inferInstanceAs (Mono (initial.to _))
  let sq := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor) j k
  have h₁ : leftAnodyneExtensions sq.ι :=
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_of_isPushout_join j hj k
      sq.isPushout.flip sq.inr_ι sq.inl_ι
  have h₂ : leftAnodyneExtensions (simplicialJoinBifunctor.map (j ×ₘ 𝟙 (⊥_ SSet.{u}))) := by
    let e (X : SSet.{u}) := simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) X
    exact (LeanFormalizations.Quasicategories.leftFibrations.llp.arrow_mk_iso_iff
      (Arrow.isoMk' j _ (e A) (e B) (simplicialJoinInl_naturality j (𝟙 _)))).1 hj
  have h₃ : leftAnodyneExtensions sq.inr :=
    LeanFormalizations.Quasicategories.leftFibrations.llp.of_isPushout sq.isPushout.flip h₂
  exact (congrArg (fun j ↦ leftAnodyneExtensions j) sq.inr_ι).mp
    (LeanFormalizations.Quasicategories.leftFibrations.llp.comp_mem _ _ h₃ h₁)

private theorem exists_lift_cocartesian_sharp {A B E S : SSet.{u}} [S.Quasicategory]
    (p : E ⟶ S) (hp : IsCocartesianFibration p)
    (i : A ⟶ B) (hi : leftAnodyneExtensions i)
    (a : A ⟶ E) (b : B ⟶ S) (ha : ∀ e, IsCocartesianEdge p (e ≫ a))
    (hw : a ≫ p = i ≫ b) :
    ∃ s : B ⟶ E, s ≫ p = b ∧ i ≫ s = a ∧ ∀ e, IsCocartesianEdge p (e ≫ s) := by
  obtain ⟨hin, he⟩ := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp
  let V : MarkedSSet.{u} := ⟨E, {e | IsCocartesianEdge p e}, fun y ↦
    (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const p y)⟩
  let q : V ⟶ sharp.obj S := ⟨p, fun {_} _ ↦ trivial⟩
  have hq : leftMarkedAnodyne.rlp q := by
    refine (leftMarkedAnodyne_rlp_iff q).2 ⟨hin, fun e ↦ ⟨fun h ↦ ⟨trivial, h⟩, And.right⟩, ?_⟩
    intro y e _ hy
    obtain ⟨f, h₁, h₂, hc⟩ := he e y hy.symm
    exact ⟨f, hc, h₁, h₂⟩
  let k : sharp.obj A ⟶ V := ⟨a, fun {e} _ ↦ ha e⟩
  have sq : CommSq k (sharp.map i) q (sharp.map b) := ⟨MarkedSSet.hom_ext hw⟩
  have := hq _ (leftMarkedAnodyne_sharp_map i hi)
  exact ⟨sq.lift.hom, congrArg MarkedSSet.Hom.hom sq.fac_right,
    congrArg MarkedSSet.Hom.hom sq.fac_left, fun e ↦ sq.lift.map_mem (e := e) trivial⟩

/-- A coCartesian fibration over a cone has a coCartesian section through
each specified object over the cone point. -/
theorem exists_cocartesian_cone_section {D E : SSet.{u}} [(simplicialLeftCone D).Quasicategory]
    (p : E ⟶ simplicialLeftCone D) (hp : IsCocartesianFibration p)
    (x : E _⦋0⦌) (hx : SSet.const x ≫ p = simplicialLeftConePoint.app D) :
    ∃ s : simplicialLeftCone D ⟶ E, s ≫ p = 𝟙 _ ∧
      simplicialLeftConePoint.app D ≫ s = SSet.const x ∧
      ∀ e, IsCocartesianEdge p (e ≫ s) := by
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  refine exists_lift_cocartesian_sharp p hp _
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point D)
    _ _ ?_ (hx.trans (Category.comp_id _).symm)
  intro e
  rw [SSet.comp_const]
  exact (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_const p x)

/-- For an object outside the diagram in a coCartesian fibration over a cone,
the comma diagram restricts along a left anodyne map to a coCartesian section. -/
theorem exists_cofinal_comma_section {D E : SSet.{u}} [(simplicialLeftCone D).Quasicategory]
    (p : E ⟶ simplicialLeftCone D) (hp : IsCocartesianFibration p)
    (x : E _⦋0⦌) (hx : ¬ joinRightProperty p (HomotopyCategory.mk x)) :
    ∃ s : simplicialLeftCone D ⟶ E, s ≫ p = 𝟙 _ ∧ (∀ e, IsCocartesianEdge p (e ≫ s)) ∧
      ∃ j : D ⟶ rightCommaLink (joinRightProperty p) x,
        simplicialLeftConeFunctor.map j ≫ rightCommaCone (joinRightProperty p) x = s ∧
        IsLeftAnodyne j := by
  obtain ⟨a, ha⟩ := exists_joinLeft_of_not_joinRightProperty p hx
  rw [stdSimplex.isTerminalObj₀.hom_ext a (𝟙 _), Category.id_comp] at ha
  obtain ⟨s, hs, hx, hc⟩ := exists_cocartesian_cone_section p hp x ha
  refine ⟨s, hs, hc, isLeftAnodyne_comma_join p (𝟙 _) s ?_ hx ?_⟩
  · exact hs.trans (simplicialJoinBifunctor.map_id _).symm
  · intro d
    exact (congrArg (IsCocartesianEdge p) (Category.assoc _ _ _)).mp (hc _)

open HigherToposTheory.PointwiseKanExtension (OutsideVertex IsRelativeCommaLimit vertexAt_zero
  exists_strictExtension_of_outsideRelativeCommaLimits)

/-- Existence step of HA B.4.12 over a cone. Extend a diagram on the inverse
image of the base of the cone. At each new vertex it suffices to prescribe a
relative limit along a coCartesian section through that vertex. The extension
preserves any additional condition `Q` imposed on each chosen limit. -/
theorem exists_extension_from_cofinal_sections {D E X S : SSet.{u}}
    [(simplicialLeftCone D).Quasicategory] [E.Quasicategory] [S.Quasicategory]
    (p : E ⟶ simplicialLeftCone D) (hp : IsCocartesianFibration p)
    (f : X ⟶ S) (hf : categoricalFibrations f) (q : E ⟶ S)
    (F₀ : (fullSubcategory E (joinRightProperty p) : SSet.{u}) ⟶ X)
    (hF₀ : F₀ ≫ f = (fullSubcategory E (joinRightProperty p)).ι ≫ q)
    (Q : (simplicialLeftCone D ⟶ X) → Prop)
    (hL : ∀ s : simplicialLeftCone D ⟶ E, s ≫ p = 𝟙 _ →
      (∀ e, IsCocartesianEdge p (e ≫ s)) →
      ∀ t : D ⟶ (fullSubcategory E (joinRightProperty p) : SSet.{u}),
        t ≫ (fullSubcategory E (joinRightProperty p)).ι = simplicialLeftConeDiagram.app D ≫ s →
        ∃ c : simplicialLeftCone D ⟶ X, simplicialLeftConeDiagram.app D ≫ c = t ≫ F₀ ∧
          c ≫ f = s ≫ q ∧ IsRelativeLimitDiagram f c ∧ Q c) :
    ∃ F : E ⟶ X, (fullSubcategory E (joinRightProperty p)).ι ≫ F = F₀ ∧ F ≫ f = q ∧
      ∀ x : E _⦋0⦌, SSet.const x ≫ p = simplicialLeftConePoint.app D →
        ∃ s : simplicialLeftCone D ⟶ E, s ≫ p = 𝟙 _ ∧
          simplicialLeftConePoint.app D ≫ s = SSet.const x ∧
            (∀ e, IsCocartesianEdge p (e ≫ s)) ∧ Q (s ≫ F) := by
  have : InnerFibration f := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _ hf)).1
  have : X.Quasicategory := quasicategory_of_innerFibration f
  let T := joinRightProperty p
  have aux (x : OutsideVertex T) :
      ∃ c : simplicialLeftCone (rightCommaLink T x.val) ⟶ X, IsRelativeCommaLimit T F₀ f q c ∧
        ∀ F : E ⟶ X, rightCommaCone T x.val ≫ F = c →
          ∃ s : simplicialLeftCone D ⟶ E, s ≫ p = 𝟙 _ ∧
            simplicialLeftConePoint.app D ≫ s = SSet.const x.val ∧
              (∀ e, IsCocartesianEdge p (e ≫ s)) ∧ Q (s ≫ F) := by
    have hx := x.property
    rw [vertexAt_zero] at hx
    obtain ⟨s, hs, hc, j, hj, ha⟩ := exists_cofinal_comma_section p hp x.val hx
    have hj' := (isLeftAnodyne_iff_leftAnodyneExtensions j).1 ha
    let t := j ≫ rightCommaTarget T x.val
    have ht : t ≫ (fullSubcategory E T).ι = simplicialLeftConeDiagram.app D ≫ s := by
      rw [← hj, ← simplicialLeftConeDiagram.naturality_assoc, diagram_rightCommaCone]
      exact Category.assoc _ _ _
    obtain ⟨c, h₁, h₂, h₃, h₄⟩ := hL s hs hc t ht
    obtain ⟨l, hl, hl', hlf⟩ := exists_leftCone_extension f hj' c (rightCommaTarget T x.val ≫ F₀)
      (rightCommaCone T x.val ≫ q) (h₁.trans (Category.assoc _ _ _))
      (by rw [h₂, ← Category.assoc, hj])
      (by rw [Category.assoc, hF₀, HigherAlgebra.Quasicategory.diagram_rightCommaCone_assoc])
    refine ⟨l, ⟨hl', hlf, (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions f hj' l).2
      (by rw [hl]; exact h₃)⟩, fun F hF ↦ ⟨s, hs, ?_, hc, ?_⟩⟩
    · rw [← hj]
      exact point_comp_map_rightCommaCone j
    · rw [← hj, Category.assoc, hF, hl]
      exact h₄
  choose c hc using aux
  obtain ⟨F, hF, hq, he⟩ := exists_strictExtension_of_outsideRelativeCommaLimits T F₀ f q hf hF₀ c
    (fun x ↦ (hc x).1)
  refine ⟨F, hF, hq, fun x hx ↦ ?_⟩
  have hx' : ¬ T (HigherToposTheory.PointwiseKanExtension.vertexAt x 0) := by
    rw [vertexAt_zero]
    intro h
    have w : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ E) ≫ p ≫
        LeanFormalizations.Quasicategories.color Δ[0] D = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ LeanFormalizations.Quasicategories.color Δ[0] D) hx).trans
          (LeanFormalizations.Quasicategories.inl_color _ _))
    rw [SSet.const_comp] at w
    change (p ≫ LeanFormalizations.Quasicategories.color Δ[0] D).app _ x =
      stdSimplex.obj₀Equiv.symm 1 at h
    rw [h] at w
    have z := congrArg SSet.yonedaEquiv w
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at z
    exact (by decide : (1 : Fin 2) ≠ 0) (stdSimplex.obj₀Equiv.symm.injective z)
  exact (hc ⟨x, hx'⟩).2 F (he _)

/-! ### Comparing marked lifts over the cone point -/

section Vertical

variable {D X S : SSet.{u}} [S.Quasicategory]

/-- An edge in a fixed fiber of the category of cones is an equivalence if
both of its endpoints are relative limits. -/
private theorem isEquivalenceEdge_of_vertical_relativeLimits
    (p : X ⟶ S) (d : D ⟶ X)
    [InnerFibration (simplicialOvercategoryPostcomp d p)]
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory d)
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (d ≫ p))
    (he : e ≫ simplicialOvercategoryPostcomp d p = stdSimplex.σ 0 ≫ v)
    (hl : ∀ i : Fin 2, IsRelativeLimitDiagram p
      (simplicialOvercategoryHomEquiv d _ (stdSimplex.δ i ≫ e)).val) :
    IsEquivalenceEdge e := by
  let q := simplicialOvercategoryPostcomp d p
  have : (simplicialOvercategory (d ≫ p)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (simplicialOvercategory d).Quasicategory := quasicategory_of_innerFibration q
  have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  have : (pullback q v).Quasicategory := quasicategory_of_innerFibration (pullback.snd q v)
  let a := pullback.lift e (stdSimplex.σ 0) he
  have ha : a ≫ pullback.fst q v = e := pullback.lift_fst _ _ _
  have hf (i : Fin 2) :
      LeanFormalizations.Quasicategories.IsFinal (pullback q v)
        (a.app _ (stdSimplex.obj₀Equiv.symm i)) := by
    apply HigherAlgebra.Quasicategory.isFinal_overcategoryPullback_of_relativeLimit p d v
    · exact fun _ _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    · have hδ : stdSimplex.δ (1 - i) = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
        fin_cases i
        · exact stdSimplex.δ_one_eq_const
        · exact stdSimplex.δ_zero_eq_const
      have h := hl (1 - i)
      rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero]
      rw [hδ, ← ha, SSet.const_comp] at h
      exact h
  have h := HigherAlgebra.Quasicategory.isEquivalenceEdge_of_isFinal (e := a) (hf 0) (hf 1)
  rw [← ha]
  exact (equivalenceMarkingMap (pullback.fst q v)).map_mem h

private theorem isCocartesianEdge_of_final_targets
    (p : X ⟶ S) (hp : IsCocartesianFibration p) (d : D ⟶ X)
    (e g : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory d)
    (hsrc : stdSimplex.δ 1 ≫ g = stdSimplex.δ 1 ≫ e)
    (hbase : g ≫ simplicialOvercategoryPostcomp d p = e ≫ simplicialOvercategoryPostcomp d p)
    (hg : IsCocartesianEdge p (g ≫ simplicialOvercategoryProjection d))
    (heL : IsRelativeLimitDiagram p (simplicialOvercategoryHomEquiv d _ (stdSimplex.δ 0 ≫ e)).val)
    (hgL : IsRelativeLimitDiagram p (simplicialOvercategoryHomEquiv d _ (stdSimplex.δ 0 ≫ g)).val) :
    IsCocartesianEdge p (e ≫ simplicialOvercategoryProjection d) := by
  let q := simplicialOvercategoryPostcomp d p
  have : (simplicialOvercategory (d ≫ p)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hq : IsCocartesianFibration q := hp.isCocartesianFibration_simplicialOvercategoryPostcomp d
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  have : (simplicialOvercategory d).Quasicategory := quasicategory_of_innerFibration q
  have hgc : IsCocartesianEdge q g :=
    (isCocartesianEdge_iff_shared _ _).2
      ((hp.isCocartesianEdge_simplicialOvercategoryPostcomp_iff d g).2
        ((isCocartesianEdge_iff_shared _ _).1 hg))
  let b := stdSimplex.σ (1 : Fin 2) ≫ e ≫ q
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
  have h₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ.{u} (0 : Fin 2) :=
    stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl
  have hgc' : IsCocartesianEdgeOver q b g (stdSimplex.δ 2) :=
    .of_isLocallyCocartesianEdge
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback q b) hq)
      (by dsimp only [b]; rw [reassoc_of% h₂]; exact hbase.trans (Category.id_comp _).symm)
      hgc.isLocallyCocartesianEdge
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := HigherAlgebra.exists_triangle hgc' hsrc
    (by dsimp only [b]; rw [reassoc_of% h₁])
  have hi := isEquivalenceEdge_of_vertical_relativeLimits p d (stdSimplex.δ 0 ≫ σ)
    (stdSimplex.δ 0 ≫ e ≫ q) (by
      change (stdSimplex.δ 0 ≫ σ) ≫ q = _
      rw [Category.assoc, hσ]
      dsimp only [b]
      rw [reassoc_of% h₀]) (by
        intro i
        fin_cases i
        · have h : stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ σ = stdSimplex.δ 0 ≫ e :=
            (stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide) σ).symm.trans
              (congrArg (stdSimplex.δ 0 ≫ ·) hσ₁)
          erw [h]
          exact heL
        · have h : stdSimplex.δ 1 ≫ stdSimplex.δ 0 ≫ σ = stdSimplex.δ 0 ≫ g :=
            (stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) σ).symm.trans
              (congrArg (stdSimplex.δ 0 ≫ ·) hσ₂)
          erw [h]
          exact hgL)
  refine (isCocartesianEdge_iff_shared _ _).2
    ((hp.isCocartesianEdge_simplicialOvercategoryPostcomp_iff d e).1
      ((isCocartesianEdge_iff_shared q _).1 ?_))
  rw [← hσ₁]
  refine (HigherAlgebra.Localization.isCocartesianEdge_last_iff_long q σ
    (hσ₂.symm ▸ hgc)).1 ?_
  exact (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct q _
      ((isEquivalenceEdge_iff_nonempty_invStruct _).1 hi))

/-- Compare two extensions of a fixed diagram over a join. If a lift of
the left cone at vertex zero preserves coCartesian edges, the initial edge
of any extension whose other cone is a relative limit is coCartesian whenever
the coCartesian extensions also have limiting target cone. -/
theorem isCocartesianEdge_join_of_limit_sections
    (p : X ⟶ S) (hp : IsCocartesianFibration p)
    (F : simplicialJoin (Δ[1] : SSet.{u}) D ⟶ X)
    (h₀ : ∀ e, IsCocartesianEdge p (e ≫
      (simplicialJoinFixedRight D).map (stdSimplex.δ (1 : Fin 2)) ≫ F))
    (h₁ : IsRelativeLimitDiagram p ((simplicialJoinFixedRight D).map (stdSimplex.δ (0 : Fin 2)) ≫ F))
    (hL : ∀ c : simplicialLeftCone D ⟶ X,
      c ≫ p = (simplicialJoinFixedRight D).map (stdSimplex.δ (0 : Fin 2)) ≫ F ≫ p →
      (∀ e, IsCocartesianEdge p (e ≫ c)) → IsRelativeLimitDiagram p c) :
    IsCocartesianEdge p (simplicialJoinInl Δ[1] D ≫ F) := by
  let i := (simplicialJoinFixedRight D).map (stdSimplex.δ (1 : Fin 2))
  let j := (simplicialJoinFixedRight D).map (stdSimplex.δ (0 : Fin 2))
  have hi : leftAnodyneExtensions i :=
    leftAnodyneExtensions_simplicialJoinFixedRight _
      LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint _
  obtain ⟨G, hG, hG₀, hGc⟩ :=
    exists_lift_cocartesian_sharp p hp i hi (i ≫ F) (F ≫ p) h₀ (Category.assoc _ _ _)
  have hG₁ : IsRelativeLimitDiagram p (j ≫ G) := hL _ (by erw [Category.assoc, hG]; rfl)
    (fun e ↦ by erw [← Category.assoc]; exact hGc _)
  let d := simplicialJoinInr Δ[1] D ≫ F
  have hw : simplicialLeftConeDiagram.app D ≫ i = simplicialJoinInr Δ[1] D :=
    (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
  have hd : simplicialJoinInr Δ[1] D ≫ G = d := by
    dsimp only [d]
    erw [← hw, Category.assoc, hG₀, Category.assoc]
    rfl
  let E := simplicialOvercategoryHomEquiv d (Δ[1] : SSet.{u})
  let e := E.symm ⟨F, rfl⟩
  let g := E.symm ⟨G, hd⟩
  have he : (simplicialOvercategoryHomEquiv d _ e).val = F :=
    congrArg Subtype.val (E.apply_symm_apply _)
  have hg : (simplicialOvercategoryHomEquiv d _ g).val = G :=
    congrArg Subtype.val (E.apply_symm_apply _)
  have hsrc : stdSimplex.δ 1 ≫ g = stdSimplex.δ 1 ≫ e := by
    apply (simplicialOvercategoryHomEquiv d _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality,
      hg, he]
    exact hG₀
  have hbase : g ≫ simplicialOvercategoryPostcomp d p = e ≫ simplicialOvercategoryPostcomp d p := by
    apply (simplicialOvercategoryHomEquiv (d ≫ p) _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_postcomp,
      hg, he, hG]
  have hc := isCocartesianEdge_of_final_targets p hp d e g hsrc hbase
    (by rw [simplicialOvercategoryProjection_homEquiv, hg]; exact hGc _)
    (by rw [simplicialOvercategoryHomEquiv_naturality, he]; exact h₁)
    (by rw [simplicialOvercategoryHomEquiv_naturality, hg]; exact hG₁)
  rwa [simplicialOvercategoryProjection_homEquiv, he] at hc

end Vertical

/-- A marked section over the target cone and a marked section over the
source cone detect marking of the intervening edge using the limit
condition over the target cone. -/
theorem marked_initialEdge_of_limit_sections {D S : SSet.{u}}
    [(simplicialJoin (Δ[1] : SSet.{u}) D).Quasicategory]
    {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}
    {X : MarkedSSetOver S} (hX : HasCocartesianMarking MS T X)
    (F : simplicialJoin (Δ[1] : SSet.{u}) D ⟶ X.left.obj)
    (h₁ : ∀ e, e ≫ F ≫ X.hom.hom ∈ MS)
    (h₂ : ∀ σ, σ ≫ F ≫ X.hom.hom ∈ T)
    (hm : ∀ i : Fin 2, ∀ e, e ≫ (simplicialJoinFixedRight D).map (stdSimplex.δ i) ≫ F ∈ X.left.marked)
    (hL : CocartesianSectionsAreLimits X.hom.hom
      ((simplicialJoinFixedRight D).map (stdSimplex.δ (0 : Fin 2)) ≫ F ≫ X.hom.hom)) :
    simplicialJoinInl Δ[1] D ≫ F ∈ X.left.marked := by
  let b := F ≫ X.hom.hom
  let p := pullback.snd X.hom.hom b
  let r := pullback.fst X.hom.hom b
  let i (k : Fin 2) := (simplicialJoinFixedRight D).map (stdSimplex.δ k)
  let g := pullback.lift F (𝟙 _) (Category.id_comp b).symm
  have hg : g ≫ r = F := pullback.lift_fst _ _ _
  have hg' : g ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  have : InnerFibration X.hom.hom := hX.1
  have hp := hX.isCocartesianFibration_pullback_snd b h₁ h₂
  have hc (k : Fin 2) : ∀ e, IsCocartesianEdge p (e ≫ i k ≫ g) := by
    apply (marked_sections_pullback_iff hX h₁ h₂ (i k ≫ g)).1
    change ∀ e, e ≫ (i k ≫ g) ≫ r ∈ X.left.marked
    erw [Category.assoc (i k), hg]
    exact hm k
  have lim (c : simplicialLeftCone D ⟶ pullback X.hom.hom b)
      (hw : c ≫ p = i 0 ≫ g ≫ p)
      (hc : ∀ e, IsCocartesianEdge p (e ≫ c)) : IsRelativeLimitDiagram p c := by
    have hw' : (c ≫ r) ≫ X.hom.hom = i 0 ≫ b := by
      have w : r ≫ X.hom.hom = p ≫ b := pullback.condition
      erw [Category.assoc, w, ← Category.assoc, hw, hg', Category.comp_id]
      rfl
    have h₁' : ∀ e, e ≫ i 0 ≫ b ∈ MS := fun e ↦ by erw [← Category.assoc]; exact h₁ _
    have h₂' : ∀ σ, σ ≫ i 0 ≫ b ∈ T := fun σ ↦ by erw [← Category.assoc]; exact h₂ _
    exact isRelativeLimitDiagram_of_isPullback (IsPullback.of_hasPullback _ _)
      (hL _ hw' ((HigherAlgebra.forall_marked_iff hX h₁' h₂' hw').1
        ((marked_sections_pullback_iff hX h₁ h₂ c).2 hc)))
  have he := isCocartesianEdge_join_of_limit_sections p hp g (hc 1)
    (lim _ (Category.assoc _ _ _) (hc 0)) lim
  have h := (isCocartesianEdgeOver_fst_snd_iff _ _ _).2 he
  erw [Category.assoc, hg, Category.assoc, hg', Category.comp_id] at h
  rw [hX.marked_eq]
  refine ⟨?_, h.isLocallyCocartesianEdge⟩
  rw [Category.assoc]
  exact h₁ _

/-! ### Extension of the marking to the whole cone -/

section JoinEdges

variable {B D E : SSet.{u}}

private theorem join_edge_cases (e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin B D) :
    (∃ x, e = SSet.const x) ∨ (∃ a, e = a ≫ simplicialJoinInl B D) ∨
    (∃ b, e = b ≫ simplicialJoinInr B D) ∨
    ∃ (x : (Δ[0] : SSet.{u}) ⟶ B) (y : (Δ[0] : SSet.{u}) ⟶ D),
      e = (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (x ×ₘ y) := by
  rcases simplicialJoin_edge_mem_range_cases (SSet.yonedaEquiv e) with
    ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨x, y, v, hv⟩
  · right; left
    refine ⟨SSet.yonedaEquiv.symm a, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ha]
  · right; right; left
    refine ⟨SSet.yonedaEquiv.symm b, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hb]
  · let d := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
    let m := simplicialJoinBifunctor.map ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ B) ×ₘ
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))
    have hw : e = SSet.yonedaEquiv.symm v ≫ m := SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hv.symm)
    rcases endomorphism_stdSimplex_one (SSet.yonedaEquiv.symm v ≫ d.hom) with h | ⟨t, ht⟩
    · right; right; right
      refine ⟨SSet.const x, SSet.const y, hw.trans ?_⟩
      exact congrArg (· ≫ m) ((Iso.eq_comp_inv _).2 (h.trans (Category.id_comp _).symm) |>.trans
        (Category.id_comp _))
    · left
      have hw' : e = SSet.const t ≫ d.inv ≫ m := by
        erw [← ht, Category.assoc, Iso.hom_inv_id_assoc]
        exact hw
      exact ⟨_, hw'.trans (SSet.const_comp _ _)⟩

/-- Precompose a cone at its vertex with a given arrow by lifting along
the right fibration of cones. -/
private theorem exists_join_of_edge_target [E.Quasicategory]
    (s : simplicialLeftCone D ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ E)
    (h : simplicialLeftConePoint.app D ≫ s = stdSimplex.δ 0 ≫ e) :
    ∃ F : simplicialJoin (Δ[1] : SSet.{u}) D ⟶ E, simplicialJoinInl Δ[1] D ≫ F = e ∧
      (simplicialJoinFixedRight D).map (stdSimplex.δ 0) ≫ F = s := by
  let d := simplicialLeftConeDiagram.app D ≫ s
  let x := (simplicialOvercategoryHomEquiv d Δ[0]).symm ⟨s, rfl⟩
  have hx : (simplicialOvercategoryHomEquiv d _ x).val = s :=
    congrArg Subtype.val ((simplicialOvercategoryHomEquiv d _).apply_symm_apply _)
  have hw : x ≫ simplicialOvercategoryProjection d = stdSimplex.δ 0 ≫ e := by
    rw [simplicialOvercategoryProjection_homEquiv, hx]
    exact h
  obtain ⟨a, ha, ha', -⟩ :=
    (isRightFibration_simplicialOvercategoryProjection d).isCartesianFibration.2 e x hw
  refine ⟨(simplicialOvercategoryHomEquiv d _ a).val,
    (simplicialOvercategoryProjection_homEquiv d a).symm.trans ha', ?_⟩
  exact (simplicialOvercategoryHomEquiv_naturality d _ a).symm.trans
    ((congrArg (fun t ↦ (simplicialOvercategoryHomEquiv d _ t).val) ha).trans hx)

/-- Over a joined edge a composition-closed marking propagates from the
initial edge and the target cone to the entire diagram. -/
private theorem marked_join_of_initialEdge {K : MarkedSSet.{u}}
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      stdSimplex.δ 2 ≫ σ ∈ K.marked → stdSimplex.δ 0 ≫ σ ∈ K.marked →
        stdSimplex.δ 1 ≫ σ ∈ K.marked)
    (F : simplicialJoin (Δ[1] : SSet.{u}) D ⟶ K.obj)
    (he : simplicialJoinInl Δ[1] D ≫ F ∈ K.marked)
    (ht : ∀ e, e ≫ (simplicialJoinFixedRight D).map (stdSimplex.δ 0) ≫ F ∈ K.marked) :
    ∀ e, e ≫ F ∈ K.marked := by
  let J := (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv
  let i := (simplicialJoinFixedRight D).map (stdSimplex.δ (0 : Fin 2))
  have hj (y : (Δ[0] : SSet.{u}) ⟶ D) :
      (J ≫ simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ y)) ≫ F ∈ K.marked := by
    have h : (J ≫ simplicialLeftConeFunctor.map y) ≫ i =
        J ≫ simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ y) := by
      erw [Category.assoc]
      refine congrArg (J ≫ ·) ((Functor.map_comp simplicialJoinBifunctor
        (𝟙 _ ×ₘ y) (stdSimplex.δ 0 ×ₘ 𝟙 D)).symm.trans ?_)
      exact congrArg _ (Prod.ext (Category.id_comp _) (Category.comp_id _))
    erw [← h, Category.assoc]
    exact ht _
  intro e
  rcases join_edge_cases e with ⟨v, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨x, y, rfl⟩
  · exact K.const_comp_mem _ _
  · rcases endomorphism_stdSimplex_one a with rfl | ⟨v, rfl⟩
    · rw [Category.id_comp]
      exact he
    · rw [SSet.const_comp]
      exact K.const_comp_mem _ _
  · have h : simplicialLeftConeDiagram.app D ≫ i = simplicialJoinInr Δ[1] D :=
      (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
    rw [← h]
    erw [← Category.assoc b, Category.assoc]
    exact ht _
  · have hx : x = stdSimplex.δ 0 ∨ x = stdSimplex.δ 1 := by
      rw [← Equiv.symm_apply_apply SSet.yonedaEquiv x, SSet.yonedaEquiv_symm_zero]
      obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective (SSet.yonedaEquiv x)
      rw [← hj, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]
      fin_cases j
      · exact .inr rfl
      · exact .inl rfl
    rcases hx with rfl | rfl
    · exact hj y
    let z := simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ y)
    let σ := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫ z ≫ F
    have hδ (j : Fin 2) :
        stdSimplex.δ j.castSucc ≫ σ = (J ≫ simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ y)) ≫ F := by
      have h : stdSimplex.δ j.castSucc ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).inv =
          J ≫ simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 Δ[0]) := by
        fin_cases j
        · exact δ0_comp_simplicialJoinStdIso_one_zero_inv
        · exact δ1_comp_simplicialJoinStdIso_one_zero_inv
      have hw : simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 Δ[0]) ≫ z =
          simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ y) := by
        dsimp only [z]
        rw [← Functor.map_comp]
        exact congrArg _ (Prod.ext (Category.comp_id _) (Category.id_comp _))
      dsimp only [σ]
      erw [← Category.assoc, h, Category.assoc, ← Category.assoc _ z, hw, Category.assoc]
    have h₂ : stdSimplex.δ 2 ≫ σ ∈ K.marked := by
      dsimp only [σ, z]
      erw [← Category.assoc, δ2_comp_simplicialJoinStdIso_one_zero_inv,
        ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
      exact he
    exact (congrArg (· ∈ K.marked) (hδ 1)).mp
      (hcomp σ h₂ ((congrArg (· ∈ K.marked) (hδ 0)).mpr (hj y)))

private theorem cone_edge_cases (e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone D) :
    (∃ a, e = a ≫ simplicialLeftConePoint.app D) ∨
    (∃ b, e = b ≫ simplicialLeftConeDiagram.app D) ∨
    (stdSimplex.δ 1 ≫ e = simplicialLeftConePoint.app D ∧
      ∃ y, stdSimplex.δ 0 ≫ e = y ≫ simplicialLeftConeDiagram.app D) := by
  rcases join_edge_cases e with ⟨v, rfl⟩ | ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨x, y, he⟩
  · rcases leftCone_vertex_cases D (SSet.const v) with h | ⟨b, hb⟩
    · exact .inl ⟨stdSimplex.σ 0, by erw [← h, SSet.comp_const]; rfl⟩
    · exact .inr (.inl ⟨stdSimplex.σ 0 ≫ b, by erw [Category.assoc, hb, SSet.comp_const]; rfl⟩)
  · exact .inl ⟨a, ha⟩
  · exact .inr (.inl ⟨b, hb⟩)
  · let J := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
    have h₁ : stdSimplex.δ (1 : Fin 2) ≫ J.inv = simplicialJoinInl Δ[0] Δ[0] := by
      erw [Iso.comp_inv_eq]
      exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).trans
        (congrArg SSet.stdSimplex.map (by decide)) |>.symm
    have h₀ : stdSimplex.δ (0 : Fin 2) ≫ J.inv = simplicialJoinInr Δ[0] Δ[0] := by
      erw [Iso.comp_inv_eq]
      exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).trans
        (congrArg SSet.stdSimplex.map (by decide)) |>.symm
    refine .inr (.inr ⟨?_, y, ?_⟩)
    · erw [he, ← Category.assoc, h₁, simplicialJoinInl_naturality,
        stdSimplex.isTerminalObj₀.hom_ext x (𝟙 _), Category.id_comp]
      rfl
    · erw [he, ← Category.assoc, h₀, simplicialJoinInr_naturality]
      rfl

/-- A marked arrow out of the cone point factors as a leg of the chosen
coCartesian section and a vertical marked arrow over the diagram. -/
private theorem marked_crossing_of_section {K : MarkedSSet.{u}}
    {T : Set ((Δ[2] : SSet.{u}) ⟶ K.obj)} {X : MarkedSSetOver K.obj}
    [(simplicialLeftCone D).Quasicategory] (hX : HasCocartesianMarking K.marked T X)
    (p : E ⟶ simplicialLeftCone D) (hp : IsCocartesianFibration p)
    (q : E ⟶ K.obj) (hq : ∀ σ, σ ≫ q ∈ T)
    (h8 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ E,
      IsCocartesianEdge p (stdSimplex.δ 2 ≫ σ) →
      IsEquivalenceEdge ((stdSimplex.δ 0 ≫ σ) ≫ p) →
      ((stdSimplex.δ 0 ≫ σ) ≫ q ∈ K.marked ↔ (stdSimplex.δ 1 ≫ σ) ≫ q ∈ K.marked))
    (F : E ⟶ X.left.obj) (hw : F ≫ X.hom.hom = q)
    (hd : ∀ a : (Δ[1] : SSet.{u}) ⟶ E, ∀ b, a ≫ p = b ≫ simplicialLeftConeDiagram.app D →
      a ≫ q ∈ K.marked → a ≫ F ∈ X.left.marked)
    (s : simplicialLeftCone D ⟶ E) (hs : s ≫ p = 𝟙 _)
    (hc : ∀ a, IsCocartesianEdge p (a ≫ s)) (hm : ∀ a, a ≫ s ≫ F ∈ X.left.marked)
    (e : (Δ[1] : SSet.{u}) ⟶ E) (he : e ≫ q ∈ K.marked)
    (hsrc : stdSimplex.δ 1 ≫ (e ≫ p) ≫ s = stdSimplex.δ 1 ≫ e)
    (y : (Δ[0] : SSet.{u}) ⟶ D)
    (htgt : stdSimplex.δ 0 ≫ e ≫ p = y ≫ simplicialLeftConeDiagram.app D) :
    e ≫ F ∈ X.left.marked := by
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).1
  let a := (e ≫ p) ≫ s
  let b := stdSimplex.σ (1 : Fin 2) ≫ e ≫ p
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
  have h₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ.{u} (0 : Fin 2) :=
    stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl
  have ha : IsCocartesianEdgeOver p b a (stdSimplex.δ 2) :=
    .of_isLocallyCocartesianEdge
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p b) hp)
      (by dsimp only [a, b]; rw [reassoc_of% h₂, Category.assoc _ s, hs, Category.comp_id])
      (hc _).isLocallyCocartesianEdge
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := HigherAlgebra.exists_triangle ha hsrc
    (by dsimp only [b]; rw [reassoc_of% h₁])
  have hσ₀ : (stdSimplex.δ 0 ≫ σ) ≫ p = (stdSimplex.σ 0 ≫ y) ≫ simplicialLeftConeDiagram.app D := by
    dsimp only [b] at hσ
    rw [Category.assoc, hσ, reassoc_of% h₀, htgt, Category.assoc]
  have m₀ : (stdSimplex.δ 0 ≫ σ) ≫ q ∈ K.marked := by
    apply (h8 σ (hσ₂.symm ▸ hc _) ?_).2 (hσ₁.symm ▸ he)
    rw [hσ₀, Category.assoc, ← Equiv.symm_apply_apply SSet.yonedaEquiv
      (y ≫ simplicialLeftConeDiagram.app D), SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    exact isEquivalenceEdge_const _
  have m₂ : (stdSimplex.δ 2 ≫ σ) ≫ F ∈ X.left.marked := by
    rw [hσ₂, Category.assoc]
    exact hm _
  have m₂' : (stdSimplex.δ 2 ≫ σ) ≫ q ∈ K.marked := by
    rw [← hw, ← Category.assoc]
    exact ((hX.2.2.1 _).1 m₂).1
  have mh : ∀ u, u ≫ (σ ≫ F) ≫ X.hom.hom ∈ K.marked := by
    rw [Category.assoc, hw]
    apply HigherAlgebra.marked_of_sides
    intro i
    rw [← Category.assoc]
    fin_cases i
    exacts [m₀, hσ₁.symm ▸ he, m₂']
  have h := HigherAlgebra.marked_last_iff_long hX (σ ≫ F)
    (by rw [Category.assoc, hw]; exact hq _) mh
    (by rw [← Category.assoc]; exact m₂)
  rw [← Category.assoc, ← Category.assoc (stdSimplex.δ 1), hσ₁] at h
  exact h.1 (hd _ _ hσ₀ m₀)

/-- An extension of a marked diagram across the cone preserves marks if
it preserves them on a coCartesian section through each point over the
apex. For edges in the apex fiber we use the relative limit criterion. -/
theorem marked_vertical_of_limit_sections {K : MarkedSSet.{u}}
    {T : Set ((Δ[2] : SSet.{u}) ⟶ K.obj)} {X : MarkedSSetOver K.obj}
    [D.Quasicategory] (hX : HasCocartesianMarking K.marked T X)
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      stdSimplex.δ 2 ≫ σ ∈ K.marked → stdSimplex.δ 0 ≫ σ ∈ K.marked →
        stdSimplex.δ 1 ≫ σ ∈ K.marked)
    (p : E ⟶ simplicialLeftCone D) (hp : IsCocartesianFibration p)
    (q : E ⟶ K.obj) (hq : ∀ σ, σ ≫ q ∈ T)
    (h8 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ E,
      IsCocartesianEdge p (stdSimplex.δ 2 ≫ σ) →
      IsEquivalenceEdge ((stdSimplex.δ 0 ≫ σ) ≫ p) →
      ((stdSimplex.δ 0 ≫ σ) ≫ q ∈ K.marked ↔ (stdSimplex.δ 1 ≫ σ) ≫ q ∈ K.marked))
    (hL : ∀ s : simplicialLeftCone D ⟶ E, s ≫ p = 𝟙 _ →
      (∀ a, IsCocartesianEdge p (a ≫ s)) → CocartesianSectionsAreLimits X.hom.hom (s ≫ q))
    (F : E ⟶ X.left.obj) (hw : F ≫ X.hom.hom = q)
    (hd : ∀ a : (Δ[1] : SSet.{u}) ⟶ E, ∀ b, a ≫ p = b ≫ simplicialLeftConeDiagram.app D →
      a ≫ q ∈ K.marked → a ≫ F ∈ X.left.marked)
    (hs : ∀ x : E _⦋0⦌, SSet.const x ≫ p = simplicialLeftConePoint.app D →
        ∃ s : simplicialLeftCone D ⟶ E, s ≫ p = 𝟙 _ ∧
          simplicialLeftConePoint.app D ≫ s = SSet.const x ∧
            (∀ a, IsCocartesianEdge p (a ≫ s)) ∧ ∀ a, a ≫ s ≫ F ∈ X.left.marked)
    (e : (Δ[1] : SSet.{u}) ⟶ E) (he : e ≫ q ∈ K.marked) : e ≫ F ∈ X.left.marked := by
  have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  have : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  have : (simplicialLeftCone D).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin Δ[0] D
  have : (simplicialJoin (Δ[1] : SSet.{u}) D).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin _ _
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).1
  have : E.Quasicategory := quasicategory_of_innerFibration p
  have choice (x : (Δ[0] : SSet.{u}) ⟶ E) (hx : x ≫ p = simplicialLeftConePoint.app D) :
      ∃ s : simplicialLeftCone D ⟶ E, s ≫ p = 𝟙 _ ∧
        simplicialLeftConePoint.app D ≫ s = x ∧ (∀ a, IsCocartesianEdge p (a ≫ s)) ∧
          ∀ a, a ≫ s ≫ F ∈ X.left.marked := by
    have h : SSet.const (SSet.yonedaEquiv x) = x :=
      (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
    rw [← h] at hx ⊢
    exact hs _ hx
  have cross (a : (Δ[1] : SSet.{u}) ⟶ E) (ha : a ≫ q ∈ K.marked)
      (h₁ : stdSimplex.δ 1 ≫ a ≫ p = simplicialLeftConePoint.app D)
      (y : (Δ[0] : SSet.{u}) ⟶ D)
      (h₀ : stdSimplex.δ 0 ≫ a ≫ p = y ≫ simplicialLeftConeDiagram.app D) :
      a ≫ F ∈ X.left.marked := by
    obtain ⟨s, hs, hv, hc, hm⟩ := choice (stdSimplex.δ 1 ≫ a) ((Category.assoc _ _ _).trans h₁)
    exact marked_crossing_of_section hX p hp q hq h8 F hw hd s hs hc hm a ha
      (by rw [← Category.assoc, h₁, hv]) y h₀
  rcases cone_edge_cases (e ≫ p) with ⟨z, hz⟩ | ⟨b, hb⟩ | ⟨h₁, y, h₀⟩
  case inr.inl => exact hd e b hb he
  case inr.inr => exact cross e he h₁ y h₀
  have htgt : (stdSimplex.δ 0 ≫ e) ≫ p = simplicialLeftConePoint.app D := by
    rw [Category.assoc, hz, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 0 ≫ z) (𝟙 _), Category.id_comp]
  obtain ⟨s, hs', hv, hc, hm⟩ := choice _ htgt
  obtain ⟨G, hG, hG₀⟩ := exists_join_of_edge_target s e hv
  let i (k : Fin 2) := (simplicialJoinFixedRight D).map (stdSimplex.δ k)
  have hproj : i 1 ≫ G ≫ p = 𝟙 _ := by
    apply LeanFormalizations.Quasicategories.simplicialJoin_endomorphism_eq_id
    · have h : simplicialLeftConePoint.app D ≫ i 1 =
          stdSimplex.δ 1 ≫ simplicialJoinInl Δ[1] D :=
        simplicialJoinInl_naturality _ _
      change simplicialLeftConePoint.app D ≫ i 1 ≫ G ≫ p = simplicialLeftConePoint.app D
      erw [← Category.assoc, h, Category.assoc, ← Category.assoc _ G, hG, hz, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ z) (𝟙 _), Category.id_comp]
    · have h (k : Fin 2) : simplicialLeftConeDiagram.app D ≫ i k = simplicialJoinInr Δ[1] D :=
        (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
      change simplicialLeftConeDiagram.app D ≫ i 1 ≫ G ≫ p = simplicialLeftConeDiagram.app D
      erw [← Category.assoc, h 1, ← h 0, Category.assoc, ← Category.assoc (i 0), hG₀, hs',
        Category.comp_id]
  have hmark : ∀ u, u ≫ G ≫ q ∈ K.marked := by
    apply marked_join_of_initialEdge hcomp
    · rw [← Category.assoc, hG]
      exact he
    · intro u
      erw [← Category.assoc _ G, hG₀, ← hw]
      have h := ((hX.2.2.1 _).1 (hm u)).1
      erw [Category.assoc, Category.assoc] at h
      exact h
  have hlim : CocartesianSectionsAreLimits X.hom.hom (i 0 ≫ (G ≫ F) ≫ X.hom.hom) := by
    erw [Category.assoc G, hw, ← Category.assoc, hG₀]
    exact hL _ hs' hc
  have m : simplicialJoinInl Δ[1] D ≫ G ≫ F ∈ X.left.marked := by
    refine marked_initialEdge_of_limit_sections hX (G ≫ F) ?_ ?_ ?_ hlim
    · rw [Category.assoc, hw]
      exact hmark
    · intro σ
      rw [Category.assoc, hw, ← Category.assoc]
      exact hq _
    · intro k a
      fin_cases k
      · erw [← Category.assoc _ G, hG₀]
        exact hm _
      · let t : simplicialLeftCone D ⟶ E := i 1 ≫ G
        have ht : t ≫ p = 𝟙 _ := (Category.assoc _ _ _).trans hproj
        have ha : (a ≫ t) ≫ q ∈ K.marked := by
          dsimp only [t]
          erw [Category.assoc, Category.assoc, ← Category.assoc]
          exact hmark _
        have h : (a ≫ t) ≫ F ∈ X.left.marked := by
          rcases cone_edge_cases a with ⟨c, rfl⟩ | ⟨b, hb⟩ | ⟨h₁, y, h₀⟩
          · erw [Category.assoc, Category.assoc]
            exact X.left.comp_vertex_mem _ _
          · exact hd _ b (by erw [Category.assoc, ht, Category.comp_id, hb]) ha
          · exact cross _ ha (by erw [Category.assoc, ht, Category.comp_id, h₁])
              y (by erw [Category.assoc, ht, Category.comp_id, h₀])
        exact (congrArg (· ∈ X.left.marked) ((Category.assoc a t F).trans
          (congrArg (a ≫ ·) (Category.assoc (i 1) G F)))).mp h
  rwa [← Category.assoc, hG] at m

/-- Marked extension over the cone in the middle term of the correspondence.
The relative Kan extension is chosen to agree with the marked cones supplied
by the limit classifiers. -/
theorem exists_extension_marked_cone_fibration {K : MarkedSSet.{u}}
    {T : Set ((Δ[2] : SSet.{u}) ⟶ K.obj)} {X : MarkedSSetOver K.obj}
    [D.Quasicategory] [K.obj.Quasicategory] (hX : HasCocartesianMarking K.marked T X)
    (hcat : categoricalFibrations X.hom.hom)
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      stdSimplex.δ 2 ≫ σ ∈ K.marked → stdSimplex.δ 0 ≫ σ ∈ K.marked →
        stdSimplex.δ 1 ≫ σ ∈ K.marked)
    (p : E ⟶ simplicialLeftCone D) (hp : IsCocartesianFibration p)
    (q : E ⟶ K.obj) (hq : ∀ σ, σ ≫ q ∈ T)
    (h8 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ E,
      IsCocartesianEdge p (stdSimplex.δ 2 ≫ σ) →
      IsEquivalenceEdge ((stdSimplex.δ 0 ≫ σ) ≫ p) →
      ((stdSimplex.δ 0 ≫ σ) ≫ q ∈ K.marked ↔ (stdSimplex.δ 1 ≫ σ) ≫ q ∈ K.marked))
    (hm : ∀ e, IsCocartesianEdge p e → e ≫ q ∈ K.marked)
    (hL : ∀ s : simplicialLeftCone D ⟶ E, s ≫ p = 𝟙 _ →
      (∀ a, IsCocartesianEdge p (a ≫ s)) → CocartesianSectionsAreLimits X.hom.hom (s ≫ q))
    (hC : ∀ s : simplicialLeftCone D ⟶ E, s ≫ p = 𝟙 _ →
      (∀ a, IsCocartesianEdge p (a ≫ s)) →
        IsClassifiedByLimitDiagram (pullback.snd X.hom.hom (s ≫ q)))
    {j : B ⟶ E} {p₀ : B ⟶ D} (pb : IsPullback j p₀ p (simplicialLeftConeDiagram.app D))
    (F₀ : B ⟶ X.left.obj) (hw : F₀ ≫ X.hom.hom = j ≫ q)
    (hm₀ : ∀ a, a ≫ j ≫ q ∈ K.marked → a ≫ F₀ ∈ X.left.marked) :
    ∃ F : E ⟶ X.left.obj, j ≫ F = F₀ ∧ F ≫ X.hom.hom = q ∧
      ∀ a, a ≫ q ∈ K.marked → a ≫ F ∈ X.left.marked := by
  have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  have : (simplicialLeftCone D).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin Δ[0] D
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).1
  have : E.Quasicategory := quasicategory_of_innerFibration p
  have : Mono (simplicialLeftConeDiagram.app D) :=
    HigherAlgebra.Quasicategory.mono_simplicialLeftConeDiagram D
  have : Mono j := pb.mono_fst_of_mono
  let U := fullSubcategory E (joinRightProperty p)
  obtain ⟨u, hu⟩ := (range_joinRightProperty_iff p U.ι).1
    (fun _ _ ⟨y, hy⟩ ↦ hy ▸ y.property)
  let k := pb.lift U.ι u hu
  have hk : k ≫ j = U.ι := pb.lift_fst _ _ _
  have hkf : (k ≫ F₀) ≫ X.hom.hom = U.ι ≫ q := by
    rw [Category.assoc, hw, ← Category.assoc, hk]
  let Q := fun c : simplicialLeftCone D ⟶ X.left.obj ↦ ∀ a, a ≫ c ∈ X.left.marked
  obtain ⟨F, hF, hFq, hs⟩ :=
    exists_extension_from_cofinal_sections p hp X.hom.hom hcat q _ hkf Q (by
      intro s hs hc t ht
      have h₁ : ∀ e, e ≫ s ≫ q ∈ K.marked := fun e ↦ by rw [← Category.assoc]; exact hm _ (hc e)
      have h₂ : ∀ σ, σ ≫ s ≫ q ∈ T := fun σ ↦ by rw [← Category.assoc]; exact hq _
      have ht' : (t ≫ k) ≫ j = simplicialLeftConeDiagram.app D ≫ s := by
        rw [Category.assoc, hk]; exact ht
      have hbase : (t ≫ k ≫ F₀) ≫ X.hom.hom = simplicialLeftConeDiagram.app D ≫ s ≫ q := by
        rw [Category.assoc, hkf, ← Category.assoc, ht, Category.assoc]
      have hmark : ∀ e, e ≫ t ≫ k ≫ F₀ ∈ X.left.marked := by
        intro e
        rw [← Category.assoc t, ← Category.assoc]
        apply hm₀
        rw [Category.assoc, ← Category.assoc _ j, ht', Category.assoc, ← Category.assoc]
        exact h₁ _
      obtain ⟨c, hcq, hct, hcm⟩ := extends_marked_sections_of_classified hX h₁ h₂
        (hC s hs hc) _ hbase hmark
      exact ⟨c, hct, hcq, hL s hs hc c hcq
        ((HigherAlgebra.forall_marked_iff hX h₁ h₂ hcq).1 hcm), hcm⟩)
  have hj : j ≫ F = F₀ := by
    have h : Subcomplex.range j ≤ U := (range_joinRightProperty_iff p j).2 ⟨p₀, pb.w⟩
    let l := Subcomplex.lift j h
    have hl : l ≫ U.ι = j := Subcomplex.lift_ι _ _
    have hlk : l ≫ k = 𝟙 _ := by rw [← cancel_mono j, Category.assoc, hk, hl, Category.id_comp]
    rw [← hl, Category.assoc, hF, ← Category.assoc, hlk, Category.id_comp]
  refine ⟨F, hj, hFq, marked_vertical_of_limit_sections hX hcomp p hp q hq h8 hL F hFq ?_ hs⟩
  intro a b hab ha
  have wa : pb.lift a b hab ≫ j = a := pb.lift_fst _ _ _
  rw [← wa, Category.assoc, hj]
  exact hm₀ _ (by rw [← Category.assoc, wa]; exact ha)

end JoinEdges

/-- Marked coCartesian sections over the diagram extend strictly to the
cone in the marked pushforward. -/
theorem exists_markedPushforward_extension {K C : MarkedSSet.{u}} [K.obj.Quasicategory]
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} {D : SSet.{u}} [D.Quasicategory]
    (π : K ⟶ C) (d : simplicialLeftCone D ⟶ C.obj)
    (h₁ : ∀ e, e ≫ d ∈ C.marked) (h₂ : ∀ σ, σ ≫ d ∈ T)
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      stdSimplex.δ 2 ≫ σ ∈ K.marked → stdSimplex.δ 0 ≫ σ ∈ K.marked →
        stdSimplex.δ 1 ≫ σ ∈ K.marked)
    (hp : IsCocartesianFibration (pullback.snd π.hom d))
    (h8 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ pullback π.hom d,
      IsCocartesianEdge (pullback.snd π.hom d) (stdSimplex.δ 2 ≫ σ) →
      IsEquivalenceEdge ((stdSimplex.δ 0 ≫ σ) ≫ pullback.snd π.hom d) →
      ((stdSimplex.δ 0 ≫ σ) ≫ pullback.fst π.hom d ∈ K.marked ↔
        (stdSimplex.δ 1 ≫ σ) ≫ pullback.fst π.hom d ∈ K.marked))
    (X : Over K) (hX : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T}
      (MarkedSSetOver.mk X.left X.hom.hom))
    (hcat : categoricalFibrations X.hom.hom)
    (hL : ∀ s : simplicialLeftCone D ⟶ pullback π.hom d,
      s ≫ pullback.snd π.hom d = 𝟙 _ →
      (∀ a, IsCocartesianEdge (pullback.snd π.hom d) (a ≫ s)) →
        CocartesianSectionsAreLimits X.hom.hom (s ≫ pullback.fst π.hom d))
    (hC : ∀ s : simplicialLeftCone D ⟶ pullback π.hom d,
      s ≫ pullback.snd π.hom d = 𝟙 _ →
      (∀ a, IsCocartesianEdge (pullback.snd π.hom d) (a ≫ s)) →
        IsClassifiedByLimitDiagram (pullback.snd X.hom.hom (s ≫ pullback.fst π.hom d)))
    (t : D ⟶ (markedPushforwardObj π X).obj)
    (ht : t ≫ (markedPushforwardProj π X).hom = simplicialLeftConeDiagram.app D ≫ d)
    (hm : ∀ e, e ≫ t ∈ (markedPushforwardObj π X).marked) :
    ∃ s, s ≫ (markedPushforwardProj π X).hom = d ∧ simplicialLeftConeDiagram.app D ≫ s = t ∧
      ∀ e, e ≫ s ∈ (markedPushforwardObj π X).marked := by
  have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  have : (simplicialLeftCone D).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin Δ[0] D
  let v := simplicialLeftConeDiagram.app D ≫ d
  let j : Over.mk v ⟶ Over.mk d := Over.homMk (simplicialLeftConeDiagram.app D) rfl
  let i := ((Over.pullback π.hom).map j).left
  let r := pullbackSymmetry d π.hom
  let p := pullback.snd π.hom d
  let q := pullback.fst π.hom d
  let p₀ := pullback.fst v π.hom
  have pb : IsPullback (i ≫ r.hom) p₀ p (simplicialLeftConeDiagram.app D) := by
    have pb₀ : IsPullback i p₀ (pullback.fst d π.hom) (simplicialLeftConeDiagram.app D) :=
      isPullback_overPullbackMap π.hom j
    have pb₁ : IsPullback r.hom (pullback.fst d π.hom) p (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp [p, r]⟩
    simpa only [Category.comp_id] using pb₀.paste_horiz pb₁
  have hi : (i ≫ r.hom) ≫ q = pullback.snd v π.hom := by
    have hw : i ≫ pullback.snd d π.hom = pullback.snd v π.hom := Over.w ((Over.pullback π.hom).map j)
    rw [Category.assoc, show r.hom ≫ q = pullback.snd d π.hom by simp [r, q], hw]
  let E₀ := ssetPushforwardHomEquiv π.hom (Over.mk v) (Over.mk X.hom.hom)
  let E := ssetPushforwardHomEquiv π.hom (Over.mk d) (Over.mk X.hom.hom)
  let t₀ : Over.mk v ⟶ (ssetPushforward π.hom).obj (Over.mk X.hom.hom) :=
    Over.homMk (t ≫ (markedPushforwardSubcomplex π X).ι) ((Category.assoc _ _ _).trans ht)
  let F₀ := E₀.symm t₀
  have hF₀ : F₀.left ≫ X.hom.hom = (i ≫ r.hom) ≫ q := (Over.w F₀).trans hi.symm
  have hq : ∀ σ : (Δ[2] : SSet.{u}) ⟶ pullback π.hom d, (σ ≫ q) ≫ π.hom ∈ T := by
    intro σ
    dsimp only [q]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact h₂ _
  obtain ⟨G, hG, hGq, hGm⟩ := exists_extension_marked_cone_fibration hX hcat hcomp p hp q hq h8
    (fun _ he ↦ marked_of_cocartesian_over_cone π d h8 he) hL hC pb F₀.left hF₀ (by
      intro a ha
      rw [hi] at ha
      let v' : sharp.obj D ⟶ C := ⟨v, fun {e} _ ↦ by
        dsimp only [v]; rw [← Category.assoc]; exact h₁ _⟩
      exact (markedPushforwardTranspose_iff π X v' F₀).1
        ⟨⟨t, fun {e} _ ↦ hm e⟩, congrArg Over.Hom.left (E₀.apply_symm_apply t₀).symm⟩ a trivial ha)
  let F : (Over.pullback π.hom).obj (Over.mk d) ⟶ Over.mk X.hom.hom :=
    Over.homMk (r.hom ≫ G) (by rw [Category.assoc]; exact
      (congrArg (r.hom ≫ ·) hGq).trans (by simp [r, q, Over.pullback_obj_hom]))
  have hF : (Over.pullback π.hom).map j ≫ F = F₀ :=
    Over.OverMorphism.ext ((Category.assoc i r.hom G).symm.trans hG)
  have hnat : j ≫ E F = t₀ := by
    have h := (ssetPullbackPushforwardAdj π.hom).homEquiv_naturality_left j F
    unfold ssetPullbackPushforwardAdj at h
    rw [Adjunction.mkOfHomEquiv_homEquiv] at h
    exact h.symm.trans ((congrArg E₀ hF).trans (E₀.apply_symm_apply t₀))
  let d' : sharp.obj (simplicialLeftCone D) ⟶ C := ⟨d, fun {e} _ ↦ h₁ e⟩
  obtain ⟨s, hs⟩ := (markedPushforwardTranspose_iff π X d' F).2 (by
    intro a _ ha
    change a ≫ r.hom ≫ G ∈ X.left.marked
    rw [← Category.assoc]
    apply hGm
    rw [Category.assoc, show r.hom ≫ q = pullback.snd d π.hom by simp [r, q]]
    exact ha)
  refine ⟨s.hom, ?_, ?_, fun e ↦ s.map_mem (e := e) trivial⟩
  · change s.hom ≫ (markedPushforwardSubcomplex π X).ι ≫
      ssetPushforwardProj π.hom (Over.mk X.hom.hom) = d
    erw [← Category.assoc, hs]
    exact Over.w (E F)
  · apply (cancel_mono (markedPushforwardSubcomplex π X).ι).1
    erw [Category.assoc, hs]
    exact congrArg Over.Hom.left hnat

/-! ### Relative version of the pointwise Kan extension filtration

The joined boundary in a relative limit test already carries a prescribed
diagram. Work oppositely, with the suffix stages of the proof of HTT
4.3.2.13. We only use a comma colimit when a cell is missing from the
prescribed subcomplex. An interior simplex of the cell has the indexing
simplex as a face, so such a cell meets the prescription only along its
attaching map.
-/

section Filtration

open HigherToposTheory.PointwiseKanExtension

variable {B D E : SSet.{u}} {P : ObjectProperty B.HomotopyCategory}
  {A : B.Subcomplex} {F : (A : SSet.{u}) ⟶ D}
  {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D} {p : D ⟶ E} {G : B ⟶ E}
  {q : OutsideVertexCones P D}

private theorem suffix_cell_meets {U : Set (OutsideSimplex P)} (s : OutsideSimplex P)
    (hlo : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ U)
    (hs : s.2.val ∉ A.obj (op ⦋s.1⦌)) :
    suffixStage P (insert s U) ⊓ A ≤ suffixStage P U := by
  rw [suffixStage_insert]
  rintro ⟨⟨n⟩⟩ x ⟨hx, hA⟩
  rcases hx with hx | ⟨y, rfl⟩
  · exact hx
  by_cases hy : y ∈ Set.range ((outsideCellBoundary P s).app (op ⦋n⦌))
  · obtain ⟨z, rfl⟩ := hy
    exact range_outsideCellBoundary_le_stage P s hlo _ ⟨z, rfl⟩
  obtain ⟨a, _, _, g, hg, he⟩ := interior_cell_cut P s (SSet.yonedaEquiv.symm y)
    (not_factorsCellBoundary_of_not_mem_range P s hy)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at he
  have h₁ := A.map (suffixInclusion a).op hA
  change suffix _ a ∈ A.obj _ at h₁
  rw [he] at h₁
  have := isSplitEpi_of_epi g
  have h₂ := A.map (CategoryTheory.section_ g).op h₁
  change B.map (CategoryTheory.section_ g).op (B.map g.op s.2.val) ∈ A.obj _ at h₂
  rw [← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id, B.map_id] at h₂
  exact (hs h₂).elim

private def prescribedStage (F : (A : SSet.{u}) ⟶ D) (X : SuffixExtensionStage P F₀ p G q) :
    Prop :=
  ∀ (n : SimplexCategoryᵒᵖ) (x : B.obj n) (hx : x ∈ (suffixStage P X.indices).obj n)
    (ha : x ∈ A.obj n), X.diagram.app n ⟨x, hx⟩ = F.app n ⟨x, ha⟩

private theorem exists_extension_on_union {U : B.Subcomplex}
    (u : (U : SSet.{u}) ⟶ D) (v : (A : SSet.{u}) ⟶ D)
    (hu : u ≫ p = U.ι ≫ G) (hv : v ≫ p = A.ι ≫ G)
    (h : ∀ (n : SimplexCategoryᵒᵖ) (x : B.obj n) (hx : x ∈ U.obj n) (ha : x ∈ A.obj n),
      u.app n ⟨x, hx⟩ = v.app n ⟨x, ha⟩) :
    ∃ f : ((U ⊔ A : B.Subcomplex) : SSet.{u}) ⟶ D,
      Subcomplex.homOfLE (le_sup_left : U ≤ U ⊔ A) ≫ f = u ∧
      Subcomplex.homOfLE (le_sup_right : A ≤ U ⊔ A) ≫ f = v ∧
      f ≫ p = (U ⊔ A : B.Subcomplex).ι ≫ G := by
  have hs : Subcomplex.BicartSq (U ⊓ A) U A (U ⊔ A) := ⟨rfl, rfl⟩
  let po := Subcomplex.BicartSq.isPushout hs
  have hw : Subcomplex.homOfLE hs.le₁₂ ≫ u = Subcomplex.homOfLE hs.le₁₃ ≫ v := by
    apply SSet.hom_ext
    intro n
    exact ConcreteCategory.hom_ext _ _ fun y ↦ h n y.1 y.2.1 y.2.2
  let f := po.desc u v hw
  have h₁ : Subcomplex.homOfLE hs.le₂₄ ≫ f = u := po.inl_desc _ _ _
  have h₂ : Subcomplex.homOfLE hs.le₃₄ ≫ f = v := po.inr_desc _ _ _
  refine ⟨f, h₁, h₂, po.hom_ext ?_ ?_⟩
  · rw [← Category.assoc, h₁, hu, Subcomplex.homOfLE_ι_assoc]
  · rw [← Category.assoc, h₂, hv, Subcomplex.homOfLE_ι_assoc]

private theorem boundedRelativeStages
    (c : Set {X : SuffixExtensionStage P F₀ p G q // prescribedStage F X})
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) : BddAbove c := by
  classical
  have he : Nonempty c := hne.to_subtype
  let Y (x : c) := x.val.val
  have hd : IsChain (· ≤ ·) (Set.range Y) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hn
    exact hc x.property y.property (fun h ↦ hn (congrArg Subtype.val h))
  obtain ⟨Z, hZ⟩ := SuffixExtensionStage.bddAbove _ hd (Set.range_nonempty _)
  let U (x : c) := (Y x).indices
  have hl (x : c) : Y x ≤ Z := hZ (Set.mem_range_self _)
  have hu : (⋃ x, U x) ⊆ Z.indices := Set.iUnion_subset fun x ↦ (hl x).choose
  let W : SuffixExtensionStage P F₀ p G q :=
    { indices := ⋃ x, U x
      dimensionInitial := by
        intro s t hs ht
        obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hs
        exact Set.mem_iUnion.mpr ⟨x, (Y x).dimensionInitial hx ht⟩
      diagram := suffixStageInclusion P hu ≫ Z.diagram
      prefix_eq := by rw [← Category.assoc, suffixStagePrefix_inclusion, Z.prefix_eq]
      base_eq := by rw [Category.assoc, Z.base_eq, Subcomplex.homOfLE_ι_assoc]
      vertex_eq := fun x hx ↦ by rw [← Category.assoc, outsideCellStageMap_inclusion, Z.vertex_eq] }
  have hW (x : c) : Y x ≤ W := by
    obtain ⟨h, hh⟩ := hl x
    refine ⟨Set.subset_iUnion U x, ?_⟩
    dsimp only [W]
    rw [← Category.assoc, Subcomplex.homOfLE_comp]
    exact hh
  have ha : prescribedStage F W := by
    intro n t ht ht'
    change t ∈ (suffixStage P (⋃ x, U x)).obj n at ht
    rw [suffixStage_iUnion, Subfunctor.iSup_obj, Set.mem_iUnion] at ht
    obtain ⟨x, hx⟩ := ht
    obtain ⟨k, hk⟩ := hW x
    exact (ConcreteCategory.congr_hom (congr_app hk n) ⟨t, hx⟩).trans
      (x.val.property n t hx ht')
  exact ⟨⟨W, ha⟩, fun x hx ↦ hW ⟨x, hx⟩⟩

private theorem exists_prolong_inside
    (X : SuffixExtensionStage P F₀ p G q) (hX : prescribedStage F X)
    (hF : F ≫ p = A.ι ≫ G)
    (hq : ∀ x : OutsideVertex P, ∃ k : _ ⟶ (A : SSet.{u}),
      k ≫ A.ι = outsideCellEvaluation P (outsideVertexIndex x) ∧ k ≫ F = q x)
    (s : OutsideSimplex P) (hlo : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ X.indices)
    (hs : Subcomplex.range (outsideCellEvaluation P s) ≤ A) :
    ∃ Y : SuffixExtensionStage P F₀ p G q, X ≤ Y ∧ s ∈ Y.indices ∧ prescribedStage F Y := by
  let U := suffixStage P X.indices
  let V := suffixStage P (insert s X.indices)
  have hV : V ≤ U ⊔ A := by
    dsimp only [V, U]
    rw [suffixStage_insert]
    exact sup_le_sup le_rfl hs
  obtain ⟨f, hf, ha, hp⟩ := exists_extension_on_union X.diagram F X.base_eq hF hX
  let g := Subcomplex.homOfLE hV ≫ f
  have hg : suffixStageInclusion P (Set.subset_insert s X.indices) ≫ g = X.diagram := by
    rw [← Category.assoc, Subcomplex.homOfLE_comp]; exact hf
  have hgp : g ≫ p = V.ι ≫ G := by
    rw [Category.assoc, hp, Subcomplex.homOfLE_ι_assoc]
  have hv (x : OutsideVertex P) (hx : outsideVertexIndex x = s) :
      outsideCellStageMap P (Set.mem_insert_iff.mpr (Or.inl hx)) ≫ g = q x := by
    obtain ⟨k, hk, hk'⟩ := hq x
    have he : outsideCellStageMap P (Set.mem_insert_iff.mpr (Or.inl hx)) ≫
        Subcomplex.homOfLE hV = k ≫ Subcomplex.homOfLE (le_sup_right : A ≤ U ⊔ A) := by
      rw [← cancel_mono (U ⊔ A : B.Subcomplex).ι, Category.assoc, Subcomplex.homOfLE_ι,
        outsideCellStageMap_ι, Category.assoc, Subcomplex.homOfLE_ι, hk]
    rw [← Category.assoc, he, Category.assoc, ha, hk']
  refine ⟨X.prolong s hlo g hg hgp hv, ⟨Set.subset_insert s X.indices, hg⟩, Set.mem_insert _ _,
    fun n y _ hy ↦ ?_⟩
  exact ConcreteCategory.congr_hom (congr_app ha n) ⟨y, hy⟩

private theorem exists_prolong_outside [B.Quasicategory] (hp : categoricalFibrations p)
    (X : SuffixExtensionStage P F₀ p G q) (hX : prescribedStage F X)
    (s : OutsideSimplex P) (hs : s ∉ X.indices)
    (hlo : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ X.indices)
    (hhi : ∀ t ∈ X.indices, t.1 ≤ s.1) (hpos : 0 < s.1)
    (ha : s.2.val ∉ A.obj (op ⦋s.1⦌))
    (hc : IsRelativeCommaColimit P F₀ p G (q (outsideCellFirstVertex P s))) :
    ∃ Y : SuffixExtensionStage P F₀ p G q, X ≤ Y ∧ s ∈ Y.indices ∧ prescribedStage F Y := by
  have : InnerFibration p := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _ hp)).1
  obtain ⟨g, hg, hgp⟩ : ∃ g : (suffixStage P (insert s X.indices) : SSet.{u}) ⟶ D,
      suffixStageInclusion P (Set.subset_insert s X.indices) ≫ g = X.diagram ∧
      g ≫ p = (suffixStage P (insert s X.indices)).ι ≫ G := by
    by_cases hd : s.2.val ∈ B.degenerate s.1
    · exact X.exists_degenerate_prolongation_for_categoricalFibration hp s hs hlo hhi hd
    obtain ⟨n, x⟩ := s
    cases n with
    | zero => exact (Nat.not_lt_zero _ hpos).elim
    | succ n =>
      exact X.exists_positive_nondegenerate_prolongation n x hs hlo hhi
        ((SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 hd) hc.isColimit hc.prefix_eq
  have hv (x : OutsideVertex P) (hx : outsideVertexIndex x = s) :
      outsideCellStageMap P (Set.mem_insert_iff.mpr (Or.inl hx)) ≫ g = q x := by
    exact (Nat.ne_of_lt hpos (congrArg Sigma.fst hx)).elim
  refine ⟨X.prolong s hlo g hg hgp hv, ⟨Set.subset_insert s X.indices, hg⟩, Set.mem_insert _ _,
    fun n y hy hy' ↦ ?_⟩
  have hmem := suffix_cell_meets s hlo ha n (show y ∈
    (suffixStage P (insert s X.indices) ⊓ A : B.Subcomplex).obj n from ⟨hy, hy'⟩)
  exact (ConcreteCategory.congr_hom (congr_app hg n) ⟨y, hmem⟩).trans (hX n y hmem hy')

/-- Relative form of the pointwise Kan extension filtration. When a suffix
simplex is prescribed, its full joined cell is prescribed. At all other
suffixes the usual attachment argument only requires a relative colimit
at the first vertex. -/
private theorem exists_relative_suffix_extension [B.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory)
    (h₀ : fullSubcategory B P ≤ A) (ha : ∀ x, x ∈ A.obj (op ⦋0⦌))
    (hA : ∀ s : OutsideSimplex P, s.2.val ∈ A.obj (op ⦋s.1⦌) →
      Subcomplex.range (outsideCellEvaluation P s) ≤ A)
    (hp : categoricalFibrations p) (hF : F ≫ p = A.ι ≫ G)
    (hl : ∀ s : OutsideSimplex P, s.2.val ∉ A.obj (op ⦋s.1⦌) →
      ∀ k : _ ⟶ (A : SSet.{u}), k ≫ A.ι =
        outsideCellEvaluation P (outsideVertexIndex (outsideCellFirstVertex P s)) →
        PointwiseKanExtension.IsRelativeColimitDiagram p (k ≫ F)) :
    ∃ f : B ⟶ D, A.ι ≫ f = F ∧ f ≫ p = G := by
  classical
  let F₀ := Subcomplex.homOfLE h₀ ≫ F
  have hF₀ : F₀ ≫ p = (fullSubcategory B P).ι ≫ G := by
    rw [Category.assoc, hF, Subcomplex.homOfLE_ι_assoc]
  let k (x : OutsideVertex P) := Subcomplex.lift _ (hA (outsideVertexIndex x) (ha x.val))
  have hk (x : OutsideVertex P) : k x ≫ A.ι = outsideCellEvaluation P (outsideVertexIndex x) :=
    Subcomplex.lift_ι _ _
  let q : OutsideVertexCones P D := fun x ↦ k x ≫ F
  have hc (s : OutsideSimplex P) (hs : s.2.val ∉ A.obj (op ⦋s.1⦌)) :
      IsRelativeCommaColimit P F₀ p G (q (outsideCellFirstVertex P s)) := by
    let x := outsideCellFirstVertex P s
    refine ⟨?_, ?_, hl s hs _ (hk x)⟩
    · have hw : simplicialJoinInl _ Δ[0] ≫ k x =
          linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x.val) ≫
            Subcomplex.homOfLE h₀ := by
        rw [← cancel_mono A.ι, Category.assoc, hk, Category.assoc, Subcomplex.homOfLE_ι]
        exact linkEvaluation_inl _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ F) hw).trans (Category.assoc _ _ _))
    · exact (Category.assoc (k x) F p).trans ((congrArg (k x ≫ ·) hF).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G) (hk x))))
  let stages := {X : SuffixExtensionStage P F₀ p G q // prescribedStage F X}
  have : Nonempty stages := ⟨⟨SuffixExtensionStage.initial hF₀, fun _ _ _ _ ↦ rfl⟩⟩
  obtain ⟨X, hX⟩ := zorn_le_nonempty (α := stages) boundedRelativeStages
  have hU : X.val.indices = Set.univ := by
    by_contra hn
    have hex : ∃ n, ∃ s : OutsideSimplex P, s.1 = n ∧ s ∉ X.val.indices := by
      obtain ⟨s, _, hs⟩ := Set.exists_of_ssubset (lt_of_le_of_ne (Set.subset_univ _) hn)
      exact ⟨s.1, s, rfl, hs⟩
    obtain ⟨s, he, hs⟩ := Nat.find_spec hex
    have hlo : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ X.val.indices := by
      intro t ht
      exact by_contra fun h ↦ Nat.find_min hex (he ▸ ht) ⟨t, rfl, h⟩
    have hhi : ∀ t ∈ X.val.indices, t.1 ≤ s.1 := fun t ht ↦
      le_of_not_gt fun h ↦ hs (X.val.dimensionInitial ht h)
    obtain ⟨Y, hXY, hY, hY'⟩ : ∃ Y : SuffixExtensionStage P F₀ p G q,
        X.val ≤ Y ∧ s ∈ Y.indices ∧ prescribedStage F Y := by
      by_cases h : s.2.val ∈ A.obj (op ⦋s.1⦌)
      · exact exists_prolong_inside X.val X.property hF (fun x ↦ ⟨k x, hk x, rfl⟩) s hlo
          (hA s h)
      · have hpos : 0 < s.1 := by
          obtain ⟨n, x⟩ := s
          cases n with
          | zero => exact (h (ha x.val)).elim
          | succ n => exact Nat.succ_pos _
        exact exists_prolong_outside hp X.val X.property s hs hlo hhi hpos h (hc s h)
    have hYX : Y ≤ X.val := hX (show X ≤ (⟨Y, hY'⟩ : stages) from hXY)
    exact hs (hYX.choose hY)
  have htop : suffixStage P X.val.indices = ⊤ := by rw [hU, suffixStage_univ]
  have hle : Subcomplex.range (𝟙 B) ≤ suffixStage P X.val.indices := by rw [htop]; exact le_top
  let w := Subcomplex.lift (𝟙 B) hle
  refine ⟨w ≫ X.val.diagram, ?_, ?_⟩
  · apply SSet.hom_ext
    intro n
    exact ConcreteCategory.hom_ext _ _ fun y ↦ X.property n _ (w.app n y.1).property y.property
  · rw [Category.assoc, X.val.base_eq, ← Category.assoc, Subcomplex.lift_ι, Category.id_comp]

private theorem mem_range_opposite {T : SSet.{u}} (i : T ⟶ B) {n : SimplexCategoryᵒᵖ}
    (y : B.op.obj n) :
    y ∈ (Subcomplex.range (opFunctor.map i)).obj n ↔ opObjEquiv y ∈ (Subcomplex.range i).obj n := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [SSet.opFunctor_map, Equiv.apply_symm_apply]
    exact ⟨_, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨opObjEquiv.symm x, by rw [SSet.opFunctor_map, Equiv.apply_symm_apply, hx,
      Equiv.symm_apply_apply]⟩

private theorem outsideCellFirstVertex_op (s : OutsideSimplex (oppositeObjectProperty P)) :
    opObjEquiv (outsideCellFirstVertex _ s).val =
      B.map (SimplexCategory.const ⦋0⦌ ⦋s.1⦌ (Fin.last s.1)).op (opObjEquiv s.2.val) := by
  have h : SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋s.1⦌ 0) =
      SimplexCategory.const ⦋0⦌ ⦋s.1⦌ (Fin.last s.1) := by
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro j
    rw [SimplexCategory.rev_map_apply]
    rfl
  have h' := congrArg SSet.yonedaEquiv (outsideCellFirstVertex_map _ s)
  rw [Equiv.apply_symm_apply, firstVertex, ← SSet.yonedaEquiv_naturality,
    Equiv.apply_symm_apply] at h'
  rw [h']
  exact congrArg (fun k ↦ B.map k.op (opObjEquiv s.2.val)) h

private theorem oppositeRightCommaCone_limit [E.Quasicategory] [InnerFibration p]
    {T : SSet.{u}} (i : T ⟶ B) (f : T ⟶ D)
    (x : B _⦋0⦌)
    (hl : ∀ k : simplicialLeftCone (rightCommaLink P x) ⟶ T, k ≫ i = rightCommaCone P x →
      IsRelativeLimitDiagram p (k ≫ f))
    (k : simplicialJoin (commaLink (oppositeObjectProperty P) (opObjEquiv.symm x)) Δ[0] ⟶ T.op)
    (hk : k ≫ opFunctor.map i = linkEvaluation (fullSubcategory B.op (oppositeObjectProperty P)).ι
      (SSet.yonedaEquiv.symm (opObjEquiv.symm x))) :
    PointwiseKanExtension.IsRelativeColimitDiagram (opFunctor.map p) (k ≫ opFunctor.map f) := by
  let e := oppositeRightCommaConeIso P x
  obtain ⟨l, hl'⟩ := SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.surjective (e.hom ≫ k)
  change opFunctor.map l = e.hom ≫ k at hl'
  have hli : l ≫ i = rightCommaCone P x := by
    apply SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.injective
    change opFunctor.map (l ≫ i) = opFunctor.map _
    rw [Functor.map_comp, hl', Category.assoc, hk]
    exact oppositeRightCommaConeIso_evaluation P x
  have h := (isRelativeLimitDiagram_iff_oppositeRightCommaCone P p _).1 (hl l hli)
  have hm : oppositeRightCommaCone P l = k :=
    (congrArg (e.inv ≫ ·) hl').trans (e.inv_hom_id_assoc k)
  exact (congrArg (PointwiseKanExtension.IsRelativeColimitDiagram (opFunctor.map p))
    ((oppositeRightCommaCone_postcomp P l f).trans
      (congrArg (· ≫ opFunctor.map f) hm))).mp h

/-- The right-handed form of the preceding extension theorem. The original
subcomplex is a union of full subcategories, all containing the selected
objects. Only the last vertices of missing simplices need to be tested. -/
private theorem exists_relative_comma_extension [B.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory)
    {T : SSet.{u}} (i : T ⟶ B) [Mono i]
    (h₀ : fullSubcategory B P ≤ Subcomplex.range i)
    (ha : ∀ x, x ∈ (Subcomplex.range i).obj (op ⦋0⦌))
    (hA : ∀ (n : ℕ) (x : B _⦋n⦌), x ∈ (Subcomplex.range i).obj (op ⦋n⦌) →
      ∃ Q : ObjectProperty B.HomotopyCategory, fullSubcategory B P ≤ fullSubcategory B Q ∧
        fullSubcategory B Q ≤ Subcomplex.range i ∧ x ∈ (fullSubcategory B Q).obj (op ⦋n⦌))
    (hp : categoricalFibrations p) (f : T ⟶ D) (hf : f ≫ p = i ≫ G)
    (hl : ∀ (n : ℕ) (σ : B _⦋n⦌), σ ∉ (Subcomplex.range i).obj (op ⦋n⦌) →
      ∀ x : B _⦋0⦌, x = B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op σ →
      ¬ P (HomotopyCategory.mk x) →
      ∀ k : simplicialLeftCone (rightCommaLink P x) ⟶ T, k ≫ i = rightCommaCone P x →
        IsRelativeLimitDiagram p (k ≫ f)) :
    ∃ l : B ⟶ D, i ≫ l = f ∧ l ≫ p = G := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have : B.op.Quasicategory := quasicategory_op
  have : InnerFibration p := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _ hp)).1
  let j := opFunctor.map i
  let W := Subcomplex.range j
  let R := oppositeObjectProperty P
  let e := asIso (Subcomplex.toRange j)
  let g := e.inv ≫ opFunctor.map f
  have he : e.hom ≫ W.ι = j := Subcomplex.toRange_ι _
  have he' : e.inv ≫ j = W.ι := (Iso.inv_comp_eq _).2 he.symm
  have hg : g ≫ opFunctor.map p = W.ι ≫ opFunctor.map G := by
    rw [Category.assoc, ← Functor.map_comp, hf, Functor.map_comp, ← Category.assoc, he']
  have hR : fullSubcategory B.op R ≤ W := fun n x hx ↦
    (mem_range_opposite i x).2 (h₀ n ((mem_fullSubcategory_opposite P x).1 hx))
  have hW (s : OutsideSimplex R) (hs : s.2.val ∈ W.obj (op ⦋s.1⦌)) :
      Subcomplex.range (outsideCellEvaluation R s) ≤ W := by
    obtain ⟨Q, hQ, hQ', hx⟩ := hA _ _ ((mem_range_opposite i _).1 hs)
    have h₁ : fullSubcategory B.op R ≤ fullSubcategory B.op (oppositeObjectProperty Q) :=
      fun n x hx ↦ (mem_fullSubcategory_opposite Q x).2
        (hQ n ((mem_fullSubcategory_opposite P x).1 hx))
    have h₂ : fullSubcategory B.op (oppositeObjectProperty Q) ≤ W := fun n x hx ↦
      (mem_range_opposite i x).2 (hQ' n ((mem_fullSubcategory_opposite Q x).1 hx))
    apply le_trans _ h₂
    apply simplicialJoin_range_le_fullSubcategory
    · rw [show simplicialJoinInl _ _ ≫ outsideCellEvaluation R s = _ from linkEvaluation_inl _ _]
      rintro n _ ⟨x, rfl⟩
      exact h₁ _ ((linkProjection _ _).app _ x).property
    · rw [show simplicialJoinInr _ _ ≫ outsideCellEvaluation R s = _ from linkEvaluation_inr _ _]
      rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
      rw [Subcomplex.ofSimplex_le_iff]
      exact (mem_fullSubcategory_opposite Q _).2 hx
  obtain ⟨l', hl', hlp⟩ := exists_relative_suffix_extension R hR
    (fun x ↦ (mem_range_opposite i x).2 (ha _)) hW
    (PointwiseKanExtension.categoricalFibrations_op p hp) hg (by
      intro s hs k hk
      let v := outsideCellFirstVertex R s
      have hv := outsideCellFirstVertex_op (P := P) s
      have hv' := v.property
      rw [vertexAt_zero] at hv'
      have hlim := hl s.1 (opObjEquiv s.2.val) (fun h ↦ hs ((mem_range_opposite i _).2 h))
        (opObjEquiv v.val) hv hv'
      let t := k ≫ e.inv
      have ht : t ≫ j = outsideCellEvaluation R (outsideVertexIndex v) := by
        rw [Category.assoc, he']; exact hk
      have h := oppositeRightCommaCone_limit (P := P) (p := p) i f (opObjEquiv v.val) hlim
      rw [Equiv.symm_apply_apply] at h
      exact (congrArg (PointwiseKanExtension.IsRelativeColimitDiagram (opFunctor.map p))
        (Category.assoc k e.inv (opFunctor.map f))).mp (h t ht))
  obtain ⟨l, hl⟩ := SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.surjective l'
  change opFunctor.map l = l' at hl
  refine ⟨l, opFunctor.map_injective ?_, opFunctor.map_injective ?_⟩
  · rw [Functor.map_comp, hl]
    change j ≫ l' = _
    rw [← he, Category.assoc, hl']
    exact e.hom_inv_id_assoc _
  · rw [Functor.map_comp, hl, hlp]

end Filtration

/-! ### The boundary of the left factor of a join -/

section Boundary

open LeanFormalizations.Quasicategories (mono_inl sameColor_induction splice splice_left
  disjoint_blocks)

variable {B D : SSet.{u}} {k n : ℕ}

private theorem join_vertex_cases (x : (Δ[0] : SSet.{u}) ⟶ simplicialJoin B D) :
    (∃ a, x = a ≫ simplicialJoinInl B D) ∨ (∃ b, x = b ≫ simplicialJoinInr B D) := by
  rcases simplicialJoin_vertex_mem_range B D (SSet.yonedaEquiv x) with ⟨a, ha⟩ | ⟨b, hb⟩
  · left
    exact ⟨SSet.yonedaEquiv.symm a, SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ha])⟩
  · right
    exact ⟨SSet.yonedaEquiv.symm b, SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hb])⟩

private theorem omitted_vertex_iff (x : (Δ[k] : SSet.{u}) ⟶ Δ[n]) :
    (∃ a, x = a ≫ (boundary n).ι) ↔ ∃ i : Fin (n + 1), ∀ t : (Δ[0] : SSet.{u}) ⟶ Δ[k],
      t ≫ x ≠ SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  have w : (∃ a, x = a ≫ (boundary n).ι) ↔ SSet.yonedaEquiv x ∈ (boundary n).obj _ := by
    constructor
    · rintro ⟨a, rfl⟩
      rw [SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv a).property
    · intro h
      have h' : Subcomplex.range x ≤ boundary n := by
        rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
        exact h
      exact ⟨Subcomplex.lift x h', (Subcomplex.lift_ι _ _).symm⟩
  rw [w, mem_boundary_iff_notMem_range]
  refine exists_congr fun i ↦ ?_
  constructor
  · intro h t ht
    obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective (SSet.yonedaEquiv t)
    have h' := congrArg SSet.yonedaEquiv ht
    rw [SSet.yonedaEquiv_comp, ← hj, SSet.yonedaEquiv_const] at h'
    exact h ⟨j, by rw [HigherAlgebra.SimplicialSet.yonedaEquiv_apply, h', Equiv.apply_symm_apply]⟩
  · rintro h ⟨j, hj⟩
    rw [HigherAlgebra.SimplicialSet.yonedaEquiv_apply] at hj
    exact h (SSet.const (stdSimplex.obj₀Equiv.symm j)) (by
      rw [SSet.const_comp, ← hj, Equiv.symm_apply_apply])

private theorem missing_vertex_of_joinBoundary (x : (Δ[k] : SSet.{u}) ⟶ simplicialJoin Δ[n] D) :
    (∃ a, x = a ≫ (simplicialJoinFixedRight D).map (boundary n).ι) →
      ∃ i : Fin (n + 1), ∀ t : (Δ[0] : SSet.{u}) ⟶ Δ[k],
        t ≫ x ≠ SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ simplicialJoinInl Δ[n] D := by
  let j := (simplicialJoinFixedRight D).map (boundary n).ι
  let l := simplicialJoinInl (Δ[n] : SSet.{u}) D
  let a := simplicialJoinInl (∂Δ[n] : SSet.{u}) D
  let b := simplicialJoinInr (∂Δ[n] : SSet.{u}) D
  have h₁ : a ≫ j = (boundary n).ι ≫ l := simplicialJoinInl_naturality _ _
  have h₂ : b ≫ j = simplicialJoinInr Δ[n] D :=
    (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
  have : Mono l := mono_inl _ _
  have aux {r : ℕ} (f : (Δ[r] : SSet.{u}) ⟶ ∂Δ[n]) :
      ∃ i : Fin (n + 1), ∀ t : (Δ[0] : SSet.{u}) ⟶ Δ[r],
        t ≫ f ≫ a ≫ j ≠ SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ l := by
    obtain ⟨i, hi⟩ := (omitted_vertex_iff (f ≫ (boundary n).ι)).1 ⟨f, rfl⟩
    refine ⟨i, fun t h ↦ hi t ((cancel_mono l).1 ?_)⟩
    rw [Category.assoc, Category.assoc, ← h₁]
    exact h
  rintro ⟨g, rfl⟩
  let C := fun m (s _ : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (∂Δ[n] : SSet.{u}) D) ↦
    ∃ i : Fin (n + 1), ∀ t : (Δ[0] : SSet.{u}) ⟶ Δ[m],
      t ≫ s ≫ j ≠ SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ l
  refine sameColor_induction C ?_ ?_ ?_ g g rfl
  · intro r f _
    obtain ⟨i, hi⟩ := aux f
    exact ⟨i, fun t h ↦ hi t ((congrArg (t ≫ ·) (Category.assoc f a j).symm).trans h)⟩
  · intro r f _
    refine ⟨0, fun t h ↦ disjoint_blocks (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)))) (t ≫ f) ?_⟩
    erw [Category.assoc f, h₂, ← Category.assoc t] at h
    exact h.symm
  · intro r m f _ g _
    obtain ⟨i, hi⟩ := aux f
    refine ⟨i, fun t h ↦ ?_⟩
    let u := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} r m
    have h' : (t ≫ u.inv) ≫ simplicialJoinBifunctor.map (f ×ₘ g) ≫ j =
        SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ l :=
      (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (Category.assoc _ _ _).symm).trans h)
    rcases join_vertex_cases (t ≫ u.inv) with ⟨z, hz⟩ | ⟨z, hz⟩
    · erw [hz] at h'
      have he : (z ≫ simplicialJoinInl _ _) ≫ simplicialJoinBifunctor.map (f ×ₘ g) ≫ j =
          (z ≫ f) ≫ a ≫ j := by
        rw [Category.assoc, reassoc_of% (simplicialJoinInl_naturality f g),
          Category.assoc]
      exact hi _ (he.symm.trans h')
    · erw [hz] at h'
      have he : (z ≫ simplicialJoinInr _ _) ≫ simplicialJoinBifunctor.map (f ×ₘ g) ≫ j =
          (z ≫ g) ≫ simplicialJoinInr Δ[n] D := by
        rw [Category.assoc, reassoc_of% (simplicialJoinInr_naturality f g), h₂,
          Category.assoc]
      exact disjoint_blocks _ _ (h'.symm.trans he)

private theorem joinBoundary_of_missing_vertex (x : (Δ[k] : SSet.{u}) ⟶ simplicialJoin Δ[n] D) :
    (∃ i : Fin (n + 1), ∀ t : (Δ[0] : SSet.{u}) ⟶ Δ[k],
        t ≫ x ≠ SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ simplicialJoinInl Δ[n] D) →
    (∃ a, x = a ≫ (simplicialJoinFixedRight D).map (boundary n).ι) := by
  let j := (simplicialJoinFixedRight D).map (boundary n).ι
  let l := simplicialJoinInl (Δ[n] : SSet.{u}) D
  let a := simplicialJoinInl (∂Δ[n] : SSet.{u}) D
  let b := simplicialJoinInr (∂Δ[n] : SSet.{u}) D
  have h₁ : a ≫ j = (boundary n).ι ≫ l := simplicialJoinInl_naturality _ _
  have h₂ : b ≫ j = simplicialJoinInr Δ[n] D :=
    (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
  let C := fun m (s _ : (Δ[m] : SSet.{u}) ⟶ simplicialJoin Δ[n] D) ↦
    (∃ i : Fin (n + 1), ∀ t : (Δ[0] : SSet.{u}) ⟶ Δ[m],
      t ≫ s ≠ SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ l) → ∃ f, s = f ≫ j
  refine sameColor_induction C ?_ ?_ ?_ x x rfl
  · rintro r f _ ⟨i, h⟩
    obtain ⟨z, hz⟩ := (omitted_vertex_iff f).2 ⟨i, fun t ht ↦ h t (by
      erw [← Category.assoc, ht]; rfl)⟩
    refine ⟨z ≫ a, ?_⟩
    erw [Category.assoc, h₁, hz, Category.assoc]
  · intro r f _ _
    exact ⟨f ≫ b, ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) h₂)).symm⟩
  · rintro r m f _ g _ ⟨i, h⟩
    obtain ⟨z, hz⟩ := (omitted_vertex_iff f).2 ⟨i, fun t ht ↦ h
      (t ≫ SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋r⦌ ⦋m⦌)) (by
        exact (Category.assoc _ _ _).trans
          ((congrArg (t ≫ ·) (splice_left f g)).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ l) ht))))⟩
    refine ⟨splice z g, ?_⟩
    have hw : simplicialJoinBifunctor.map (z ×ₘ g) ≫ j = simplicialJoinBifunctor.map (f ×ₘ g) :=
      (Functor.map_comp simplicialJoinBifunctor (z ×ₘ g) ((boundary n).ι ×ₘ 𝟙 D)).symm.trans
        (congrArg _ (Prod.ext hz.symm (Category.comp_id _)))
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hw)).symm

private theorem joinBoundary_iff (x : (Δ[k] : SSet.{u}) ⟶ simplicialJoin Δ[n] D) :
    (∃ a, x = a ≫ (simplicialJoinFixedRight D).map (boundary n).ι) ↔
      ∃ i : Fin (n + 1), ∀ t : (Δ[0] : SSet.{u}) ⟶ Δ[k],
        t ≫ x ≠ SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ simplicialJoinInl Δ[n] D :=
  ⟨missing_vertex_of_joinBoundary x, joinBoundary_of_missing_vertex x⟩

private def joinOmit (r : B ⟶ simplicialJoin Δ[n] D) (i : Fin (n + 1)) :
    ObjectProperty B.HomotopyCategory :=
  fun x ↦ (SSet.const (HomotopyCategory.objEquiv x) : (Δ[0] : SSet.{u}) ⟶ B) ≫ r ≠
    SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ simplicialJoinInl Δ[n] D

private theorem mem_joinOmit (r : B ⟶ simplicialJoin Δ[n] D) (i : Fin (n + 1))
    (x : (Δ[k] : SSet.{u}) ⟶ B) :
    SSet.yonedaEquiv x ∈ (fullSubcategory B (joinOmit r i)).obj _ ↔
      ∀ t : (Δ[0] : SSet.{u}) ⟶ Δ[k],
        t ≫ x ≫ r ≠ SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ simplicialJoinInl Δ[n] D := by
  have h (t : (Δ[0] : SSet.{u}) ⟶ Δ[k]) :
      SSet.const (SSet.yonedaEquiv (t ≫ x)) ≫ r = t ≫ x ≫ r := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, Category.assoc]
  rw [mem_fullSubcategory_obj]
  constructor
  · intro hx t
    rw [← h, ← SSet.stdSimplex.map_preimage t, ← SSet.yonedaEquiv_naturality]
    exact hx _
  · intro hx v
    have hv := hx (SSet.stdSimplex.map v)
    rw [← h, ← SSet.yonedaEquiv_naturality] at hv
    exact hv

private theorem joinRightProperty_le_joinOmit (r : B ⟶ simplicialJoin Δ[n] D)
    (i : Fin (n + 1)) :
    fullSubcategory B (joinRightProperty r) ≤ fullSubcategory B (joinOmit r i) := by
  let A := fullSubcategory B (joinRightProperty r)
  obtain ⟨d, hd⟩ := (range_joinRightProperty_iff r A.ι).1 (by rintro _ _ ⟨x, rfl⟩; exact x.property)
  have h : Subcomplex.range A.ι ≤ fullSubcategory B (joinOmit r i) := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change SSet.const (A.ι.app _ x) ≫ r ≠ _
    rw [← SSet.const_comp, Category.assoc, hd, ← Category.assoc]
    exact (disjoint_blocks _ _).symm
  exact fun m y hy ↦ h m ⟨⟨y, hy⟩, rfl⟩

private theorem mem_joinBoundary {U : SSet.{u}} (r : B ⟶ simplicialJoin Δ[n] D)
    {i : U ⟶ B} {u : U ⟶ simplicialJoin (∂Δ[n] : SSet.{u}) D}
    (pb : IsPullback i u r ((simplicialJoinFixedRight D).map (boundary n).ι))
    (σ : B _⦋k⦌) :
    σ ∈ (Subcomplex.range i).obj _ ↔
      ∃ j : Fin (n + 1), σ ∈ (fullSubcategory B (joinOmit r j)).obj _ := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.surjective σ
  simp only [mem_joinOmit]
  rw [← joinBoundary_iff]
  constructor
  · rintro ⟨y, hy⟩
    have hw : x = SSet.yonedaEquiv.symm y ≫ i := SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy])
    refine ⟨SSet.yonedaEquiv.symm y ≫ u, ?_⟩
    rw [hw, Category.assoc, pb.w, Category.assoc]
    rfl
  · rintro ⟨y, hy⟩
    exact ⟨SSet.yonedaEquiv (pb.lift x y hy), by erw [← SSet.yonedaEquiv_comp, pb.lift_fst]⟩

/-- A missing simplex ending outside the right factor must end at the last
vertex of the left simplex. Its projection has color zero and the resulting
ordinal map surjects onto the left simplex. -/
private theorem lastVertex_of_missing {U : SSet.{u}} (r : B ⟶ simplicialJoin Δ[n] D)
    {i : U ⟶ B} {u : U ⟶ simplicialJoin (∂Δ[n] : SSet.{u}) D}
    (pb : IsPullback i u r ((simplicialJoinFixedRight D).map (boundary n).ι))
    (σ : B _⦋k⦌) (hs : σ ∉ (Subcomplex.range i).obj _)
    (x : B _⦋0⦌) (hx : x = B.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)).op σ)
    (h : ¬ joinRightProperty r (HomotopyCategory.mk x)) :
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B) ≫ r =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≫ simplicialJoinInl Δ[n] D := by
  let c := LeanFormalizations.Quasicategories.color (Δ[n] : SSet.{u}) D
  let z := SSet.yonedaEquiv.symm σ
  let v := SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)
  have hc : (z ≫ r) ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rcases HigherAlgebra.Quasicategory.interval_cases ((r ≫ c).app _ σ) with h₀ | h₁
    · apply SSet.yonedaEquiv.injective
      erw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (h₀ _ (SSet.yonedaEquiv (𝟙 _))).symm.trans
        ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.id_comp _)))
    · apply (h _).elim
      change (r ≫ c).app _ x = stdSimplex.obj₀Equiv.symm 1
      rw [hx, NatTrans.naturality_apply]
      exact h₁.symm
  obtain ⟨f, hf⟩ := LeanFormalizations.Quasicategories.pure_left (z ≫ r) hc
  have hsurj : Function.Surjective (stdSimplex.asOrderHom (SSet.yonedaEquiv f)) := by
    by_contra hn
    have hm : SSet.yonedaEquiv f ∈ (boundary n).obj (op ⦋k⦌) := hn
    have hle : Subcomplex.range f ≤ boundary n := by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
      exact hm
    let f' := Subcomplex.lift f hle
    have hw : (f' ≫ simplicialJoinInl (∂Δ[n] : SSet.{u}) D) ≫
        (simplicialJoinFixedRight D).map (boundary n).ι = z ≫ r := by
      refine (Category.assoc _ _ _).trans ((congrArg (f' ≫ ·)
        (simplicialJoinInl_naturality (boundary n).ι (𝟙 D))).trans ?_)
      erw [← Category.assoc, Subcomplex.lift_ι, hf]
      rfl
    let w := pb.lift z (f' ≫ simplicialJoinInl (∂Δ[n] : SSet.{u}) D) hw.symm
    have hw' : w ≫ i = z := pb.lift_fst _ _ _
    exact hs ⟨SSet.yonedaEquiv w, by rw [← SSet.yonedaEquiv_comp, hw', Equiv.apply_symm_apply]⟩
  obtain ⟨a, ha⟩ := hsurj (Fin.last n)
  have hv : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last k)) =
      stdSimplex.obj₀Equiv.symm (Fin.last n) := by
    apply stdSimplex.obj₀Equiv.injective
    rw [← HigherAlgebra.SimplicialSet.yonedaEquiv_apply, Equiv.apply_symm_apply]
    exact le_antisymm (Fin.le_last _) (ha ▸ stdSimplex.monotone_apply _ (Fin.le_last a))
  have hz : z.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last k)) = x := by
    rw [hx]
    exact SSet.yonedaEquiv_symm_app_objEquiv_symm σ v
  erw [← hz, ← SSet.const_comp, Category.assoc, hf, ← Category.assoc, SSet.const_comp, hv]
  rfl

private theorem factor_lastVertexCone (c : (Δ[k] : SSet.{u}) ⟶ simplicialJoin Δ[n] D)
    (hc : c.app _ (stdSimplex.obj₀Equiv.symm 0) =
      (simplicialJoinInl Δ[n] D).app _ (stdSimplex.obj₀Equiv.symm (Fin.last n))) :
    ∃ c', c = c' ≫ (simplicialJoinFixedRight D).map
      (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  let u := (simplicialJoinFixedRight D).map v
  let l := simplicialJoinInl (Δ[n] : SSet.{u}) D
  have : Mono l := mono_inl _ _
  have aux {r : ℕ} (f : (Δ[r] : SSet.{u}) ⟶ Δ[n])
      (hf : (f ≫ l).app _ (stdSimplex.obj₀Equiv.symm 0) =
        l.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n))) :
      f = stdSimplex.isTerminalObj₀.from _ ≫ v := by
    have he : f.app _ (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm (Fin.last n) :=
      (CategoryTheory.mono_iff_injective (l.app _)).1 inferInstance hf
    apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
    intro x
    obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    apply stdSimplex.obj₀Equiv.injective
    dsimp only [v]
    rw [SSet.comp_const, const_app_zero_vertex, Equiv.apply_symm_apply,
      ← HigherAlgebra.SimplicialSet.yonedaEquiv_apply]
    have hz := SSet.stdSimplex.monotone_apply (SSet.yonedaEquiv f) (Fin.zero_le a)
    change SSet.yonedaEquiv f 0 ≤ SSet.yonedaEquiv f a at hz
    rw [HigherAlgebra.SimplicialSet.yonedaEquiv_apply, he, Equiv.apply_symm_apply] at hz
    exact le_antisymm (Fin.le_last _) hz
  let C := fun r (f _ : (Δ[r] : SSet.{u}) ⟶ simplicialJoin Δ[n] D) ↦
    f.app _ (stdSimplex.obj₀Equiv.symm 0) = l.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)) →
      ∃ t, f = t ≫ u
  refine sameColor_induction C ?_ ?_ ?_ c c rfl hc
  · intro r f _ hf
    refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ simplicialLeftConePoint.app D, ?_⟩
    have h : simplicialLeftConePoint.app D ≫ u = v ≫ l := simplicialJoinInl_naturality _ _
    exact (congrArg (· ≫ l) (aux f hf)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans (Category.assoc _ _ _).symm))
  · intro r f _ _
    have h : simplicialLeftConeDiagram.app D ≫ u = simplicialJoinInr Δ[n] D :=
      (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
    exact ⟨f ≫ simplicialLeftConeDiagram.app D,
      ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) h)).symm⟩
  · intro r m f _ g _ h
    have hf : (f ≫ l).app _ (stdSimplex.obj₀Equiv.symm 0) =
        l.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
      refine (ConcreteCategory.congr_hom (congr_app (splice_left f g).symm _)
        (stdSimplex.obj₀Equiv.symm 0)).trans ?_
      refine Eq.trans ?_ h
      apply congrArg ((splice f g).app (op ⦋0⦌))
      apply SSet.stdSimplex.ext
      intro j
      change (AugmentedSimplexCategory.inl' ⦋r⦌ ⦋m⦌).toOrderHom 0 = 0
      rw [AugmentedSimplexCategory.inl'_eval]
      exact Fin.ext rfl
    let z := stdSimplex.isTerminalObj₀.from (Δ[r] : SSet.{u})
    refine ⟨splice z g, ?_⟩
    have hw : simplicialJoinBifunctor.map (z ×ₘ g) ≫ u = simplicialJoinBifunctor.map (f ×ₘ g) :=
      (Functor.map_comp simplicialJoinBifunctor (z ×ₘ g) (v ×ₘ 𝟙 D)).symm.trans
        (congrArg _ (Prod.ext (aux f hf).symm (Category.comp_id _)))
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hw)).symm

private theorem isCocartesianEdge_of_mono_pullback {Y Y' S S' : SSet.{u}}
    {i : Y' ⟶ Y} {p' : Y' ⟶ S'} {p : Y ⟶ S} {u : S' ⟶ S} (hu : Mono u)
    (pb : IsPullback i p' p u)
    {e : (Δ[1] : SSet.{u}) ⟶ Y'} (he : IsCocartesianEdge p' e)
    (h : ∀ (m : ℕ) (c : Δ[m] ⟶ S), c.app _ (stdSimplex.obj₀Equiv.symm 0) =
      (e ≫ i ≫ p).app _ (stdSimplex.obj₀Equiv.symm 0) → ∃ c', c = c' ≫ u) :
    IsCocartesianEdge p (e ≫ i) := by
  have : Mono i := pb.mono_fst_of_mono hu
  refine (isCocartesianEdge_iff_hasLift_firstOuterHorn p _).2 fun m d c sq hd ↦ ?_
  have h₁ : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge m ≫
      (horn (0 + m + 2) 0).ι ≫ c = e ≫ i ≫ p := by
    rw [← sq.w, reassoc_of% hd]
  rw [← Category.assoc, LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι] at h₁
  obtain ⟨c', rfl⟩ := h _ c (by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h₁ _) (stdSimplex.obj₀Equiv.symm 0))
    refine congrArg (c.app _) (SSet.stdSimplex.ext _ _ fun k ↦ ?_)
    rfl)
  let d' := pb.lift d ((horn (0 + m + 2) 0).ι ≫ c') (by rw [sq.w, Category.assoc])
  obtain ⟨⟨l⟩⟩ := (isCocartesianEdge_iff_hasLift_firstOuterHorn p' _).1 he m (d := d')
    (c := c') ⟨pb.lift_snd _ _ _⟩ (by rw [← cancel_mono i, Category.assoc, pb.lift_fst, hd])
  refine CommSq.HasLift.mk' ⟨l.l ≫ i, ?_, ?_⟩
  · rw [← Category.assoc, l.fac_left, pb.lift_fst]
  · rw [Category.assoc, pb.w, ← Category.assoc, l.fac_right]

/-- HA B.4.12(1) in terms of the boundary lifting test for relative limits.
The last cone is the only part of the prescribed boundary on which a limit
condition is needed. -/
theorem exists_extension_over_joinBoundary
    [B.Quasicategory] [D.Quasicategory] {W U X S : SSet.{u}} [S.Quasicategory]
    (r : B ⟶ simplicialJoin Δ[n + 1] D)
    {i : U ⟶ B} {u : U ⟶ simplicialJoin (∂Δ[n + 1] : SSet.{u}) D}
    (pb : IsPullback i u r ((simplicialJoinFixedRight D).map (boundary (n + 1)).ι))
    (p : W ⟶ simplicialLeftCone D) (hp : IsCocartesianFibration p)
    (j : W ⟶ U) (pw : IsPullback (j ≫ i) p r ((simplicialJoinFixedRight D).map
      (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) :
        (Δ[0] : SSet.{u}) ⟶ Δ[n + 1])))
    (f : X ⟶ S) (hf : categoricalFibrations f) (G : B ⟶ S)
    (F : U ⟶ X) (hF : F ≫ f = i ≫ G)
    (hL : ∀ s : simplicialLeftCone D ⟶ W, s ≫ p = 𝟙 _ →
      (∀ e, IsCocartesianEdge p (e ≫ s)) → IsRelativeLimitDiagram f (s ≫ j ≫ F)) :
    ∃ l : B ⟶ X, i ≫ l = F ∧ l ≫ f = G := by
  have : InnerFibration f := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _ hf)).1
  have : X.Quasicategory := quasicategory_of_innerFibration f
  have hi : Mono ((simplicialJoinFixedRight D).map (boundary (n + 1)).ι) :=
    HigherToposTheory.simplicialJoin_map_mono (boundary (n + 1)).ι (𝟙 D)
  have : Mono i := pb.mono_fst_of_mono hi
  have hle (j : Fin (n + 2)) : fullSubcategory B (joinOmit r j) ≤ Subcomplex.range i := by
    rintro ⟨⟨m⟩⟩ σ hσ
    exact (mem_joinBoundary r pb σ).2 ⟨j, hσ⟩
  refine exists_relative_comma_extension (joinRightProperty r) i
    ((joinRightProperty_le_joinOmit r 0).trans (hle 0)) ?_ ?_ hf F hF ?_
  · apply LeanFormalizations.Quasicategories.surjective_vertices_of_isPullback pb
    intro x
    obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.surjective x
    rcases join_vertex_cases y with ⟨a, rfl⟩ | ⟨d, rfl⟩
    · have h : Subcomplex.range a ≤ boundary (n + 1) := by
        rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
          boundary_obj_eq_univ 0 _ (Nat.succ_pos _)]
        trivial
      let a' := Subcomplex.lift a h
      have hw : (a' ≫ simplicialJoinInl _ D) ≫ (simplicialJoinFixedRight D).map
          (boundary (n + 1)).ι = a ≫ simplicialJoinInl _ D := by
        refine (Category.assoc _ _ _).trans ((congrArg (a' ≫ ·)
          (simplicialJoinInl_naturality (boundary (n + 1)).ι (𝟙 D))).trans ?_)
        erw [← Category.assoc, Subcomplex.lift_ι]
      exact ⟨SSet.yonedaEquiv (a' ≫ simplicialJoinInl _ D), by
        erw [← SSet.yonedaEquiv_comp, hw]⟩
    · have h : simplicialJoinInr (∂Δ[n + 1] : SSet.{u}) D ≫
          (simplicialJoinFixedRight D).map (boundary (n + 1)).ι = simplicialJoinInr Δ[n + 1] D :=
        (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
      exact ⟨SSet.yonedaEquiv (d ≫ simplicialJoinInr (∂Δ[n + 1] : SSet.{u}) D), by
        erw [← SSet.yonedaEquiv_comp, Category.assoc, h]⟩
  · intro m σ hσ
    obtain ⟨a, ha⟩ := (mem_joinBoundary r pb σ).1 hσ
    exact ⟨_, joinRightProperty_le_joinOmit r a, hle a, ha⟩
  intro m σ hσ x hx hnot k hk
  let a : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] :=
    SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))
  let v := (simplicialJoinFixedRight D).map a
  have : Mono a := stdSimplex.isTerminalObj₀.mono_from _
  have hvmono : Mono v := HigherToposTheory.simplicialJoin_map_mono a (𝟙 D)
  have hv : simplicialLeftConePoint.app D ≫ v = a ≫ simplicialJoinInl Δ[n + 1] D :=
    simplicialJoinInl_naturality _ _
  have hxp : SSet.const x ≫ r = simplicialLeftConePoint.app D ≫ v :=
    (lastVertex_of_missing r pb σ hσ x hx hnot).trans hv.symm
  let y := pw.lift _ _ hxp
  have hxp' : SSet.const (SSet.yonedaEquiv y) ≫ p = simplicialLeftConePoint.app D := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    exact pw.lift_snd _ _ _
  have : (simplicialLeftCone D).Quasicategory := by
    have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    exact LeanFormalizations.Quasicategories.quasicategory_simplicialJoin Δ[0] D
  obtain ⟨s, hs, hsy, hc⟩ := exists_cocartesian_cone_section p hp _ hxp'
  have hsr : (s ≫ j ≫ i) ≫ r = v := by
    erw [Category.assoc, pw.w, ← Category.assoc, hs, Category.id_comp]
    rfl
  have hsx : simplicialLeftConePoint.app D ≫ s ≫ j ≫ i = SSet.const x := by
    rw [← Category.assoc, hsy, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    exact pw.lift_fst _ _ _
  obtain ⟨t, ht, ht'⟩ := isLeftAnodyne_comma_join r a _ hsr hsx (by
    intro d
    let J := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
    let l := J.inv ≫ simplicialLeftConeFunctor.map d
    have h₁ : stdSimplex.δ (1 : Fin 2) ≫ J.inv = simplicialJoinInl Δ[0] Δ[0] := by
      erw [Iso.comp_inv_eq]
      exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).trans
        (congrArg SSet.stdSimplex.map (by decide)) |>.symm
    have h₀ : stdSimplex.δ 1 ≫ l = simplicialLeftConePoint.app D :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ simplicialLeftConeFunctor.map d) h₁).trans
        ((simplicialJoinInl_naturality (𝟙 _) d).trans (Category.id_comp _)))
    have hm : (l ≫ s) ≫ (j ≫ i) ≫ r = l ≫ v := by
      erw [Category.assoc, ← Category.assoc s, hsr]
    have hv' : ((l ≫ s) ≫ (j ≫ i) ≫ r).app _ (stdSimplex.obj₀Equiv.symm 0) =
        (simplicialJoinInl Δ[n + 1] D).app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) := by
      have h : stdSimplex.δ 1 ≫ l ≫ v = a ≫ simplicialJoinInl Δ[n + 1] D := by
        erw [← Category.assoc, h₀, hv]
      rw [hm]
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
      dsimp only [a] at h
      rw [SSet.const_comp] at h
      exact (SSet.yonedaEquiv_const _).symm.trans
        ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _))
    have h := isCocartesianEdge_of_mono_pullback hvmono pw (hc l)
      (fun _ c hw ↦ factor_lastVertexCone c (hw.trans hv'))
    exact (congrArg (IsCocartesianEdge r) ((Category.assoc _ _ _).trans
      (Category.assoc _ _ _))).mp h)
  have htk : simplicialLeftConeFunctor.map t ≫ k = s ≫ j := by
    rw [← cancel_mono i, Category.assoc, hk, ht, Category.assoc]
  apply (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions f
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 ht') _).2
  rw [← Category.assoc, htk, Category.assoc]
  exact hL s hs hc

end Boundary

/-- HA B.4.12(1). A cone in the simplicial pushforward is a relative limit
if its transpose evaluates to a relative limit on coCartesian sections.
The joined-boundary argument only needs the inner fibration part of flat
categorical base change. -/
theorem isRelativeLimitDiagram_ssetPushforward {C K D : SSet.{u}}
    [D.Quasicategory] [K.Quasicategory] (π : K ⟶ C) [InnerFibration π]
    (X : Over K) (hX : categoricalFibrations X.hom)
    (d : simplicialLeftCone D ⟶ C)
    (hp : IsCocartesianFibration (pullback.snd π d))
    (F : (Over.pullback π).obj (Over.mk d) ⟶ X)
    (hL : ∀ s : simplicialLeftCone D ⟶ pullback π d,
      s ≫ pullback.snd π d = 𝟙 _ →
      (∀ e, IsCocartesianEdge (pullback.snd π d) (e ≫ s)) →
      IsRelativeLimitDiagram X.hom (s ≫ (pullbackSymmetry π d).hom ≫ F.left)) :
    IsRelativeLimitDiagram (ssetPushforwardProj π X)
      (ssetPushforwardHomEquiv π (Over.mk d) X F).left := by
  let c := ssetPushforwardHomEquiv π (Over.mk d) X F
  let q := ssetPushforwardProj π X
  have hc : c.left ≫ q = d := Over.w c
  apply (HigherAlgebra.Quasicategory.isRelativeLimitDiagram_iff_boundary_join _ _).2
  intro n a b ha hca
  have : (Δ[n + 1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex _
  have : (simplicialJoin (Δ[n + 1] : SSet.{u}) D).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin _ _
  let incl := (simplicialJoinFixedRight D).map (boundary (n + 1)).ι
  let μ := (simplicialJoinFixedRight D).map (SSet.const
    (LeanFormalizations.Quasicategories.boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1])
  let ν := (simplicialJoinFixedRight D).map (SSet.const
    (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1])
  have hμ : μ ≫ incl = ν := (Functor.map_comp _ _ _).symm.trans (congrArg
    (simplicialJoinFixedRight D).map (SSet.const_comp _ _))
  let v := incl ≫ b
  have hv : μ ≫ v = d := by
    change μ ≫ a = c.left at hca
    change a ≫ q = v at ha
    rw [← ha, ← Category.assoc, hca]
    exact hc
  let i : Over.mk v ⟶ Over.mk b := Over.homMk incl rfl
  let j : Over.mk d ⟶ Over.mk v := Over.homMk μ hv
  let w := pullbackSymmetry π d
  let i' := ((Over.pullback π).map i).left
  let j' := ((Over.pullback π).map j).left
  let p := pullback.snd π d
  let p₀ := pullback.fst v π
  let r := pullback.fst b π
  let g := pullback.snd b π
  have : InnerFibration r := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback b π).flip (mem_innerFibrations π))
  have : (pullback b π).Quasicategory := quasicategory_of_innerFibration r
  have pb : IsPullback i' p₀ r incl := isPullback_overPullbackMap π i
  have pw : IsPullback ((w.hom ≫ j') ≫ i') p r ν := by
    have pb₀ : IsPullback j' (pullback.fst d π) p₀ μ := isPullback_overPullbackMap π j
    have pb₁ : IsPullback w.hom p (pullback.fst d π) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp [w, p]⟩
    have h := (pb₁.paste_horiz pb₀).paste_horiz pb
    erw [Category.id_comp, hμ] at h
    exact h
  let a' : Over.mk v ⟶ (ssetPushforward π).obj X := Over.homMk a ha
  let E₀ := ssetPushforwardHomEquiv π (Over.mk v) X
  let F₀ := E₀.symm a'
  have hw : F₀.left ≫ X.hom = i' ≫ g :=
    (Over.w F₀).trans (Over.w ((Over.pullback π).map i)).symm
  have hj : j ≫ a' = c := Over.OverMorphism.ext hca
  have hj' : j' ≫ F₀.left = F.left := by
    have h := (ssetPullbackPushforwardAdj π).homEquiv_naturality_left_symm j a'
    unfold ssetPullbackPushforwardAdj at h
    rw [Adjunction.mkOfHomEquiv_homEquiv, hj] at h
    exact congrArg Over.Hom.left
      (h.symm.trans ((ssetPushforwardHomEquiv π (Over.mk d) X).symm_apply_apply F))
  obtain ⟨l, hl, hlg⟩ := exists_extension_over_joinBoundary r pb p hp _ pw X.hom hX g F₀.left hw
    (fun s hs hse ↦ by
      erw [Category.assoc w.hom, hj']
      exact hL s hs hse)
  let L : (Over.pullback π).obj (Over.mk b) ⟶ X := Over.homMk l hlg
  let E := ssetPushforwardHomEquiv π (Over.mk b) X
  have hF : (Over.pullback π).map i ≫ L = F₀ := Over.OverMorphism.ext hl
  have hnat : i ≫ E L = a' := by
    have h := (ssetPullbackPushforwardAdj π).homEquiv_naturality_left i L
    unfold ssetPullbackPushforwardAdj at h
    rw [Adjunction.mkOfHomEquiv_homEquiv] at h
    exact h.symm.trans ((congrArg E₀ hF).trans (E₀.apply_symm_apply a'))
  exact ⟨(E L).left, congrArg Over.Hom.left hnat, Over.w (E L)⟩

private theorem isRelativeLimitDiagram_of_fullSubcomplex_eq {Y C D : SSet.{u}}
    (q : Y ⟶ C) (U : Y.Subcomplex) {P : ObjectProperty Y.HomotopyCategory}
    (h : U = fullSubcategory Y P) (s : simplicialLeftCone D ⟶ (U : SSet.{u}))
    (hs : IsRelativeLimitDiagram q (s ≫ U.ι)) : IsRelativeLimitDiagram (U.ι ≫ q) s := by
  subst U
  exact HigherAlgebra.Quasicategory.isRelativeLimitDiagram_of_fullSubcategory
    (j := 𝟙 C) (Category.comp_id _) hs

/-- The last fibrancy condition of B.4.1. Restrict the relative limit in
the ordinary pushforward to the full subcomplex on marked fiber maps. -/
theorem cocartesianSectionsAreLimits_markedPushforward {K C : MarkedSSet.{u}}
    [K.obj.Quasicategory] {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)}
    {D : SSet.{u}} [D.Quasicategory]
    (π : K ⟶ C) [InnerFibration π.hom] (d : simplicialLeftCone D ⟶ C.obj)
    (h₁ : ∀ e, e ≫ d ∈ C.marked) (h₂ : ∀ σ, σ ≫ d ∈ T)
    (hp : IsCocartesianFibration (pullback.snd π.hom d))
    (h8 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ pullback π.hom d,
      IsCocartesianEdge (pullback.snd π.hom d) (stdSimplex.δ 2 ≫ σ) →
      IsEquivalenceEdge ((stdSimplex.δ 0 ≫ σ) ≫ pullback.snd π.hom d) →
      ((stdSimplex.δ 0 ≫ σ) ≫ pullback.fst π.hom d ∈ K.marked ↔
        (stdSimplex.δ 1 ≫ σ) ≫ pullback.fst π.hom d ∈ K.marked))
    (X : Over K) (hX : HasCocartesianMarking K.marked {σ | σ ≫ π.hom ∈ T}
      (MarkedSSetOver.mk X.left X.hom.hom))
    (hcat : categoricalFibrations X.hom.hom)
    (hL : ∀ s : simplicialLeftCone D ⟶ pullback π.hom d,
      s ≫ pullback.snd π.hom d = 𝟙 _ →
      (∀ a, IsCocartesianEdge (pullback.snd π.hom d) (a ≫ s)) →
        CocartesianSectionsAreLimits X.hom.hom (s ≫ pullback.fst π.hom d))
    (hY : HasCocartesianMarking C.marked T
      (MarkedSSetOver.mk (markedPushforwardObj π X) (markedPushforwardProj π X).hom)) :
    CocartesianSectionsAreLimits (markedPushforwardProj π X).hom d := by
  have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  have : (simplicialLeftCone D).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin Δ[0] D
  intro c hc hcm
  have hm := (HigherAlgebra.forall_marked_iff hY h₁ h₂ hc).2 hcm
  let E := ssetPushforwardHomEquiv π.hom (Over.mk d) (Over.mk X.hom.hom)
  let c' : Over.mk d ⟶ (ssetPushforward π.hom).obj (Over.mk X.hom.hom) :=
    Over.homMk (c ≫ (markedPushforwardSubcomplex π X).ι) ((Category.assoc _ _ _).trans hc)
  let F := E.symm c'
  have hw : F.left ≫ X.hom.hom = pullback.snd d π.hom := Over.w F
  have hF : (E F).left = c ≫ (markedPushforwardSubcomplex π X).ι :=
    congrArg Over.Hom.left (E.apply_symm_apply c')
  let d' : sharp.obj (simplicialLeftCone D) ⟶ C := ⟨d, fun {e} _ ↦ h₁ e⟩
  have hF' := (markedPushforwardTranspose_iff π X d' F).1
    ⟨⟨c, fun {e} _ ↦ hm e⟩, hF.symm⟩
  refine isRelativeLimitDiagram_of_fullSubcomplex_eq
    (ssetPushforwardProj π.hom (Over.mk X.hom.hom)) _ (markedPushforwardSubcomplex_eq_fullSubcategory
      π X) c ?_
  erw [← hF]
  refine isRelativeLimitDiagram_ssetPushforward π.hom (Over.mk X.hom.hom) hcat d hp F ?_
  intro s hs hsc
  let g := (pullbackSymmetry π.hom d).hom
  let q := pullback.fst π.hom d
  have hg : g ≫ pullback.snd d π.hom = q := by simp [g, q]
  have hb : (s ≫ g ≫ F.left) ≫ X.hom.hom = s ≫ q := by
    rw [Category.assoc, Category.assoc, hw, hg]
  have hs₁ : ∀ e, e ≫ s ≫ q ∈ K.marked := fun e ↦ by
    rw [← Category.assoc]
    exact marked_of_cocartesian_over_cone π d h8 (hsc e)
  have hs₂ : ∀ σ : (Δ[2] : SSet.{u}) ⟶ simplicialLeftCone D,
      (σ ≫ s ≫ q) ≫ π.hom ∈ T := by
    intro σ
    dsimp only [q]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc s,
      hs, Category.id_comp]
    exact h₂ _
  refine hL s hs hsc _ hb ((HigherAlgebra.forall_marked_iff hX hs₁ hs₂ hb).1 ?_)
  intro e
  change e ≫ s ≫ g ≫ F.left ∈ X.left.marked
  rw [← Category.assoc s, ← Category.assoc]
  apply hF' _ trivial
  rw [Category.assoc, Category.assoc, hg]
  exact hs₁ e

/-! ### The Quillen adjunction -/

/-- HA B.4.2. The correspondence adjunction is Quillen for the characterized
pattern model structures. The assumptions that the source marking contains
all equivalences and is closed under composition are unnecessary in this
direction. The corresponding conditions on the middle term are used in the
pullback and in extension of the marking. -/
theorem isQuillenAdjunction_correspondence {C C' K : MarkedSSet.{u}}
    [C.obj.Quasicategory] [C'.obj.Quasicategory]
    {T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)} {T' : Set ((Δ[2] : SSet.{u}) ⟶ C'.obj)}
    {A A' : Type u} {D : A → SSet.{u}} {D' : A' → SSet.{u}}
    {d : ∀ a, simplicialLeftCone (D a) ⟶ C.obj}
    {d' : ∀ b, simplicialLeftCone (D' b) ⟶ C'.obj}
    (hP : IsCategoricalPattern C.obj C.marked T D d)
    (hP' : IsCategoricalPattern C'.obj C'.marked T' D' d')
    (π : K ⟶ C) (π' : K ⟶ C')
    (hπ : SimplicialMap.IsCategoricalFibration π.hom) (hflat : IsFlat π.hom)
    (hKeq : ∀ e, IsEquivalenceEdge e → e ∈ K.marked)
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      stdSimplex.δ 2 ≫ σ ∈ K.marked → stdSimplex.δ 0 ≫ σ ∈ K.marked →
        stdSimplex.δ 1 ≫ σ ∈ K.marked)
    (hT : ∀ σ, σ ≫ π.hom ∈ T → σ ≫ π'.hom ∈ T')
    (hTeq : ∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T)
    (h4 : ∀ e ∈ C.marked, IsCartesianFibration (pullback.snd π.hom e))
    (h5 : ∀ a, (D a).Quasicategory ∧ IsCocartesianFibration (pullback.snd π.hom (d a)))
    (h6 : ∀ a (s : simplicialLeftCone (D a) ⟶ pullback π.hom (d a)),
      s ≫ pullback.snd π.hom (d a) = 𝟙 _ →
      (∀ e, IsCocartesianEdge (pullback.snd π.hom (d a)) (e ≫ s)) →
      ∃ (b : A') (i : D a ≅ D' b),
        s ≫ pullback.fst π.hom (d a) ≫ π'.hom = (simplicialLeftConeFunctor.mapIso i).hom ≫ d' b)
    (h7 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      IsLocallyCartesianEdge π.hom (stdSimplex.δ 0 ≫ σ) →
      (stdSimplex.δ 0 ≫ σ) ≫ π.hom ∈ C.marked →
      IsEquivalenceEdge ((stdSimplex.δ 2 ≫ σ) ≫ π.hom) →
      (stdSimplex.δ 2 ≫ σ ∈ K.marked ↔ stdSimplex.δ 1 ≫ σ ∈ K.marked))
    (h8 : ∀ a (σ : (Δ[2] : SSet.{u}) ⟶ pullback π.hom (d a)),
      IsCocartesianEdge (pullback.snd π.hom (d a)) (stdSimplex.δ 2 ≫ σ) →
      IsEquivalenceEdge ((stdSimplex.δ 0 ≫ σ) ≫ pullback.snd π.hom (d a)) →
      ((stdSimplex.δ 0 ≫ σ) ≫ pullback.fst π.hom (d a) ∈ K.marked ↔
        (stdSimplex.δ 1 ≫ σ) ≫ pullback.fst π.hom (d a) ∈ K.marked))
    [ModelCategory (MarkedOver C.marked)] [ModelCategory (MarkedOver C'.marked)]
    (hc : ∀ ⦃X Y : MarkedOver C.marked⦄ (i : X ⟶ Y), Cofibration i ↔ Mono i.hom.left.hom)
    (hc' : ∀ ⦃X Y : MarkedOver C'.marked⦄ (i : X ⟶ Y), Cofibration i ↔ Mono i.hom.left.hom)
    (hf : ∀ Y : MarkedOver C.marked, IsFibrant Y ↔ IsPatternFibered C.marked T d Y.obj)
    (hf' : ∀ Z : MarkedOver C'.marked, IsFibrant Z ↔ IsPatternFibered C'.marked T' d' Z.obj) :
    IsQuillenAdjunction (correspondenceAdjunction π π') := by
  have : InnerFibration π.hom := hπ.innerFibration
  have : K.obj.Quasicategory := quasicategory_of_innerFibration π.hom
  have hπ' : categoricalFibrations π.hom := by
    intro U V i hi
    have : Mono i := hi.1
    exact hπ i (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hi.2)
  apply isQuillenAdjunction_correspondence_of_fibrant π π' hc hc'
  intro Z hZ
  apply (hf _).2
  let X := (toOver C' ⋙ Over.pullback π').obj Z
  have hX := intermediateFiberedData_pullback (T := T) (d := d) hP' π π' hπ hKeq hT hTeq h6 Z
    ((hf' Z).1 hZ)
  have hY := hasCocartesianMarking_markedPushforward π hπ' hflat h4 hP.2.1 hcomp h7 X
    hX.hasCocartesianMarking hX.categoricalFibration
  have hL (a : A) : CocartesianSectionsAreLimits (markedPushforwardProj π X).hom (d a) := by
    have : (D a).Quasicategory := (h5 a).1
    exact cocartesianSectionsAreLimits_markedPushforward π (d a) (hP.2.2 a).1 (hP.2.2 a).2
      (h5 a).2 (h8 a) X hX.hasCocartesianMarking hX.categoricalFibration (hX.limitSections a) hY
  refine ⟨hY, fun a ↦ ?_, hL⟩
  have : (D a).Quasicategory := (h5 a).1
  exact isClassifiedByLimitDiagram_of_marked_extensions hY (hP.2.2 a).1 (hP.2.2 a).2 (hL a)
    (exists_markedPushforward_extension π (d a) (hP.2.2 a).1 (hP.2.2 a).2 hcomp (h5 a).2 (h8 a) X
      hX.hasCocartesianMarking hX.categoricalFibration (hX.limitSections a) (hX.limitClassified a))

end

end HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
