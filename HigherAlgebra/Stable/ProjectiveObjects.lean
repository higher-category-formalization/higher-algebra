module

public import HigherAlgebra.Stable.ConnectiveResolutions
public import HigherToposTheory.Chapter5.CompactProjectiveObjects
public import HigherToposTheory.Chapter5.FreeCocompletionExistence
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.HomExactness
import HigherAlgebra.Stable.RealizationsOfResolutions
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.TStructureUniverseLift
import HigherAlgebra.Stable.UniverseLift
import HigherToposTheory.Chapter5.CorepresentedGenerators
import HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter7.YonedaPathComponents

/-!
# Projective objects of the first class of a t-structure

Let `D` be a stable quasicategory with a t-structure `(P, Q)`, and let `x` be an object of `P` that
has no nonzero map to an object of `P[1]`. Then the functor `Map(x, -)` preserves geometric
realizations of simplicial objects of `P` (`IsTStructure.isColimitDiagram_compactTestCone`). If `P`
has geometric realizations, then `x` is projective in the sense of `HigherToposTheory`
(`IsTStructure.isProjectiveObject`).

A colimit cone on a simplicial object of `P` is a resolution in `P`. The functor `Map(x, -)` is left
exact, and it lifts points along maps whose fiber lies in `P`, because `x` has no nonzero map to the
suspension of this fiber. So the image of the resolution is a resolution of spaces.

The functor `Map(x, -)` takes values in the spaces of the next universe. So we prove the statement
for the lift of `D` to the next universe. This also gives that `x` stays projective after this lift
(`IsTStructure.corepresentedPreservesColimits_ulift`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff uliftJoinStdIso)
open HigherToposTheory.LeftExactInfinityCategories
open HigherAlgebra.Limits HigherAlgebra.Pointed
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {D : SSet.{u}} [D.Quasicategory] {P Q : ObjectProperty D.HomotopyCategory}

private theorem liftsPoints_printedCovariantYonedaRestriction (hD : IsStable D)
    (hP : P.IsClosedUnderIsomorphisms) {x : D _⦋0⦌}
    (hx : ∀ X, shift P 1 X → Subsingleton (mk x ⟶ X)) :
    LiftsPoints (uliftClass P) (printedCovariantYonedaRestriction x) := by
  have : (SSet.uliftFunctor.{u + 1, u}.obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  have hU := isStable_ulift_iff.2 hD
  obtain ⟨_, ⟨_⟩⟩ := hU.hasFiniteProducts_and_nonempty_preadditive
  obtain ⟨r⟩ := nonempty_corepresentableBy_spacesπ₀_of_zigzag _ _
    (Relation.EqvGen.symm _ _ (printedCovariantYonedaRestriction_pointUnder_zigzag x))
  intro a y b f g hfg ha t
  let T := printedCovariantYonedaRestriction x
  let e (z) (t : mk RelativeHomotopyBoundary.spacesPoint ⟶ mk (T.app (op ⦋0⦌) z)) :=
    spacesπ₀CorepresentableBy.homEquiv (Y := mk (T.app (op ⦋0⦌) z)) t
  obtain ⟨φ, hφ⟩ := (r.homEquiv (Y := mk b)).surjective (e b t)
  obtain ⟨c, k, hk, hac⟩ := hfg.exists_rotate hU
  have : Subsingleton (mk (ULift.up x) ⟶ mk c) := subsingleton_hom_ulift (hx _
    ((shift_uliftClass_iff hD hP 1 _).1 ((hac.shift_one_iff hU
      (isClosedUnderIsomorphisms_uliftClass hP)).2 ha)))
  obtain ⟨ψ, rfl⟩ := hk.exists_comp_eq (φ := φ) (this.elim _ _)
  refine ⟨spacesπ₀CorepresentableBy.homEquiv.symm (r.homEquiv ψ),
    spacesπ₀CorepresentableBy.homEquiv.injective ?_⟩
  exact (spacesπ₀CorepresentableBy.homEquiv_comp _ _).trans ((congrArg (spacesπ₀.map _)
    (Equiv.apply_symm_apply _ _)).trans ((r.homEquiv_comp _ _).symm.trans hφ))

private theorem isLeftExact_printedCovariantYonedaRestriction (hD : IsStable D) (x : D _⦋0⦌) :
    IsLeftExact (printedCovariantYonedaRestriction x) := by
  have : (SSet.uliftFunctor.{u + 1, u}.obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  refine (preservesFiniteLimits_iff_isLeftExact (isStable_ulift_iff.2 hD)).1 ?_
  intro K _ q hq
  exact isLimitDiagram_comp_printedCovariantYonedaRestriction x q hq

/-- **Projective objects and geometric realizations.** Let `D` be a stable quasicategory with a
t-structure `(P, Q)`, and let `x` be an object with no nonzero map to an object of `P[1]`. Then
`Map(x, -)` preserves every geometric realization of objects of `P`. -/
theorem IsTStructure.isColimitDiagram_compactTestCone (hD : IsStable D) (h : IsTStructure P Q)
    {x : D _⦋0⦌} (hx : ∀ X, shift P 1 X → Subsingleton (mk x ⟶ X))
    {K : SSet.{u}} (e : (simplexCategoryNerve.{u}).op ≅ K) {c : simplicialRightCone K ⟶ D}
    (hc : IsColimitDiagram c) (hcP : ∀ v, P (mk (c.app (op ⦋0⦌) v))) :
    IsColimitDiagram (compactTestCone x c) := by
  have : (SSet.uliftFunctor.{u + 1, u}.obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  let ρ := RelativeHomotopyBoundary.uliftSimplexIndexIso.{u, u + 1}.symm ≪≫
    SSet.uliftFunctor.{u + 1, u}.mapIso e
  have hρ := isCofinal_of_isIso ρ.hom
  let c' := simplicialRightConeFunctor.map ρ.hom ≫ IndAmbient.liftCone.{u, u + 1} c
  let Y := (augmentedSimplicialObjectConeEquiv _).symm c'
  have hc' : simplicialObjectAugmentationIso.hom ≫ Y = c' :=
    (augmentedSimplicialObjectConeEquiv_apply Y).symm.trans (Equiv.apply_symm_apply _ c')
  have hY : IsResolutionIn (uliftClass P) (SSet.functionSpaceVertexEquiv _ _ Y) := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Equiv.symm_apply_apply]
      refine (congrArg IsColimitDiagram (Equiv.apply_symm_apply _ c')).mpr ?_
      exact (hρ.isColimitDiagram_reindex_iff _).2
        ((IndAmbient.isColimitDiagram_liftCone_iff c).2 hc)
    · have hv := (evalAtVertex_app_functionSpaceVertexEquiv Y v).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((Iso.eq_inv_comp simplicialObjectAugmentationIso).2 hc') (op ⦋0⦌)) v)
      exact (congrArg (fun y ↦ uliftClass P (mk y)) hv).mpr (hcP
        ((uliftJoinStdIso.{u, u + 1} _ ⦋0⦌).inv.app (op ⦋0⦌)
          ((simplicialRightConeFunctor.map ρ.hom).app (op ⦋0⦌)
            (simplicialObjectAugmentationIso.inv.app (op ⦋0⦌) v))).down)
  have h' := hY.isSimplicialResolution_comp (isStable_ulift_iff.2 hD) (h.ulift hD)
    (isLeftExact_printedCovariantYonedaRestriction hD x)
    (liftsPoints_printedCovariantYonedaRestriction hD h.1 hx)
  refine (hρ.isColimitDiagram_reindex_iff _).1 ?_
  refine (congrArg IsColimitDiagram ?_).mp h'
  exact (augmentedSimplicialObjectConeEquiv_apply _).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hc').trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))

section Left

variable {x : (fullSubcategory D P : SSet.{u}) _⦋0⦌}

/-- The functor that `x` corepresents on the first class preserves geometric realizations, also
after a lift to the next universe. -/
theorem IsTStructure.corepresentedPreservesColimits_ulift (hD : IsStable D) (h : IsTStructure P Q)
    (hx : ∀ X, shift P 1 X → Subsingleton (mk x.val ⟶ X)) {𝒦 : ObjectProperty SSet.{u}}
    (h𝒦 : ∀ K, 𝒦 K → Nonempty ((simplexCategoryNerve.{u}).op ≅ K)) :
    CorepresentedPreservesColimits (universeLiftShapes.{u, u + 1} 𝒦)
      (C := SSet.uliftFunctor.{u + 1, u}.obj (fullSubcategory D P)) (ULift.up x) := by
  rintro K ⟨K₀, hK, ⟨e⟩⟩ q hq
  obtain ⟨e₀⟩ := h𝒦 K₀ hK
  have : (SSet.uliftFunctor.{u + 1, u}.obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  have : (fullSubcategory D P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (SSet.uliftFunctor.{u + 1, u}.obj (fullSubcategory D P : SSet.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let F := SSet.uliftFunctor.{u + 1, u}.map (fullSubcategory D P).ι
  have hι : PreservesColimitsIndexedBy 𝒦 (fullSubcategory D P).ι :=
    fun _ _ c hc ↦ (h.isTruncationPair_left hD).preservesColimitsOfShape_left_ι hD c hc
  have hF : IsColimitDiagram (q ≫ F) :=
    (preservesColimitsIndexedBy_universeLift_iff _).2 hι ⟨K₀, hK, ⟨e⟩⟩ q hq
  refine (isColimitDiagram_compactTestCone_comp_iff
    (LargeUniverseToposSheaves.isFullyFaithful_uliftFunctor_map
      (isFullyFaithful_fullSubcategory_ι P)) (ULift.up x) q).1 ?_
  exact (h.ulift hD).isColimitDiagram_compactTestCone (isStable_ulift_iff.2 hD)
    (fun X hX ↦ subsingleton_hom_ulift (hx _ ((shift_uliftClass_iff hD h.1 1 _).1 hX)))
    (e ≪≫ SSet.uliftFunctor.{u + 1, u}.mapIso e₀.symm ≪≫
      RelativeHomotopyBoundary.uliftSimplexIndexIso.{u, u + 1}).symm hF
    fun v ↦ (mem_fullSubcategory_obj_zero _ _).1 (q.app (op ⦋0⦌) v).down.2

/-- **Projective objects of a stable quasicategory with a t-structure.** Suppose that the first
class of the t-structure has geometric realizations. An object of this class with no nonzero map to
an object of its shift by one is projective. -/
theorem IsTStructure.isProjectiveObject (hD : IsStable D) (h : IsTStructure P Q)
    (hP : AdmitsColimitsIndexedBy realizationShape (fullSubcategory D P : SSet.{u}))
    (hx : ∀ X, shift P 1 X → Subsingleton (mk x.val ⟶ X)) :
    IsProjectiveObject (C := (fullSubcategory D P : SSet.{u})) x := by
  have : (fullSubcategory D P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨this, hP, ?_⟩
  rintro _ rfl q hq
  exact (isColimitDiagram_compactTestCone_comp_iff (isFullyFaithful_fullSubcategory_ι P) x q).1
    (h.isColimitDiagram_compactTestCone hD hx (Iso.refl _)
      ((h.isTruncationPair_left hD).preservesColimitsOfShape_left_ι hD q hq)
      fun v ↦ (mem_fullSubcategory_obj_zero _ _).1 (q.app (op ⦋0⦌) v).2)

end Left

end HigherAlgebra.Stable
