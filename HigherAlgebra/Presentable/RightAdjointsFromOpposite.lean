module

public import HigherAlgebra.Quasicategories.OppositeDiagrams
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.Quasicategories.OppositeFullSubcategory
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.ContinuousFunctorLimits
import HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter5.IndObjectsCharacterization
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresentableAdjointConverse
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import HigherToposTheory.Chapter5.PrintedPresheafDensity
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.StronglyReflectiveSubcategories
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.LargeSheafificationFibers
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionKanEdges
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Presentability of right adjoints from an opposite presentable ∞-category

This module proves [Higher Algebra, Lemma 4.8.1.16](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=713):
for presentable ∞-categories `C` and `D`, the ∞-category `Fun^R(Cᵒᵖ, D)` of right adjoint functors
from `Cᵒᵖ` to `D` is presentable.

The proof follows Lurie's argument:
1. For any small simplicial set `A` and presentable `D`, `Dᵒᵖ` is locally small and admits small
   colimits, so `Fun^R(P(A)ᵒᵖ, D) ≅ Fun^L(P(A), Dᵒᵖ)ᵒᵖ = Fun^colim(P(A), Dᵒᵖ)ᵒᵖ ≃ Fun(Aᵒᵖ, D)`
   is presentable by HTT Theorem 5.1.5.6 and HTT Proposition 5.5.3.6.
2. For each arrow `α : Δ¹ ⟶ P(A)ᵒᵖ`, evaluation `ev_α : Fun^R(P(A)ᵒᵖ, D) ⟶ Fun(Δ¹, D)` preserves
   small limits (since `Fun^R(P(A)ᵒᵖ, D)` is closed under pointwise small limits) and is accessible
   (expressing each presheaf as a small colimit of representables and using that `κ`-filtered
   colimits commute with `κ`-small limits in spaces). By HTT Corollary 5.5.2.9 and HTT Lemma
   5.5.4.17, the full subcategory `E(α)` of functors inverting `α` is strongly reflective.
3. Writing `C` as a small-set localization `S⁻¹ P(A)` via HTT Theorem 5.5.1.1 and HTT §5.5.4,
   HTT Proposition 5.5.4.20 identifies `Fun^R(Cᵒᵖ, D)` with the small intersection `⋂_{α ∈ S} E(α)`,
   which is strongly reflective (hence presentable) by HTT Lemma 5.5.4.18.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.Quasicategories (oppositeDiagramIso uncurry_oppositeDiagramIso
  functionSpaceVertexEquiv_symm_oppositeDiagramIso exists_fullSubcategory_op_iso)
open HigherToposTheory.AdjointFunctorCategories (FunLeft FunRight)
open HigherToposTheory.AdjointPreservationConverse
  (exists_leftAdjoint_of_isAccessibleFunctor_of_preservesSmallLimits_inAmbient)
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open LeanFormalizations.Quasicategories (leftMappingSpaceOpIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable

noncomputable section

private theorem funRight_quasicategory (A B : SSet.{u + 1}) [B.Quasicategory] :
    (FunRight A B : SSet.{u + 1}).Quasicategory := by
  let : (functorSimplicialSet A B).Quasicategory := functorSimplicialSet_quasicategory A B
  exact fullSubcategory_quasicategory _

private theorem evalAtVertex_pre {I J X : SSet.{u + 1}} (i : J ⟶ I) (t : J _⦋0⦌) :
    (pre i).app X ≫ evalAtVertex t X = evalAtVertex (i.app (op ⦋0⦌) t) X := by
  rw [comp_evalAtVertex, ← Category.id_comp ((pre i).app X), uncurry_pre_app,
    ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
    SSet.const_comp, ← comp_evalAtVertex, Category.id_comp]

private theorem isEquivalenceEdge_postcomp_iso {C D : SSet.{u + 1}} [C.Quasicategory]
    [D.Quasicategory] {f : (Δ[1] : SSet.{u + 1}) ⟶ C} (hf : IsEquivalenceEdge f) (e : C ≅ D) :
    IsEquivalenceEdge (f ≫ e.hom) := by
  have h1 : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f))) :=
    (EdgeClass.isEquivalenceEdge_edge_iff _).1 (by simpa [SSet.Edge.mk'_edge] using hf)
  have h2 : IsIso (HomotopyCategory.homMk ((Edge.mk' (SSet.yonedaEquiv f)).map e.hom)) :=
    show IsIso ((mapHomotopyCategory e.hom).map
      (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f)))) from inferInstance
  have h3 := (EdgeClass.isEquivalenceEdge_edge_iff ((Edge.mk' (SSet.yonedaEquiv f)).map e.hom)).2 h2
  have h4 : ((Edge.mk' (SSet.yonedaEquiv f)).map e.hom).edge = SSet.yonedaEquiv (f ≫ e.hom) := by
    change e.hom.app (op ⦋1⦌) (SSet.yonedaEquiv f) = SSet.yonedaEquiv (f ≫ e.hom)
    exact (SSet.yonedaEquiv_comp f e.hom).symm
  rw [h4, Equiv.symm_apply_apply] at h3
  exact h3

private theorem isFullyFaithful_of_isIso {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) [IsIso f] : SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso f)).1

/-! ### Local smallness and small colimits in opposite quasicategories -/

/-- The opposite of a locally `u`-small quasicategory is locally `u`-small. -/
theorem isLocallySmallQuasicategory_op {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsLocallySmallQuasicategory.{u, u + 1} C) :
    IsLocallySmallQuasicategory.{u, u + 1} C.op := by
  intro x y
  obtain ⟨y₀, rfl⟩ := SSet.opObjEquiv.symm.surjective x
  obtain ⟨x₀, rfl⟩ := SSet.opObjEquiv.symm.surjective y
  obtain ⟨K, hK, hKan, g, hg⟩ := hC x₀ y₀
  have hOp : IsEssentiallySmallSpace.{u, u + 1} (rightMappingSpace x₀ y₀).op :=
    ⟨K.op, fun d ↦ hK d, HigherToposTheory.kanComplex_op,
      opFunctor.map g, (simplicialGeometricWeakEquivalences_opFunctor_map_iff g).2 hg⟩
  obtain ⟨rLR, hrLR⟩ :=
    exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace x₀ y₀
  have hLeftOp : IsEssentiallySmallSpace.{u, u + 1}
      (LeanFormalizations.Quasicategories.leftMappingSpace x₀ y₀).op :=
    hOp.of_we ((simplicialGeometricWeakEquivalences_opFunctor_map_iff rLR).2
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hrLR))
  have e : rightMappingSpace (C := C.op) (opObjEquiv.symm y₀) (opObjEquiv.symm x₀) ≅
      (LeanFormalizations.Quasicategories.leftMappingSpace x₀ y₀).op :=
    (rightMappingSpaceIso (X := C.op) (opObjEquiv.symm y₀) (opObjEquiv.symm x₀)) ≪≫
      (leftMappingSpaceOpIso x₀ y₀).symm
  exact (isEssentiallySmallSpace_iff_of_iso e).2 hLeftOp

set_option backward.isDefEq.respectTransparency false in
/-- The opposite of a presentable quasicategory admits all `u`-small colimits. -/
theorem admitsSmallColimits_op {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    PresheafUniversalProperty.AdmitsSmallColimits.{u} D.op := by
  let : D.op.Quasicategory := quasicategory_op
  let : (opFunctor.obj D.op).Quasicategory := quasicategory_op
  let : ((opFunctor ⋙ opFunctor).obj D).Quasicategory := quasicategory_op
  let : ((𝟭 SSet.{u + 1}).obj D).Quasicategory := ‹D.Quasicategory›
  let : opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  intro K hK d
  let : FunctorToTypes.Small.{u} K.op := fun n ↦ hK n
  let d' : K.op ⟶ D := opFunctor.map d ≫ (opFunctorCompOpFunctorIso.app D).hom
  obtain ⟨q, hq, hlim⟩ := hD.exists_limitDiagram.{u, 0} d'
  let r : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ D.op :=
    opFunctor.preimage ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).hom ≫
      q ≫ (opFunctorCompOpFunctorIso.app D).inv)
  have hr : oppositeCoconeDiagram r = q ≫ (opFunctorCompOpFunctorIso.app D).inv := by
    unfold oppositeCoconeDiagram r
    rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
  refine ⟨r, ?_, ?_⟩
  · apply opFunctor.map_injective
    have h1 := oppositeCoconeDiagram_restrict r
    rw [hr, ← Category.assoc] at h1
    change opFunctor.map (simplicialJoinInl K Δ[0] ≫ r) = opFunctor.map d
    rw [← h1]
    have h2 : simplicialJoinInr (Δ[0] : SSet.{u + 1}) K.op ≫ q = d' := hq
    rw [h2]
    dsimp only [d']
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · apply (isColimitDiagram_iff_isLimitDiagram_opposite r).2
    rw [hr]
    exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso
        (opFunctorCompOpFunctorIso.app D).inv) q).2 hlim

/-! ### Opposite isomorphism between `Fun^L(X, Dᵒᵖ)ᵒᵖ` and `Fun^R(Xᵒᵖ, D)` -/

/-- The canonical isomorphism `Fun(X, Dᵒᵖ)ᵒᵖ ≅ Fun(Xᵒᵖ, D)`. -/
def oppositeFunIso (X D : SSet.{u + 1}) :
    ((ihom X).obj D.op).op ≅ (ihom X.op).obj D :=
  oppositeDiagramIso (Iso.refl X.op) D.op ≪≫ (ihom X.op).mapIso (opFunctorCompOpFunctorIso.app D)

private theorem oppositeFunIso_vertex (X D : SSet.{u + 1}) (x : ((ihom X).obj D.op) _⦋0⦌) :
    (functionSpaceVertexEquiv X.op D).symm
        ((oppositeFunIso X D).hom.app (op ⦋0⦌) (opObjEquiv.symm x)) =
      opFunctor.map ((functionSpaceVertexEquiv X D.op).symm x) ≫
        (opFunctorCompOpFunctorIso.app D).hom := by
  let y := (oppositeDiagramIso (Iso.refl X.op) D.op).hom.app (op ⦋0⦌) (opObjEquiv.symm x)
  have h1 : (functionSpaceVertexEquiv X.op D.op.op).symm y =
      opFunctor.map ((functionSpaceVertexEquiv X D.op).symm x) := by
    simpa [y] using functionSpaceVertexEquiv_symm_oppositeDiagramIso (Iso.refl X.op) (C := D.op) x
  apply (functionSpaceVertexEquiv X.op D).injective
  rw [Equiv.apply_symm_apply, ← h1, ← SSet.functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
  rfl

private theorem oppositeFunIso_natural_pre {X Y : SSet.{u + 1}} (k : X ⟶ Y) (D : SSet.{u + 1}) :
    opFunctor.map ((pre k).app D.op) ≫ (oppositeFunIso X D).hom =
      (oppositeFunIso Y D).hom ≫ (pre (opFunctor.map k)).app D := by
  have hun : uncurry (opFunctor.map ((pre k).app D.op) ≫ (oppositeDiagramIso (Iso.refl X.op) D.op).hom) =
      uncurry ((oppositeDiagramIso (Iso.refl Y.op) D.op).hom ≫ (pre (opFunctor.map k)).app D.op.op) := by
    rw [uncurry_oppositeDiagramIso, uncurry_pre_app]
    have h2 := uncurry_oppositeDiagramIso (Iso.refl Y.op) (𝟙 ((ihom Y).obj D.op))
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at h2
    rw [h2]
    simp only [HigherAlgebra.Quasicategories.oppositeProductIso, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, Iso.refl_hom, MonoidalCategory.id_whiskerRight, Category.id_comp]
    rw [← Category.assoc]
    have hnat : (opFunctor.map k ▷ ((ihom Y).obj D.op).op) ≫ (opTensorIso Y ((ihom Y).obj D.op)).inv =
        (opTensorIso X ((ihom Y).obj D.op)).inv ≫ opFunctor.map (k ▷ (ihom Y).obj D.op) := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    rw [hnat, Category.assoc, ← Functor.map_comp, ← uncurry_pre_app, Category.id_comp]
  have hdiag : opFunctor.map ((pre k).app D.op) ≫ (oppositeDiagramIso (Iso.refl X.op) D.op).hom =
      (oppositeDiagramIso (Iso.refl Y.op) D.op).hom ≫ (pre (opFunctor.map k)).app D.op.op := by
    apply ((ihom.adjunction X.op).homEquiv _ _).symm.injective
    exact hun
  dsimp only [oppositeFunIso]
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hdiag, Category.assoc, Category.assoc]
  exact congrArg ((oppositeDiagramIso (Iso.refl Y.op) D.op).hom ≫ ·)
    ((pre (opFunctor.map k)).naturality (opFunctorCompOpFunctorIso.app D).hom).symm

private theorem exists_leftAdjoint_op_iff {X D : SSet.{u + 1}} [X.Quasicategory] [D.Quasicategory]
    (F : X ⟶ D.op) :
    (∃ g : D.op ⟶ X, IsQuasicategoryLeftAdjoint F g) ↔
      (∃ f : D ⟶ X.op, IsQuasicategoryLeftAdjoint f
        (opFunctor.map F ≫ (opFunctorCompOpFunctorIso.app D).hom)) := by
  let : X.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : (opFunctor.obj D.op).Quasicategory := quasicategory_op
  let : ((opFunctor ⋙ opFunctor).obj D).Quasicategory := quasicategory_op
  let : opFunctor.{u + 1}.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(opFunctorCompOpFunctorIso.app D).inv ≫ opFunctor.map g,
      hg.op.of_endpointIso (opFunctorCompOpFunctorIso.app D).symm (Iso.refl X.op) ?_ ?_⟩
    · simp
    · simp
  · rintro ⟨f, hf⟩
    have hf' : IsQuasicategoryLeftAdjoint ((opFunctorCompOpFunctorIso.app D).hom ≫ f)
        (opFunctor.map F) := by
      refine hf.of_endpointIso (opFunctorCompOpFunctorIso.app D) (Iso.refl X.op) ?_ ?_
      · simp
      · simp
    obtain ⟨g, hg⟩ := opFunctor.map_surjective ((opFunctorCompOpFunctorIso.app D).hom ≫ f)
    rw [← hg] at hf'
    exact ⟨g, isQuasicategoryLeftAdjoint_of_op hf'⟩

set_option backward.isDefEq.respectTransparency false in
private theorem functorSimplicialSetVertexEquiv_eq_symm (A B : SSet.{u + 1})
    (x : ((ihom A).obj B) _⦋0⦌) :
    functorSimplicialSetVertexEquiv A B x = (functionSpaceVertexEquiv A B).symm x := by
  apply (functorSimplicialSetVertexEquiv A B).symm.injective
  rw [Equiv.symm_apply_apply, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    Equiv.apply_symm_apply]

/-- The canonical isomorphism `(Fun^L(X, Dᵒᵖ))ᵒᵖ ≅ Fun^R(Xᵒᵖ, D)` compatible with ambient
inclusions. -/
theorem exists_funLeft_op_iso_funRight (X D : SSet.{u + 1}) [X.Quasicategory] [D.Quasicategory] :
    ∃ e : (FunLeft X D.op : SSet.{u + 1}).op ≅ (FunRight X.op D : SSet.{u + 1}),
      e.hom ≫ (FunRight X.op D).ι =
        opFunctor.map (FunLeft X D.op).ι ≫ (oppositeFunIso X D).hom := by
  apply exists_fullSubcategory_op_iso (oppositeFunIso X D)
  intro x
  change (∃ g : D.op ⟶ X, IsQuasicategoryLeftAdjoint (functorSimplicialSetVertexEquiv X D.op x) g) ↔
    (∃ f : D ⟶ X.op, IsQuasicategoryLeftAdjoint f
      (functorSimplicialSetVertexEquiv X.op D
        ((oppositeFunIso X D).hom.app (op ⦋0⦌) (opObjEquiv.symm x))))
  rw [functorSimplicialSetVertexEquiv_eq_symm, functorSimplicialSetVertexEquiv_eq_symm,
    oppositeFunIso_vertex]
  exact exists_leftAdjoint_op_iff _

/-! ### Presentability of `Fun^R(P(A)ᵒᵖ, D)` via Yoneda restriction -/

set_option backward.isDefEq.respectTransparency false in
private theorem funLeft_eq_colimitPreservingFunctors (A : SSet.{u}) {D : SSet.{u + 1}}
    [D.Quasicategory] (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    FunLeft (printedPresheaves A) D.op =
      PresheafUniversalProperty.colimitPreservingFunctors A D.op := by
  let P := printedPresheaves A
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : D.op.Quasicategory := quasicategory_op
  have hPpres : IsPresentableQuasicategory.{u, u + 1} P := isPresentableQuasicategory_printedPresheaves A
  have hDloc : IsLocallySmallQuasicategory.{u, u + 1} D.op := isLocallySmallQuasicategory_op hD.1.1
  have hiff (x : ((ihom P).obj D.op) _⦋0⦌) :
      (∃ g : D.op ⟶ P, IsQuasicategoryLeftAdjoint (functorSimplicialSetVertexEquiv P D.op x) g) ↔
        PresheafUniversalProperty.PreservesSmallColimits ((functionSpaceVertexEquiv P D.op).symm x) := by
    rw [functorSimplicialSetVertexEquiv_eq_symm]
    constructor
    · rintro ⟨g, hg⟩ K _ q hq
      exact hg.isColimitDiagram_comp q hq
    · intro hF
      exact ElementaryToposCartesianClosed.exists_rightAdjoint_of_isPresentable hPpres hDloc hF
  apply le_antisymm
  · have h1 := range_le_fullSubcategory_of_vertices
      (fun v ↦ PresheafUniversalProperty.PreservesSmallColimits
        ((functionSpaceVertexEquiv P D.op).symm (HomotopyCategory.objEquiv v)))
      (FunLeft P D.op).ι fun x ↦ (hiff x.1).1 ((mem_fullSubcategory_obj_zero _ _).1 x.2)
    intro n s hs
    exact h1 n ⟨⟨s, hs⟩, rfl⟩
  · have h2 := range_le_fullSubcategory_of_vertices
      (fun v ↦ ∃ g : D.op ⟶ P, IsQuasicategoryLeftAdjoint
        (functorSimplicialSetVertexEquiv P D.op (HomotopyCategory.objEquiv v)) g)
      (PresheafUniversalProperty.colimitPreservingFunctors A D.op).ι fun x ↦
        (hiff x.1).2 ((mem_fullSubcategory_obj_zero _ _).1 x.2)
    intro n s hs
    exact h2 n ⟨⟨s, hs⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along the opposite of the Yoneda embedding gives a categorical equivalence
`Fun^R(P(A)ᵒᵖ, D) ⟶ Fun(Aᵒᵖ, D)`. -/
private theorem categoricalEquivalences_funRight_presheavesOp_yoneda (A : SSet.{u})
    {D : SSet.{u + 1}} [D.Quasicategory] (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    categoricalEquivalences
      ((FunRight (printedPresheaves A).op D).ι ≫
        (pre (opFunctor.map (printedYonedaEmbedding A))).app D) := by
  let P := printedPresheaves A
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : D.op.Quasicategory := quasicategory_op
  obtain ⟨eP, heP⟩ := exists_funLeft_op_iso_funRight P D
  have heq := funLeft_eq_colimitPreservingFunctors A hD
  have hY : categoricalEquivalences (PresheafUniversalProperty.yonedaRestriction A D.op) :=
    PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction A (admitsSmallColimits_op hD)
  let eqIso : (FunLeft P D.op : SSet.{u + 1}) ≅
      (PresheafUniversalProperty.colimitPreservingFunctors A D.op : SSet.{u + 1}) :=
    Subcomplex.eqToIso heq
  have hinner : (FunLeft P D.op).ι ≫ (pre (printedYonedaEmbedding A)).app D.op =
      eqIso.hom ≫ PresheafUniversalProperty.yonedaRestriction A D.op := by
    rw [PresheafUniversalProperty.yonedaRestriction_eq, ← Category.assoc]
    rfl
  have hcomm : eP.hom ≫ ((FunRight P.op D).ι ≫ (pre (opFunctor.map (printedYonedaEmbedding A))).app D) =
      opFunctor.map (eqIso.hom ≫ PresheafUniversalProperty.yonedaRestriction A D.op) ≫
        (oppositeFunIso ((SSet.uliftFunctor.{u + 1, u}).obj A) D).hom := by
    calc
      eP.hom ≫ ((FunRight P.op D).ι ≫ (pre (opFunctor.map (printedYonedaEmbedding A))).app D)
        = (eP.hom ≫ (FunRight P.op D).ι) ≫ (pre (opFunctor.map (printedYonedaEmbedding A))).app D :=
            (Category.assoc _ _ _).symm
      _ = opFunctor.map (FunLeft P D.op).ι ≫
            ((oppositeFunIso P D).hom ≫ (pre (opFunctor.map (printedYonedaEmbedding A))).app D) := by
            rw [heP, Category.assoc]
      _ = opFunctor.map (FunLeft P D.op).ι ≫
            (opFunctor.map ((pre (printedYonedaEmbedding A)).app D.op) ≫
              (oppositeFunIso ((SSet.uliftFunctor.{u + 1, u}).obj A) D).hom) := by
            rw [← oppositeFunIso_natural_pre]
      _ = opFunctor.map ((FunLeft P D.op).ι ≫ (pre (printedYonedaEmbedding A)).app D.op) ≫
            (oppositeFunIso ((SSet.uliftFunctor.{u + 1, u}).obj A) D).hom := by
            rw [← Category.assoc, ← opFunctor.map_comp]
      _ = _ := by rw [hinner]
  have hrhs : categoricalEquivalences
      (opFunctor.map (eqIso.hom ≫ PresheafUniversalProperty.yonedaRestriction A D.op) ≫
        (oppositeFunIso ((SSet.uliftFunctor.{u + 1, u}).obj A) D).hom) :=
    categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences_op_iff _).2
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hY))
      (categoricalEquivalences.of_isIso _)
  rw [← hcomm] at hrhs
  exact categoricalEquivalences.of_precomp _ _ (categoricalEquivalences.of_isIso eP.hom) hrhs

private theorem small_ulift_op (A : SSet.{u}) :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj A).op := fun _ ↦
  small_map Equiv.ulift

/-- For any small simplicial set `A` and presentable `D`, `Fun^R(P(A)ᵒᵖ, D)` is presentable. -/
theorem isPresentableQuasicategory_funRight_presheavesOp (A : SSet.{u}) {D : SSet.{u + 1}}
    [D.Quasicategory] (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    IsPresentableQuasicategory.{u, u + 1} (FunRight (printedPresheaves A).op D : SSet.{u + 1}) := by
  let P := printedPresheaves A
  let : (FunRight P.op D : SSet.{u + 1}).Quasicategory := funRight_quasicategory P.op D
  let : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj A).op := small_ulift_op A
  let : ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj A).op).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hFun : IsPresentableQuasicategory.{u, u + 1}
      ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj A).op).obj D) :=
    hD.functorQuasicategory
  have hρ := categoricalEquivalences_funRight_presheavesOp_yoneda A hD
  obtain ⟨g, hρg, hgρ⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hρ
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨_, hgρ, hρg⟩
  exact hFun.of_categoricalEquivalences hg

/-! ### Evaluation at an arrow of `P(A)ᵒᵖ` preserves small limits and is accessible -/

set_option backward.isDefEq.respectTransparency false in
private theorem mem_funRight_presheavesOp_iff (A : SSet.{u}) {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u + 1} D) (G : (printedPresheaves A).op ⟶ D) :
    (∃ L : D ⟶ (printedPresheaves A).op, IsQuasicategoryLeftAdjoint L G) ↔
      PresentableSectionLocalization.PreservesSmallLimits.{u, u + 1} G := by
  let P := printedPresheaves A
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : P.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : (opFunctor.obj D.op).Quasicategory := quasicategory_op
  let : ((opFunctor ⋙ opFunctor).obj D).Quasicategory := quasicategory_op
  let : ((𝟭 SSet.{u + 1}).obj D).Quasicategory := ‹D.Quasicategory›
  let : opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  constructor
  · rintro ⟨L, hL⟩ K _ q hq
    exact hL.isLimitDiagram_comp q hq
  · intro hG
    let F : P ⟶ D.op := opFunctor.preimage (G ≫ (opFunctorCompOpFunctorIso.app D).inv)
    have hFG : opFunctor.map F ≫ (opFunctorCompOpFunctorIso.app D).hom = G := by
      dsimp only [F]
      rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hFcol : PresheafAmbient.PreservesSmallColimits.{u, u + 1} F := by
      intro K hK q hq
      let : FunctorToTypes.Small.{u} (SimplexCategory.rev.op ⋙ K) :=
        fun n ↦ hK (op (SimplexCategory.rev.obj n.unop))
      let q₀ : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ P := q
      apply (isColimitDiagram_iff_isLimitDiagram_opposite (q₀ ≫ F)).2
      rw [oppositeCoconeDiagram_postcomp]
      have hq' : IsLimitDiagram (oppositeCoconeDiagram q₀) :=
        (isColimitDiagram_iff_isLimitDiagram_opposite q₀).1 hq
      have h1 : IsLimitDiagram (oppositeCoconeDiagram q₀ ≫ G) := hG (oppositeCoconeDiagram q₀) hq'
      have h2 : oppositeCoconeDiagram q₀ ≫ opFunctor.map F =
          (oppositeCoconeDiagram q₀ ≫ G) ≫ (opFunctorCompOpFunctorIso.app D).inv := by
        rw [Category.assoc, ← hFG, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h2]
      exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso
          (opFunctorCompOpFunctorIso.app D).inv) _).2 h1
    have hPpres : IsPresentableQuasicategory.{u, u + 1} P := isPresentableQuasicategory_printedPresheaves A
    have hDloc : IsLocallySmallQuasicategory.{u, u + 1} D.op := isLocallySmallQuasicategory_op hD.1.1
    obtain ⟨R, hR⟩ := ElementaryToposCartesianClosed.exists_rightAdjoint_of_isPresentable hPpres hDloc hFcol
    rw [← hFG]
    exact (exists_leftAdjoint_op_iff F).1 ⟨R, hR⟩

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion `Fun^R(P(A)ᵒᵖ, D) ↪ Fun(P(A)ᵒᵖ, D)` preserves all `u`-small limits. -/
private theorem preservesSmallLimits_funRight_presheavesOp_ι (A : SSet.{u}) {D : SSet.{u + 1}}
    [D.Quasicategory] (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    PresentableSectionLocalization.PreservesSmallLimits.{u, u + 1}
      (FunRight (printedPresheaves A).op D).ι := by
  let P := printedPresheaves A
  let : (functorSimplicialSet P.op D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (FunRight P.op D : SSet.{u + 1}).Quasicategory := funRight_quasicategory P.op D
  intro K hK c hc
  let d : K ⟶ (ihom P.op).obj D := simplicialLeftConeDiagram.app K ≫ (c ≫ (FunRight P.op D).ι)
  obtain ⟨q, hqd, hqlim⟩ :=
    exists_limitDiagram_functorSimplicialSet d (fun _ ↦ hD.exists_limitDiagram.{u, 0} _)
  have hmem : ∀ v : (simplicialLeftCone K) _⦋0⦌,
      q.app (op ⦋0⦌) v ∈ (FunRight P.op D).obj (op ⦋0⦌) := by
    intro v
    obtain ⟨v₀, rfl⟩ | ⟨k, rfl⟩ := simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1}) K v
    · have hv₀ : v₀ = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.ext _ _ (fun i ↦ Fin.ext (by omega))
      subst hv₀
      have hlv : (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          simplicialLeftConeVertex K := by
        unfold simplicialLeftConeVertex
        have h0 : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u + 1}) _⦋0⦌) =
            SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
          stdSimplex.ext _ _ (fun i ↦ Subsingleton.elim (α := Fin 1) _ _)
        exact congrArg ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) K).app (op ⦋0⦌)) h0
      rw [hlv]
      refine (mem_fullSubcategory_obj_zero (C := functorSimplicialSet P.op D)
        (fun y ↦ ∃ L, IsQuasicategoryLeftAdjoint L
          (functorSimplicialSetVertexEquiv P.op D (HomotopyCategory.objEquiv y)))
        (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))).2 ?_
      change ∃ L, IsQuasicategoryLeftAdjoint L
        (functorSimplicialSetVertexEquiv P.op D (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)))
      rw [functorSimplicialSetVertexEquiv_eq_symm, mem_funRight_presheavesOp_iff A hD]
      intro L hL r hr
      refine isLimitDiagram_comp_of_pointwise r q
        (fun x ↦ (isLimitDiagram_functor_iff q
          (fun _ ↦ hD.exists_limitDiagram.{u, 0} _)).1 hqlim (r.app (op ⦋0⦌) x))
        (fun k ↦ ?_)
      have hqk : q.app (op ⦋0⦌) (leftConeBaseVertex k) =
          (c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) (leftConeBaseVertex k) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hqd (op ⦋0⦌)) k
      refine (congrArg (fun z ↦ IsLimitDiagram (r ≫ (functionSpaceVertexEquiv P.op D).symm z))
        hqk).mpr ?_
      have hck : (c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) (leftConeBaseVertex k) ∈
          (FunRight P.op D).obj (op ⦋0⦌) :=
        (c.app (op ⦋0⦌) (leftConeBaseVertex k)).2
      have hadj := (mem_fullSubcategory_obj_zero _ _).1 hck
      change ∃ L, IsQuasicategoryLeftAdjoint L
        (functorSimplicialSetVertexEquiv P.op D _) at hadj
      rw [functorSimplicialSetVertexEquiv_eq_symm] at hadj
      exact ((mem_funRight_presheavesOp_iff A hD _).1 hadj) r hr
    · have hqk : q.app (op ⦋0⦌) ((simplicialJoinInr Δ[0] K).app (op ⦋0⦌) k) =
          (c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) ((simplicialJoinInr Δ[0] K).app (op ⦋0⦌) k) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hqd (op ⦋0⦌)) k
      rw [hqk]
      exact (c.app (op ⦋0⦌) ((simplicialJoinInr Δ[0] K).app (op ⦋0⦌) k)).2
  let q' : simplicialLeftCone K ⟶ (FunRight P.op D : SSet.{u + 1}) :=
    Subcomplex.lift q (range_le_fullSubcategory_of_vertices _ q fun v ↦
      (mem_fullSubcategory_obj_zero _ _).1 (hmem v))
  have hq'ι : q' ≫ (FunRight P.op D).ι = q := Subcomplex.lift_ι _ _
  have hq'lim : IsLimitDiagram q' := isLimitDiagram_of_fullSubcategory _ q' (hq'ι.symm ▸ hqlim)
  have hbase : simplicialLeftConeDiagram.app K ≫ c = simplicialLeftConeDiagram.app K ≫ q' := by
    apply (cancel_mono (FunRight P.op D).ι).1
    rw [Category.assoc, Category.assoc, hq'ι]
    exact hqd.symm
  have hhom : AreHomotopic c q' := hc.areHomotopic hq'lim (hbase ▸ AreHomotopic.refl _)
  have hhom' : AreHomotopic (c ≫ (FunRight P.op D).ι) q :=
    hq'ι ▸ hhom.comp_right (FunRight P.op D).ι
  exact (isLimitDiagram_iff_of_areHomotopic hhom').2 hqlim

set_option backward.isDefEq.respectTransparency false in
/-- For any map `α : B ⟶ P(A)ᵒᵖ`, evaluation `(FunRight P(A)ᵒᵖ D).ι ≫ (pre α).app D` preserves
`u`-small limits. -/
private theorem preservesSmallLimits_funRight_presheavesOp_pre (A : SSet.{u}) {D B : SSet.{u + 1}}
    [D.Quasicategory] (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (α : B ⟶ (printedPresheaves A).op) :
    PresentableSectionLocalization.PreservesSmallLimits.{u, u + 1}
      ((FunRight (printedPresheaves A).op D).ι ≫ (pre α).app D) := by
  let P := printedPresheaves A
  let : (functorSimplicialSet P.op D).Quasicategory := functorSimplicialSet_quasicategory _ _
  intro K hK c hc
  have hlim : IsLimitDiagram (c ≫ (FunRight P.op D).ι) :=
    preservesSmallLimits_funRight_presheavesOp_ι A hD c hc
  rw [← Category.assoc]
  apply isLimitDiagram_functor_of_pointwise
  intro b
  rw [Category.assoc, evalAtVertex_pre]
  exact (isLimitDiagram_functor_iff (c ≫ (FunRight P.op D).ι)
    (fun _ ↦ hD.exists_limitDiagram.{u, 0} _)).1 hlim (α.app (op ⦋0⦌) b)

private theorem isColimitDiagram_of_fullyFaithful {K C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : SimplicialMap.IsFullyFaithful F)
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram (q ≫ F)) :
    IsColimitDiagram q := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  apply (isColimitDiagram_iff_isLimitDiagram_opposite q).2
  apply isLimitDiagram_of_fullyFaithful (SimplicialMap.isFullyFaithful_op hF)
  have h := (isColimitDiagram_iff_isLimitDiagram_opposite (q ≫ F)).1 hq
  exact (oppositeCoconeDiagram_postcomp q F) ▸ h

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialJoinInl_vertex_ne_simplicialJoinInr_vertex {X Y : SSet.{u + 1}}
    (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (simplicialJoinInl X Y).app (op ⦋0⦌) x ≠ (simplicialJoinInr X Y).app (op ⦋0⦌) y := by
  intro h
  let p : simplicialJoin X Y ⟶ (Δ[1] : SSet.{u + 1}) :=
    simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from X, stdSimplex.isTerminalObj₀.from Y) ≫
      (HigherToposTheory.simplicialJoinStdIso.{u + 1} 0 0).hom
  have hp := congrArg (p.app (op ⦋0⦌)) h
  have hl : simplicialJoinInl X Y ≫ p =
      stdSimplex.isTerminalObj₀.from X ≫ stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
    dsimp only [p]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      simplicialJoinStdIso_inl]
  have hr : simplicialJoinInr X Y ≫ p =
      stdSimplex.isTerminalObj₀.from Y ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
    dsimp only [p]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      simplicialJoinStdIso_inr]
  have h1 : p.app (op ⦋0⦌) ((simplicialJoinInl X Y).app (op ⦋0⦌) x) =
      stdSimplex.obj₀Equiv.symm 0 := by
    have ht : (stdSimplex.isTerminalObj₀.from X).app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.ext _ _ (fun i ↦ Fin.ext (by omega))
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) x
    change p.app (op ⦋0⦌) ((simplicialJoinInl X Y).app (op ⦋0⦌) x) =
      (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)).app (op ⦋0⦌)
        ((stdSimplex.isTerminalObj₀.from X).app (op ⦋0⦌) x) at this
    rw [this, ht]
    apply stdSimplex.obj₀Equiv.injective
    rfl
  have h2 : p.app (op ⦋0⦌) ((simplicialJoinInr X Y).app (op ⦋0⦌) y) =
      stdSimplex.obj₀Equiv.symm 1 := by
    have ht : (stdSimplex.isTerminalObj₀.from Y).app (op ⦋0⦌) y = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.ext _ _ (fun i ↦ Fin.ext (by omega))
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) y
    change p.app (op ⦋0⦌) ((simplicialJoinInr X Y).app (op ⦋0⦌) y) =
      (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).app (op ⦋0⦌)
        ((stdSimplex.isTerminalObj₀.from Y).app (op ⦋0⦌) y) at this
    rw [this, ht]
    apply stdSimplex.obj₀Equiv.injective
    rfl
  rw [h1, h2] at hp
  exact absurd (stdSimplex.obj₀Equiv.symm.injective hp) (by decide)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeCoconeDiagram_app_vertex {K X : SSet.{u + 1}}
    (p : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ X) (x : X _⦋0⦌)
    (hx : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ p = SSet.const x) :
    (oppositeCoconeDiagram p).app (op ⦋0⦌) (simplicialLeftConeVertex K.op) =
      opObjEquiv.symm x := by
  let iso := LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌
  let z := iso.inv.app (op ⦋0⦌) (simplicialLeftConeVertex K.op)
  obtain ⟨w, hw⟩ := SSet.opObjEquiv.symm.surjective z
  obtain ⟨k, rfl⟩ | ⟨v₀, rfl⟩ := simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u + 1}) w
  · exfalso
    have hfix : (iso.hom.app (op ⦋0⦌)) z =
        (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K.op).app (op ⦋0⦌) (opObjEquiv.symm k) := by
      rw [← hw]
      have hf := LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_fixed K ⦋0⦌
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) (opObjEquiv.symm k)
    have hinv : iso.hom.app (op ⦋0⦌) z = simplicialLeftConeVertex K.op :=
      ConcreteCategory.congr_hom (NatTrans.congr_app iso.inv_hom_id (op ⦋0⦌)) _
    rw [hinv] at hfix
    have hlv : simplicialLeftConeVertex K.op =
        (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) := by
      unfold simplicialLeftConeVertex
      have h0 : (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) : (Δ[0] : SSet.{u + 1}) _⦋0⦌) =
          stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.ext _ _ (fun i ↦ Subsingleton.elim (α := Fin 1) _ _)
      exact congrArg ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op).app (op ⦋0⦌)) h0
    rw [hlv] at hfix
    exact simplicialJoinInl_vertex_ne_simplicialJoinInr_vertex (stdSimplex.obj₀Equiv.symm 0)
      (opObjEquiv.symm k) hfix
  · have hv₀ : v₀ = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.ext _ _ (fun i ↦ Fin.ext (by omega))
    subst hv₀
    change (opFunctor.map p).app (op ⦋0⦌) z = opObjEquiv.symm x
    rw [← hw]
    change opObjEquiv.symm (p.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) _)) = _
    congr 1
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hx (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    have hc0 : (SSet.const (X := (Δ[0] : SSet.{u + 1})) x).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = x := by
      have h0 : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u + 1}) _⦋0⦌) =
          SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
        stdSimplex.ext _ _ (fun i ↦ Subsingleton.elim (α := Fin 1) _ _)
      rw [h0]
      exact SSet.yonedaEquiv_const x
    exact hpt.trans hc0

set_option backward.isDefEq.respectTransparency false in
/-- For a single vertex `x : P(A)ᵒᵖ _⦋0⦌`, evaluation at `x` on `Fun^R(P(A)ᵒᵖ, D)` preserves
`u`-small `τ`-filtered colimits for all sufficiently large regular `τ`. -/
private theorem exists_kappa_preserves_filteredColimit_evalAtVertex (A : SSet.{u})
    {D : SSet.{u + 1}} [D.Quasicategory] (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (x : (printedPresheaves A).op _⦋0⦌) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      ∀ {τ : Cardinal.{u}}, τ.IsRegular → κ ≤ τ →
        ∀ {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I],
          IsKappaFiltered I τ →
          ∀ c : simplicialRightCone I ⟶ (FunRight (printedPresheaves A).op D : SSet.{u + 1}),
            IsColimitDiagram c →
            IsColimitDiagram (c ≫ (FunRight (printedPresheaves A).op D).ι ≫ evalAtVertex x D) := by
  let P := printedPresheaves A
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : P.op.Quasicategory := quasicategory_op
  let : (functorSimplicialSet P.op D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (FunRight P.op D : SSet.{u + 1}).Quasicategory := funRight_quasicategory P.op D
  let X : P _⦋0⦌ := opObjEquiv x
  let Kx : SSet.{u + 1} := printedYonedaDensityIndex A X
  have hKxSmall : FunctorToTypes.Small.{u} Kx := printedYonedaDensityIndex_degreewiseSmall A X
  have hKxOpSmall : FunctorToTypes.Small.{u} Kx.op := fun d ↦ hKxSmall d
  let p : simplicialJoin Kx (Δ[0] : SSet.{u + 1}) ⟶ P := printedYonedaDensityCone A X
  have hpCol : IsColimitDiagram p := isColimitDiagram_printedYonedaDensityCone A X
  let p' : simplicialLeftCone Kx.op ⟶ P.op := oppositeCoconeDiagram p
  have hp'Lim : IsLimitDiagram p' := (isColimitDiagram_iff_isLimitDiagram_opposite p).1 hpCol
  -- Obtain an accessible presheaf localization `D ↪ P(B)`.
  obtain ⟨B, _, LD, RD, adjD, hRDff, -⟩ :=
    ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable hD
  let PB := printedPresheaves B
  let : PB.Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨κD, hRDcont, -⟩ := exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction
    adjD hRDff (isIndAccessible_iff.1 (isIndAccessible_printedPresheaves B)) hD.1
  have hSmallN : Small.{u} (Kx.op).N := small_of_injective (β := Σ n : ℕ, (Kx.op) _⦋n⦌)
    (f := fun s ↦ ⟨s.dim, s.simplex⟩) fun s₁ s₂ h ↦ by
      rw [SSet.N.ext_iff]
      exact congrArg (fun q : Σ n : ℕ, (Kx.op) _⦋n⦌ ↦ (SSet.S.mk q.2 : (Kx.op).S)) h
  let μ : Cardinal.{u} := Cardinal.mk (Shrink.{u} (Kx.op).N)
  let κ : Cardinal.{u} := Order.succ (max (max Cardinal.aleph0.{u} κD) μ)
  have hκReg : κ.IsRegular := Cardinal.isRegular_succ ((le_max_left _ _).trans (le_max_left _ _))
  have hκD : κD ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans (Order.le_succ _)
  have hμκ : HasCardinalLT (Kx.op).N κ := by
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{u} (Kx.op).N), hasCardinalLT_iff_cardinal_mk_lt]
    exact (le_max_right _ _).trans_lt (Order.lt_succ _)
  have hρ : categoricalEquivalences
      ((FunRight P.op D).ι ≫ (pre (opFunctor.map (printedYonedaEmbedding A))).app D) :=
    categoricalEquivalences_funRight_presheavesOp_yoneda A hD
  refine ⟨κ, hκReg, fun {τ} hτReg hκτ {I} hISmall hI c hc ↦ ?_⟩
  have hμτ : HasCardinalLT (Kx.op).N τ := by
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{u} (Kx.op).N), hasCardinalLT_iff_cardinal_mk_lt] at hμκ ⊢
    exact hμκ.trans_le hκτ
  have hRDτ := hRDcont.of_le hτReg (hκD.trans hκτ)
  apply isColimitDiagram_of_fullyFaithful hRDff
  apply (isColimitDiagram_functorSimplicialSet_iff _
    (fun _ ↦ HigherToposTheory.admitsSmallColimits_spaces _)).2
  intro b
  let evalFamily : simplicialRightCone I ⊗ simplicialLeftCone Kx.op ⟶ spaces.{u} :=
    (β_ (simplicialRightCone I) (simplicialLeftCone Kx.op)).hom ≫
      (p' ⊗ₘ (c ≫ (FunRight P.op D).ι)) ≫
      (ihom.ev P.op).app D ≫ RD ≫ evalAtVertex b spaces.{u}
  let Q : simplicialLeftCone Kx.op ⟶ (ihom (simplicialRightCone I)).obj spaces.{u} :=
    curry evalFamily
  have hQ_eval (v : (simplicialRightCone I) _⦋0⦌) :
      Q ≫ evalAtVertex v spaces.{u} =
        p' ≫ (functionSpaceVertexEquiv P.op D).symm ((c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) v) ≫
          RD ≫ evalAtVertex b spaces.{u} := by
    rw [comp_evalAtVertex]
    dsimp only [Q]
    rw [uncurry_curry]
    dsimp only [evalFamily]
    have hswap : lift (SSet.const v) (𝟙 (simplicialLeftCone Kx.op)) ≫
        (β_ (simplicialRightCone I) (simplicialLeftCone Kx.op)).hom ≫
        (p' ⊗ₘ (c ≫ (FunRight P.op D).ι)) =
        p' ≫ lift (𝟙 P.op) (SSet.const ((c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) v)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp]
      · simp [SSet.const_comp]
    have hev : lift (𝟙 P.op) (SSet.const ((c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) v)) ≫
        (ihom.ev P.op).app D =
        (functionSpaceVertexEquiv P.op D).symm ((c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) v) := by
      have hv := LocalEquivalences.functionSpaceVertexEquiv_symm_app (c ≫ (FunRight P.op D).ι) v
      have hcomp : lift (𝟙 P.op) (SSet.const v) ≫ (P.op ◁ (c ≫ (FunRight P.op D).ι)) =
          lift (𝟙 P.op) (SSet.const ((c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) v)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.const_comp]
      calc
        lift (𝟙 P.op) (SSet.const ((c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) v)) ≫
            (ihom.ev P.op).app D
          = (lift (𝟙 P.op) (SSet.const v) ≫ (P.op ◁ (c ≫ (FunRight P.op D).ι))) ≫
              (ihom.ev P.op).app D := by rw [← hcomp]
        _ = lift (𝟙 P.op) (SSet.const v) ≫ uncurry (c ≫ (FunRight P.op D).ι) := by
              rw [Category.assoc, ← uncurry_eq]
        _ = _ := hv.symm
    calc
      lift (SSet.const v) (𝟙 (simplicialLeftCone Kx.op)) ≫
          (β_ (simplicialRightCone I) (simplicialLeftCone Kx.op)).hom ≫
          (p' ⊗ₘ (c ≫ (FunRight P.op D).ι)) ≫
          (ihom.ev P.op).app D ≫ RD ≫ evalAtVertex b spaces.{u}
        = (lift (SSet.const v) (𝟙 (simplicialLeftCone Kx.op)) ≫
            (β_ (simplicialRightCone I) (simplicialLeftCone Kx.op)).hom ≫
            (p' ⊗ₘ (c ≫ (FunRight P.op D).ι))) ≫
            (ihom.ev P.op).app D ≫ RD ≫ evalAtVertex b spaces.{u} := by
            simp only [Category.assoc]
      _ = p' ≫ (lift (𝟙 P.op) (SSet.const ((c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) v)) ≫
            (ihom.ev P.op).app D) ≫ RD ≫ evalAtVertex b spaces.{u} := by
            rw [hswap]
            simp only [Category.assoc]
      _ = p' ≫ (functionSpaceVertexEquiv P.op D).symm ((c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) v) ≫
            RD ≫ evalAtVertex b spaces.{u} := by
            rw [hev]
  have hQ_at (w : (simplicialLeftCone Kx.op) _⦋0⦌) :
      (functionSpaceVertexEquiv (simplicialRightCone I) spaces.{u}).symm (Q.app (op ⦋0⦌) w) =
        (c ≫ (FunRight P.op D).ι ≫ evalAtVertex (p'.app (op ⦋0⦌) w) D) ≫
          RD ≫ evalAtVertex b spaces.{u} := by
    rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app]
    dsimp only [Q]
    rw [uncurry_curry]
    dsimp only [evalFamily]
    have hswap : lift (𝟙 (simplicialRightCone I)) (SSet.const w) ≫
        (β_ (simplicialRightCone I) (simplicialLeftCone Kx.op)).hom ≫
        (p' ⊗ₘ (c ≫ (FunRight P.op D).ι)) =
        lift (SSet.const (p'.app (op ⦋0⦌) w)) (c ≫ (FunRight P.op D).ι) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp]
      · simp [SSet.const_comp]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _) (β_ _ _).hom, hswap]
    have hev : lift (SSet.const (p'.app (op ⦋0⦌) w)) (c ≫ (FunRight P.op D).ι) ≫
        (ihom.ev P.op).app D = c ≫ (FunRight P.op D).ι ≫ evalAtVertex (p'.app (op ⦋0⦌) w) D := by
      rw [comp_evalAtVertex]
      simp [uncurry_eq, ← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const]
    rw [← Category.assoc, hev, Category.assoc, Category.assoc]
  have hcol_apex := hI.isColimitDiagram_vertex_of_isLimitDiagram hμτ Q
    (fun v ↦ by
      rw [hQ_eval v]
      have hadj := (mem_fullSubcategory_obj_zero _ _).1 (c.app (op ⦋0⦌) v).2
      change ∃ L, IsQuasicategoryLeftAdjoint L
        (functorSimplicialSetVertexEquiv P.op D ((c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) v)) at hadj
      rw [functorSimplicialSetVertexEquiv_eq_symm] at hadj
      obtain ⟨L, hL⟩ := hadj
      have h1 : IsLimitDiagram (p' ≫ (functionSpaceVertexEquiv P.op D).symm
          ((c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) v)) := hL.isLimitDiagram_comp p' hp'Lim
      have h2 : IsLimitDiagram ((p' ≫ (functionSpaceVertexEquiv P.op D).symm
          ((c ≫ (FunRight P.op D).ι).app (op ⦋0⦌) v)) ≫ RD) := adjD.isLimitDiagram_comp _ h1
      have h3 := (isLimitDiagram_functor_iff _
        (fun _ ↦ isPresentableQuasicategory_spaces.exists_limitDiagram.{u, 0} _)).1 h2 b
      simpa only [Category.assoc] using h3)
    (fun k ↦ by
      rw [hQ_at (leftConeBaseVertex k)]
      have hbase_eq : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Kx.op ≫ p' =
          opFunctor.map (printedYonedaDensityDiagram A X) :=
        (oppositeCoconeDiagram_restrict p).trans (congrArg opFunctor.map (printedYonedaDensityCone_diagram A X))
      have hk : p'.app (op ⦋0⦌) (leftConeBaseVertex k) =
          (opFunctor.map (printedYonedaEmbedding A)).app (op ⦋0⦌)
            ((opFunctor.map (printedYonedaDensityProjection A X)).app (op ⦋0⦌) k) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hbase_eq (op ⦋0⦌)) k
      rw [hk]
      let a := (opFunctor.map (printedYonedaDensityProjection A X)).app (op ⦋0⦌) k
      have hce : IsColimitDiagram (c ≫ (FunRight P.op D).ι ≫
          (pre (opFunctor.map (printedYonedaEmbedding A))).app D) := by
        rw [← Category.assoc]
        exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hρ) c).2 hc
      have hca : IsColimitDiagram (c ≫ (FunRight P.op D).ι ≫
          evalAtVertex ((opFunctor.map (printedYonedaEmbedding A)).app (op ⦋0⦌) a) D) := by
        have hpt := (isColimitDiagram_functorSimplicialSet_iff _ (fun _ ↦ hD.2 _)).1 hce a
        simpa only [Category.assoc, evalAtVertex_pre] using hpt
      have hRDcol : IsColimitDiagram
          ((c ≫ (FunRight P.op D).ι ≫
            evalAtVertex ((opFunctor.map (printedYonedaEmbedding A)).app (op ⦋0⦌) a) D) ≫ RD) :=
        hRDτ.preserves_colimit hI _ hca
      have hfinal := (isColimitDiagram_functorSimplicialSet_iff _
        (fun _ ↦ HigherToposTheory.admitsSmallColimits_spaces _)).1 hRDcol b
      simpa only [Category.assoc] using hfinal)
  have hp'_apex : p'.app (op ⦋0⦌) (simplicialLeftConeVertex Kx.op) = x :=
    (oppositeCoconeDiagram_app_vertex p X (printedYonedaDensityCone_apex A X)).trans
      (Equiv.symm_apply_apply _ _)
  rw [hQ_at (simplicialLeftConeVertex Kx.op), hp'_apex] at hcol_apex
  simpa only [Category.assoc] using hcol_apex

set_option backward.isDefEq.respectTransparency false in
/-- For any `α : Δ¹ ⟶ P(A)ᵒᵖ`, evaluation `(FunRight P(A)ᵒᵖ D).ι ≫ (pre α).app D` is accessible. -/
private theorem isAccessibleFunctor_funRight_presheavesOp_arrow (A : SSet.{u}) {D : SSet.{u + 1}}
    [D.Quasicategory] (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (α : (Δ[1] : SSet.{u + 1}) ⟶ (printedPresheaves A).op) :
    IsAccessibleFunctor.{u, u + 1}
      ((FunRight (printedPresheaves A).op D).ι ≫ (pre α).app D) := by
  let P := printedPresheaves A
  let : (FunRight P.op D : SSet.{u + 1}).Quasicategory := funRight_quasicategory P.op D
  have hFR : IsPresentableQuasicategory.{u, u + 1} (FunRight P.op D : SSet.{u + 1}) :=
    isPresentableQuasicategory_funRight_presheavesOp A hD
  obtain ⟨κ₀, hκ₀, h0⟩ := exists_kappa_preserves_filteredColimit_evalAtVertex A hD
    (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨κ₁, hκ₁, h1⟩ := exists_kappa_preserves_filteredColimit_evalAtVertex A hD
    (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  let τ : Cardinal.{u} := Order.succ (max (max Cardinal.aleph0.{u} κ₀) κ₁)
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ ((le_max_left _ _).trans (le_max_left _ _))
  have hle₀ : κ₀ ≤ τ := ((le_max_right _ _).trans (le_max_left _ _)).trans (Order.le_succ _)
  have hle₁ : κ₁ ≤ τ := (le_max_right _ _).trans (Order.le_succ _)
  refine ⟨τ, ⟨⟨inferInstance, hτReg, fun _ q ↦ hFR.2 q⟩, inferInstance, fun {I} hI hIf c hc ↦ ?_⟩⟩
  apply (isColimitDiagram_functorSimplicialSet_iff _ (fun _ ↦ hD.2 _)).2
  intro v
  rw [Category.assoc, Category.assoc, evalAtVertex_pre]
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  subst hi
  fin_cases i
  · exact h0 hτReg hle₀ hIf c hc
  · exact h1 hτReg hle₁ hIf c hc

/-! ### Strong reflectivity of functors inverting a small family of arrows -/

private theorem stdSimplex_one_auto_eq_id (eAuto : (Δ[1] : SSet.{u + 1}) ≅ (Δ[1] : SSet.{u + 1})) :
    eAuto.hom = 𝟙 (Δ[1] : SSet.{u + 1}) := by
  have hmap (k : ⦋1⦌ ⟶ ⦋1⦌) :
      stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.map k)) = k := by
    ext i
    rfl
  let f : ⦋1⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv eAuto.hom)
  let g : ⦋1⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv eAuto.inv)
  have hf : stdSimplex.map f = eAuto.hom :=
    SSet.yonedaEquiv.injective (stdSimplex.objEquiv.injective (hmap f))
  have hg : stdSimplex.map g = eAuto.inv :=
    SSet.yonedaEquiv.injective (stdSimplex.objEquiv.injective (hmap g))
  have hfg : f ≫ g = 𝟙 ⦋1⦌ := by
    rw [← hmap (f ≫ g), stdSimplex.map_comp, hf, hg, eAuto.hom_inv_id]
    ext i
    rfl
  have hf_id : f = 𝟙 ⦋1⦌ := by
    ext i
    have hinj : Function.Injective f.toOrderHom := by
      intro a b hab
      have := congrArg g.toOrderHom hab
      have hga : g.toOrderHom (f.toOrderHom a) = a :=
        congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ ↦ φ.toOrderHom a) hfg
      have hgb : g.toOrderHom (f.toOrderHom b) = b :=
        congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ ↦ φ.toOrderHom b) hfg
      rwa [hga, hgb] at this
    have h01 := f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    have hne : f.toOrderHom 0 ≠ f.toOrderHom 1 := fun h ↦ by cases hinj h
    generalize h0 : f.toOrderHom 0 = a0 at h01 hne
    generalize h1 : f.toOrderHom 1 = a1 at h01 hne
    fin_cases i
    · fin_cases a0 <;> fin_cases a1 <;> simp_all
    · fin_cases a0 <;> fin_cases a1 <;> simp_all
  rw [← hf, hf_id]
  exact CategoryTheory.Functor.map_id stdSimplex ⦋1⦌

set_option backward.isDefEq.respectTransparency false in
/-- A cone `Δ[0] ⋆ Δ[0] ⟶ D` is a limit diagram if and only if the corresponding edge `Δ[1] ⟶ D`
is an equivalence edge. -/
private theorem isLimitDiagram_pointCone_iff_isEquivalenceEdge {D : SSet.{u + 1}} [D.Quasicategory]
    (e : (Δ[1] : SSet.{u + 1}) ⟶ D) :
    IsLimitDiagram ((HigherToposTheory.simplicialJoinStdIso.{u + 1} 0 0).hom ≫ e) ↔
      IsEquivalenceEdge e := by
  let iso := HigherToposTheory.simplicialJoinStdIso.{u + 1} 0 0
  let : D.op.Quasicategory := quasicategory_op
  let : (opFunctor.obj D.op).Quasicategory := quasicategory_op
  let : ((opFunctor ⋙ opFunctor).obj D).Quasicategory := quasicategory_op
  let : ((𝟭 SSet.{u + 1}).obj D).Quasicategory := ‹D.Quasicategory›
  constructor
  · intro h
    have hiso := isIso_homMk_of_isLimitDiagram_stdSimplexZero (iso.hom ≫ e) h
    rw [Iso.inv_hom_id_assoc] at hiso
    have h' := (EdgeClass.isEquivalenceEdge_edge_iff (Edge.mk' (SSet.yonedaEquiv e))).2 hiso
    simpa [SSet.Edge.mk'_edge] using h'
  · intro h
    have hop : IsEquivalenceEdge ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e) :=
      (isEquivalenceEdge_op_iff (f := e)).2 h
    have hcol : IsColimitDiagram
        (iso.hom ≫ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e) :=
      isColimitDiagram_pointCone_of_isEquivalenceEdge hop
    have hlim := (isColimitDiagram_iff_isLimitDiagram_opposite
      (iso.hom ≫ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e)).1 hcol
    let ptOp : (Δ[0] : SSet.{u + 1}) ≅ (Δ[0] : SSet.{u + 1}).op := (stdSimplex.opIso ⦋0⦌).symm
    let joinPtOp : simplicialJoin (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≅
        simplicialJoin (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}).op :=
      simplicialJoinBifunctor.mapIso (Iso.prod (Iso.refl _) ptOp)
    have h2 : joinPtOp.hom ≫
        oppositeCoconeDiagram (iso.hom ≫ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e) ≫
        (opFunctorCompOpFunctorIso.app D).hom = iso.hom ≫ e := by
      let eAuto : (Δ[1] : SSet.{u + 1}) ≅ (Δ[1] : SSet.{u + 1}) :=
        iso.symm ≪≫ joinPtOp ≪≫
          (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso
            (Δ[0] : SSet.{u + 1}) ⦋0⦌).symm ≪≫
          opFunctor.mapIso iso ≪≫
          opFunctor.mapIso (stdSimplex.opIso ⦋1⦌).symm ≪≫
          opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 1})
      have hid : eAuto.hom = 𝟙 (Δ[1] : SSet.{u + 1}) := stdSimplex_one_auto_eq_id eAuto
      have hauto : joinPtOp.hom ≫
          (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso
            (Δ[0] : SSet.{u + 1}) ⦋0⦌).inv ≫
          opFunctor.map iso.hom ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
          iso.hom ≫ (opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 1})).inv := by
        have hcomp : iso.hom ≫ eAuto.hom ≫ (opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 1})).inv =
            iso.hom ≫ (opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 1})).inv := by
          rw [hid, Category.id_comp]
        simpa [eAuto, Category.assoc] using hcomp
      change joinPtOp.hom ≫
          ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso
              (Δ[0] : SSet.{u + 1}) ⦋0⦌).inv ≫
            opFunctor.map (iso.hom ≫ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e)) ≫
          (opFunctorCompOpFunctorIso.app D).hom = iso.hom ≫ e
      rw [Functor.map_comp, Functor.map_comp]
      calc
        joinPtOp.hom ≫
            ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso
                (Δ[0] : SSet.{u + 1}) ⦋0⦌).inv ≫
              opFunctor.map iso.hom ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv ≫
              opFunctor.map (opFunctor.map e)) ≫
            (opFunctorCompOpFunctorIso.app D).hom
          = (joinPtOp.hom ≫
              (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso
                (Δ[0] : SSet.{u + 1}) ⦋0⦌).inv ≫
              opFunctor.map iso.hom ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv) ≫
            (opFunctor.map (opFunctor.map e) ≫ (opFunctorCompOpFunctorIso.app D).hom) := by
              simp only [Category.assoc]
        _ = (iso.hom ≫ (opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 1})).inv) ≫
            ((opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 1})).hom ≫ e) := by
              rw [hauto]
              rfl
        _ = iso.hom ≫ e := by simp [Category.assoc]
    have hlim' := (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso
        (opFunctorCompOpFunctorIso.app D).hom) _).2 hlim
    have hlim'' : IsLimitDiagram (simplicialLeftConeFunctor.map ptOp.hom ≫
        (oppositeCoconeDiagram (iso.hom ≫ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e) ≫
          (opFunctorCompOpFunctorIso.app D).hom)) :=
      (isLimitDiagram_restrict_iff_of_op_cofinal
        (isCofinal_of_isIso (opFunctor.map ptOp.hom)) _).1 hlim'
    exact (congrArg IsLimitDiagram h2).mp hlim''

private theorem small_leftCone_point :
    FunctorToTypes.Small.{u} (simplicialLeftCone (Δ[0] : SSet.{u + 1})) := by
  intro d
  have hfin : Finite ((Δ[1] : SSet.{u + 1}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  have : Small.{u} ((Δ[1] : SSet.{u + 1}).obj d) := inferInstance
  let iso := HigherToposTheory.simplicialJoinStdIso.{u + 1} 0 0
  exact small_of_injective (f := iso.hom.app d)
    ((isIso_iff_bijective _).1 (inferInstance : IsIso (iso.hom.app d))).1

set_option backward.isDefEq.respectTransparency false in
/-- For a single edge `α : Δ¹ ⟶ P(A)ᵒᵖ`, the full subcategory of `Fun^R(P(A)ᵒᵖ, D)` spanned by
functors carrying `α` to an equivalence in `D` is strongly reflective. -/
private theorem isStronglyReflective_funRight_inverts_edge (A : SSet.{u}) {D : SSet.{u + 1}}
    [D.Quasicategory] (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (α : (Δ[1] : SSet.{u + 1}) ⟶ (printedPresheaves A).op) :
    IsStronglyReflectiveSubcategory.{u, u + 1}
      (C := (FunRight (printedPresheaves A).op D : SSet.{u + 1}))
      (fun Y ↦ IsEquivalenceEdge (α ≫ (functionSpaceVertexEquiv (printedPresheaves A).op D).symm
        (HomotopyCategory.objEquiv Y).val)) := by
  let P := printedPresheaves A
  let : (FunRight P.op D : SSet.{u + 1}).Quasicategory := funRight_quasicategory P.op D
  let iso := HigherToposTheory.simplicialJoinStdIso.{u + 1} 0 0
  let : FunctorToTypes.Small.{u} (simplicialLeftCone (Δ[0] : SSet.{u + 1})) :=
    small_leftCone_point.{u}
  let : ((ihom (simplicialLeftCone (Δ[0] : SSet.{u + 1}))).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((internalHom.obj (op (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]))).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((internalHom.obj (op (Δ[0 + 0 + 1] : SSet.{u + 1}))).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let g : (FunRight P.op D : SSet.{u + 1}) ⟶
      (ihom (simplicialLeftCone (Δ[0] : SSet.{u + 1}))).obj D :=
    (FunRight P.op D).ι ≫ (pre (iso.hom ≫ α)).app D
  have hFR : IsPresentableQuasicategory.{u, u + 1} (FunRight P.op D : SSet.{u + 1}) :=
    isPresentableQuasicategory_funRight_presheavesOp A hD
  have hTarget : IsPresentableQuasicategory.{u, u + 1}
      ((ihom (simplicialLeftCone (Δ[0] : SSet.{u + 1}))).obj D) := hD.functorQuasicategory
  have hglim : PresentableSectionLocalization.PreservesSmallLimits.{u, u + 1} g :=
    preservesSmallLimits_funRight_presheavesOp_pre A hD (iso.hom ≫ α)
  have hgacc : IsAccessibleFunctor.{u, u + 1} g := by
    have h1 : g = ((FunRight P.op D).ι ≫ (pre α).app D) ≫ (pre iso.hom).app D := by
      dsimp only [g]
      rw [Category.assoc]
      congr 1
    obtain ⟨τ, hτ⟩ := isAccessibleFunctor_funRight_presheavesOp_arrow A hD α
    refine ⟨τ, ⟨hτ.domain, inferInstance, fun {I} _ hIf c hc ↦ ?_⟩⟩
    rw [h1, ← Category.assoc]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso
        ((internalHom.mapIso iso.op).app D).hom) _).2 (hτ.preserves_colimit hIf c hc)
  obtain ⟨f, hfg⟩ := exists_leftAdjoint_of_isAccessibleFunctor_of_preservesSmallLimits_inAmbient.{u, 0}
    hFR hTarget hgacc hglim
  have hSR := (isStronglyReflectiveSubcategory_limitConeObjects_stdSimplex hD 0).inverseImage_rightAdjoint
    hTarget hFR hfg
  have hEq : (limitConeObjects (Δ[0] : SSet.{u + 1}) D).inverseImage (mapHomotopyCategory g) =
      fun (Y : (FunRight P.op D : SSet.{u + 1}).HomotopyCategory) ↦
        IsEquivalenceEdge (α ≫ (functionSpaceVertexEquiv P.op D).symm
          (HomotopyCategory.objEquiv Y).val) := by
    funext Y
    induction Y using HomotopyCategory.rec with
    | mk y =>
      apply propext
      have hgv : (functionSpaceVertexEquiv (simplicialLeftCone (Δ[0] : SSet.{u + 1})) D).symm
          (g.app (op ⦋0⦌) y) =
          iso.hom ≫ α ≫ (functionSpaceVertexEquiv P.op D).symm y.val := by
        apply (functionSpaceVertexEquiv _ D).injective
        rw [Equiv.apply_symm_apply, ← Category.assoc, ← SSet.functionSpaceVertexEquiv_pre,
          Equiv.apply_symm_apply]
        rfl
      exact (congrArg IsLimitDiagram hgv).to_iff.trans
        (isLimitDiagram_pointCone_iff_isEquivalenceEdge _)
  rwa [hEq] at hSR

/-! ### Reduction of general presentable `C` to a small-set localization of `P(A)` -/

set_option backward.isDefEq.respectTransparency false in
private theorem nonempty_iso_funRight_of_areHomotopic {A B : SSet.{u + 1}} [B.Quasicategory]
    (x y : (FunRight A B : SSet.{u + 1}) _⦋0⦌)
    (h : AreHomotopic ((functionSpaceVertexEquiv A B).symm x.val)
      ((functionSpaceVertexEquiv A B).symm y.val)) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let : (functorSimplicialSet A B).Quasicategory := functorSimplicialSet_quasicategory A B
  have hi : SimplicialMap.IsFullyFaithful (FunRight A B).ι := isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ff⟩ := hi.ordinary
  have hq := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h
  change Quotient.mk _ (HomotopyCategory.mk (functionSpaceVertexEquiv A B
      ((functionSpaceVertexEquiv A B).symm x.val))) =
    Quotient.mk _ (HomotopyCategory.mk (functionSpaceVertexEquiv A B
      ((functionSpaceVertexEquiv A B).symm y.val))) at hq
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hq
  exact ⟨ff.preimageIso (Quotient.exact hq).some⟩

private theorem funRight_precomp_val {A B D : SSet.{u + 1}} {f : A ⟶ B}
    {S : Subcomplex ((ihom A).obj D)} {T : Subcomplex ((ihom B).obj D)}
    {φ : (T : SSet.{u + 1}) ⟶ (S : SSet.{u + 1})}
    (hφι : φ ≫ S.ι = T.ι ≫ (pre f).app D)
    {y : (T : SSet.{u + 1}) _⦋0⦌} {G' : B ⟶ D}
    (hy : y.val = functionSpaceVertexEquiv B D G') :
    (functionSpaceVertexEquiv A D).symm (φ.app (op ⦋0⦌) y).val = f ≫ G' := by
  apply (functionSpaceVertexEquiv A D).injective
  rw [Equiv.apply_symm_apply]
  have h1 : (φ.app (op ⦋0⦌) y).val = ((pre f).app D).app (op ⦋0⦌) y.val :=
    congrArg (fun k : (T : SSet.{u + 1}) ⟶ (ihom A).obj D ↦ k.app (op ⦋0⦌) y) hφι
  rw [h1, hy, ← SSet.functionSpaceVertexEquiv_pre]

private theorem subcomplex_op_iso_val {X Y : SSet.{u + 1}}
    {S : Subcomplex X} {T : Subcomplex Y}
    {e : (S : SSet.{u + 1}).op ≅ (T : SSet.{u + 1})} {f : X.op ⟶ Y}
    (he : e.hom ≫ T.ι = opFunctor.map S.ι ≫ f) (x : (S : SSet.{u + 1}) _⦋0⦌) :
    (e.hom.app (op ⦋0⦌) (opObjEquiv.symm x)).val = f.app (op ⦋0⦌) (opObjEquiv.symm x.val) :=
  congrArg (fun k ↦ k.app (op ⦋0⦌) (opObjEquiv.symm x)) he

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition along a categorical equivalence `e : C ⟶ C'` induces a categorical equivalence
`Fun^R(C'ᵒᵖ, D) ⟶ Fun^R(Cᵒᵖ, D)`. -/
private theorem exists_funRight_op_precomp_equivalence {C C' D : SSet.{u + 1}}
    [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    {e : C ⟶ C'} (he : categoricalEquivalences e) :
    ∃ φ : (FunRight C'.op D : SSet.{u + 1}) ⟶ (FunRight C.op D : SSet.{u + 1}),
      categoricalEquivalences φ := by
  let : C.op.Quasicategory := quasicategory_op
  let : C'.op.Quasicategory := quasicategory_op
  let : (functorSimplicialSet C.op D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet C'.op D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (FunRight C.op D : SSet.{u + 1}).Quasicategory := funRight_quasicategory C.op D
  let : (FunRight C'.op D : SSet.{u + 1}).Quasicategory := funRight_quasicategory C'.op D
  have heop : categoricalEquivalences (opFunctor.map e) := (categoricalEquivalences_op_iff e).2 he
  obtain ⟨eInv, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse (opFunctor.map e)).1 heop
  have heAdjL : IsQuasicategoryLeftAdjoint (opFunctor.map e) eInv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2)
  have heAdjR : IsQuasicategoryLeftAdjoint eInv (opFunctor.map e) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1)
  have hmem : Subcomplex.range ((FunRight C'.op D).ι ≫ (pre (opFunctor.map e)).app D) ≤
      FunRight C.op D := by
    apply range_le_fullSubcategory_of_vertices
    intro y
    have hy := (mem_fullSubcategory_obj_zero _ _).1 y.2
    change ∃ L, IsQuasicategoryLeftAdjoint L (functorSimplicialSetVertexEquiv C'.op D y.val) at hy
    rw [functorSimplicialSetVertexEquiv_eq_symm] at hy
    obtain ⟨L, hL⟩ := hy
    change ∃ L', IsQuasicategoryLeftAdjoint L'
      (functorSimplicialSetVertexEquiv C.op D (((pre (opFunctor.map e)).app D).app (op ⦋0⦌) y.val))
    rw [functorSimplicialSetVertexEquiv_eq_symm]
    have hpre : (functionSpaceVertexEquiv C.op D).symm
        (((pre (opFunctor.map e)).app D).app (op ⦋0⦌) y.val) =
        opFunctor.map e ≫ (functionSpaceVertexEquiv C'.op D).symm y.val := by
      apply (functionSpaceVertexEquiv C.op D).injective
      rw [Equiv.apply_symm_apply, ← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    rw [hpre]
    exact ⟨L ≫ eInv, isQuasicategoryLeftAdjoint_comp _ _ _ _ hL heAdjR⟩
  obtain ⟨φ, hφι⟩ : ∃ φ : (FunRight C'.op D : SSet.{u + 1}) ⟶ (FunRight C.op D : SSet.{u + 1}),
      φ ≫ (FunRight C.op D).ι = (FunRight C'.op D).ι ≫ (pre (opFunctor.map e)).app D :=
    ⟨Subcomplex.lift _ hmem, Subcomplex.lift_ι _ _⟩
  have hPreEquiv : categoricalEquivalences ((pre (opFunctor.map e)).app D) :=
    (SSet.categoricalEquivalences_iff_pre (opFunctor.map e)).1 heop D
  have hPreGeom := (SimplicialMap.isGeometricEquivalence_iff ((pre (opFunctor.map e)).app D)).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hPreEquiv)
  have hFF : SimplicialMap.IsFullyFaithful φ :=
    isFullyFaithful_restrict_fullSubcategories hPreGeom.1 hφι
  have hEss : (mapHomotopyCategory φ).EssSurj := by
    refine ⟨fun X ↦ ?_⟩
    induction X using HomotopyCategory.rec with
    | mk x =>
      have hx := (mem_fullSubcategory_obj_zero _ _).1 x.2
      change ∃ L, IsQuasicategoryLeftAdjoint L (functorSimplicialSetVertexEquiv C.op D x.val) at hx
      rw [functorSimplicialSetVertexEquiv_eq_symm] at hx
      obtain ⟨L, hL⟩ := hx
      let G : C.op ⟶ D := (functionSpaceVertexEquiv C.op D).symm x.val
      let G' : C'.op ⟶ D := eInv ≫ G
      have hG'adj : IsQuasicategoryLeftAdjoint (L ≫ opFunctor.map e) G' :=
        isQuasicategoryLeftAdjoint_comp _ _ _ _ hL heAdjL
      obtain ⟨y, hy⟩ : ∃ y : (FunRight C'.op D : SSet.{u + 1}) _⦋0⦌,
          y.val = functionSpaceVertexEquiv C'.op D G' :=
        ⟨⟨functionSpaceVertexEquiv C'.op D G', (mem_fullSubcategory_obj_zero _ _).2
          ⟨L ≫ opFunctor.map e, by
            change IsQuasicategoryLeftAdjoint (L ≫ opFunctor.map e)
              (functorSimplicialSetVertexEquiv C'.op D (functionSpaceVertexEquiv C'.op D G'))
            rw [functorSimplicialSetVertexEquiv_eq_symm, Equiv.symm_apply_apply]
            exact hG'adj⟩⟩, rfl⟩
      have hhom : AreHomotopic (opFunctor.map e ≫ G') G := by
        have h1' := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1).comp_right G
        simpa only [G', Category.assoc, Category.id_comp] using h1'
      have hval : (functionSpaceVertexEquiv C.op D).symm ((φ.app (op ⦋0⦌) y).val) =
          opFunctor.map e ≫ G' := funRight_precomp_val hφι hy
      have hhom2 : AreHomotopic ((functionSpaceVertexEquiv C.op D).symm (φ.app (op ⦋0⦌) y).val)
          ((functionSpaceVertexEquiv C.op D).symm x.val) := hval.symm ▸ hhom
      exact ⟨HomotopyCategory.mk y,
        nonempty_iso_funRight_of_areHomotopic (φ.app (op ⦋0⦌) y) x hhom2⟩
  refine ⟨φ, (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences φ).1 ?_⟩
  exact (SimplicialMap.isGeometricEquivalence_iff φ).2 ⟨hFF, hEss⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Higher Algebra, Lemma 4.8.1.16.** For presentable ∞-categories `C` and `D`, the ∞-category
`Fun^R(Cᵒᵖ, D)` of right adjoints from `Cᵒᵖ` to `D` is presentable. -/
theorem isPresentableQuasicategory_funRight_op
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    IsPresentableQuasicategory.{u, u + 1} (FunRight C.op D : SSet.{u + 1}) := by
  -- Step 1: Write `C` as a reflective localization of `P = P(A)` for a small quasicategory `A`.
  obtain ⟨A, hA, L₀, R₀, adj₀, hR₀ff, -⟩ :=
    ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable hC
  let P := printedPresheaves A
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : D.op.Quasicategory := quasicategory_op
  let : (opFunctor.obj D.op).Quasicategory := quasicategory_op
  let : ((opFunctor ⋙ opFunctor).obj D).Quasicategory := quasicategory_op
  let : ((𝟭 SSet.{u + 1}).obj D).Quasicategory := ‹D.Quasicategory›
  let : P.op.Quasicategory := quasicategory_op
  have hPpres : IsPresentableQuasicategory.{u, u + 1} P :=
    isPresentableQuasicategory_printedPresheaves A
  -- Factor `R₀` through its essential image `E ⊆ P`, which is strongly reflective in `P`.
  let E := essentialImageSubcategory R₀
  let : (E : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let e : C ⟶ (E : SSet.{u + 1}) := toEssentialImage R₀
  have heEq : categoricalEquivalences e :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences e).1
      (hR₀ff.isCategoricalEquivalence_toEssentialImage)
  have hEpres : IsPresentableQuasicategory.{u, u + 1} (E : SSet.{u + 1}) :=
    hC.of_categoricalEquivalences heEq
  -- Transport `L₀ ⊣ R₀` to `L₀ ≫ e ⊣ E.ι`.
  obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 heEq
  have heAdj : IsQuasicategoryLeftAdjoint e eInv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he1)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he2)
  have hE_adj_raw : IsQuasicategoryLeftAdjoint (L₀ ≫ e) (eInv ≫ R₀) :=
    isQuasicategoryLeftAdjoint_comp L₀ e R₀ eInv adj₀ heAdj
  have hE_hom : AreHomotopic (eInv ≫ R₀) E.ι := by
    have h1 : e ≫ E.ι = R₀ := toEssentialImage_ι R₀
    rw [← h1, ← Category.assoc]
    have h2 := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he2).comp_right E.ι
    simpa only [Category.id_comp] using h2
  have hL : IsQuasicategoryLeftAdjoint (L₀ ≫ e) E.ι :=
    hE_adj_raw.of_areHomotopic_right hE_hom
  have hP0SR : IsStronglyReflectiveSubcategory.{u, u + 1}
      (mapHomotopyCategory R₀).essImage :=
    ⟨⟨L₀ ≫ e, hL⟩, ⟨fun i ⟨Z, ⟨iso⟩⟩ ↦ ⟨Z, ⟨iso ≪≫ i⟩⟩⟩, hEpres⟩
  -- Step 2: By HTT §5.5.4, `E = localObjects S` for a `u`-small set `S` of edges of `P`.
  obtain ⟨S, hSsmall, hS_eq⟩ := hP0SR.exists_small_isLocal hPpres
  let s : S → ((Δ[1] : SSet.{u + 1}) ⟶ P) := Subtype.val
  have hLocEq : E = LocalizationLeftAdjoints.localObjects s := by
    change fullSubcategory P (mapHomotopyCategory R₀).essImage = fullSubcategory P _
    congr 1
    rw [hS_eq]
    funext X
    induction X using HomotopyCategory.rec with
    | mk z =>
      apply propext
      have hrange : Set.range s = S := Subtype.range_coe
      have h1 := isSLocalObject_range_iff_localizationLeftAdjoints s z
      rw [hrange] at h1
      exact h1
  let eLoc : (E : SSet.{u + 1}) ≅ (LocalizationLeftAdjoints.localObjects s : SSet.{u + 1}) :=
    Subcomplex.eqToIso hLocEq
  let Cloc : SSet.{u + 1} := (LocalizationLeftAdjoints.localObjects s : SSet.{u + 1})
  let : Cloc.Quasicategory := fullSubcategory_quasicategory _
  have hL_loc : IsQuasicategoryLeftAdjoint ((L₀ ≫ e) ≫ eLoc.hom)
      (LocalizationLeftAdjoints.inclusion s) := by
    refine hL.of_endpointIso (Iso.refl P) eLoc.symm ?_ ?_
    · exact Category.id_comp _
    · exact (Category.comp_id _).symm
  -- Step 3: Transport HTT Proposition 5.5.4.20 to `φ : Fun^R(Clocᵒᵖ, D) ⟶ Fun^R(Pᵒᵖ, D)`.
  let : Cloc.op.Quasicategory := quasicategory_op
  let : (FunRight Cloc.op D : SSet.{u + 1}).Quasicategory := funRight_quasicategory Cloc.op D
  let : (FunRight P.op D : SSet.{u + 1}).Quasicategory := funRight_quasicategory P.op D
  let : (FunLeft Cloc D.op : SSet.{u + 1}).Quasicategory := AdjointFunctorCategories.leftQuasicategory
  let : (FunLeft P D.op : SSet.{u + 1}).Quasicategory := AdjointFunctorCategories.leftQuasicategory
  let : (FunLeft Cloc D.op : SSet.{u + 1}).op.Quasicategory := quasicategory_op
  let : (FunLeft P D.op : SSet.{u + 1}).op.Quasicategory := quasicategory_op
  obtain ⟨eCloc, heCloc⟩ := exists_funLeft_op_iso_funRight Cloc D
  obtain ⟨eP, heP⟩ := exists_funLeft_op_iso_funRight P D
  let pLeft := LocalizationLeftAdjoints.precomposition hL_loc (D := D.op)
  let φ : (FunRight Cloc.op D : SSet.{u + 1}) ⟶ (FunRight P.op D : SSet.{u + 1}) :=
    eCloc.inv ≫ opFunctor.map pLeft ≫ eP.hom
  have hφFF : SimplicialMap.IsFullyFaithful φ := by
    have h1 : SimplicialMap.IsFullyFaithful (opFunctor.map pLeft) :=
      SimplicialMap.isFullyFaithful_op (LocalizationLeftAdjoints.precomposition_isFullyFaithful hL_loc)
    exact SimplicialMap.IsFullyFaithful.comp
      (isFullyFaithful_of_isIso eCloc.inv)
      (SimplicialMap.IsFullyFaithful.comp h1 (isFullyFaithful_of_isIso eP.hom))
  -- Step 4: Identify the essential image of `φ` with the `S`-indexed intersection of `E(α)`.
  let α (j : S) : (Δ[1] : SSet.{u + 1}) ⟶ P.op :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (s j)
  let T (j : S) : ObjectProperty (FunRight P.op D : SSet.{u + 1}).HomotopyCategory :=
    fun Y ↦ IsEquivalenceEdge (α j ≫ (functionSpaceVertexEquiv P.op D).symm
      (HomotopyCategory.objEquiv Y).val)
  have hEssEq : (mapHomotopyCategory φ).essImage = fun Y ↦ ∀ j : S, T j Y := by
    funext Y
    induction Y using HomotopyCategory.rec with
    | mk y =>
      apply propext
      let x₀ : (FunLeft P D.op : SSet.{u + 1}) _⦋0⦌ :=
        opObjEquiv (eP.inv.app (op ⦋0⦌) y)
      have hy_eq : eP.hom.app (op ⦋0⦌) (opObjEquiv.symm x₀) = y := by
        dsimp only [x₀]
        rw [Equiv.symm_apply_apply]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app eP.inv_hom_id (op ⦋0⦌)) y
      have hG_eq : (functionSpaceVertexEquiv P.op D).symm y.val =
          opFunctor.map (LocalizationLeftAdjoints.leftFunctor x₀) ≫
            (opFunctorCompOpFunctorIso.app D).hom := by
        have h1 : y.val = (oppositeFunIso P D).hom.app (op ⦋0⦌) (opObjEquiv.symm x₀.val) := by
          rw [← hy_eq]
          exact subcomplex_op_iso_val heP x₀
        rw [h1, oppositeFunIso_vertex]
      have hmem_iff : (mapHomotopyCategory φ).essImage (HomotopyCategory.mk y) ↔
          (mapHomotopyCategory pLeft).essImage (HomotopyCategory.mk x₀) := by
        constructor
        · rintro ⟨z, ⟨iso⟩⟩
          induction z using HomotopyCategory.rec with
          | mk z =>
            let w : (FunLeft Cloc D.op : SSet.{u + 1}) _⦋0⦌ :=
              opObjEquiv (eCloc.inv.app (op ⦋0⦌) z)
            have hw : eCloc.inv.app (op ⦋0⦌) z = opObjEquiv.symm w := (Equiv.symm_apply_apply _ _).symm
            have iso1 : HomotopyCategory.mk (opObjEquiv.symm (pLeft.app (op ⦋0⦌) w)) ≅
                HomotopyCategory.mk (opObjEquiv.symm x₀) := by
              have hiso' := (mapHomotopyCategory eP.inv).mapIso iso
              have hlhs : eP.inv.app (op ⦋0⦌) (φ.app (op ⦋0⦌) z) =
                  opObjEquiv.symm (pLeft.app (op ⦋0⦌) w) := by
                have hcomp : φ ≫ eP.inv = eCloc.inv ≫ opFunctor.map pLeft := by
                  simp [φ, Category.assoc]
                have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) z
                exact h1.trans (by
                  change (opFunctor.map pLeft).app (op ⦋0⦌) (eCloc.inv.app (op ⦋0⦌) z) = _
                  rw [hw]
                  rfl)
              have hrhs : eP.inv.app (op ⦋0⦌) y = opObjEquiv.symm x₀ := (Equiv.symm_apply_apply _ _).symm
              exact (eqToIso (congrArg HomotopyCategory.mk hlhs.symm)) ≪≫ hiso' ≪≫
                (eqToIso (congrArg HomotopyCategory.mk hrhs))
            let : ((opFunctor ⋙ opFunctor).obj (FunLeft P D.op : SSet.{u + 1})).Quasicategory :=
              quasicategory_op
            obtain ⟨iso2⟩ := nonempty_iso_op iso1
            have iso3 := (mapHomotopyCategory (opFunctorCompOpFunctorIso.app
              (FunLeft P D.op : SSet.{u + 1})).hom).mapIso iso2
            exact ⟨HomotopyCategory.mk w, ⟨iso3⟩⟩
        · rintro ⟨w, ⟨iso⟩⟩
          induction w using HomotopyCategory.rec with
          | mk w =>
            have iso' : HomotopyCategory.mk (pLeft.app (op ⦋0⦌) w) ≅ HomotopyCategory.mk x₀ := iso
            obtain ⟨isoOp⟩ := nonempty_iso_op iso'
            let z : (FunRight Cloc.op D : SSet.{u + 1}) _⦋0⦌ :=
              eCloc.hom.app (op ⦋0⦌) (opObjEquiv.symm w)
            have hφz : φ.app (op ⦋0⦌) z =
                eP.hom.app (op ⦋0⦌) (opObjEquiv.symm (pLeft.app (op ⦋0⦌) w)) := by
              have hcomp : eCloc.hom ≫ φ = opFunctor.map pLeft ≫ eP.hom := by
                simp [φ]
              have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) (opObjEquiv.symm w)
              change φ.app (op ⦋0⦌) (eCloc.hom.app (op ⦋0⦌) (opObjEquiv.symm w)) =
                eP.hom.app (op ⦋0⦌) ((opFunctor.map pLeft).app (op ⦋0⦌) (opObjEquiv.symm w)) at h1
              exact h1
            refine ⟨HomotopyCategory.mk z, ⟨?_⟩⟩
            exact (eqToIso (congrArg HomotopyCategory.mk hφz)) ≪≫
              (mapHomotopyCategory eP.hom).mapIso isoOp ≪≫
              (eqToIso (congrArg HomotopyCategory.mk hy_eq))
      rw [hmem_iff, LocalizationLeftAdjoints.mem_essImage_precomposition_iff hL_loc x₀]
      refine forall_congr' fun j ↦ ?_
      have hinv_iff : IsIso (HomotopyCategory.homMk
          ((Edge.mk' (SSet.yonedaEquiv (s j))).map (LocalizationLeftAdjoints.leftFunctor x₀))) ↔
          IsEquivalenceEdge (s j ≫ LocalizationLeftAdjoints.leftFunctor x₀) := by
        have h1 := (EdgeClass.isEquivalenceEdge_edge_iff
          ((Edge.mk' (SSet.yonedaEquiv (s j))).map (LocalizationLeftAdjoints.leftFunctor x₀))).symm
        have h2 : ((Edge.mk' (SSet.yonedaEquiv (s j))).map
            (LocalizationLeftAdjoints.leftFunctor x₀)).edge =
            SSet.yonedaEquiv (s j ≫ LocalizationLeftAdjoints.leftFunctor x₀) := by
          change (LocalizationLeftAdjoints.leftFunctor x₀).app (op ⦋1⦌) (SSet.yonedaEquiv (s j)) = _
          exact (SSet.yonedaEquiv_comp (s j) _).symm
        rwa [h2, Equiv.symm_apply_apply] at h1
      refine hinv_iff.trans ?_
      change IsEquivalenceEdge (s j ≫ LocalizationLeftAdjoints.leftFunctor x₀) ↔
        IsEquivalenceEdge (α j ≫ (functionSpaceVertexEquiv P.op D).symm y.val)
      rw [hG_eq, ← Category.assoc]
      have hcomp_op : α j ≫ opFunctor.map (LocalizationLeftAdjoints.leftFunctor x₀) =
          (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (s j ≫ LocalizationLeftAdjoints.leftFunctor x₀) := by
        dsimp only [α]
        rw [Category.assoc, Functor.map_comp]
      rw [hcomp_op]
      refine (isEquivalenceEdge_op_iff (f := s j ≫ LocalizationLeftAdjoints.leftFunctor x₀)).symm.trans ?_
      change IsEquivalenceEdge ((stdSimplex.opIso ⦋1⦌).inv ≫
          opFunctor.map (s j ≫ LocalizationLeftAdjoints.leftFunctor x₀)) ↔ _
      constructor
      · intro h
        exact isEquivalenceEdge_postcomp_iso h (opFunctorCompOpFunctorIso.app D)
      · intro h
        have h' := isEquivalenceEdge_postcomp_iso h (opFunctorCompOpFunctorIso.app D).symm
        rwa [Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] at h'
  -- Step 5: Apply HTT Lemma 5.5.4.18 to show `essImage φ` is strongly reflective, hence presentable.
  have hFR_P : IsPresentableQuasicategory.{u, u + 1} (FunRight P.op D : SSet.{u + 1}) :=
    isPresentableQuasicategory_funRight_presheavesOp A hD
  have hInterSR : IsStronglyReflectiveSubcategory.{u, u + 1} (fun Y ↦ ∀ j : S, T j Y) :=
    IsStronglyReflectiveSubcategory.iInf hFR_P T fun j ↦
      isStronglyReflective_funRight_inverts_edge A hD (α j)
  have hEssSR : IsStronglyReflectiveSubcategory.{u, u + 1} (mapHomotopyCategory φ).essImage :=
    hEssEq.symm ▸ hInterSR
  have hEssPres : IsPresentableQuasicategory.{u, u + 1}
      (essentialImageSubcategory φ : SSet.{u + 1}) := hEssSR.2.2
  have htoEssEq : categoricalEquivalences (toEssentialImage φ) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      hφFF.isCategoricalEquivalence_toEssentialImage
  let : (essentialImageSubcategory φ : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨ψ, hψ1, hψ2⟩ := (categoricalEquivalences_iff_exists_inverse _).1 htoEssEq
  have hψEq : categoricalEquivalences ψ :=
    (categoricalEquivalences_iff_exists_inverse ψ).2 ⟨_, hψ2, hψ1⟩
  have hClocPres : IsPresentableQuasicategory.{u, u + 1} (FunRight Cloc.op D : SSet.{u + 1}) :=
    hEssPres.of_categoricalEquivalences hψEq
  -- Step 6: Transfer presentability along the equivalence `C ≃ Cloc`.
  have hCEq : categoricalEquivalences (e ≫ eLoc.hom) :=
    categoricalEquivalences.comp_mem _ _ heEq (categoricalEquivalences.of_isIso eLoc.hom)
  obtain ⟨θ, hθ⟩ := exists_funRight_op_precomp_equivalence (D := D) hCEq
  let : C.op.Quasicategory := quasicategory_op
  let : (FunRight C.op D : SSet.{u + 1}).Quasicategory := funRight_quasicategory C.op D
  exact hClocPres.of_categoricalEquivalences hθ

end

end HigherAlgebra.Presentable
