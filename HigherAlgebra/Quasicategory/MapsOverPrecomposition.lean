module

public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter6.EssentialImageClosure
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Restricting sections along an equivalence of domains

Suppose that a diagram over a base is replaced by an equivalent one.
For a categorical fibration over that base, the induced restriction of
sections is an equivalence. Hence any full subcategory of sections maps
equivalently onto its essential image. The last formula tracks the
underlying functor after this change of domain.

In [HA 2.3.3.20–23](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=266)
the two full subcategories are the algebras and the locally constant algebras
for a categorical-fibration replacement of a weak approximation.
-/

public section

open CategoryTheory Limits MonoidalClosed SSet
open HigherToposTheory SimplicialMap
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S A B : SSet.{u}} [X.Quasicategory] [S.Quasicategory] {q : X ⟶ S}

omit [X.Quasicategory] in
private theorem quasicategoryIsofibrations_post (hq : categoricalFibrations q) :
    quasicategoryIsofibrations ((ihom A).map q) :=
  LeanFormalizations.Quasicategories.quasicategoryIsofibrations_leibnizCotensor
    ((categoricalFibrations_iff_quasicategoryIsofibrations q).1 hq)
    (Functor.PullbackObjObj.ofIsInitial internalHom (initial.to A) q initialIsInitial)

/-- Restriction along an equivalence of domains preserves the whole category of sections. -/
theorem isCategoricalEquivalence_sectionSpaceRestrictTo
    (hq : categoricalFibrations q) {a : A ⟶ S} {b : B ⟶ S} {i : A ⟶ B}
    (w : i ≫ b = a) (hi : IsCategoricalEquivalence i) :
    IsCategoricalEquivalence (sectionSpaceRestrictTo q i w) := by
  have := functorSimplicialSet_quasicategory A S
  have := functorSimplicialSet_quasicategory B S
  have pt : functionSpaceDiagramPoint b ≫ (pre i).app S = 𝟙 _ ≫ functionSpaceDiagramPoint a := by
    rw [Category.id_comp, ← w]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertexEquiv_pre,
      Equiv.apply_symm_apply]
  have hpre := (categoricalEquivalences_iff_pre i).mp hi.categoricalEquivalences
  apply IsCategoricalEquivalence.of_categoricalEquivalences
  exact categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback ((ihom B).map q) (functionSpaceDiagramPoint b)).flip
    (IsPullback.of_hasPullback ((ihom A).map q) (functionSpaceDiagramPoint a)).flip
    (quasicategoryIsofibrations_post hq) (quasicategoryIsofibrations_post hq)
    pt ((pre i).naturality q)
    (categoricalEquivalences.id_mem _) (hpre S) (hpre X) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (sectionSpaceRestrictTo_fst q i w)

/-- Any full subcategory of sections maps equivalently onto its essential
image, the full subcategory spanned by objects equivalent to its images. -/
theorem isCategoricalEquivalence_toEssentialImage_sectionSpaceRestrictTo
    (hq : categoricalFibrations q) {a : A ⟶ S} {b : B ⟶ S} {i : A ⟶ B}
    (w : i ≫ b = a) (hi : IsCategoricalEquivalence i)
    (P : ObjectProperty (overMappingSpace (Over.mk b) (Over.mk q)).HomotopyCategory) :
    IsCategoricalEquivalence
      (toEssentialImage ((fullSubcategory _ P).ι ≫ sectionSpaceRestrictTo q i w)) := by
  have : InnerFibration q :=
    ((quasicategoryIsofibrations_iff q).1
      ((categoricalFibrations_iff_quasicategoryIsofibrations q).1 hq)).1
  have : (overMappingSpace (Over.mk b) (Over.mk q)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q b
  have := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q a
  have := fullSubcategory_quasicategory P
  have hr := ((SimplicialMap.isGeometricEquivalence_iff _).mp
    (isCategoricalEquivalence_sectionSpaceRestrictTo hq w hi)).1
  exact ((isFullyFaithful_fullSubcategory_ι P).comp hr).isCategoricalEquivalence_toEssentialImage

omit [S.Quasicategory] [X.Quasicategory] in
/-- A map given by precomposition with `g` is still given by precomposition
with `i ≫ g` after passing to the essential image of restriction along `i`.
This identity does not require any equivalence or fibration hypotheses. -/
theorem toEssentialImage_sectionSpaceRestrictTo_comp_fst {O T : SSet.{u}} {p : O ⟶ S} {q : X ⟶ S}
    (i : A ⟶ B) (g : B ⟶ O)
    (U : T ⟶ overMappingSpace (Over.mk p) (Over.mk q))
    (V : (overMappingSpace (Over.mk (g ≫ p)) (Over.mk q)).Subcomplex) (θ : T ⟶ V)
    (w : θ ≫ V.ι ≫ pullback.fst _ _ = U ≫ pullback.fst _ _ ≫ (pre g).app X) :
    let R := sectionSpaceRestrictTo q i (Category.assoc i g p).symm
    let F := V.ι ≫ R
    (θ ≫ toEssentialImage F) ≫ (essentialImageSubcategory F).ι ≫ pullback.fst _ _ =
      U ≫ pullback.fst _ _ ≫ (pre (i ≫ g)).app X := by
  intro R F
  simp only [Category.assoc, toEssentialImage_ι_assoc, F, R, pre_map, NatTrans.comp_app]
  erw [sectionSpaceRestrictTo_fst q i (Category.assoc i g p).symm]
  simpa only [Category.assoc] using! congrArg (fun k ↦ k ≫ (pre i).app X) w

end HigherAlgebra.Quasicategory
