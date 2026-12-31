module

public import HigherAlgebra.DGCategory.Nerve.DegreeZeroInclusion
public import HigherAlgebra.Stable.ProjectiveHeartFunctors
import HigherAlgebra.DGCategory.Nerve.DerivedHeartFunctor
import HigherAlgebra.Limits.FiniteColimitsOfRealizations
import HigherAlgebra.Limits.HomotopyCategoryCoproducts
import HigherAlgebra.Preadditive.FullyFaithful
import HigherAlgebra.Projective.ProjectiveRestriction
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.FunctorHomotopyCategories
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.HeartAbelian
import HigherAlgebra.Stable.HeartNerve
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AccessibleFunctorPresentations
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# The universal property of the derived quasicategory

Let `A` be an abelian category with enough projective objects, and let `M` be the nerve of the
complexes of projective objects of `A` that vanish in low degrees. Let `C` be a stable quasicategory
with a t-structure. We consider the right t-exact functors `F` from `M` to `C` that send the objects
of the heart with projective homology to the heart. On the heart of `M`, which is equivalent to `A`,
such a functor followed by the truncation to `C≤0` gives a right exact functor from `A` to the heart
of `C`.

We prove that this defines a functor `T` to the category of right exact functors, and that `T` is
unique up to isomorphism. We also prove that `T` gives an equivalence of quasicategories, if every
functor from the projective objects to `C≥0` that preserves finite coproducts extends to a right
t-exact functor in an essentially unique way. For this we compare both sides with functors on the
projective objects: a right exact functor on `A` is determined by its values on projective objects,
and these are in the heart of `C`, where the truncation changes nothing.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Homology HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HomologicalComplex (homologyMap)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.Stable

/-- The inclusion of the heart preserves finite coproducts. -/
private theorem IsTStructure.preservesFiniteCoproducts_heart {C : SSet.{u}} [C.Quasicategory]
    {P Q : ObjectProperty C.HomotopyCategory} (hC : IsStable C) (h : IsTStructure P Q) :
    PreservesFiniteCoproducts (mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι) := by
  obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  obtain ⟨_⟩ := h.nonempty_abelian_heart hC
  have := additive_of_fullyFaithful (mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι)
  exact ⟨fun n ↦ preservesCoproductsOfShape_of_preservesBiproductsOfShape _⟩

end HigherAlgebra.Stable

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughProjectives A]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}
  {H : M.toSSet.HomotopyCategory ⥤ A}
  {C : SSet.{max u v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {τ : C ⟶ (fullSubcategory C Q : SSet.{max u v})}

variable (H P Q) in
/-- The class of the right t-exact functors from the derived quasicategory of `A` to `C` that send
the objects of the heart with projective homology to the heart. -/
@[expose] def derivedFunctors : ObjectProperty ((ihom M.toSSet).obj C).HomotopyCategory := fun X ↦
  let F := (SSet.functionSpaceVertexEquiv M.toSSet C).symm (SSet.HomotopyCategory.objEquiv X)
  (IsExact F ∧ ∀ X, M.connective X → P ((mapHomotopyCategory F).obj X)) ∧
    ∀ Y, (M.connective ⊓ M.coconnective) Y → Projective (H.obj Y) →
      (P ⊓ Q) ((mapHomotopyCategory F).obj Y)

/-- A functor `T` from the class `derivedFunctors` to the right exact functors is determined by
truncation if `T F` is given by the functor `F` on the heart, followed by the truncation to
`C≤0`. -/
@[expose] def IsDeterminedByTruncation (H : M.toSSet.HomotopyCategory ⥤ A)
    (τ : C ⟶ (fullSubcategory C Q : SSet.{max u v}))
    (T : (fullSubcategory _ (derivedFunctors H P Q) : SSet.{max u v}).HomotopyCategory ⥤
      (A ⥤ᵣ (fullSubcategory C (P ⊓ Q) : SSet.{max u v}).HomotopyCategory)) : Prop :=
  Nonempty (restrictAlong (derivedFunctors H P Q)
      (mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι)
        (mapHomotopyCategory (τ ≫ (fullSubcategory C Q).ι)) ≅
    T ⋙ RightExactFunctor.forget _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (mapHomotopyCategory
      (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙ H) ⋙
        (Functor.whiskeringRight _ _ _).obj (mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι))

omit [EnoughProjectives A] [C.Quasicategory] in
/-- The membership of a functor in the class `derivedFunctors`. -/
theorem derivedFunctors_functorHomotopyObj {F : M.toSSet ⟶ C} :
    derivedFunctors H P Q (functorHomotopyObj F) ↔
      (IsExact F ∧ ∀ X, M.connective X → P ((mapHomotopyCategory F).obj X)) ∧
        ∀ Y, (M.connective ⊓ M.coconnective) Y → Projective (H.obj Y) →
          (P ⊓ Q) ((mapHomotopyCategory F).obj Y) := by
  rw [derivedFunctors, functorHomotopyObj]
  exact Iff.of_eq (congrArg (fun F : M.toSSet ⟶ C ↦
    (IsExact F ∧ ∀ X, M.connective X → P ((mapHomotopyCategory F).obj X)) ∧
      ∀ Y, (M.connective ⊓ M.coconnective) Y → Projective (H.obj Y) →
        (P ⊓ Q) ((mapHomotopyCategory F).obj Y))
    ((SSet.functionSpaceVertexEquiv M.toSSet C).symm_apply_apply F))

/-- There is a functor that is determined by truncation, and it is unique up to isomorphism. -/
theorem exists_isDeterminedByTruncation (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y),
      ComposableArrows.mk₁ (H.map (homMk t)) =
        ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
    (hC : IsStable C) (h : IsTStructure P Q)
    (hsep : ∀ x : C _⦋0⦌, (∀ n, shift P n (SSet.HomotopyCategory.mk x)) →
      LeanFormalizations.Quasicategories.IsZero C x)
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι) :
    (∃ T, IsDeterminedByTruncation (P := P) H τ T) ∧
      ∀ T T', IsDeterminedByTruncation (P := P) H τ T → IsDeterminedByTruncation (P := P) H τ T' →
        Nonempty (T ≅ T') := by
  have : (mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙
    H).IsEquivalence := isEquivalence_heart_homology hH
  let W := RightExactFunctor.forget A
      (fullSubcategory C (P ⊓ Q) : SSet.{max u v}).HomotopyCategory ⋙
    (Functor.whiskeringLeft _ _ _).obj (mapHomotopyCategory
      (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙ H) ⋙
        (Functor.whiskeringRight _ _ _).obj (mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι)
  have hW : W.Full ∧ W.Faithful := ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := hW
  refine ⟨⟨Functor.essImage.liftFunctor _ W fun X ↦ ?_,
    ⟨(Functor.essImage.liftFunctorCompIso _ W _).symm⟩⟩, fun T T' ⟨i⟩ ⟨i'⟩ ↦
      ⟨Functor.fullyFaithfulCancelRight W (i.symm ≪≫ i')⟩⟩
  obtain ⟨F, hF⟩ := exists_functorHomotopyObj_eq
    ((mapHomotopyCategory (fullSubcategory _ (derivedFunctors H P Q)).ι).obj X)
  obtain ⟨i⟩ := nonempty_restrictAlong_obj_iso
    (k := mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι)
    (θ := mapHomotopyCategory (τ ≫ (fullSubcategory C Q).ι)) hF.symm
  have hF' := derivedFunctors_functorHomotopyObj.1
    (hF ▸ mapHomotopyCategory_fullSubcategory_ι_obj_mem X)
  obtain ⟨⟨f, hf⟩, -, h₃⟩ := leftTExact_criterion hH hC h hsep hτ hF'.1.1 hF'.1.2 hF'.2
  obtain ⟨a⟩ := id hf
  exact ⟨⟨f, (h₃ f hf).1⟩, ⟨(i ≪≫ eqToIso (by
    simp only [mapHomotopyCategory_comp_eq_comp]) ≪≫ a).symm⟩⟩

/-- **The universal property of the derived quasicategory.** Suppose that restriction along the
inclusion `j` in degree zero gives an equivalence `θ` from the right t-exact functors to the
functors from the projective objects of `A` to `C≥0` that preserve finite coproducts. Then every
functor `T` that is determined by truncation gives an equivalence from the right t-exact functors
that send the projective objects to the heart, to the nerve of the category of right exact functors
from `A` to the heart of `C`. -/
theorem IsDeterminedByTruncation.categoricalEquivalences
    (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y), ComposableArrows.mk₁ (H.map (homMk t)) =
      ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
    (hC : IsStable C) (h : IsTStructure P Q)
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι)
    {j : CategoryTheory.nerve (isProjective A).FullSubcategory ⟶ M.toSSet}
    (hj : M.IsDegreeZeroInclusion j) {V : ObjectProperty ((ihom M.toSSet).obj C).HomotopyCategory}
    (hV : ∀ F, V (functorHomotopyObj F) ↔
      IsExact F ∧ ∀ X, M.connective X → P ((mapHomotopyCategory F).obj X))
    {W : ObjectProperty ((ihom (CategoryTheory.nerve (isProjective A).FullSubcategory)).obj
      (fullSubcategory C P : SSet.{max u v})).HomotopyCategory}
    (hW : ∀ g, (∀ (J : Type (max u v)) [Finite J] (c : simplicialJoin (CategoryTheory.nerve
      (Discrete J)) (Δ[0] : SSet.{max u v}) ⟶
        CategoryTheory.nerve (isProjective A).FullSubcategory),
        IsColimitDiagram c → IsColimitDiagram (c ≫ g)) → W (functorHomotopyObj g))
    {θ : (fullSubcategory _ V : SSet.{max u v}) ⟶ (fullSubcategory _ W : SSet.{max u v})}
    (hθ : θ ≫ (fullSubcategory _ W).ι ≫ (ihom _).map (fullSubcategory C P).ι =
      (fullSubcategory _ V).ι ≫ (pre j).app C)
    (hθ' : SSet.categoricalEquivalences θ)
    {T : (fullSubcategory _ (derivedFunctors H P Q) : SSet.{max u v}).HomotopyCategory ⥤
      (A ⥤ᵣ (fullSubcategory C (P ⊓ Q) : SSet.{max u v}).HomotopyCategory)}
    (hT : IsDeterminedByTruncation H τ T) :
    SSet.categoricalEquivalences (homotopyCategoryNerveComparison
      (fullSubcategory _ (derivedFunctors H P Q) : SSet.{max u v}) ≫ nerveMap T) := by
  have := h.1
  have := h.2.1
  have : (mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙
    H).IsEquivalence := isEquivalence_heart_homology hH
  obtain ⟨_⟩ := h.nonempty_abelian_heart hC
  obtain ⟨a⟩ := hj.nonempty_homology_iso hH
  obtain ⟨t⟩ := (areHomotopic_ι_comp_leftAdjoint (inf_le_right : P ⊓ Q ≤ Q)
    hτ).nonempty_mapHomotopyCategory_iso
  rw [categoricalEquivalences_nerveComparison_comp_nerveMap_iff, homotopyCategoryNerveComparison_eq]
  refine ProjectiveObjects.isEquivalence_of_restriction_projective (V := V) hj.mem_heart a
    (h.categoricalEquivalences_nerveAdjunction_unit hC)
      (eqToIso (mapHomotopyCategory_comp_eq_comp _ _).symm ≪≫ t) ?_
        (fun F ↦ derivedFunctors_functorHomotopyObj.trans (and_congr_left' (hV F).symm))
          (fun g hg ↦ ?_) hT
  · rw [← hθ]
    exact SimplicialMap.IsFullyFaithful.comp
      (HigherToposTheory.categoricalEquivalences.fullyFaithful hθ')
        (SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _)
          (FunctorAccessibility.isFullyFaithful_ihom_map_fullSubcategory _ _ P))
  · -- `g` preserves finite coproducts as a functor to `C`, and hence as a functor to `C≥0`
    have hg' (x) : P ((mapHomotopyCategory (g ≫ (fullSubcategory C (P ⊓ Q)).ι)).obj x) := by
      rw [mapHomotopyCategory_comp_eq_comp]
      exact (mapHomotopyCategory_fullSubcategory_ι_obj_mem (P := P ⊓ Q)
        ((mapHomotopyCategory g).obj x)).1
    obtain ⟨g', hg'⟩ := exists_comp_fullSubcategory_ι_eq _ hg'
    have hι := h.preservesFiniteCoproducts_heart hC
    have : PreservesFiniteCoproducts
        (mapHomotopyCategory (g ≫ (fullSubcategory C (P ⊓ Q)).ι)) := by
      rw [mapHomotopyCategory_comp_eq_comp]
      exact ⟨fun n ↦ inferInstance⟩
    have hy : W (functorHomotopyObj g') := hW g' fun J _ c hc ↦
      isColimitDiagram_of_fullSubcategory P _ (by
        rw [Category.assoc, hg']
        exact HigherAlgebra.Limits.preservesColimitsOfShape_discrete_of_homotopyCategory
          (hC.admitsFiniteColimits _) _ hc)
    obtain ⟨Y, hY⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq hy
    have : (mapHomotopyCategory θ).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hθ'
    obtain ⟨F, hF⟩ := exists_functorHomotopyObj_eq
      ((mapHomotopyCategory (fullSubcategory _ V).ι).obj ((mapHomotopyCategory θ).objPreimage Y))
    refine ⟨F, hF ▸ mapHomotopyCategory_fullSubcategory_ι_obj_mem _,
      (areHomotopic_iff_nonempty_iso _ _).2 ⟨?_⟩⟩
    let G := mapHomotopyCategory ((fullSubcategory _ W).ι ≫ (ihom _).map (fullSubcategory C P).ι)
    refine eqToIso ?_ ≪≫ G.mapIso ((mapHomotopyCategory θ).objObjPreimageIso Y) ≪≫ eqToIso ?_
    · refine (functorHomotopyObj_pre _ _).symm.trans ?_
      rw [hF]
      have e := congrArg mapHomotopyCategory hθ
      simp only [mapHomotopyCategory_comp_eq_comp] at e
      simp only [G, mapHomotopyCategory_comp_eq_comp]
      exact (Functor.congr_obj e _).symm
    · simp only [G, mapHomotopyCategory_comp_eq_comp, Functor.comp_obj]
      rw [hY]
      exact (functorHomotopyObj_post _ _).trans (congrArg functorHomotopyObj hg')

omit [C.Quasicategory] in
/-- Let `j` be a functor from `A` to the heart that is inverse to homology in degree zero. If a
functor that is determined by truncation gives an equivalence, then `j` has the universal property
for functors to `C`. -/
theorem IsDeterminedByTruncation.hasUniversalRestriction
    (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y), ComposableArrows.mk₁ (H.map (homMk t)) =
      ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
    (h : IsTStructure P Q)
    {T : (fullSubcategory _ (derivedFunctors H P Q) : SSet.{max u v}).HomotopyCategory ⥤
      (A ⥤ᵣ (fullSubcategory C (P ⊓ Q) : SSet.{max u v}).HomotopyCategory)}
    (hT : IsDeterminedByTruncation H τ T)
    (hT' : SSet.categoricalEquivalences (homotopyCategoryNerveComparison
      (fullSubcategory _ (derivedFunctors H P Q) : SSet.{max u v}) ≫ nerveMap T))
    {j : A ⥤ (fullSubcategory M.toSSet
      (M.connective ⊓ M.coconnective) : SSet.{max u v}).HomotopyCategory}
    (hj : Nonempty (j ⋙ mapHomotopyCategory
      (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙ H ≅ 𝟭 A)) :
    HasUniversalRestriction M.connective M.coconnective P Q j τ := by
  have := h.1
  have := h.2.1
  have : (mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙
    H).IsEquivalence := isEquivalence_heart_homology hH
  obtain ⟨a⟩ := hj
  have e : projectiveHeartFunctors M.connective M.coconnective P Q j = derivedFunctors H P Q := by
    ext X
    obtain ⟨F, rfl⟩ := exists_functorHomotopyObj_eq X
    rw [projectiveHeartFunctors_functorHomotopyObj, derivedFunctors_functorHomotopyObj]
    refine and_congr_right' ⟨fun hF Y hY hp ↦ ?_, fun hF b hb ↦ ?_⟩
    · obtain ⟨Y, rfl⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq hY
      have := hF _ hp
      rw [mapHomotopyCategory_comp_eq_comp] at this
      exact (P ⊓ Q).prop_of_iso ((mapHomotopyCategory (fullSubcategory M.toSSet _).ι ⋙
        mapHomotopyCategory F).mapIso ((mapHomotopyCategory (fullSubcategory M.toSSet
          (M.connective ⊓ M.coconnective)).ι ⋙ H).preimageIso (a.app _))) this
    · rw [mapHomotopyCategory_comp_eq_comp]
      exact hF _ (mapHomotopyCategory_fullSubcategory_ι_obj_mem _) (.of_iso (a.app b).symm hb)
  obtain ⟨i⟩ := hT
  rw [HasUniversalRestriction, e]
  exact ⟨T, ⟨Functor.isoWhiskerRight i ((Functor.whiskeringLeft _ _ _).obj j) ≪≫
    Functor.isoWhiskerLeft (T ⋙ RightExactFunctor.forget _ _)
      (Functor.isoWhiskerRight ((Functor.whiskeringLeft _ _ _).mapIso a)
        ((Functor.whiskeringRight _ _ _).obj
          (mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι)))⟩, hT'⟩

end HigherAlgebra.DGCategory.NerveModel
