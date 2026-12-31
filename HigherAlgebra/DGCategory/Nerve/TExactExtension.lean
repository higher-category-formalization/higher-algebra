module

public import HigherAlgebra.DGCategory.Nerve.UniversalProperty
public import HigherAlgebra.Stable.LeftCompletionFunctor
public import HigherAlgebra.Stable.TExactFunctorCategory
import HigherAlgebra.CategoryTheory.UniqueUpToIso
import HigherAlgebra.DGCategory.Nerve.DerivedHeartFunctor
import HigherAlgebra.DGCategory.Nerve.DerivedUniversalProperty
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.FunctorHomotopyCategories
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.SeparatedTStructure
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter6.HypercompleteModelPresentation
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# Extension of functors from the heart to the derived quasicategory

Let `A` be an abelian category with enough projective objects and let `M` be the nerve of the
bounded below complexes of projective objects of `A`. Let `C` be a stable quasicategory with a left
complete t-structure.

We show that a t-exact functor from `M` to `C` is determined by its restriction to the heart: the
quasicategory of t-exact functors is equivalent to an ordinary category, and restriction to the
heart is fully faithful. Every exact functor from `A` to the heart of `C` is the restriction of a
t-exact functor. So the extension of an exact functor exists and is unique up to a unique
isomorphism.

A t-exact functor sends the heart to `C≤0`, so the truncation to `C≤0` does not change its
restriction to the heart. This gives the comparison with the right t-exact functors that send the
projective objects to the heart, which correspond to the right exact functors on `A`. The existence
uses that a right t-exact functor is t-exact if the functor it induces on `A` is exact.

## Main results

* `HigherAlgebra.DGCategory.NerveModel.restrictToHeart`
* `HigherAlgebra.DGCategory.NerveModel.full_faithful_restrictToHeart`
* `HigherAlgebra.DGCategory.NerveModel.existsUnique_restrictToHeart_iso`
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.HypercompletePresentation (isFullyFaithful_of_comp)
open HigherAlgebra.Homology HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HomologicalComplex (homologyMap)
open SSet (Edge mapHomotopyCategory homotopyCategoryFunctionSpaceComparison)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

/-- Let `N` be a fully faithful functor and let `θ` be a functor that does not change the objects in
the image of `N`. If all values of `R` are functors to the essential image of `N`, then composition
with `θ` does not change `R`. -/
private theorem nonempty_iso_comp_whiskeringRight {X Y E B : Type*} [Category* X] [Category* Y]
    [Category* E] [Category* B] {N : E ⥤ B} [N.Full] [N.Faithful] {θ : B ⥤ B} (t : N ⋙ θ ≅ N)
    (R : X ⥤ Y ⥤ B) (hR : ∀ x y, N.essImage ((R.obj x).obj y)) :
    Nonempty (R ⋙ (Functor.whiskeringRight Y B B).obj θ ≅ R) := by
  let V := (Functor.whiskeringRight Y E B).obj N
  let R' : X ⥤ Y ⥤ E := Functor.essImage.liftFunctor R V fun x ↦
    ⟨Functor.essImage.liftFunctor (R.obj x) N (hR x),
      ⟨Functor.essImage.liftFunctorCompIso (R.obj x) N (hR x)⟩⟩
  let i : R' ⋙ V ≅ R := Functor.essImage.liftFunctorCompIso R V _
  exact ⟨Functor.isoWhiskerRight i.symm _ ≪≫
    Functor.isoWhiskerLeft R' ((Functor.whiskeringRight Y E B).mapIso t) ≪≫ i⟩

variable {A : Type u} [Category.{v} A] [Abelian A]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}
  {H : M.toSSet.HomotopyCategory ⥤ A}
  {C : SSet.{max u v}} {P Q : ObjectProperty C.HomotopyCategory}
  {τ : C ⟶ (fullSubcategory C Q : SSet.{max u v})}

variable (M P Q) in
/-- The functor that restricts a t-exact functor on the derived quasicategory of `A` to the
heart. -/
noncomputable abbrev restrictToHeart :
    (tExactFunctors M.connective M.coconnective P Q : SSet.{max u v}).HomotopyCategory ⥤
      (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective) :
        SSet.{max u v}).HomotopyCategory ⥤ C.HomotopyCategory :=
  mapHomotopyCategory (tExactFunctors M.connective M.coconnective P Q).ι ⋙
    homotopyCategoryFunctionSpaceComparison M.toSSet C ⋙
      (Functor.whiskeringLeft _ _ _).obj (mapHomotopyCategory
        (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι)

/-- An object of the homotopy category of t-exact functors is given by a t-exact functor `F`. Its
restriction to the heart is the functor on homotopy categories given by `F`. -/
theorem exists_isTExact_restrictToHeart_iso
    (X : (tExactFunctors M.connective M.coconnective P Q : SSet.{max u v}).HomotopyCategory) :
    ∃ F : M.toSSet ⟶ C, functorHomotopyObj F =
        (mapHomotopyCategory (tExactFunctors M.connective M.coconnective P Q).ι).obj X ∧
      IsTExact M.connective M.coconnective P Q F ∧
        Nonempty ((restrictToHeart M P Q).obj X ≅ mapHomotopyCategory (fullSubcategory M.toSSet
          (M.connective ⊓ M.coconnective)).ι ⋙ mapHomotopyCategory F) := by
  obtain ⟨F, hF⟩ := exists_functorHomotopyObj_eq
    ((mapHomotopyCategory (tExactFunctors M.connective M.coconnective P Q).ι).obj X)
  refine ⟨F, hF, ?_, ?_⟩
  · have h : IsTExact M.connective M.coconnective P Q
        ((SSet.functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv
          ((mapHomotopyCategory (tExactFunctors _ _ P Q).ι).obj X))) :=
      mapHomotopyCategory_fullSubcategory_ι_obj_mem X
    rw [← hF] at h
    exact (SSet.functionSpaceVertexEquiv M.toSSet C).symm_apply_apply F ▸ h
  · obtain ⟨i⟩ := nonempty_functionSpaceComparison_obj_iso F
    exact ⟨((Functor.whiskeringLeft _ _ _).obj _).mapIso
      ((homotopyCategoryFunctionSpaceComparison M.toSSet C).mapIso (eqToIso hF.symm) ≪≫ i)⟩

variable {T : (fullSubcategory _ (derivedFunctors H P Q) : SSet.{max u v}).HomotopyCategory ⥤
    (A ⥤ᵣ (fullSubcategory C (P ⊓ Q) : SSet.{max u v}).HomotopyCategory)}

variable (H P Q) in
/-- The t-exact functors are in the class `derivedFunctors`. -/
private theorem tExactFunctors_le :
    tExactFunctors M.connective M.coconnective P Q ≤ fullSubcategory _ (derivedFunctors H P Q) :=
  fun _ _ hs v ↦
    have h : IsTExact M.connective M.coconnective P Q _ := hs v
    ⟨⟨h.1, fun X ↦ (h.2 X).1⟩, fun Y hY _ ↦ ⟨(h.2 Y).1 hY.1, (h.2 Y).2 hY.2⟩⟩

variable [C.Quasicategory]

/-- The truncation to `C≤0` does not change the restriction of a t-exact functor to the heart. -/
private theorem nonempty_restrictToHeart_comp_iso
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι) :
    Nonempty (restrictToHeart M P Q ⋙ (Functor.whiskeringRight _ _ _).obj
      (mapHomotopyCategory (τ ≫ (fullSubcategory C Q).ι)) ≅ restrictToHeart M P Q) := by
  obtain ⟨t⟩ := (areHomotopic_ι_comp_leftAdjoint le_rfl hτ).nonempty_mapHomotopyCategory_iso
  rw [mapHomotopyCategory_comp_eq_comp] at t
  refine nonempty_iso_comp_whiskeringRight t _ fun X Y ↦ ?_
  obtain ⟨F, -, hF, ⟨i⟩⟩ := exists_isTExact_restrictToHeart_iso X
  obtain ⟨Z, hZ⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq
    ((hF.2 _).2 (mapHomotopyCategory_fullSubcategory_ι_obj_mem Y).2)
  exact ⟨Z, ⟨eqToIso hZ ≪≫ (i.app Y).symm⟩⟩

/-- The functor from right exact functors on `A` to functors on the heart. -/
private noncomputable abbrev extendToHeart (H : M.toSSet.HomotopyCategory ⥤ A)
    (P Q : ObjectProperty C.HomotopyCategory) :
    (A ⥤ᵣ (fullSubcategory C (P ⊓ Q) : SSet.{max u v}).HomotopyCategory) ⥤
      (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective) :
        SSet.{max u v}).HomotopyCategory ⥤ C.HomotopyCategory :=
  RightExactFunctor.forget _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (mapHomotopyCategory
      (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙ H) ⋙
        (Functor.whiskeringRight _ _ _).obj (mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι)

/-- The restriction of t-exact functors to the heart is given by `T`. -/
private theorem IsDeterminedByTruncation.nonempty_restrictToHeart_iso
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι)
    (hT : IsDeterminedByTruncation H τ T) :
    Nonempty (restrictToHeart M P Q ≅
      mapHomotopyCategory (SSet.Subcomplex.homOfLE (tExactFunctors_le H P Q)) ⋙ T ⋙
        extendToHeart H P Q) := by
  obtain ⟨t⟩ := nonempty_restrictToHeart_comp_iso (M := M) (P := P) hτ
  obtain ⟨i⟩ := hT
  refine ⟨t.symm ≪≫ eqToIso ?_ ≪≫ Functor.isoWhiskerLeft _ i⟩
  rw [restrictToHeart, ← SSet.Subcomplex.homOfLE_ι (tExactFunctors_le H P Q),
    mapHomotopyCategory_comp_eq_comp]
  rfl

private theorem isFullyFaithful_homOfLE : SimplicialMap.IsFullyFaithful
    (SSet.Subcomplex.homOfLE (tExactFunctors_le (M := M) H P Q)) :=
  isFullyFaithful_of_comp (isFullyFaithful_fullSubcategory_ι _)
    ((SSet.Subcomplex.homOfLE_ι _).symm ▸ isFullyFaithful_fullSubcategory_ι _)

variable [EnoughProjectives A] (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y),
    ComposableArrows.mk₁ (H.map (homMk t)) =
      ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
  (hC : IsStable C) (h : IsTStructure P Q) (hQ : IsLeftComplete Q)

include hH hC h hQ

/-- The right t-exact functors that send the projective objects to the heart are equivalent to the
right exact functors from `A` to the heart. -/
private theorem exists_comparison :
    ∃ (τ : C ⟶ (fullSubcategory C Q : SSet.{max u v}))
      (T : (fullSubcategory _ (derivedFunctors H P Q) : SSet.{max u v}).HomotopyCategory ⥤
        (A ⥤ᵣ (fullSubcategory C (P ⊓ Q) : SSet.{max u v}).HomotopyCategory)),
      IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι ∧ IsDeterminedByTruncation H τ T ∧
        SSet.categoricalEquivalences (homotopyCategoryNerveComparison
          (fullSubcategory _ (derivedFunctors H P Q) : SSet.{max u v})) ∧ T.IsEquivalence := by
  obtain ⟨τ, hτ⟩ := (h.isTruncationPair_right hC).isReflectiveSubcategory hC
  obtain ⟨⟨T, hT⟩, -⟩ := exists_isDeterminedByTruncation_of_isLeftComplete hH hC h hQ hτ
  exact ⟨τ, T, hτ, hT, (categoricalEquivalences_nerveComparison_comp_nerveMap_iff T).1
    (hT.categoricalEquivalences_of_isLeftComplete hH hC h hQ hτ)⟩

/-- The quasicategory of t-exact functors is equivalent to the nerve of its homotopy category. -/
theorem categoricalEquivalences_tExactFunctors :
    SSet.categoricalEquivalences (homotopyCategoryNerveComparison
      (tExactFunctors M.connective M.coconnective P Q : SSet.{max u v})) := by
  obtain ⟨-, -, -, -, hT, -⟩ := exists_comparison hH hC h hQ
  rw [homotopyCategoryNerveComparison_eq]
  exact categoricalEquivalences_nerveAdjunction_unit_of_isFullyFaithful
    (isFullyFaithful_homOfLE (H := H)) (homotopyCategoryNerveComparison_eq _ ▸ hT)

/-- The restriction of t-exact functors to the heart is fully faithful. -/
theorem full_faithful_restrictToHeart :
    (restrictToHeart M P Q).Full ∧ (restrictToHeart M P Q).Faithful := by
  have := isEquivalence_heart_homology hH
  obtain ⟨τ, T, hτ, hT, -, _⟩ := exists_comparison hH hC h hQ
  obtain ⟨hJ⟩ := (isFullyFaithful_homOfLE (M := M) (H := H) (P := P) (Q := Q)).ordinary
  have := hJ.full
  have := hJ.faithful
  have hW : (extendToHeart H P Q).Full ∧ (extendToHeart H P Q).Faithful :=
    ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := hW
  obtain ⟨i⟩ := hT.nonempty_restrictToHeart_iso hτ
  exact ⟨.of_iso i.symm, .of_iso i.symm⟩

/-- **Extension of exact functors.** Every exact functor `f` from `A` to the heart of `C` extends to
a t-exact functor on the derived quasicategory of `A`, and the extension is unique up to a unique
isomorphism that is compatible with `f`. -/
theorem existsUnique_restrictToHeart_iso
    (f : A ⥤ (fullSubcategory C (P ⊓ Q) : SSet.{max u v}).HomotopyCategory)
    [PreservesFiniteLimits f] [PreservesFiniteColimits f] :
    let g := mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙
      H ⋙ f ⋙ mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι
    (∃ F, Nonempty ((restrictToHeart M P Q).obj F ≅ g)) ∧
      ∀ F F' (α : (restrictToHeart M P Q).obj F ≅ g) (α' : (restrictToHeart M P Q).obj F' ≅ g),
        ∃! β : F ≅ F', (restrictToHeart M P Q).map β.hom ≫ α'.hom = α.hom := by
  intro g
  refine ⟨?_, fun F F' α α' ↦ ?_⟩
  · obtain ⟨τ, T, hτ, hT, -, _⟩ := exists_comparison hH hC h hQ
    obtain ⟨θ, ⟨η, hη⟩, hθ⟩ := hQ
    have hsep (x : C _⦋0⦌) (hx : ∀ n, shift P n (SSet.HomotopyCategory.mk x)) :=
      h.isZero_of_forall_shift hC hθ η (v := Nerve.intVertex)
        (fun k ↦ ⟨(k.obj 0).down, ComposableArrows.ext₀ rfl⟩) hη hx
    obtain ⟨t⟩ := nonempty_restrictToHeart_comp_iso (M := M) (P := P) hτ
    obtain ⟨i⟩ := hT
    -- The right exact functor `f` gives a right t-exact functor `F`, which is t-exact.
    let X := T.objPreimage ⟨f, ‹_›⟩
    let e : (extendToHeart H P Q).obj (T.obj X) ≅ g :=
      (extendToHeart H P Q).mapIso (T.objObjPreimageIso _)
    obtain ⟨F, hF⟩ := exists_functorHomotopyObj_eq
      ((mapHomotopyCategory (fullSubcategory _ (derivedFunctors H P Q)).ι).obj X)
    obtain ⟨j⟩ := nonempty_restrictAlong_obj_iso
      (k := mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι)
      (θ := mapHomotopyCategory (τ ≫ (fullSubcategory C Q).ι)) hF.symm
    have hF' := derivedFunctors_functorHomotopyObj.1
      (hF ▸ mapHomotopyCategory_fullSubcategory_ι_obj_mem X)
    have hf := ((leftTExact_criterion hH hC h hsep hτ hF'.1.1 hF'.1.2 hF'.2).2.2 f ⟨eqToIso (by
      simp only [mapHomotopyCategory_comp_eq_comp]) ≪≫ j.symm ≪≫ i.app X ≪≫ e⟩).2
    have hf' : (IsExact F ∧ ∀ X, M.coconnective X → Q ((mapHomotopyCategory F).obj X)) ↔
      PreservesFiniteLimits f ∧ PreservesFiniteColimits f := hf.out 1 3
    have hF₀ : IsTExact M.connective M.coconnective P Q F :=
      ⟨hF'.1.1, fun Y ↦ ⟨hF'.1.2 Y, (hf'.2 ⟨‹_›, ‹_›⟩).2 Y⟩⟩
    obtain ⟨Y, hY⟩ : ∃ Y, (mapHomotopyCategory
        (tExactFunctors M.connective M.coconnective P Q).ι).obj Y = functorHomotopyObj F :=
      exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq
        ((SSet.functionSpaceVertexEquiv M.toSSet C).symm_apply_apply F ▸ hF₀)
    let r := homotopyCategoryFunctionSpaceComparison M.toSSet C ⋙
      (Functor.whiskeringLeft _ _ _).obj (mapHomotopyCategory
        (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι) ⋙
          (Functor.whiskeringRight _ _ _).obj (mapHomotopyCategory (τ ≫ (fullSubcategory C Q).ι))
    exact ⟨Y, ⟨t.symm.app Y ≪≫ r.mapIso (eqToIso (hY.trans hF)) ≪≫ i.app X ≪≫ e⟩⟩
  · obtain ⟨_, _⟩ := full_faithful_restrictToHeart hH hC h hQ
    exact (existsUnique_iso_of_iso_comp (T := 𝟭 _) (Iso.refl (restrictToHeart M P Q)) α).2 F F' α α'

end HigherAlgebra.DGCategory.NerveModel
