module

public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Localization.ProductTests
import HigherAlgebra.Quasicategory.LocalizationHorns
import HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
-- The components of a localization unit have no public description, so their definition is
-- unfolded.
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.ReflectorUnitEdges
import HigherToposTheory.Chapter6.HypercompleteModelPresentation
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import HigherToposTheory.Chapter6.LocalizationIntersection
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# Units of localization functors

Let `X` be a quasicategory and `P` a property of its objects that is closed under isomorphisms. A
transformation from the identity of `X` to a functor with values in the full subcategory on `P` is
the unit of an adjunction if and only if its components are localization morphisms for `P`
(`isUnit_iff_forall_isLocalizationMorphism`). Two such functors are homotopic
(`areHomotopic_of_forall_isLocalizationMorphism`).

We also describe the essential image of a localization functor and the edges that it inverts after
passage to an equivalent quasicategory (`mem_arrowsInvertedBy_inverseImage_iff`,
`exists_isLocalizationMorphism_inverseImage`, `essentialImageProperty_of_map`) and in a product of
quasicategories (`isEquivalenceEdge_comp_piMap_iff`, `isLocalizationEndofunctor_piMap`,
`essentialImageProperty_piMap_iff`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

open Quasicategory

/-! ### Components -/

variable {K X : SSet.{u}}

/-- A component of a natural transformation is an equivalence if and only if its class in the
homotopy category is an isomorphism. -/
theorem isEquivalenceEdge_iff_homEdge [X.Quasicategory] {F G : K ⟶ X}
    (A : SSet.Homotopy F G) (k : K _⦋0⦌) :
    HigherToposTheory.IsEquivalenceEdge (lift (SSet.const k) (𝟙 _) ≫ A.h) ↔
      IsIso (homMk (homEdge A k)) := by
  rw [← homEdge_yoneda]
  exact ⟨isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _),
    isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm⟩

/-! ### Units of reflections -/

section

variable [X.Quasicategory] {P : ObjectProperty X.HomotopyCategory}

/-- A corestriction of a localization functor to its essential image is a reflector. -/
private theorem isQuasicategoryLeftAdjoint_of_comp_eq {Q : ObjectProperty X.HomotopyCategory}
    {L : X ⟶ X} (hL : IsLocalizationEndofunctor L) (hQ : essentialImageProperty L = Q)
    (F : X ⟶ (fullSubcategory X Q : SSet.{u})) (hF : F ≫ (fullSubcategory X Q).ι = L) :
    IsQuasicategoryLeftAdjoint F (fullSubcategory X Q).ι := by
  subst hQ
  have : F = toEssentialImage L :=
    (cancel_mono (essentialImageSubcategory L).ι).1 (hF.trans (toEssentialImage_ι L).symm)
  rw [this]
  exact ((localizationUnitCriterion L).out 1 2).1 hL

/-- A comparison of two morphisms with the same source is an isomorphism if there is one in the
other direction and both morphisms can be cancelled. -/
private theorem isIso_of_comp_eq {C : Type*} [Category* C] {x y y' : C} {e : x ⟶ y} {e' : x ⟶ y'}
    (h : Function.Injective fun s : y ⟶ y ↦ e ≫ s)
    (h' : Function.Injective fun s : y' ⟶ y' ↦ e' ≫ s) {g : y ⟶ y'} {k : y' ⟶ y}
    (hg : e ≫ g = e') (hk : e' ≫ k = e) : IsIso g :=
  ⟨k, h (by simp only [← Category.assoc, hg, hk, Category.comp_id]),
    h' (by simp only [← Category.assoc, hg, hk, Category.comp_id])⟩

/-- The inclusion of a full subcategory is bijective on maps of the homotopy category. -/
private theorem bijective_map_ι (a b : (fullSubcategory X P : SSet.{u}) _⦋0⦌) :
    Function.Bijective fun φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b ↦
      (show HomotopyCategory.mk a.val ⟶ HomotopyCategory.mk b.val from
        (mapHomotopyCategory (fullSubcategory X P).ι).map φ) := by
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  exact ff.map_bijective _ _

/-- A natural transformation from the identity to a functor `F` with values in the full subcategory
on `P` is the unit of an adjunction if and only if its components are localization morphisms. -/
theorem isUnit_iff_forall_isLocalizationMorphism [P.IsClosedUnderIsomorphisms]
    {F : X ⟶ (fullSubcategory X P : SSet.{u})}
    (α : AdjunctionUnitTransformation F (fullSubcategory X P).ι) :
    α.IsUnit ↔ ∀ x, IsLocalizationMorphism P (SSet.yonedaEquiv.symm (homEdge α x).edge) := by
  have : (fullSubcategory X P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hF (x : X _⦋0⦌) : P (HomotopyCategory.mk ((F ≫ (fullSubcategory X P).ι).app (op ⦋0⦌) x)) :=
    (mem_fullSubcategory_obj_zero P _).1 (F.app (op ⦋0⦌) x).property
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨H, h₀, h₁, hH⟩ := ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
      ⟨α, h⟩).exists_unitCylinder
    let β : AdjunctionUnitTransformation F (fullSubcategory X P).ι :=
      simplicialHomotopyOfCylinder H h₀ h₁
    have hβ : IsLocalizationMorphism P (SSet.yonedaEquiv.symm (homEdge β x).edge) := by
      refine (isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).2 ⟨?_, ?_⟩
      · rw [edgeTarget_yonedaEquiv_symm]
        exact hF x
      · rw [homEdge_yoneda]
        exact (hH x).1
    have hα : Function.Bijective fun s ↦ homMk (homEdge α x) ≫ s :=
      (Function.Bijective.of_comp_iff _
        (bijective_map_ι (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) x))).1
          (α.bijective_component_comp h x (F.app (op ⦋0⦌) x))
    obtain ⟨φ, hφ⟩ := hα.2 (homMk (homEdge β x))
    obtain ⟨ψ, hψ⟩ := (hβ.bijective_homMk_comp (hF x)).2 (homMk (homEdge α x))
    dsimp only at hφ hψ
    have : IsIso ψ := isIso_of_comp_eq (hβ.bijective_homMk_comp (hF x)).1 hα.1 hψ hφ
    exact isLocalizationMorphism_of_comp_isIso hβ this hψ
  · refine IsQuasicategoryLeftAdjoint.isUnit_of_bijective_component_comp ?_ α fun x y ↦ ?_
    · have := isLocalizationEndofunctor_of_isLocalizationMorphism (F := F ≫ _) α
        fun x ↦ by rw [LocalizationUnit.app]; exact h x
      exact isQuasicategoryLeftAdjoint_of_comp_eq this.1 this.2 F rfl
    · exact ((h x).bijective_homMk_comp ((mem_fullSubcategory_obj_zero P _).1 y.property)).comp
        (bijective_map_ι _ y)

/-- The composite of a reflector onto a full subcategory with the inclusion is a localization
functor, and its essential image is the full subcategory. -/
theorem isLocalizationEndofunctor_of_isQuasicategoryLeftAdjoint [P.IsClosedUnderIsomorphisms]
    {F : X ⟶ (fullSubcategory X P : SSet.{u})}
    (hF : IsQuasicategoryLeftAdjoint F (fullSubcategory X P).ι) :
    IsLocalizationEndofunctor (F ≫ (fullSubcategory X P).ι) ∧
      essentialImageProperty (F ≫ (fullSubcategory X P).ι) = P := by
  obtain ⟨α, hα⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hF
  exact isLocalizationEndofunctor_of_isLocalizationMorphism (F := F ≫ _) α fun x ↦ by
    rw [LocalizationUnit.app]
    exact (isUnit_iff_forall_isLocalizationMorphism α).1 hα x

/-- A localization functor has a unit whose components are localization morphisms for its essential
image. -/
theorem exists_unit_of_isLocalizationEndofunctor {L : X ⟶ X} (hL : IsLocalizationEndofunctor L) :
    ∃ α : SSet.Homotopy (𝟙 X) L, ∀ x,
      IsLocalizationMorphism (essentialImageProperty L)
        (SSet.yonedaEquiv.symm (homEdge α x).edge) := by
  obtain ⟨α, hα⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (((localizationUnitCriterion L).out 1 2).1 hL)
  let β := simplicialHomotopyOfCylinder α.h α.h₀ (α.h₁.trans (toEssentialImage_ι L))
  refine ⟨β, fun x ↦ ?_⟩
  have h := (isUnit_iff_forall_isLocalizationMorphism α).1 hα x
  rw [homEdge_yoneda] at h ⊢
  exact h

/-- Two transformations from the identity whose components are localization morphisms for the same
objects have homotopic targets. -/
theorem areHomotopic_of_forall_isLocalizationMorphism [P.IsClosedUnderIsomorphisms] {F G : X ⟶ X}
    (α : SSet.Homotopy (𝟙 X) F) (β : SSet.Homotopy (𝟙 X) G)
    (hα : ∀ x, IsLocalizationMorphism P (SSet.yonedaEquiv.symm (homEdge α x).edge))
    (hβ : ∀ x, IsLocalizationMorphism P (SSet.yonedaEquiv.symm (homEdge β x).edge)) :
    AreHomotopic F G := by
  obtain ⟨hG, hP⟩ := isLocalizationEndofunctor_of_isLocalizationMorphism (F := G) β fun x ↦ by
    rw [LocalizationUnit.app]
    exact hβ x
  let γ : SSet.Homotopy G (F ≫ G) := simplicialHomotopyOfCylinder (α.h ≫ G)
    (by rw [← Category.assoc, α.h₀, Category.id_comp]) (by rw [← Category.assoc, α.h₁])
  let δ : SSet.Homotopy F (F ≫ G) := simplicialHomotopyOfCylinder (F ▷ (Δ[1] : SSet.{u}) ≫ β.h)
    ((Category.assoc F ι₀ β.h).trans ((congrArg (F ≫ ·) β.h₀).trans (Category.comp_id F)))
    ((Category.assoc F ι₁ β.h).trans (congrArg (F ≫ ·) β.h₁))
  have hγ : AreHomotopic G (F ≫ G) :=
    SliceClassification.areHomotopic_of_homotopy γ fun x ↦ (isEquivalenceEdge_iff_homEdge γ x).1 (by
      change IsEquivalenceEdge (lift (SSet.const x) (𝟙 _) ≫ α.h ≫ G)
      rw [← Category.assoc, isEquivalenceEdge_iff_invertedBy_essentialImage hG, hP,
        ← homEdge_yoneda]
      exact ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).1 (hα x)).2)
  have hδ : AreHomotopic F (F ≫ G) :=
    SliceClassification.areHomotopic_of_homotopy δ fun x ↦ (isEquivalenceEdge_iff_homEdge δ x).1 (by
      have hx := ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).1 (hα x)).1
      rw [edgeTarget_yonedaEquiv_symm] at hx
      have h : lift (SSet.const x) (𝟙 _) ≫ δ.h =
          lift (SSet.const (F.app (op ⦋0⦌) x)) (𝟙 _) ≫ β.h := by
        change lift _ _ ≫ F ▷ _ ≫ β.h = _
        rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      rw [h]
      exact (isEquivalenceEdge_iff_homEdge β (F.app (op ⦋0⦌) x)).2
        ((hβ (F.app (op ⦋0⦌) x)).isIso_homMk_of_mem hx))
  exact hδ.trans hγ.symm

end

/-! ### Equivalences -/

section

variable {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {Φ : A ⟶ B} {M : B ⟶ B}

omit [A.Quasicategory] [B.Quasicategory] in
private theorem isFullyFaithful_of_categoricalEquivalences (hΦ : categoricalEquivalences Φ) :
    SimplicialMap.IsFullyFaithful Φ :=
  ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hΦ)).1

/-- Let `Φ : A ⟶ B` be an equivalence and `M` a localization functor on `B`. The maps of `A` that
`Φ` followed by `M` sends to equivalences are the maps inverted by the objects of `A` whose image
lies in the essential image of `M`. -/
theorem mem_arrowsInvertedBy_inverseImage_iff (hΦ : categoricalEquivalences Φ)
    (hM : IsLocalizationEndofunctor M) (k : (Δ[1] : SSet.{u}) ⟶ A) :
    k ∈ arrowsInvertedBy ((essentialImageProperty M).inverseImage (mapHomotopyCategory Φ)) ↔
      IsEquivalenceEdge ((k ≫ Φ) ≫ M) := by
  have hΦ' := isFullyFaithful_of_categoricalEquivalences hΦ
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    hΦ).isEquivalence_mapHomotopyCategory
  rw [isEquivalenceEdge_iff_invertedBy_essentialImage hM]
  constructor
  · intro h w hw
    obtain ⟨z, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory Φ)
      (HomotopyCategory.mk w)
    induction z using SSet.HomotopyCategory.rec with
    | mk z =>
      have hz := (HypercompletePresentation.isEquivalenceEdge_representedEdge_comp_iff hΦ' k z).1
        (h z ((essentialImageProperty M).prop_of_iso e.symm hw))
      exact (HypercompletePresentation.isLocal_iff {k ≫ Φ} w).1
        ((isLocal_iff_of_iso (z := Φ.app (op ⦋0⦌) z) e).1
          ((HypercompletePresentation.isLocal_iff {k ≫ Φ} _).2 fun _ hf ↦ hf ▸ hz)) _ rfl
  · intro h z hz
    exact (HypercompletePresentation.isEquivalenceEdge_representedEdge_comp_iff hΦ' k z).2 (h _ hz)

/-- Let `Φ : A ⟶ B` be an equivalence and `M` a localization functor on `B`. Every object of `A` is
the source of a localization morphism for the objects of `A` whose image lies in the essential image
of `M`. -/
theorem exists_isLocalizationMorphism_inverseImage (hΦ : categoricalEquivalences Φ)
    (hM : IsLocalizationEndofunctor M) (a : A _⦋0⦌) :
    ∃ (b : A _⦋0⦌) (e : Edge a b), IsLocalizationMorphism
      ((essentialImageProperty M).inverseImage (mapHomotopyCategory Φ))
        (SSet.yonedaEquiv.symm e.edge) := by
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    hΦ).isEquivalence_mapHomotopyCategory
  obtain ⟨α, hα⟩ := exists_unit_of_isLocalizationEndofunctor hM
  let l := homEdge α (Φ.app (op ⦋0⦌) a)
  obtain ⟨b, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory Φ)
    (HomotopyCategory.mk (M.app (op ⦋0⦌) (Φ.app (op ⦋0⦌) a)))
  induction b using SSet.HomotopyCategory.rec with
  | mk b =>
    obtain ⟨m, hm⟩ := (mapHomotopyCategory Φ).map_surjective (X := HomotopyCategory.mk a)
      (Y := HomotopyCategory.mk b) (homMk l ≫ i.inv)
    obtain ⟨e, rfl⟩ : ∃ e : Edge a b, homMk e = m :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom m
    have h : IsLocalizationMorphism (essentialImageProperty M)
        (SSet.yonedaEquiv.symm (e.map Φ).edge) :=
      isLocalizationMorphism_of_comp_isIso (hα _) (inferInstance : IsIso i.inv) hm.symm
    rw [isLocalizationMorphism_iff_mem_arrowsInvertedBy, edgeTarget_yonedaEquiv_symm] at h
    refine ⟨b, e, (isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).2 ⟨?_, ?_⟩⟩
    · rw [edgeTarget_yonedaEquiv_symm]
      exact h.1
    · rw [mem_arrowsInvertedBy_inverseImage_iff hΦ hM,
        isEquivalenceEdge_iff_invertedBy_essentialImage hM, SSet.yonedaEquiv_symm_comp]
      exact h.2

/-- Let `L` and `M` be localization functors on `A` and `B`, and let `Φ : A ⟶ B` be an equivalence
that sends the maps inverted by `L` to maps inverted by `M`. If the image of an object lies in the
essential image of `M`, then the object lies in the essential image of `L`. -/
theorem essentialImageProperty_of_map {L : A ⟶ A} (hΦ : categoricalEquivalences Φ)
    (hL : IsLocalizationEndofunctor L) (hM : IsLocalizationEndofunctor M)
    (h : ∀ k : (Δ[1] : SSet.{u}) ⟶ A, IsEquivalenceEdge (k ≫ L) → IsEquivalenceEdge ((k ≫ Φ) ≫ M))
    {a : A _⦋0⦌} (ha : essentialImageProperty M (HomotopyCategory.mk (Φ.app (op ⦋0⦌) a))) :
    essentialImageProperty L (HomotopyCategory.mk a) := by
  refine (hL.isLocal_invertedArrows_iff a).1
    ((HypercompletePresentation.isLocal_iff _ _).2 fun k hk ↦ ?_)
  rw [HypercompletePresentation.isEquivalenceEdge_representedEdge_comp_iff
    (isFullyFaithful_of_categoricalEquivalences hΦ)]
  exact (isEquivalenceEdge_iff_invertedBy_essentialImage hM _).1
    (h k ((isIso_homMk_iff_nonempty_invStruct _).2 hk)) _ ha

end

/-! ### Products -/

section

variable {J : Type u} {C : J → SSet.{u}} [∀ i, (C i).Quasicategory] {L : ∀ i, C i ⟶ C i}

/-- A product of functors sends a map to an equivalence if and only if each functor does so for the
component of the map. -/
theorem isEquivalenceEdge_comp_piMap_iff (g : (Δ[1] : SSet.{u}) ⟶ ∏ᶜ C) :
    IsEquivalenceEdge (g ≫ Limits.Pi.map L) ↔ ∀ i, IsEquivalenceEdge ((g ≫ Pi.π C i) ≫ L i) := by
  refine (isEquivalenceEdge_pi_iff _).trans (forall_congr' fun i ↦ ?_)
  rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc]

omit [∀ i, (C i).Quasicategory] in
private theorem piMap_app (x : (∏ᶜ C) _⦋0⦌) (i : J) :
    (Pi.π C i).app (op ⦋0⦌) ((Limits.Pi.map L).app (op ⦋0⦌) x) =
      (L i).app (op ⦋0⦌) ((Pi.π C i).app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (congr_app (Limits.Pi.map_π L i) (op ⦋0⦌)) x

/-- A product of localization functors is a localization functor. -/
theorem isLocalizationEndofunctor_piMap (hL : ∀ i, IsLocalizationEndofunctor (L i)) :
    IsLocalizationEndofunctor (Limits.Pi.map L) := by
  have : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors fun _ ↦ inferInstance
  choose α hα using fun i ↦ ((localizationUnitCriterion (L i)).out 1 3).1 (hL i)
  let H : (∏ᶜ C) ⊗ (Δ[1] : SSet.{u}) ⟶ ∏ᶜ C :=
    Pi.lift fun i ↦ Pi.π C i ▷ (Δ[1] : SSet.{u}) ≫ (α i).h
  have h₀ : ι₀ ≫ H = 𝟙 _ := by
    refine Limits.Pi.hom_ext _ _ fun i ↦ ?_
    rw [Category.assoc, Pi.lift_comp_π, ι₀_comp_assoc, (α i).h₀, Category.comp_id, Category.id_comp]
  have h₁ : ι₁ ≫ H = Limits.Pi.map L := by
    refine Limits.Pi.hom_ext _ _ fun i ↦ ?_
    rw [Category.assoc, Pi.lift_comp_π, ι₁_comp_assoc, (α i).h₁, Limits.Pi.map_π]
  have hH (x : (∏ᶜ C) _⦋0⦌) (i) : (lift (SSet.const x) (𝟙 _) ≫ H) ≫ Pi.π C i =
      lift (SSet.const ((Pi.π C i).app (op ⦋0⦌) x)) (𝟙 _) ≫ (α i).h := by
    rw [Category.assoc, Pi.lift_comp_π, ← Category.assoc,
      CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  let η : LocalizationUnit (Limits.Pi.map L) := simplicialHomotopyOfCylinder H h₀ h₁
  apply ((localizationUnitCriterion (Limits.Pi.map L)).out 1 3).2
  refine ⟨η, ?_⟩
  refine η.hasInvertibleWhiskerings_iff.2 fun x ↦ ⟨?_, ?_⟩
  · refine (isEquivalenceEdge_iff_homEdge η.whiskerRight x).1 ?_
    change IsEquivalenceEdge (lift (SSet.const x) (𝟙 _) ≫ H ≫ Limits.Pi.map L)
    rw [← Category.assoc, isEquivalenceEdge_comp_piMap_iff]
    intro i
    rw [hH, Category.assoc]
    exact (isEquivalenceEdge_iff_homEdge (α i).whiskerRight _).2
      ((α i).hasInvertibleWhiskerings_iff.1 (hα i) _).1
  · refine (isEquivalenceEdge_iff_homEdge η.whiskerLeft x).1 ((isEquivalenceEdge_pi_iff _).2 ?_)
    intro i
    have h : (lift (SSet.const x) (𝟙 _) ≫ η.whiskerLeft.h) ≫ Pi.π C i =
        lift (SSet.const ((Pi.π C i).app (op ⦋0⦌) x)) (𝟙 _) ≫ (α i).whiskerLeft.h := by
      change (lift _ _ ≫ Limits.Pi.map L ▷ _ ≫ H) ≫ _ = lift _ _ ≫ L i ▷ _ ≫ (α i).h
      rw [← Category.assoc (lift _ _), ← Category.assoc (lift _ _),
        CartesianMonoidalCategory.lift_whiskerRight, CartesianMonoidalCategory.lift_whiskerRight,
        SSet.const_comp, SSet.const_comp, hH, piMap_app]
    rw [h]
    exact (isEquivalenceEdge_iff_homEdge (α i).whiskerLeft _).2
      ((α i).hasInvertibleWhiskerings_iff.1 (hα i) _).2

/-- An object of a product is in the essential image of a product of functors if and only if its
components are in the essential images. -/
theorem essentialImageProperty_piMap_iff (z : (∏ᶜ C) _⦋0⦌) :
    essentialImageProperty (Limits.Pi.map L) (HomotopyCategory.mk z) ↔
      ∀ i, essentialImageProperty (L i) (HomotopyCategory.mk ((Pi.π C i).app (op ⦋0⦌) z)) := by
  constructor
  · rintro ⟨a, ⟨e⟩⟩ i
    induction a using SSet.HomotopyCategory.rec with
    | mk a =>
      have e' := (mapHomotopyCategory (Pi.π C i)).mapIso e
      refine ⟨HomotopyCategory.mk ((Pi.π C i).app (op ⦋0⦌) a), ⟨?_⟩⟩
      change HomotopyCategory.mk ((L i).app (op ⦋0⦌) ((Pi.π C i).app (op ⦋0⦌) a)) ≅ _
      rw [← piMap_app]
      exact e'
  · intro h
    have h' (i) : ∃ a : (C i) _⦋0⦌, Nonempty (HomotopyCategory.mk ((L i).app (op ⦋0⦌) a) ≅
        HomotopyCategory.mk ((Pi.π C i).app (op ⦋0⦌) z)) := by
      obtain ⟨a, ⟨e⟩⟩ := h i
      induction a using SSet.HomotopyCategory.rec with
      | mk a => exact ⟨a, ⟨e⟩⟩
    choose a ha using h'
    let x : (∏ᶜ C) _⦋0⦌ := SSet.yonedaEquiv (Pi.lift fun i ↦ SSet.yonedaEquiv.symm (a i))
    have hx (i) : (Pi.π C i).app (op ⦋0⦌) x = a i := by
      rw [← SSet.yonedaEquiv_comp, Pi.lift_comp_π, Equiv.apply_symm_apply]
    refine ⟨HomotopyCategory.mk x, AccessibleProducts.homotopyCategory_pi_iso_of_factors
      (fun _ ↦ inferInstance) (x := (Limits.Pi.map L).app (op ⦋0⦌) x) fun i ↦ ?_⟩
    rw [piMap_app, hx]
    exact ha i

end

end HigherAlgebra.Localization
