module

public import HigherToposTheory.Chapter5.SubcategoryLimitClosureComplete
import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import HigherToposTheory.Chapter5.PresentableJoyalPullbacks
import HigherToposTheory.Chapter5.CompactlyGeneratedEquivalence
import HigherToposTheory.Chapter7.CoproductHomotopyDimension

/-!
# Limits of essentially small quasicategories

We work in the quasicategory of quasicategories of some universe. The essentially small ones, which
are those that are equivalent to a quasicategory of a smaller universe, are closed under small
products and under homotopy pullbacks. These are the two conditions that
`HigherToposTheory.SubcategoryLimitClosureComplete` needs for closure under all small limits.

For products we multiply the given equivalences. For a homotopy pullback we first replace the
corner of the cospan by a small quasicategory, which does not change the pullback. Then the two
other corners have small models over it. The homotopy pullback of the small models can be formed in
the smaller universe, and it is equivalent to the given one.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite HigherToposTheory SSet
open HigherToposTheory.CompactlyGeneratedEquivalence
  (isEssentiallySmallQuasicategory_of_categoricalEquivalences)
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open HigherToposTheory.SubcategoryLimitClosureComplete
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherAlgebra.Quasicategory

/-- A product of categorical equivalences between quasicategories is a categorical equivalence. -/
theorem categoricalEquivalences_piMap {ι : Type u} {X Y : ι → SSet.{u}}
    (hX : ∀ i, (X i).Quasicategory) (hY : ∀ i, (Y i).Quasicategory) (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, categoricalEquivalences (f i)) : categoricalEquivalences (Limits.Pi.map f) := by
  have := quasicategory_pi_of_factors hX
  have := quasicategory_pi_of_factors hY
  choose g hfg hgf using fun i => (categoricalEquivalences_iff_exists_inverse (f i)).1 (hf i)
  refine (categoricalEquivalences_iff_exists_inverse _).2 ⟨Limits.Pi.map g, ?_, ?_⟩
  · refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      ((areHomotopic_pi_iff hX).2 fun i => ?_)
    have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (hfg i)).comp_left (Pi.π X i)
    simpa using h
  · refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      ((areHomotopic_pi_iff hY).2 fun i => ?_)
    have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (hgf i)).comp_left (Pi.π Y i)
    simpa using h

/-- A small product of essentially small quasicategories is essentially small. -/
theorem isEssentiallySmallQuasicategory_pi {ι : Type u} [Small.{v} ι] {X : ι → SSet.{u}}
    (hq : ∀ i, (X i).Quasicategory) (hX : ∀ i, IsEssentiallySmallQuasicategory.{v} (X i)) :
    IsEssentiallySmallQuasicategory.{v} (∏ᶜ X) := by
  choose D hD hDq f hf using hX
  refine ⟨∏ᶜ D, fun d => ?_, quasicategory_pi_of_factors hDq, Limits.Pi.map f,
    categoricalEquivalences_piMap hDq hq f hf⟩
  have (i : ι) : Small.{v} ((D i).obj d) := hD i d
  exact small_of_injective (f := fun x i => (Pi.π D i).app d x) fun x y h =>
    Concrete.isLimit_ext (Discrete.functor D ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
      (isLimitOfPreserves ((evaluation _ _).obj d) (limit.isLimit _)) x y fun i => congrFun h i.as

section Pullback

variable {P X B Y : SSet.{u}} {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}

/-- A functor of quasicategories factors as a categorical equivalence followed by a categorical
fibration, and every pullback of the second functor is a quasicategory. -/
private theorem exists_factorization [Y.Quasicategory] (p : X ⟶ Y) :
    ∃ (Z : SSet.{u}) (i : X ⟶ Z) (r : Z ⟶ Y), i ≫ r = p ∧ categoricalAnodyneExtensions i ∧
      categoricalFibrations r ∧
        ∀ {B : SSet.{u}} [B.Quasicategory] (q : B ⟶ Y), (pullback r q).Quasicategory := by
  let d := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations p
  refine ⟨d.Z, d.i, d.p, d.fac,
    quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ d.hi,
    (categoricalFibrations_iff_quasicategoryIsofibrations _).2 d.hp, fun q => ?_⟩
  let : InnerFibration d.p := ((quasicategoryIsofibrations_iff _).1 d.hp).1
  exact quasicategory_of_innerFibration (pullback.snd d.p q)

/-- A homotopy pullback square stays one when its corner is replaced by an equivalent
quasicategory. -/
theorem isJoyalHomotopyCartesian_comp_of_categoricalEquivalences [X.Quasicategory]
    [B.Quasicategory] [Y.Quasicategory] {M : SSet.{u}} [M.Quasicategory] {g : Y ⟶ M}
    (sq : IsJoyalHomotopyCartesian a b p q) (hg : categoricalEquivalences g) :
    IsJoyalHomotopyCartesian a b (p ≫ g) (q ≫ g) := by
  obtain ⟨Z, k, r, hk, hk', hr, -⟩ := exists_factorization (p ≫ g)
  have hr' := (categoricalFibrations_iff_quasicategoryIsofibrations r).1 hr
  have hfst : categoricalEquivalences (pullback.fst r g) :=
    categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback r g).flip
      (IsPullback.id_horiz r).flip hr' hr' (r := g) (p := 𝟙 _) (q := 𝟙 _) (by simp) (by simp)
      hg (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
      pullback.condition (by simp)
  let j : X ⟶ pullback r g := pullback.lift k p hk
  have hj : categoricalEquivalences j :=
    categoricalEquivalences.of_postcomp _ _ hfst (by rw [pullback.lift_fst]; exact hk'.2)
  have h1 := (isJoyalHomotopyCartesian_iff_of_fibrantCospan sq.toCommSq j (𝟙 B)
    (pullback.lift_snd _ _ _) (Category.id_comp q)
    ((categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasPullback r g) hr')) hj
    (categoricalEquivalences.id_mem _)).1 sq
  have w : CommSq a b (p ≫ g) (q ≫ g) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  refine (isJoyalHomotopyCartesian_iff_of_fibrantCospan w k (𝟙 B) hk (Category.id_comp _)
    hr hk'.2 (categoricalEquivalences.id_mem _)).2 ?_
  let e := (IsPullback.paste_horiz (IsPullback.of_hasPullback (pullback.snd r g) q)
    (IsPullback.of_hasPullback r g)).isoPullback
  have : joyalPullbackGap w k (𝟙 B) hk (Category.id_comp _) =
      joyalPullbackGap sq.toCommSq j (𝟙 B) (pullback.lift_snd _ _ _) (Category.id_comp q) ≫
        e.hom := by
    apply pullback.hom_ext <;> simp [e, j]
  rw [this]
  exact categoricalEquivalences.comp_mem _ _ h1 (categoricalEquivalences.of_isIso _)

end Pullback

private theorem essentiallySmall_iff {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : categoricalEquivalences f) :
    IsEssentiallySmallQuasicategory.{v} C ↔ IsEssentiallySmallQuasicategory.{v} D := by
  refine ⟨isEssentiallySmallQuasicategory_of_categoricalEquivalences hf, ?_⟩
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  exact isEssentiallySmallQuasicategory_of_categoricalEquivalences
    ((categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩)

/-- A homotopy pullback of essentially small quasicategories is essentially small. -/
theorem isEssentiallySmallQuasicategory_of_isJoyalHomotopyCartesian {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory] {a : P ⟶ X} {b : P ⟶ B}
    {p : X ⟶ Y} {q : B ⟶ Y} (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsEssentiallySmallQuasicategory.{u} X) (hB : IsEssentiallySmallQuasicategory.{u} B)
    (hY : IsEssentiallySmallQuasicategory.{u} Y) : IsEssentiallySmallQuasicategory.{u} P := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff : L.FullyFaithful := fullyFaithfulSSetULift.{u, u + 1}
  have hL (Z : SSet.{u}) [Z.Quasicategory] : (L.obj Z).Quasicategory :=
    (quasicategory_ulift_iff Z).2 inferInstance
  obtain ⟨⟨X₀, _⟩, i, hi⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift X).1 hX
  obtain ⟨⟨B₀, _⟩, j, hj⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift B).1 hB
  obtain ⟨⟨M, _⟩, g', hg'⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift Y).1 hY
  change L.obj X₀ ⟶ X at i
  change L.obj B₀ ⟶ B at j
  change L.obj M ⟶ Y at g'
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse g').1
    hg'.categoricalEquivalences
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨g', h₂, h₁⟩
  have sq₁ := isJoyalHomotopyCartesian_comp_of_categoricalEquivalences sq hg
  let p₀ : X₀ ⟶ M := ff.preimage (i ≫ p ≫ g)
  let q₀ : B₀ ⟶ M := ff.preimage (j ≫ q ≫ g)
  obtain ⟨Z, k, r, hk, hk', hr, hZ⟩ := exists_factorization (p ≫ g)
  obtain ⟨Z₀, k₀, r₀, hk₀, hk₀', hr₀, hZ₀⟩ := exists_factorization p₀
  have := hZ (q ≫ g)
  have := hZ₀ q₀
  have sq₀ := (IsJoyalHomotopyCartesian.of_isPullback
    (IsPullback.of_hasPullback r₀ q₀) hr₀).uliftFunctor_map
  have e₀ : i ≫ p ≫ g = L.map k₀ ≫ L.map r₀ := by
    rw [← L.map_comp, hk₀]
    exact (ff.map_preimage _).symm
  have hL₀ : categoricalEquivalences (L.map k₀) := categoricalEquivalences_uliftFunctor_map hk₀'.2
  have : Mono k₀ := hk₀'.1
  have : Mono (L.map k₀) := (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    fun x y h => ULift.ext ((mono_iff_injective (k₀.app d)).1 inferInstance
      (congrArg ULift.down h))
  have : HasLiftingProperty (L.map k₀) r := hr _ ⟨inferInstanceAs (Mono (L.map k₀)), hL₀⟩
  let s : CommSq (i ≫ k) (L.map k₀) r (L.map r₀) := ⟨by rw [Category.assoc, hk, e₀]⟩
  have hs : categoricalEquivalences s.lift := categoricalEquivalences.of_precomp _ _ hL₀ (by
    rw [s.fac_left]
    exact categoricalEquivalences.comp_mem _ _ hi.categoricalEquivalences hk'.2)
  have h₁ := (isJoyalHomotopyCartesian_iff_of_fibrantCospan sq₁.toCommSq k (𝟙 B)
      hk (Category.id_comp _) hr hk'.2 (categoricalEquivalences.id_mem _)).1 sq₁
  have h₂ := (isJoyalHomotopyCartesian_iff_of_fibrantCospan sq₀.toCommSq s.lift j
      s.fac_right (ff.map_preimage _).symm hr hs hj.categoricalEquivalences).1 sq₀
  exact (essentiallySmall_iff h₁).2 ((essentiallySmall_iff h₂).1
    ⟨_, fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} _)), hL _, 𝟙 _,
      categoricalEquivalences.id_mem _⟩)

/-- Essentially small quasicategories and all functors between them. -/
@[expose] def essentiallySmallCatSubcategory : CatInfinitySubcategory.{u + 1} where
  obj X := IsEssentiallySmallQuasicategory.{u} X
  hom _ := True
  obj_of_categoricalEquivalence h := by
    exact isEssentiallySmallQuasicategory_of_categoricalEquivalences h
  hom_id _ _ _ := trivial
  hom_comp _ _ _ _ _ := trivial
  hom_of_areHomotopic _ _ _ _ := trivial
  hom_of_categoricalEquivalence _ _ _ := trivial

/-- Essentially small quasicategories are closed under small products. -/
theorem essentiallySmallCatSubcategory_products :
    SatisfiesSmallProductLimitCriterion.{u} essentiallySmallCatSubcategory.{u} :=
  fun _ _ _ hq hX => ⟨isEssentiallySmallQuasicategory_pi hq hX, fun _ => trivial, fun _ _ _ _ =>
    ⟨fun _ _ => trivial, fun _ => trivial⟩⟩

/-- Essentially small quasicategories are closed under homotopy pullbacks. -/
theorem essentiallySmallCatSubcategory_homotopyPullbacks :
    essentiallySmallCatSubcategory.{u}.SatisfiesHomotopyPullbackLimitCriterion :=
  fun sq hX hB hY _ _ => ⟨isEssentiallySmallQuasicategory_of_isJoyalHomotopyCartesian sq hX hB hY,
    trivial, trivial, fun _ _ _ _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩⟩

end HigherAlgebra.Quasicategory
