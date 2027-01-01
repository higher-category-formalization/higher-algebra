module

public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.FlatInnerFibrations
public import HigherToposTheory.Chapter2.CartesianFibrations
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import HigherToposTheory.Chapter3.CartesianInnerAnodynePullbacks
import LeanFormalizations.Quasicategories.CategoricalGluing
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Restriction of relative function objects along a subobject

Let `a₀ a₁ : K ⟶ O` be maps of simplicial sets, and let `q : C ⟶ O` be a categorical fibration. The
pushforward `P ⟶ O` of `a₁^* C` along `a₀` represents maps `Y ×_O K ⟶ C` over `a₁`. We show that
`P ⟶ O` is a categorical fibration if `a₀` is a flat categorical fibration, and that restriction to
the pushforward for a subobject `j : K₀ ⟶ K` is a categorical fibration if `j ≫ a₀` is flat too.

A lifting problem against a trivial cofibration `A ⟶ B` is an extension problem for `q` along the
inclusion of the union of `A ×_O K` and `B ×_O K₀` into `B ×_O K`. By flatness this inclusion is a
categorical equivalence.
-/

public section

open CategoryTheory Limits SSet
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (IsPushforward)
open HigherToposTheory (IsCartesianFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

/-- A Cartesian fibration is flat. -/
theorem isFlat_of_isCartesianFibration {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) : IsFlat p := by
  intro σ
  rw [isFlatOverTriangle_iff_pullback_fst]
  exact HigherToposTheory.categoricalEquivalences_pullback_innerAnodyne_cartesianFibration _
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))
    (HigherToposTheory.isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p σ) hp)

variable {O C K P : SSet.{u}} {a₀ a₁ : K ⟶ O} {q : C ⟶ O} {π : P ⟶ O}
  {ev : pullback π a₀ ⟶ C} {hev : ev ≫ q = pullback.snd π a₀ ≫ a₁}

/-- The map `Y ×_O K ⟶ C` that corresponds to a map `Y ⟶ P` into the pushforward. -/
private noncomputable abbrev transpose (ev : pullback π a₀ ⟶ C) {Y : SSet.{u}} (g : Y ⟶ P)
    {f : Y ⟶ O} (hg : g ≫ π = f) : pullback f a₀ ⟶ C :=
  pullback.map f a₀ π a₀ g (𝟙 K) (𝟙 O) (by simpa using hg.symm) (by simp) ≫ ev

private theorem exists_transpose_eq (h : IsPushforward K a₀ a₁ q P π ev hev) {Y : SSet.{u}}
    (f : Y ⟶ O) (F : pullback f a₀ ⟶ C) (hF : F ≫ q = pullback.snd f a₀ ≫ a₁) :
    ∃ (g : Y ⟶ P) (hg : g ≫ π = f), transpose ev g hg = F := by
  obtain ⟨⟨g, hg⟩, h'⟩ := (h Y f).2 ⟨F, hF⟩
  exact ⟨g, hg, congrArg Subtype.val h'⟩

private theorem eq_of_transpose_eq (h : IsPushforward K a₀ a₁ q P π ev hev) {Y : SSet.{u}}
    {f : Y ⟶ O} {g g' : Y ⟶ P} (hg : g ≫ π = f) (hg' : g' ≫ π = f)
    (e : transpose ev g hg = transpose ev g' hg') : g = g' :=
  congrArg Subtype.val ((h Y f).1 (a₁ := ⟨g, hg⟩) (a₂ := ⟨g', hg'⟩) (Subtype.ext e))

private theorem transpose_congr {Y : SSet.{u}} {f : Y ⟶ O} {g g' : Y ⟶ P} (e : g = g')
    (hg : g ≫ π = f) (hg' : g' ≫ π = f) : transpose ev g hg = transpose ev g' hg' := by
  subst e
  rfl

private theorem transpose_comp_q (hev : ev ≫ q = pullback.snd π a₀ ≫ a₁) {Y : SSet.{u}}
    (g : Y ⟶ P) {f : Y ⟶ O} (hg : g ≫ π = f) :
    transpose ev g hg ≫ q = pullback.snd f a₀ ≫ a₁ := by
  simp [hev]

private theorem map_transpose {X Y : SSet.{u}} (i : X ⟶ Y) (g : Y ⟶ P) {f : Y ⟶ O}
    (hg : g ≫ π = f) :
    pullback.map (i ≫ f) a₀ f a₀ i (𝟙 K) (𝟙 O) (by simp) (by simp) ≫ transpose ev g hg =
      transpose ev (i ≫ g) (by rw [Category.assoc, hg]) := by
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

private theorem mono_map {X Y Z W S : SSet.{u}} (f : X ⟶ S) (g : Y ⟶ S) (f' : Z ⟶ S) (g' : W ⟶ S)
    (i₁ : X ⟶ Z) (i₂ : Y ⟶ W) [Mono i₁] [Mono i₂] (e₁ : f ≫ 𝟙 S = i₁ ≫ f')
    (e₂ : g ≫ 𝟙 S = i₂ ≫ g') : Mono (pullback.map f g f' g' i₁ i₂ (𝟙 S) e₁ e₂) := by
  refine ⟨fun a b h ↦ pullback.hom_ext ?_ ?_⟩
  · rw [← cancel_mono i₁]
    simpa using h =≫ pullback.fst f' g'
  · rw [← cancel_mono i₂]
    simpa using h =≫ pullback.snd f' g'

variable [O.Quasicategory]

/-- The pushforward of a categorical fibration along a flat categorical fibration is a categorical
fibration over the base. This is for any object with the universal property. For the constructed
pushforward see `categoricalFibrations_ssetPushforwardProj`. -/
theorem categoricalFibrations_of_isPushforward (ha : categoricalFibrations a₀) (hflat : IsFlat a₀)
    (hq : categoricalFibrations q) (h : IsPushforward K a₀ a₁ q P π ev hev) :
    categoricalFibrations π := by
  rintro A B i ⟨hi, he⟩
  have : Mono i := hi
  refine ⟨fun {u f} sq ↦ ?_⟩
  let n := pullback.map (i ≫ f) a₀ f a₀ i (𝟙 K) (𝟙 O) (by simp) (by simp)
  have hn : categoricalEquivalences n :=
    FlatFibration.categoricalEquivalences_pullbackMap_of_isFlat a₀ ha hflat i he f
  have : HasLiftingProperty n q := hq n ⟨mono_map _ _ _ _ _ _ _ _, hn⟩
  have sq' : CommSq (transpose ev u sq.w) n q (pullback.snd f a₀ ≫ a₁) :=
    ⟨by rw [transpose_comp_q hev]; simp [n]⟩
  obtain ⟨g, hg, hG⟩ := exists_transpose_eq h f sq'.lift sq'.fac_right
  refine ⟨⟨g, ?_, hg⟩⟩
  refine eq_of_transpose_eq h (f := i ≫ f) (by rw [Category.assoc, hg]) sq.w ?_
  rw [← map_transpose i g hg, hG]
  exact sq'.fac_left

variable {K₀ P₀ : SSet.{u}} {j : K₀ ⟶ K} {π₀ : P₀ ⟶ O} {ev₀ : pullback π₀ (j ≫ a₀) ⟶ C}
  {hev₀ : ev₀ ≫ q = pullback.snd π₀ (j ≫ a₀) ≫ j ≫ a₁}

omit [O.Quasicategory] in
private theorem isPullback_map {A B : SSet.{u}} (i : A ⟶ B) (f : B ⟶ O) [Mono i] [Mono j] :
    IsPullback
      (pullback.map (i ≫ f) (j ≫ a₀) (i ≫ f) a₀ (𝟙 A) j (𝟙 O) (by simp) (by simp))
      (pullback.map (i ≫ f) (j ≫ a₀) f (j ≫ a₀) i (𝟙 K₀) (𝟙 O) (by simp) (by simp))
      (pullback.map (i ≫ f) a₀ f a₀ i (𝟙 K) (𝟙 O) (by simp) (by simp))
      (pullback.map f (j ≫ a₀) f a₀ (𝟙 B) j (𝟙 O) (by simp) (by simp)) := by
  refine ⟨⟨by apply pullback.hom_ext <;> simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ pullback.lift (s.fst ≫ pullback.fst _ _) (s.snd ≫ pullback.snd _ _) ?_)
    (fun s ↦ ?_) (fun s ↦ ?_) fun s m h₁ h₂ ↦ ?_⟩⟩
  · have h₁ := s.condition =≫ pullback.fst f a₀
    simp only [Category.assoc, pullback.lift_fst, pullback.map, Category.comp_id] at h₁
    simpa only [Category.assoc, pullback.condition] using h₁ =≫ f
  · have h₂ := s.condition =≫ pullback.snd f a₀
    simp only [Category.assoc, pullback.lift_snd, pullback.map, Category.comp_id] at h₂
    apply pullback.hom_ext <;> simp [h₂]
  · have h₁ := s.condition =≫ pullback.fst f a₀
    simp only [Category.assoc, pullback.lift_fst, pullback.map, Category.comp_id] at h₁
    apply pullback.hom_ext <;> simp [h₁]
  · apply pullback.hom_ext
    · simp [← h₁]
    · simp [← h₂]

/-- Restriction of pushforwards along a subobject `j : K₀ ⟶ K` is a categorical fibration, if the
two maps `K ⟶ O` and `K₀ ⟶ O` are flat categorical fibrations. -/
theorem categoricalFibrations_restriction [Mono j] (ha : categoricalFibrations a₀)
    (hflat : IsFlat a₀) (hj : categoricalFibrations (j ≫ a₀)) (hjflat : IsFlat (j ≫ a₀))
    (hq : categoricalFibrations q) (h : IsPushforward K a₀ a₁ q P π ev hev)
    (h₀ : IsPushforward K₀ (j ≫ a₀) (j ≫ a₁) q P₀ π₀ ev₀ hev₀) (ρ : P ⟶ P₀) (hρ : ρ ≫ π₀ = π)
    (hρev : pullback.map π (j ≫ a₀) π₀ (j ≫ a₀) ρ (𝟙 K₀) (𝟙 O) (by simp [hρ]) (by simp) ≫ ev₀ =
      pullback.map π (j ≫ a₀) π a₀ (𝟙 P) j (𝟙 O) (by simp) (by simp) ≫ ev) :
    categoricalFibrations ρ := by
  rintro A B i ⟨hi, he⟩
  have : Mono i := hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  let f := v ≫ π₀
  have hu : u ≫ π = i ≫ f := by rw [← hρ, ← Category.assoc, sq.w, Category.assoc]
  -- Restriction to `K₀` corresponds to composition with `ρ`.
  have key {Y : SSet.{u}} (g : Y ⟶ P) {k : Y ⟶ O} (hg : g ≫ π = k) :
      pullback.map k (j ≫ a₀) k a₀ (𝟙 Y) j (𝟙 O) (by simp) (by simp) ≫ transpose ev g hg =
        transpose ev₀ (g ≫ ρ) (by rw [Category.assoc, hρ, hg]) := by
    have h₁ : transpose ev₀ (g ≫ ρ) (by rw [Category.assoc, hρ, hg]) =
        pullback.map k (j ≫ a₀) π (j ≫ a₀) g (𝟙 K₀) (𝟙 O) (by simp [hg]) (by simp) ≫
          pullback.map π (j ≫ a₀) π₀ (j ≫ a₀) ρ (𝟙 K₀) (𝟙 O) (by simp [hρ]) (by simp) ≫ ev₀ := by
      refine Eq.trans (congrArg (· ≫ ev₀) ?_) (Category.assoc _ _ _)
      apply pullback.hom_ext <;> simp
    rw [h₁, hρev, ← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp
  have sqp := isPullback_map (a₀ := a₀) (j := j) i f
  let m₁ := pullback.map (i ≫ f) (j ≫ a₀) (i ≫ f) a₀ (𝟙 A) j (𝟙 O) (by simp) (by simp)
  let m₂ := pullback.map (i ≫ f) (j ≫ a₀) f (j ≫ a₀) i (𝟙 K₀) (𝟙 O) (by simp) (by simp)
  let n₁ := pullback.map (i ≫ f) a₀ f a₀ i (𝟙 K) (𝟙 O) (by simp) (by simp)
  let n₂ := pullback.map f (j ≫ a₀) f a₀ (𝟙 B) j (𝟙 O) (by simp) (by simp)
  have hn : categoricalEquivalences n₁ :=
    FlatFibration.categoricalEquivalences_pullbackMap_of_isFlat a₀ ha hflat i he f
  have hm : categoricalEquivalences m₂ :=
    FlatFibration.categoricalEquivalences_pullbackMap_of_isFlat (j ≫ a₀) hj hjflat i he f
  have : Mono n₁ := mono_map _ _ _ _ _ _ _ _
  have : Mono n₂ := mono_map _ _ _ _ _ _ _ _
  have : Mono m₁ := mono_map _ _ _ _ _ _ _ _
  have po : IsPushout m₁ m₂ (pushout.inl m₁ m₂) (pushout.inr m₁ m₂) := IsPushout.of_hasPushout _ _
  let d := po.desc n₁ n₂ sqp.w
  have hd : Mono d := IsPushout.desc_mono_of_isPullback po sqp
  have hde : categoricalEquivalences d := by
    refine categoricalEquivalences.of_precomp (pushout.inl m₁ m₂) d
      (categoricalEquivalences_of_isPushout_of_mono po.flip hm) ?_
    rw [po.inl_desc]
    exact hn
  have : HasLiftingProperty d q := hq d ⟨hd, hde⟩
  have hw : m₁ ≫ transpose ev u hu = m₂ ≫ transpose ev₀ v rfl := by
    rw [key u hu, map_transpose i v rfl]
    exact transpose_congr sq.w _ _
  have sq' : CommSq (po.desc (transpose ev u hu) (transpose ev₀ v rfl) hw) d q
      (pullback.snd f a₀ ≫ a₁) := by
    refine ⟨po.hom_ext ?_ ?_⟩
    · rw [po.inl_desc_assoc, po.inl_desc_assoc, transpose_comp_q hev]
      simp [n₁]
    · rw [po.inr_desc_assoc, po.inr_desc_assoc, transpose_comp_q hev₀]
      simp [n₂, f]
  obtain ⟨g, hg, hG⟩ := exists_transpose_eq h f sq'.lift sq'.fac_right
  refine ⟨⟨g, ?_, ?_⟩⟩
  · refine eq_of_transpose_eq h (f := i ≫ f) (by rw [Category.assoc, hg]) hu ?_
    rw [← map_transpose i g hg, hG]
    change n₁ ≫ _ = _
    rw [← po.inl_desc n₁ n₂ sqp.w, Category.assoc]
    exact (congrArg (_ ≫ ·) sq'.fac_left).trans (po.inl_desc _ _ _)
  · refine eq_of_transpose_eq h₀ (f := f) (by rw [Category.assoc, hρ, hg]) rfl ?_
    rw [← key g hg, hG]
    change n₂ ≫ _ = _
    rw [← po.inr_desc n₁ n₂ sqp.w, Category.assoc]
    exact (congrArg (_ ≫ ·) sq'.fac_left).trans (po.inr_desc _ _ _)

end HigherAlgebra.Module
