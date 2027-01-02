module

public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
import HigherAlgebra.ModelCategory.HomotopyPullbackSymmetry
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence

/-!
# Homotopy pullbacks and corners

Let `σ : F' ⟶ B'` be a categorical fibration. A commutative square with the sides `s : F ⟶ B`,
`c : F ⟶ F'`, `b : B ⟶ B'` and `σ` is a homotopy pullback square if the map from `F` to the strict
pullback is a categorical equivalence (`isJoyalHomotopyPullback_of_categoricalFibrations`).

Suppose that `A` is equivalent to the pullback `F ×_B A₀`, that `A'` is equivalent to
`F' ×_{B'} A₀'`, and that there are compatible equivalences `A ⟶ A'` and `A₀ ⟶ A₀'`. If also
`A₀ ⟶ B` is an equivalence, then the map from `F` to the strict pullback is an equivalence
(`categoricalEquivalences_lift_of_corner`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits SSet
open HigherToposTheory (IsJoyalHomotopyPullback joyalModelCategory)

universe u

namespace HigherAlgebra.Quasicategory

variable {F B F' B' : SSet.{u}} [B.Quasicategory] [B'.Quasicategory]
  {s : F ⟶ B} {c : F ⟶ F'} {b : B ⟶ B'} {σ : F' ⟶ B'}

/-- If one leg of a cospan of ∞-categories is a categorical fibration, then a square is a homotopy
pullback square if its map to the strict pullback is a categorical equivalence. -/
theorem isJoyalHomotopyPullback_of_categoricalFibrations (hσ : categoricalFibrations σ)
    (sq : CommSq s c b σ) (h : categoricalEquivalences (pullback.lift s c sq.w)) :
    IsJoyalHomotopyPullback sq := by
  let := joyalModelCategory.{u}
  refine (ModelCategory.isHomotopyPullback_flip_iff sq).1
    ((HigherToposTheory.isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq.flip).1
      ((HigherToposTheory.isJoyalHomotopyCartesian_iff_of_fibrantCospan sq.flip (𝟙 _) (𝟙 _)
        (Category.id_comp _) (Category.id_comp _) hσ (MorphismProperty.id_mem _ _)
        (MorphismProperty.id_mem _ _)).2 ?_))
  have : HigherToposTheory.joyalPullbackGap sq.flip (𝟙 _) (𝟙 _) (Category.id_comp _)
      (Category.id_comp _) = pullback.lift s c sq.w ≫ (pullbackSymmetry _ _).hom := by
    apply pullback.hom_ext <;> simp
  exact this ▸ categoricalEquivalences.comp_mem _ _ h (MorphismProperty.of_isIso _ _)

omit [B.Quasicategory] [B'.Quasicategory] in
/-- Let `σ` be a categorical fibration, and suppose that the map from `F` to the strict pullback of
`b` and `σ` is a categorical equivalence. Then a square with corner `F` is a homotopy pullback
square if its cospan is isomorphic to that of `b` and `σ` by isomorphisms `j` of `B` and `j'` of
`B'`. -/
theorem isJoyalHomotopyPullback_of_isIso {B₁ B₁' : SSet.{u}} [B₁.Quasicategory]
    [B₁'.Quasicategory] (hσ : categoricalFibrations σ) {w : s ≫ b = c ≫ σ}
    (h : categoricalEquivalences (pullback.lift s c w)) {j : B ⟶ B₁} {j' : B' ⟶ B₁'} [IsIso j]
    [IsIso j'] {b₁ : B₁ ⟶ B₁'} (hb : b ≫ j' = j ≫ b₁) {s₁ : F ⟶ B₁} {σ₁ : F' ⟶ B₁'}
    (hs₁ : s ≫ j = s₁) (hσ₁ : σ ≫ j' = σ₁) (sq : CommSq s₁ c b₁ σ₁) :
    IsJoyalHomotopyPullback sq := by
  subst hs₁ hσ₁
  refine isJoyalHomotopyPullback_of_categoricalFibrations
    (categoricalFibrations.comp_mem _ _ hσ (MorphismProperty.of_isIso _ _)) sq ?_
  have : pullback.lift (s ≫ j) c sq.w = pullback.lift s c w ≫
      pullback.map b σ b₁ (σ ≫ j') j (𝟙 _) j' hb (by simp) := by
    apply pullback.hom_ext <;> simp
  exact this ▸ categoricalEquivalences.comp_mem _ _ h (MorphismProperty.of_isIso _ _)

/-- Suppose that the base change `A` of `F` along an equivalence `A₀ ⟶ B` is equivalent to the base
change `A'` of `F'` along a map `A₀' ⟶ B'`, compatibly with an equivalence `A₀ ⟶ A₀'`. Then the map
from `F` to the pullback of `B` and `F'` is an equivalence. -/
theorem categoricalEquivalences_lift_of_corner {A₀ A A₀' A' : SSet.{u}} [A₀.Quasicategory]
    [A₀'.Quasicategory] (hs : categoricalFibrations s) (hσ : categoricalFibrations σ)
    (w₀ : s ≫ b = c ≫ σ) {r : A₀ ⟶ B} {l : A ⟶ F} {l₀ : A ⟶ A₀} {w : l ≫ s = l₀ ≫ r}
    (hl : categoricalEquivalences (pullback.lift l l₀ w)) {ρ : A₀' ⟶ B'} {k : A' ⟶ F'}
    {k₀ : A' ⟶ A₀'} {w' : k ≫ σ = k₀ ≫ ρ} (hk : categoricalEquivalences (pullback.lift k k₀ w'))
    {a : A ⟶ A'} {a₀ : A₀ ⟶ A₀'} (h : a ≫ k = l ≫ c) (h₀ : a ≫ k₀ = l₀ ≫ a₀)
    (hr : a₀ ≫ ρ = r ≫ b) (ea : categoricalEquivalences a) (ea₀ : categoricalEquivalences a₀)
    (er : categoricalEquivalences r) :
    categoricalEquivalences (pullback.lift s c w₀) := by
  have hs' := categoricalFibrations_le_quasicategoryIsofibrations _ hs
  have hσ' := categoricalFibrations_le_quasicategoryIsofibrations _ hσ
  have el : categoricalEquivalences l := by
    rw [← pullback.lift_fst l l₀ w]
    refine categoricalEquivalences.comp_mem _ _ hl ?_
    exact HigherToposTheory.categoricalEquivalences_of_pullbackMap (r := r) (p := 𝟙 B) (q := 𝟙 F)
      (g' := 𝟙 B) (IsPullback.of_hasPullback s r).flip IsPullback.of_id_snd hs' hs'
      (by simp) (by simp) er (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _)
      pullback.condition (by simp)
  let n : A ⟶ pullback (r ≫ b) σ := pullback.lift l₀ (l ≫ c) (by
    rw [← reassoc_of% w, w₀, Category.assoc])
  let u : pullback (r ≫ b) σ ⟶ pullback σ ρ := pullback.lift (pullback.snd _ _)
    (pullback.fst _ _ ≫ a₀) (by rw [← pullback.condition, Category.assoc, hr])
  let v : pullback (r ≫ b) σ ⟶ pullback b σ := pullback.lift (pullback.fst _ _ ≫ r)
    (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
  have eu : categoricalEquivalences u :=
    HigherToposTheory.categoricalEquivalences_of_pullbackMap (r := a₀) (p := 𝟙 B') (q := 𝟙 F')
      (IsPullback.of_hasPullback (r ≫ b) σ) (IsPullback.of_hasPullback σ ρ).flip hσ' hσ'
      (by simp [hr]) (by simp) ea₀ (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _)
      (pullback.lift_snd _ _ _) (by simp [u])
  have ev : categoricalEquivalences v :=
    HigherToposTheory.categoricalEquivalences_of_pullbackMap (r := r) (p := 𝟙 B') (q := 𝟙 F')
      (IsPullback.of_hasPullback (r ≫ b) σ) (IsPullback.of_hasPullback b σ) hσ' hσ'
      (by simp) (by simp) er (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _)
      (pullback.lift_fst _ _ _) (by simp [v])
  have en : categoricalEquivalences n := by
    refine categoricalEquivalences.of_postcomp _ _ eu ?_
    have : n ≫ u = a ≫ pullback.lift k k₀ w' := by
      apply pullback.hom_ext <;> simp [n, u, h, h₀]
    exact this ▸ categoricalEquivalences.comp_mem _ _ ea hk
  refine categoricalEquivalences.of_precomp _ _ el ?_
  have : l ≫ pullback.lift s c w₀ = n ≫ v := by
    apply pullback.hom_ext <;> simp [n, v, w]
  exact this ▸ categoricalEquivalences.comp_mem _ _ en ev

end HigherAlgebra.Quasicategory
