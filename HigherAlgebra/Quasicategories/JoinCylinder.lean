module

public import HigherToposTheory.Chapter4.FatJoin
public import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
-- The private theorems `joinCases` and `uniqueMixedSimplices_simplicialJoin` describe the simplices
-- of a join.
import all HigherAlgebra.SimplicialSet.JoinSimplices
-- The private theorem `join_pullback` says that joins preserve pullback squares.
import all HigherToposTheory.Chapter4.WeakExponentialLimit.WalkingArrowPrism
-- The private theorem `blocks_in_horn` says that an inner horn contains both parts of a cut.
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The comparison of a cylinder with a join

Let `B` be a simplicial set. We study the map from the cylinder `B ⊗ Δ[1]` to the join `B ⋆ B` which
cuts a simplex of `B` into a front face and a back face. It is an inner fibration if `B` is an
∞-category. We also prove that maps between joins are determined by their restrictions to both
factors, and that joins preserve pullback squares.
-/

public section

open AugmentedSimplexCategory CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory HigherToposTheory.DiagramDecomposition
open LeanFormalizations.Quasicategories (UniqueMixedSimplices blocks_in_horn)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {A B X Y X' Y' : SSet.{u}}

/-- The map from a join to the interval which sends both factors to the two ends. It is
`LeanFormalizations.Quasicategories.simplicialJoinColor`, as a map from `simplicialJoin X Y`. -/
@[expose]
def joinColor (X Y : SSet.{u}) : simplicialJoin X Y ⟶ Δ[1] :=
  LeanFormalizations.Quasicategories.simplicialJoinColor X Y

/-- Maps between joins preserve the color. -/
@[reassoc (attr := simp)]
theorem map_joinColor (f : X ⟶ X') (g : Y ⟶ Y') : ⋆[f, g] ≫ joinColor X' Y' = joinColor X Y :=
  LeanFormalizations.Quasicategories.simplicialJoinColor_naturality f g

/-- A map into the cylinder which lies over the first end. -/
private theorem lift_const_zero (x : X ⟶ B) :
    lift x (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = x ≫ (SSet.ι₀ : B ⟶ B ⊗ Δ[1]) := rfl

/-- A map into the cylinder which lies over the second end. -/
private theorem lift_const_one (x : X ⟶ B) :
    lift x (SSet.const (stdSimplex.obj₀Equiv.symm 1)) = x ≫ (SSet.ι₁ : B ⟶ B ⊗ Δ[1]) := rfl

/-- Maps between joins are equal if they agree on both factors and preserve the factors. -/
theorem join_hom_ext {f g : simplicialJoin X Y ⟶ simplicialJoin X' Y'} (x : X ⟶ X') (y : Y ⟶ Y')
    (hf : simplicialJoinInl X Y ≫ f = x ≫ simplicialJoinInl X' Y')
    (hf' : simplicialJoinInr X Y ≫ f = y ≫ simplicialJoinInr X' Y')
    (hg : simplicialJoinInl X Y ≫ g = x ≫ simplicialJoinInl X' Y')
    (hg' : simplicialJoinInr X Y ≫ g = y ≫ simplicialJoinInr X' Y') : f = g := by
  have h : UniqueMixedSimplices (x ≫ simplicialJoinInl X' Y') (y ≫ simplicialJoinInr X' Y') := by
    intro p q a b
    simpa only [Category.assoc] using
      SimplicialSet.uniqueMixedSimplices_simplicialJoin X' Y' (a ≫ x) (b ≫ y)
  exact h.existsUnique.unique ⟨hf, hf'⟩ ⟨hg, hg'⟩

/-- The first factor of a join has color `0`. -/
@[reassoc]
theorem inl_color (X Y : SSet.{u}) :
    simplicialJoinInl X Y ≫ joinColor X Y =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  refine (LeanFormalizations.Quasicategories.simplicialJoinInl_color X Y).trans ?_
  rw [stdSimplex.δ_one_eq_const, SSet.comp_const]

/-- The second factor of a join has color `1`. -/
@[reassoc]
theorem inr_color (X Y : SSet.{u}) :
    simplicialJoinInr X Y ≫ joinColor X Y =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  refine (LeanFormalizations.Quasicategories.simplicialJoinInr_color X Y).trans ?_
  rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]

/-- A map to a join which lies over the first end is a map to the first factor. -/
theorem exists_of_color_zero {T : SSet.{u}} (s : T ⟶ simplicialJoin X Y)
    (h : s ≫ joinColor X Y = SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    ∃ x, x ≫ simplicialJoinInl X Y = s :=
  ⟨_, (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInl_color X Y).lift_fst s
    (stdSimplex.isTerminalObj₀.from _)
    (h.trans (by rw [stdSimplex.δ_one_eq_const, SSet.comp_const]))⟩

/-- A map to a join which lies over the second end is a map to the second factor. -/
theorem exists_of_color_one {T : SSet.{u}} (s : T ⟶ simplicialJoin X Y)
    (h : s ≫ joinColor X Y = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    ∃ y, y ≫ simplicialJoinInr X Y = s :=
  ⟨_, (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInr_color X Y).lift_fst s
    (stdSimplex.isTerminalObj₀.from _)
    (h.trans (by rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]))⟩

/-- A map from a point to the interval is the inclusion of one of the ends. -/
theorem interval_point_cases (c : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    c = SSet.const (stdSimplex.obj₀Equiv.symm 0) ∨
      c = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective (yonedaEquiv c)
  have hc : c = SSet.const (stdSimplex.obj₀Equiv.symm i) :=
    yonedaEquiv.injective (by rw [hi, SSet.yonedaEquiv_const])
  fin_cases i
  exacts [.inl hc, .inr hc]

/-- The inclusion of the first factor in a join is a monomorphism. -/
theorem mono_joinInl (X Y : SSet.{u}) : Mono (simplicialJoinInl X Y) :=
  (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInl_color X Y).mono_fst_of_mono

/-- The inclusion of the second factor in a join is a monomorphism. -/
theorem mono_joinInr (X Y : SSet.{u}) : Mono (simplicialJoinInr X Y) :=
  (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInr_color X Y).mono_fst_of_mono

/-- Joins preserve pullback squares. -/
theorem isPullback_join {P X Y Z P' X' Y' Z' : SSet.{u}} {l : P ⟶ X} {r : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} {l' : P' ⟶ X'} {r' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (h : IsPullback l r f g) (h' : IsPullback l' r' f' g') :
    IsPullback ⋆[l, l'] ⋆[r, r'] ⋆[f, f'] ⋆[g, g'] :=
  WeakExponentialLimit.WalkingArrowPrism.join_pullback h h'

/-- A simplex of a join lifts to a smaller join if its back face lifts. -/
theorem exists_lift_join (j : Y' ⟶ Y) {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ simplicialJoin X Y)
    (h : ∀ (m : ℕ) (a : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (y : Δ[m] ⟶ Y),
      a ≫ s = y ≫ simplicialJoinInr X Y → ∃ y', y' ≫ j = y) :
    ∃ t, t ≫ ⋆[𝟙 X, j] = s := by
  cases SimplicialSet.joinCases s with
  | inl x =>
    exact ⟨x ≫ simplicialJoinInl _ _, by
      rw [Category.assoc, simplicialJoinInl_naturality, Category.id_comp]⟩
  | inr y =>
    obtain ⟨y', rfl⟩ := h n (𝟙 _) y (Category.id_comp _)
    exact ⟨y' ≫ simplicialJoinInr _ _, by
      rw [Category.assoc, simplicialJoinInr_naturality, Category.assoc]⟩
  | @mixed p q _ x y hx hy =>
    obtain ⟨y', rfl⟩ := h q _ y hy
    obtain ⟨t, ⟨ht, ht'⟩, -⟩ := SimplicialSet.uniqueMixedSimplices_simplicialJoin X Y' x y'
    refine ⟨t, (SimplicialSet.uniqueMixedSimplices_simplicialJoin X Y x (y' ≫ j)).unique
      ⟨?_, ?_⟩ ⟨hx, hy⟩⟩
    · rw [reassoc_of% ht, simplicialJoinInl_naturality, Category.id_comp]
    · rw [reassoc_of% ht', simplicialJoinInr_naturality, Category.assoc]

/-- The map from the cylinder on `B` to the join of `B` with itself which cuts a simplex into a
front face and a back face. -/
def joinCylinder (B : SSet.{u}) : B ⊗ Δ[1] ⟶ simplicialJoin B B :=
  lift (𝟙 B) (𝟙 B) ▷ Δ[1] ≫ fatJoinCylinderComparison B B

/-- The map from the cylinder to the join is the first inclusion at the start. -/
@[reassoc]
theorem joinCylinder_zero (B : SSet.{u}) : SSet.ι₀ ≫ joinCylinder B = simplicialJoinInl B B := by
  rw [joinCylinder, ι₀_comp_assoc, ι₀_fatJoinCylinderComparison]
  simp

/-- The map from the cylinder to the join is the second inclusion at the end. -/
@[reassoc]
theorem joinCylinder_one (B : SSet.{u}) : SSet.ι₁ ≫ joinCylinder B = simplicialJoinInr B B := by
  rw [joinCylinder, ι₁_comp_assoc, ι₁_fatJoinCylinderComparison]
  rfl

/-- The map from the cylinder to the join is natural. -/
@[reassoc]
theorem joinCylinder_naturality (f : A ⟶ B) :
    f ▷ Δ[1] ≫ joinCylinder B = joinCylinder A ≫ ⋆[f, f] := by
  rw [joinCylinder, joinCylinder, Category.assoc, ← fatJoinCylinderComparison_naturality]
  simp only [← MonoidalCategory.comp_whiskerRight_assoc]
  congr 2

/-- The map from the cylinder to the join takes the color to the interval coordinate. -/
@[reassoc]
theorem joinCylinder_color (B : SSet.{u}) :
    joinCylinder B ≫ joinColor B B = snd _ _ := by
  refine (congrArg (_ ≫ ·) (LeanFormalizations.Quasicategories.simplicialJoinColor_eq B B)).trans ?_
  rw [joinCylinder]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (fatJoinCylinderComparison_comp_projection B B)).trans (by simp))

/-- The part of a simplex over the first end is the front face of its cut. -/
theorem lift_joinCylinder_zero (a : X ⟶ Y) (v : Y ⟶ B) (c : Y ⟶ Δ[1])
    (h : a ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    a ≫ lift v c ≫ joinCylinder B = (a ≫ v) ≫ simplicialJoinInl B B := by
  have := CartesianMonoidalCategory.comp_lift a v c
  rw [h, lift_const_zero] at this
  rw [reassoc_of% this, joinCylinder_zero, Category.assoc]

/-- The part of a simplex over the second end is the back face of its cut. -/
theorem lift_joinCylinder_one (a : X ⟶ Y) (v : Y ⟶ B) (c : Y ⟶ Δ[1])
    (h : a ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    a ≫ lift v c ≫ joinCylinder B = (a ≫ v) ≫ simplicialJoinInr B B := by
  have := CartesianMonoidalCategory.comp_lift a v c
  rw [h, lift_const_one] at this
  rw [reassoc_of% this, joinCylinder_one, Category.assoc]

/-- On a join, the cut given by the projection to the interval is the cut into both factors. -/
theorem lift_color_joinCylinder (v : simplicialJoin X Y ⟶ B) :
    lift v (joinColor X Y) ≫ joinCylinder B =
      ⋆[simplicialJoinInl X Y ≫ v, simplicialJoinInr X Y ≫ v] := by
  apply join_hom_ext (simplicialJoinInl X Y ≫ v) (simplicialJoinInr X Y ≫ v)
  · rw [lift_joinCylinder_zero _ _ _ (inl_color X Y)]
  · rw [lift_joinCylinder_one _ _ _ (inr_color X Y)]
  · exact simplicialJoinInl_naturality _ _
  · exact simplicialJoinInr_naturality _ _

/-- The cut of simplices of an ∞-category into two faces is an inner fibration. -/
theorem innerFibration_joinCylinder (B : SSet.{u}) [B.Quasicategory] :
    InnerFibration (joinCylinder B) := by
  have := mono_joinInl B B
  have := mono_joinInr B B
  suffices H : ∀ (m : ℕ) (w : (Δ[m] : SSet.{u}) ⟶ simplicialJoin B B) (k : Fin (m + 1)), 0 < k →
      k < Fin.last m → ∀ u : (Λ[m, k] : SSet.{u}) ⟶ B,
        lift u ((horn m k).ι ≫ w ≫ joinColor B B) ≫ joinCylinder B = (horn m k).ι ≫ w →
        ∃ v : (Δ[m] : SSet.{u}) ⟶ B, (horn m k).ι ≫ v = u ∧
          lift v (w ≫ joinColor B B) ≫ joinCylinder B = w by
    refine ⟨fun _ _ a ha ↦ ?_⟩
    obtain @⟨n, k, hk, hn⟩ := ha
    refine ⟨fun {f w} sq ↦ ?_⟩
    have hf : f = lift (f ≫ fst _ _) ((horn (n + 2) k).ι ≫ w ≫ joinColor B B) := by
      ext1
      · exact (CartesianMonoidalCategory.lift_fst _ _).symm
      · rw [CartesianMonoidalCategory.lift_snd, ← reassoc_of% sq.w, joinCylinder_color]
    obtain ⟨v, hv, hv'⟩ := H _ w k hk hn (f ≫ fst _ _) (by rw [← hf]; exact sq.w)
    refine ⟨⟨⟨lift v _, ?_, hv'⟩⟩⟩
    rw [hf, ← hv]
    exact CartesianMonoidalCategory.comp_lift _ _ _
  intro m w k hk hn u h
  have h₀ {T T' : SSet.{u}} (v : T ⟶ B) (a : T ⟶ T') (x : T' ⟶ B) :
      lift v (a ≫ (x ≫ simplicialJoinInl B B) ≫ joinColor B B) ≫ joinCylinder B =
        v ≫ simplicialJoinInl B B := by
    simpa using lift_joinCylinder_zero (𝟙 T) v (a ≫ (x ≫ simplicialJoinInl B B) ≫ joinColor B B)
      (by rw [Category.assoc, inl_color]; rfl)
  have h₁ {T T' : SSet.{u}} (v : T ⟶ B) (a : T ⟶ T') (x : T' ⟶ B) :
      lift v (a ≫ (x ≫ simplicialJoinInr B B) ≫ joinColor B B) ≫ joinCylinder B =
        v ≫ simplicialJoinInr B B := by
    simpa using lift_joinCylinder_one (𝟙 T) v (a ≫ (x ≫ simplicialJoinInr B B) ≫ joinColor B B)
      (by rw [Category.assoc, inr_color]; rfl)
  cases SimplicialSet.joinCases w with
  | inl v =>
    exact ⟨v, by rw [← cancel_mono (simplicialJoinInl B B), Category.assoc, ← h, h₀],
      by simpa using h₀ v (𝟙 _) v⟩
  | inr v =>
    exact ⟨v, by rw [← cancel_mono (simplicialJoinInr B B), Category.assoc, ← h, h₁],
      by simpa using h₁ v (𝟙 _) v⟩
  | @mixed p q w x y hx hy =>
    have h₀ : stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ w ≫ joinColor B B =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [reassoc_of% hx, inl_color, SSet.comp_const]
    have h₁ : stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ w ≫ joinColor B B =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      rw [reassoc_of% hy, inr_color, SSet.comp_const]
    obtain ⟨v, rfl⟩ := Quasicategory.hornFilling hk hn u
    obtain ⟨⟨r, hr⟩, s, hs⟩ := blocks_in_horn.{u} p q k hk hn
    refine ⟨v, rfl, (SimplicialSet.uniqueMixedSimplices_simplicialJoin B B (r ≫ (horn _ k).ι ≫ v)
      (s ≫ (horn _ k).ι ≫ v)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩⟩
    · rw [lift_joinCylinder_zero _ _ _ h₀, reassoc_of% hr]
    · rw [lift_joinCylinder_one _ _ _ h₁, reassoc_of% hs]
    · rw [← hr, Category.assoc, ← h]
      exact lift_joinCylinder_zero _ _ _ (by rw [reassoc_of% hr, h₀])
    · rw [← hs, Category.assoc, ← h]
      exact lift_joinCylinder_one _ _ _ (by rw [reassoc_of% hs, h₁])

end

end HigherAlgebra.Quasicategory
