module

public import HigherAlgebra.Quasicategories.Collage
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity

/-!
# Families of maps from a join to a collage

Let `T` be a simplicial set of parameters. There is a canonical map from `(X ⋆ Y) ⊗ T` to
`(X ⊗ T) ⋆ (Y ⊗ T)`. We use it to describe families of maps from a join `X ⋆ Y` to the collage of
two maps `i : A ⟶ B` and `g : Z ⟶ B`: such a family is given by a family of maps to `B` with lifts
of the restrictions to `X` and `Y`.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open LeanFormalizations.Quasicategories (simplicialJoinColor_eq)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {A B X Y Z T : SSet.{u}} {i : A ⟶ B} {g : Z ⟶ B}

private theorem from_join (X Y : SSet.{u}) :
    ⋆[stdSimplex.isTerminalObj₀.from X, stdSimplex.isTerminalObj₀.from Y] =
      joinColor X Y ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv :=
  (Iso.eq_comp_inv _).2 (simplicialJoinColor_eq X Y).symm

private theorem isPullback_tensor (X Y : SSet.{u}) :
    IsPullback (fst X Y) (snd X Y) (stdSimplex.isTerminalObj₀.from X)
      (stdSimplex.isTerminalObj₀.from Y) :=
  IsPullback.of_isLimit' ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    (PullbackCone.IsLimit.mk _ (fun s ↦ lift s.fst s.snd) (fun _ ↦ by simp) (fun _ ↦ by simp)
      fun s m h₁ h₂ ↦ CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
        (by simpa using h₂))

private theorem exists_joinTensor (X Y T : SSet.{u}) :
    ∃ f : simplicialJoin X Y ⊗ T ⟶ simplicialJoin (X ⊗ T) (Y ⊗ T),
      f ≫ ⋆[fst X T, fst Y T] = fst _ _ ∧
        f ≫ ⋆[snd X T, snd Y T] = lift (snd _ _) (fst _ _ ≫ joinColor X Y) ≫ joinCylinder T := by
  refine (isPullback_join (isPullback_tensor X T) (isPullback_tensor Y T)).exists_lift _ _ ?_
  have h : fst _ _ ≫ joinColor X Y =
      (lift (snd _ _) (fst _ _ ≫ joinColor X Y) ≫ joinCylinder T) ≫ joinColor T T := by
    rw [Category.assoc, joinCylinder_color, CartesianMonoidalCategory.lift_snd]
  rw [from_join, from_join]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans (Category.assoc _ _ _)

/-- The canonical map from a product with a join. -/
private def joinTensor (X Y T : SSet.{u}) :
    simplicialJoin X Y ⊗ T ⟶ simplicialJoin (X ⊗ T) (Y ⊗ T) :=
  (exists_joinTensor X Y T).choose

private theorem joinTensor_map (X Y T : SSet.{u}) :
    joinTensor X Y T ≫ ⋆[simplicialJoinInl X Y ▷ T, simplicialJoinInr X Y ▷ T] =
      lift (𝟙 _) (fst _ _ ≫ joinColor X Y) ≫ joinCylinder _ := by
  obtain ⟨h₁, h₂⟩ := (exists_joinTensor X Y T).choose_spec
  have hn {Z : SSet.{u}} (v : simplicialJoin X Y ⊗ T ⟶ Z) :
      (lift (𝟙 _) (fst _ _ ≫ joinColor X Y) ≫ joinCylinder _) ≫ ⋆[v, v] =
        lift v (fst _ _ ≫ joinColor X Y) ≫ joinCylinder _ := by
    rw [Category.assoc, ← joinCylinder_naturality]
    simp
  refine (isPullback_join (isPullback_tensor _ T) (isPullback_tensor _ T)).hom_ext ?_ ?_
  · rw [hn, Category.assoc, simplicialJoin_map_comp_map]
    simp only [CartesianMonoidalCategory.whiskerRight_fst]
    rw [← simplicialJoin_map_comp_map]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    have h := lift_color_joinCylinder (𝟙 (simplicialJoin X Y))
    rw [Category.comp_id, Category.comp_id] at h
    rw [← h, ← Category.assoc]
    simp
  · rw [hn, Category.assoc, simplicialJoin_map_comp_map]
    simp only [CartesianMonoidalCategory.whiskerRight_snd]
    exact h₂

private theorem inl_joinTensor (X Y T : SSet.{u}) :
    simplicialJoinInl X Y ▷ T ≫ joinTensor X Y T = simplicialJoinInl _ _ := by
  obtain ⟨h₁, h₂⟩ := (exists_joinTensor X Y T).choose_spec
  refine (isPullback_join (isPullback_tensor X T) (isPullback_tensor Y T)).hom_ext ?_ ?_
  · rw [Category.assoc, simplicialJoinInl_naturality]
    exact (congrArg (_ ≫ ·) h₁).trans (CartesianMonoidalCategory.whiskerRight_fst _ _)
  · rw [Category.assoc, simplicialJoinInl_naturality]
    refine (congrArg (_ ≫ ·) h₂).trans ((lift_joinCylinder_zero _ _ _ ?_).trans ?_)
    · rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, inl_color, SSet.comp_const]
    · rw [CartesianMonoidalCategory.whiskerRight_snd]

private theorem inr_joinTensor (X Y T : SSet.{u}) :
    simplicialJoinInr X Y ▷ T ≫ joinTensor X Y T = simplicialJoinInr _ _ := by
  obtain ⟨h₁, h₂⟩ := (exists_joinTensor X Y T).choose_spec
  refine (isPullback_join (isPullback_tensor X T) (isPullback_tensor Y T)).hom_ext ?_ ?_
  · rw [Category.assoc, simplicialJoinInr_naturality]
    exact (congrArg (_ ≫ ·) h₁).trans (CartesianMonoidalCategory.whiskerRight_fst _ _)
  · rw [Category.assoc, simplicialJoinInr_naturality]
    refine (congrArg (_ ≫ ·) h₂).trans ((lift_joinCylinder_one _ _ _ ?_).trans ?_)
    · rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, inr_color, SSet.comp_const]
    · rw [CartesianMonoidalCategory.whiskerRight_snd]

/-- A family of maps from a join to the collage of `i` and `g` is given by a family of maps to the
base, with a lift to `A` of its restriction to the first factor and a lift to `Z` of its restriction
to the second factor. -/
theorem exists_join_tensor_collage (a : X ⊗ T ⟶ A) (z : Y ⊗ T ⟶ Z) (b : simplicialJoin X Y ⊗ T ⟶ B)
    (ha : simplicialJoinInl X Y ▷ T ≫ b = a ≫ i) (hz : simplicialJoinInr X Y ▷ T ≫ b = z ≫ g) :
    ∃ f : simplicialJoin X Y ⊗ T ⟶ collage i g, f ≫ collageToBase i g = b ∧
      simplicialJoinInl X Y ▷ T ≫ f = a ≫ collageInl i g ∧
        simplicialJoinInr X Y ▷ T ≫ f = z ≫ collageInr i g := by
  have h : IsCollagePair i g (joinTensor X Y T ≫ ⋆[a, z]) b := by
    rw [IsCollagePair, Category.assoc, Category.assoc, map_joinColor, simplicialJoin_map_comp_map,
      ← ha, ← hz, ← simplicialJoin_map_comp_map, reassoc_of% joinTensor_map,
      ← joinCylinder_naturality]
    simp only [← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.lift_snd]
      have h := (congrArg (· ≫ joinColor _ _) (joinTensor_map X Y T)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (joinCylinder_color _)))
      rw [Category.assoc, map_joinColor, CartesianMonoidalCategory.lift_snd] at h
      exact h
  refine ⟨collageLift _ _ h, collageLift_toBase _ _ _, ?_, ?_⟩
  · refine collage_hom_ext ?_ ?_
    · rw [Category.assoc, collageLift_toJoin, reassoc_of% inl_joinTensor,
        simplicialJoinInl_naturality, Category.assoc, collageInl_toJoin]
    · rw [Category.assoc, collageLift_toBase, Category.assoc, collageInl_toBase, ha]
  · refine collage_hom_ext ?_ ?_
    · rw [Category.assoc, collageLift_toJoin, reassoc_of% inr_joinTensor,
        simplicialJoinInr_naturality, Category.assoc, collageInr_toJoin]
    · rw [Category.assoc, collageLift_toBase, Category.assoc, collageInr_toBase, hz]

end

end HigherAlgebra.Quasicategory
