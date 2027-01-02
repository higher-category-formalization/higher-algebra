module

public import HigherAlgebra.FinitePointed.SubsetLevelPullback
public import HigherAlgebra.Operad.FreeAlgebras.SubsetCover
public import HigherAlgebra.Quasicategories.Collage
public import HigherAlgebra.Quasicategories.LiftMappingSpaces
import HigherAlgebra.Quasicategories.CollageSlices
import HigherAlgebra.Quasicategories.LiftMappingSpacesCells

/-!
# Restriction of maps along simplices of the base

Let `p : B ⟶ N(Fin∗)` be a map and `g` a map to `B` from the objects of `B` with a chosen subset of
their inputs. We consider maps of lifts on the collage of `i : A ⟶ B` and `g`. Such maps are
determined by their restrictions to `A` if this holds for the chosen subsets along each simplex
of `B`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherAlgebra.Quasicategory HigherAlgebra.FinitePointed
open HigherAlgebra.FinitePointed.ChosenSubset (projection)
open HigherAlgebra.FinitePointed.SubsetLevel (chosenSubsetFunctor levelMap isPullback_levelMap)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Operad.FreeAlgebras

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {A B C O : SSet.{u}} {q : C ⟶ O} {i : A ⟶ B} (p : B ⟶ FinitePointed.nerve.{u})
  {m : ℕ}

/-- The chain of finite pointed sets given by a simplex of `B`. -/
def simplexChain (x : (Δ[m] : SSet.{u}) ⟶ B) : ComposableArrows FinitePointed.{u} m :=
  SSet.yonedaEquiv (x ≫ p)

private theorem levelMap_comp (x : (Δ[m] : SSet.{u}) ⟶ B) : (levelMap (simplexChain p x) ≫ x) ≫ p =
    nerveMap (chosenSubsetFunctor (simplexChain p x)) ≫ nerveMap projection := by
  rw [(isPullback_levelMap _).w, simplexChain, Equiv.symm_apply_apply, Category.assoc]

/-- The chosen subsets along a simplex of `B`, as objects of `B` with a chosen subset of their
inputs. -/
def levelToCover (x : (Δ[m] : SSet.{u}) ⟶ B) :
    CategoryTheory.nerve (SubsetLevel (simplexChain p x)) ⟶ subsetCover p :=
  pullback.lift (levelMap _ ≫ x) (nerveMap (chosenSubsetFunctor _)) (levelMap_comp p x)

/-- The objects of `B` given by the chosen subsets along a simplex. -/
@[reassoc (attr := simp)]
theorem levelToCover_fst (x : (Δ[m] : SSet.{u}) ⟶ B) :
    levelToCover p x ≫ pullback.fst _ _ = levelMap _ ≫ x := pullback.lift_fst _ _ _

/-- The finite pointed sets given by the chosen subsets along a simplex. -/
@[reassoc (attr := simp)]
theorem levelToCover_snd (x : (Δ[m] : SSet.{u}) ⟶ B) :
    levelToCover p x ≫ pullback.snd _ _ = nerveMap (chosenSubsetFunctor _) :=
  pullback.lift_snd _ _ _

private theorem isPullback_levelToCover (x : (Δ[m] : SSet.{u}) ⟶ B) :
    IsPullback (levelToCover p x) (levelMap _) (pullback.fst p (nerveMap projection)) x := by
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := p) ?_ (levelToCover_fst p x)
    (IsPullback.of_hasPullback _ _).flip
  have h := isPullback_levelMap (simplexChain p x)
  rw [simplexChain, Equiv.symm_apply_apply] at h
  rwa [levelToCover_snd]

private theorem isPullback_collageInl {Z Z' : SSet.{u}} (g : Z ⟶ B) (f : Z ⟶ Z') :
    IsPullback (collageInl i g) (𝟙 A) (collageToJoin i g ≫ ⋆[𝟙 A, f]) (simplicialJoinInl A Z') := by
  have := mono_joinInl A Z'
  have hi : collageInl i g ≫ collageToJoin i g ≫ ⋆[𝟙 A, f] = simplicialJoinInl A Z' := by
    rw [collageInl_toJoin_assoc, simplicialJoinInl_naturality, Category.id_comp]
  refine ⟨⟨by rw [hi, Category.id_comp]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ s.snd) (fun s ↦ ?_) (fun s ↦ Category.comp_id _) fun s t _ h ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := exists_collageInl s.fst (by
      have h := congrArg (· ≫ joinColor A Z') s.condition
      simp only [Category.assoc, map_joinColor, inl_color, SSet.comp_const] at h
      rw [Category.assoc, h])
    have h : a ≫ simplicialJoinInl A Z' = s.snd ≫ simplicialJoinInl A Z' := by
      rw [← s.condition, ← ha, Category.assoc, hi]
    rw [← ha, (cancel_mono _).1 h]
  · exact (Category.comp_id _).symm.trans h

/-- Maps of lifts on the collage of `i` and a map `g` from the objects of `B` with a chosen subset
are determined by their restrictions to `A`, if this holds for the collages of `i` and the chosen
subsets along every simplex of `B`. -/
theorem trivialKanFibrations_liftHomMap_subsetCover [O.Quasicategory]
    (hq : categoricalFibrations q) (g : subsetCover p ⟶ B) {h k : collage i g ⟶ C}
    (w : h ≫ q = k ≫ q)
    (hs : ∀ (m : ℕ) (x : (Δ[m] : SSet.{u}) ⟶ B), trivialKanFibrations (liftHomMap w
      (y := collageMap i (levelToCover p x) rfl) (collageInl i (levelToCover p x ≫ g))
      (collageInl_map _ _))) :
    trivialKanFibrations (liftHomMap w (collageInl i g) (Category.comp_id _)) := by
  let π : collage i g ⟶ simplicialJoin A B :=
    collageToJoin i g ≫ ⋆[𝟙 A, pullback.fst p (nerveMap projection)]
  have sq₀ : IsPullback (𝟙 A) (collageInl i g) (simplicialJoinInl A B) π :=
    (isPullback_collageInl g _).flip
  refine (trivialKanFibrations_liftHomMap_iff_of_iso w (Iso.refl _) sq₀.isoPullback.symm
    (by simp) rfl _ (by simp) (by simp)).1
    (trivialKanFibrations_liftHomMap_of_simplices w π (𝟙 _) hq fun m x ↦ ?_)
  have sq : IsPullback (collageToJoin i (levelToCover p x ≫ g) ≫ ⋆[𝟙 A, levelMap _])
      (collageMap i (levelToCover p x) rfl) ⋆[𝟙 A, x] π :=
    ((isPullback_collageMap (levelToCover p x) rfl).flip.paste_horiz
      (isPullback_join (IsPullback.of_id_fst (f := 𝟙 A)) (isPullback_levelToCover p x).flip))
  refine (trivialKanFibrations_liftHomMap_iff_of_iso w sq.isoPullback.symm sq₀.isoPullback.symm
    ?_ _ (collageInl_map _ _) ?_ ?_).2 (hs m x)
  · refine sq.hom_ext ?_ ?_
    · have h : collageInl i (levelToCover p x ≫ g) ≫ collageToJoin i _ ≫ ⋆[𝟙 A, levelMap _] =
          simplicialJoinInl A _ := by
        rw [collageInl_toJoin_assoc, simplicialJoinInl_naturality, Category.id_comp]
      have h' : pullback.fst (simplicialJoinInl A B) π = sq₀.isoPullback.inv := by
        rw [← sq₀.isoPullback_inv_fst, Category.comp_id]
      simp only [Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_fst, h,
        pullback.lift_fst, h']
    · simp only [Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_snd, collageInl_map,
        pullback.lift_snd]
  · exact sq.isoPullback_inv_snd.trans (Category.comp_id _).symm
  · exact sq₀.isoPullback_inv_snd.trans (Category.comp_id _).symm

end

end HigherAlgebra.Operad.FreeAlgebras
