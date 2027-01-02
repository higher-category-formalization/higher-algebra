module

public import HigherAlgebra.Quasicategories.CollageSlices
public import HigherAlgebra.RelativeSlices.ColimitsOver

/-!
# Cones on the relative slices of a collage

Let `i : A ⟶ B` be a map of ∞-categories, and let `h` be a map from the collage of `i` and the
identity of `B` to an ∞-category `C` over `O`. We say that `h` is free at an object `b` of `B` if
the cone given by `h` on the relative slice of `A` over `b` is a colimit for all cones over a given
class of maps out of `b`. We prove that this condition can be used in the collage of `i` and any map
`g : Z ⟶ B`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open HigherAlgebra.RelativeSlices
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {A B C O Z : SSet.{u}}

/-- The cone in the collage of `i` and the identity of `B` on the relative slice of `A` over an
object `b` of `B`. -/
@[expose] def freeCone (i : A ⟶ B) (b : (Δ[0] : SSet.{u}) ⟶ B) :
    simplicialJoin (relativeLink i b) (Δ[0] : SSet.{u}) ⟶ collage i (𝟙 B) :=
  collageOfJoin (linkEvaluation i b) (linkProjection i b) b (linkEvaluation_inl _ _)
    ((linkEvaluation_inr _ _).trans (Category.comp_id _).symm)

/-- The map `h` is free at `b` for the class `W` of maps in `B` if the cone given by `h` on the
relative slice of `A` over `b` is a colimit over each cone whose last map belongs to `W`. Here `h`
is meant to be a map over `O`, so that `h ≫ q` is the map `collageToBase i (𝟙 B) ≫ j`. -/
@[expose] def IsFreeAt (q : C ⟶ O) (j : B ⟶ O) (i : A ⟶ B) (h : collage i (𝟙 B) ⟶ C)
    (W : (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ B) → Prop)
    (b : (Δ[0] : SSet.{u}) ⟶ B) : Prop :=
  ∀ e : simplicialJoin (simplicialJoin (relativeLink i b) Δ[0]) (Δ[0] : SSet.{u}) ⟶ B,
    simplicialJoinInl _ _ ≫ e = linkEvaluation i b →
      W (⋆[simplicialJoinInr _ _, 𝟙 (Δ[0] : SSet.{u})] ≫ e) →
        IsColimitOverCone q (freeCone i b ≫ h) (e ≫ j)

/-- If `h` is free at the image of `z`, then the cone on the relative slice of `A` over `z` in the
collage of `i` and `g` is a colimit over each cone whose last map belongs to the given class. -/
theorem IsFreeAt.isColimitOverCone_collageInl {q : C ⟶ O} [InnerFibration q] {j : B ⟶ O} {i : A ⟶ B}
    {h : collage i (𝟙 B) ⟶ C} {W : (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ B) → Prop}
    {g : Z ⟶ B} {z : (Δ[0] : SSet.{u}) ⟶ Z} (hz : IsFreeAt q j i h W (z ≫ g))
    {σ : (Δ[0] : SSet.{u}) ⟶ collage i g} (hσ : z ≫ collageInr i g = σ)
    (e : simplicialJoin (simplicialJoin (relativeLink (collageInl i g) σ) Δ[0])
      (Δ[0] : SSet.{u}) ⟶ collage i g)
    (he : simplicialJoinInl _ _ ≫ e = linkEvaluation (collageInl i g) σ)
    (hW : W (⋆[simplicialJoinInr _ _, 𝟙 (Δ[0] : SSet.{u})] ≫ e ≫ collageToBase i g)) :
    IsColimitOverCone q
      (linkEvaluation (collageInl i g) σ ≫ collageMap i g (Category.comp_id g) ≫ h)
      (e ≫ collageToBase i g ≫ j) := by
  have w : collageInl i g ≫ collageToBase i g = 𝟙 A ≫ i := by
    rw [collageInl_toBase, Category.id_comp]
  have hσ' : σ ≫ collageToBase i g = z ≫ g := by rw [← hσ, Category.assoc, collageInr_toBase]
  have := isIso_linkPostcomp_collageToBase z hσ hσ' w
  let r := inv (linkPostcomp w hσ')
  have hr : ⋆[r, 𝟙 (Δ[0] : SSet.{u})] ≫ linkEvaluation (collageInl i g) σ ≫ collageToBase i g =
      linkEvaluation i (z ≫ g) := by
    rw [← linkPostcomp_evaluation w hσ', ← Category.assoc, ← Functor.map_comp,
      prod_comp, Category.comp_id, IsIso.inv_hom_id, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hc : ⋆[r, 𝟙 (Δ[0] : SSet.{u})] ≫ linkEvaluation (collageInl i g) σ ≫
      collageMap i g (Category.comp_id g) = freeCone i (z ≫ g) := by
    have hp : r ≫ linkProjection (collageInl i g) σ = linkProjection i (z ≫ g) := by
      rw [IsIso.inv_comp_eq, linkPostcomp_projection, Category.comp_id]
    refine collage_hom_ext_of_join (linkProjection i (z ≫ g)) (z ≫ g) ?_ ?_
      (inl_collageOfJoin _ _ _ _ _) (inr_collageOfJoin _ _ _ _ _) ?_
    · rw [reassoc_of% simplicialJoinInl_naturality, linkEvaluation_inl_assoc, collageInl_map,
        reassoc_of% hp]
    · rw [reassoc_of% simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr_assoc,
        ← hσ, Category.assoc, collageInr_map, Category.assoc]
    · rw [Category.assoc, Category.assoc, collageMap_toBase, hr, freeCone, collageOfJoin_toBase]
  refine isColimitOverCone_of_isRightAnodyne (i := r) (fun _ _ _ _ ↦ inferInstance) ?_
  have key := hz (⋆[⋆[r, 𝟙 (Δ[0] : SSet.{u})], 𝟙 (Δ[0] : SSet.{u})] ≫ e ≫ collageToBase i g)
    (by rw [reassoc_of% simplicialJoinInl_naturality, reassoc_of% he, hr])
    (by
      rw [← Category.assoc, ← Functor.map_comp, prod_comp, simplicialJoinInr_naturality,
        Category.id_comp]
      exact hW)
  rw [← hc] at key
  simpa only [Category.assoc] using key

end

end HigherAlgebra.Quasicategory
