module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
-- The family that corresponds to a map to `overMappingSpace` is the curried first projection. This
-- is the definition of `overMappingSpaceHomEquiv`, which is not exposed.
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherAlgebra.Quasicategory.MapsOverFamilies

/-!
# Precomposition of maps over a base

Let `i : A ⟶ B`, `b : B ⟶ S` and `q : X ⟶ S` be maps of simplicial sets. Restriction along `i`
takes maps `B ⟶ X` over `b` to maps `A ⟶ X` over `i ≫ b`. It can be defined by restriction of the
universal family of maps over `b`. We show that this map is the restriction of the precomposition
map on the simplicial sets of all maps (`overMappingSpaceHomEquiv_symm_whiskerRight_fst`). The same
comparison holds for maps with a given property (`comp_mapsOverInclusion_iff`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory (overMappingSpace overMappingSpaceHomEquiv)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)

universe u

namespace HigherAlgebra.Quasicategory

variable {A B S X T : SSet.{u}}

/-- The family that corresponds to a map to the simplicial set of maps over `S`. -/
theorem overMappingSpaceHomEquiv_val (b : B ⟶ S) (q : X ⟶ S)
    (g : T ⟶ overMappingSpace (Over.mk b) (Over.mk q)) :
    (overMappingSpaceHomEquiv (Over.mk b) (Over.mk q) T g).val =
      uncurry (g ≫ pullback.fst ((ihom B).map q) (functionSpaceDiagramPoint b)) := by
  rfl

/-- The map that restricts the universal family of maps over `b` along `i : A ⟶ B` is compatible
with precomposition with `i` on the simplicial sets of all maps. -/
theorem overMappingSpaceHomEquiv_symm_whiskerRight_fst (i : A ⟶ B) (b : B ⟶ S) (q : X ⟶ S)
    (h : (i ▷ overMappingSpace (Over.mk b) (Over.mk q) ≫
      (overMappingSpaceHomEquiv (Over.mk b) (Over.mk q) _ (𝟙 _)).val) ≫ q =
        CartesianMonoidalCategory.fst A _ ≫ i ≫ b) :
    (overMappingSpaceHomEquiv (Over.mk (i ≫ b)) (Over.mk q) _).symm ⟨_, h⟩ ≫
        pullback.fst ((ihom A).map q) (functionSpaceDiagramPoint (i ≫ b)) =
      pullback.fst ((ihom B).map q) (functionSpaceDiagramPoint b) ≫ (pre i).app X := by
  let E := overMappingSpaceHomEquiv (Over.mk (i ≫ b)) (Over.mk q)
    (overMappingSpace (Over.mk b) (Over.mk q))
  apply uncurry_injective
  refine (overMappingSpaceHomEquiv_val _ _ _).symm.trans
    ((congrArg Subtype.val (E.apply_symm_apply ⟨_, h⟩)).trans ?_)
  dsimp only
  rw [overMappingSpaceHomEquiv_val, Category.id_comp, uncurry_pre_app]

/-- A map from the maps over `b` with the property `Q` to the maps over `i ≫ b` with the property
`Q'` is precomposition with `i` if and only if it is compatible with the restriction of the
universal family of maps over `b`. -/
theorem comp_mapsOverInclusion_iff {i : A ⟶ B} {b : B ⟶ S} {q : X ⟶ S} {Q : (B ⟶ X) → Prop}
    {Q' : (A ⟶ X) → Prop} (h : (i ▷ overMappingSpace (Over.mk b) (Over.mk q) ≫
      (overMappingSpaceHomEquiv (Over.mk b) (Over.mk q) _ (𝟙 _)).val) ≫ q =
        CartesianMonoidalCategory.fst A _ ≫ i ≫ b)
    (θ : (mapsOverSubcomplex b q Q : SSet.{u}) ⟶ (mapsOverSubcomplex (i ≫ b) q Q' : SSet.{u})) :
    θ ≫ mapsOverInclusion (i ≫ b) q Q' = mapsOverInclusion b q Q ≫ (pre i).app X ↔
      θ ≫ (mapsOverSubcomplex (i ≫ b) q Q').ι = (mapsOverSubcomplex b q Q).ι ≫
        (overMappingSpaceHomEquiv (Over.mk (i ≫ b)) (Over.mk q) _).symm ⟨_, h⟩ := by
  have := mono_overMappingSpace_fst (i ≫ b) q
  rw [← cancel_mono (pullback.fst ((ihom A).map q) (functionSpaceDiagramPoint (i ≫ b))),
    Category.assoc, Category.assoc, overMappingSpaceHomEquiv_symm_whiskerRight_fst]
  exact Iff.rfl

end HigherAlgebra.Quasicategory
