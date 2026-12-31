module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Maps of simplicial sets given by relations

A relation between the simplices of `B` and the simplices of `Z` that is compatible with the
simplicial structure and is the graph of a map in each degree defines a map `B ⟶ Z`. So a map can be
glued from maps on pieces of `B`, if these pieces cover `B` and the maps agree on their overlaps.
-/

public section

open CategoryTheory

universe u

namespace HigherAlgebra.SimplicialSet

/-- A natural relation that is the graph of a map in each degree is the graph of a map. -/
theorem exists_hom_of_relation {B Z : SSet.{u}} (r : ∀ n, B.obj n → Z.obj n → Prop)
    (hr : ∀ {n m} (f : n ⟶ m) {x z}, r n x z → r m (B.map f x) (Z.map f z))
    (exists_rel : ∀ n x, ∃ z, r n x z) (eq : ∀ {n x z z'}, r n x z → r n x z' → z = z') :
    ∃ g : B ⟶ Z, ∀ {n x z}, r n x z → g.app n x = z := by
  choose g hg using exists_rel
  refine ⟨⟨fun n ↦ ↾(g n), fun n m f ↦ ?_⟩, fun h ↦ eq (hg _ _) h⟩
  ext x
  exact eq (hg _ _) (hr f (hg _ _))

end HigherAlgebra.SimplicialSet
