module

public import HigherToposTheory.Chapter6.FiniteLimitCompletionRestriction
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# Full subcategories of simplicial sets of maps

Let `K` and `C` be simplicial sets. A property of maps from `K` to `C` gives the full simplicial
subset `functorSubcategory K C R` of the simplicial set of all maps. This file describes the maps to
this simplicial subset. In particular, restriction along a map `K' ⟶ K` gives a map between two such
simplicial subsets when it respects the properties.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι
  restrictFunctors_ι_assoc)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K K' K'' B C : SSet.{u}} {R : (K ⟶ C) → Prop} {R' : (K' ⟶ C) → Prop}
  {R'' : (K'' ⟶ C) → Prop}

/-- Restriction along `f` on the vertices of the simplicial set of maps. -/
theorem functionSpaceVertexEquiv_symm_pre (f : K' ⟶ K) (x : ((ihom K).obj C) _⦋0⦌) :
    (functionSpaceVertexEquiv _ C).symm (((pre f).app C).app _ x) =
      f ≫ (functionSpaceVertexEquiv _ C).symm x := by
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv _ C).surjective x
  rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The vertices of a map to `functorSubcategory K C R` have the property `R`. -/
theorem property_of_hom (g : B ⟶ (functorSubcategory K C R : SSet.{u})) (b : B _⦋0⦌) :
    R ((functionSpaceVertexEquiv _ C).symm ((g ≫ (functorSubcategory K C R).ι).app _ b)) :=
  (mem_fullSubcategory_obj_zero _ _).1 (g.app _ b).2

/-- A map to the simplicial set of maps factors through `functorSubcategory K C R` if its vertices
have the property `R`. -/
noncomputable def liftFunctors (g : B ⟶ (ihom K).obj C)
    (hg : ∀ b : B _⦋0⦌, R ((functionSpaceVertexEquiv _ C).symm (g.app _ b))) :
    B ⟶ (functorSubcategory K C R : SSet.{u}) :=
  Subcomplex.lift g (range_le_fullSubcategory_of_vertices _ _ hg)

/-- The map `liftFunctors g hg` is a factorization of `g`. -/
@[reassoc (attr := simp)]
theorem liftFunctors_ι (g : B ⟶ (ihom K).obj C)
    (hg : ∀ b : B _⦋0⦌, R ((functionSpaceVertexEquiv _ C).symm (g.app _ b))) :
    liftFunctors g hg ≫ (functorSubcategory K C R).ι = g :=
  Subcomplex.lift_ι _ _

/-- Restriction is compatible with composition. -/
theorem restrictFunctors_comp (f : K' ⟶ K) (g : K'' ⟶ K') (h : ∀ F, R F → R' (f ≫ F))
    (h' : ∀ F, R' F → R'' (g ≫ F)) (h'' : ∀ F, R F → R'' ((g ≫ f) ≫ F)) :
    restrictFunctors f h ≫ restrictFunctors g h' = restrictFunctors (g ≫ f) h'' := by
  rw [← cancel_mono (functorSubcategory K'' C R'').ι, Category.assoc, restrictFunctors_ι,
    restrictFunctors_ι_assoc, restrictFunctors_ι, pre_map, NatTrans.comp_app]

/-- If all maps have the property `R`, then `functorSubcategory K C R` is the whole simplicial set
of maps. -/
theorem isIso_functorSubcategory_ι (h : ∀ F, R F) : IsIso (functorSubcategory K C R).ι :=
  ⟨liftFunctors (𝟙 _) fun _ ↦ h _, by
    rw [← cancel_mono (functorSubcategory K C R).ι, Category.assoc, liftFunctors_ι,
      Category.comp_id, Category.id_comp], liftFunctors_ι _ _⟩

end HigherAlgebra.Quasicategory
