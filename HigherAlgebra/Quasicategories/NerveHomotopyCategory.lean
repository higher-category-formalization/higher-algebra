module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The homotopy category of the nerve of a category

The homotopy category of the nerve of a category `A` is equivalent to `A`. We define the functor in
one direction for categories in all universes. It sends a vertex to its object and the class of an
edge to its morphism.
-/

@[expose] public section

open CategoryTheory SSet.HomotopyCategory
open scoped Simplicial

universe v w

namespace HigherAlgebra.Quasicategories

variable (A : Type w) [Category.{v} A]

/-- The functor from the homotopy category of the nerve of `A` to `A`. It sends a vertex to its
object and the class of an edge to its morphism. -/
noncomputable def nerveHomotopyCategoryFunctor : (nerve A).HomotopyCategory ⥤ A :=
  SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj (nerve A))
    (fun x ↦ nerveEquiv x)
    (fun e ↦ nerve.homEquiv (SSet.Edge.ofTruncated e))
    (fun x ↦ nerve.homEquiv_id x) (fun h ↦ nerve.homEquiv_comp h)

/-- The value of the functor at the class of an edge. -/
theorem nerveHomotopyCategoryFunctor_map {x y : (nerve A) _⦋0⦌} (e : SSet.Edge x y) :
    (nerveHomotopyCategoryFunctor A).map (homMk e) = nerve.homEquiv e :=
  Category.id_comp _

/-- The homotopy category of the nerve of `A` is equivalent to `A`. -/
instance : (nerveHomotopyCategoryFunctor A).IsEquivalence where
  essSurj := ⟨fun a ↦ ⟨mk (nerveEquiv.symm a), ⟨Iso.refl _⟩⟩⟩
  full := ⟨fun {x y} f ↦ by
    induction x using SSet.HomotopyCategory.rec with | mk x => ?_
    induction y using SSet.HomotopyCategory.rec with | mk y => ?_
    exact ⟨homMk (nerve.homEquiv.symm f),
      (nerveHomotopyCategoryFunctor_map A _).trans (Equiv.apply_symm_apply _ _)⟩⟩
  faithful := ⟨fun {x y} f g h ↦ by
    induction x using SSet.HomotopyCategory.rec with | mk x => ?_
    induction y using SSet.HomotopyCategory.rec with | mk y => ?_
    obtain ⟨f, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
    obtain ⟨g, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
    exact congrArg homMk (nerve.homEquiv.injective
      ((nerveHomotopyCategoryFunctor_map A f).symm.trans
        (h.trans (nerveHomotopyCategoryFunctor_map A g))))⟩

end HigherAlgebra.Quasicategories
