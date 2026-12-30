module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherAlgebra.Quasicategory.MapsOver
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

/-!
# Functors preserving coCartesian edges

In the space of maps over a fixed base, preservation of coCartesian edges is
invariant under equivalence. For the full subcategory to be a quasicategory
it suffices that the target map be an inner fibration.
-/

@[expose] public section

open CategoryTheory SSet
open HigherToposTheory (IsCocartesianEdge fullSubcategory overMappingSpace
  overMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S)

/-- The property of a functor over the base that it preserves coCartesian edges. -/
noncomputable def cocartesianFunctorProperty :
    ObjectProperty (overMappingSpace (Over.mk p) (Over.mk q)).HomotopyCategory := fun A =>
  let F := (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q)
    (HomotopyCategory.objEquiv A)).left
  ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)

private theorem overMapsQuasicategory [InnerFibration q] :
    (overMappingSpace (Over.mk p) (Over.mk q)).Quasicategory :=
  have : InnerFibration (Over.mk q).hom := ‹InnerFibration q›
  HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _

/-- Functors over a base preserving coCartesian edges form a quasicategory. -/
theorem quasicategory_cocartesianFunctors [InnerFibration q] :
    (fullSubcategory _ (cocartesianFunctorProperty p q) : SSet.{u}).Quasicategory := by
  have := overMapsQuasicategory p q
  exact HigherToposTheory.fullSubcategory_quasicategory _

/-- An equivalence of functors over the base preserves the condition that a functor
carries coCartesian edges to coCartesian edges. -/
theorem cocartesianFunctorProperty_isClosedUnderIsomorphisms [Y.Quasicategory]
    [S.Quasicategory] [InnerFibration q] :
    (cocartesianFunctorProperty p q).IsClosedUnderIsomorphisms where
  of_iso {A B} i hA := by
    have := overMapsQuasicategory p q
    have : (Over.mk q).left.Quasicategory := ‹Y.Quasicategory›
    obtain ⟨H, _, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv A)
      (G := HomotopyCategory.objEquiv B) i
    intro e he
    exact (isCocartesianEdge_comp_iff_of_homotopy (q := q) H hH e).mp (hA e he)

end HigherAlgebra.Quasicategory
