module

public import HigherToposTheory.Chapter1.WeakContractibility
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.RightMappingSpaces
import HigherAlgebra.Operad.Generalized.ObjectsOverZero
import HigherAlgebra.Pointed.ZeroMorphism
import HigherAlgebra.Quasicategory.RelativelyFinal
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality

/-!
# Contractible Kan complexes among quasicategories

Let `K` be a quasicategory. The following conditions are equivalent.

* `K` is a Kan complex and weakly contractible.
* The map from `K` to the point is a categorical equivalence
  (`kanComplex_and_isWeaklyContractible_iff_categoricalEquivalences`).
* `K` is not empty and its mapping spaces are weakly contractible
  (`kanComplex_and_isWeaklyContractible_iff_rightMappingSpace`).
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsWeaklyContractible
  trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex)
open HigherToposTheory.ZeroToposDisjointCoproducts
  (forall_isFinal_of_categoricalEquivalences_toPoint)
open LeanFormalizations.Quasicategories (IsFinal rightMappingSpace)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K : SSet.{u}} [K.Quasicategory]

/-- A quasicategory is a contractible Kan complex if and only if it is categorically equivalent to
the point. -/
theorem kanComplex_and_isWeaklyContractible_iff_categoricalEquivalences :
    K.KanComplex ∧ IsWeaklyContractible K ↔
      categoricalEquivalences (stdSimplex.isTerminalObj₀.from K) := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact categoricalEquivalence_of_rlp_monomorphisms
      (HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms.le _
        ((trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex K).2 h))
  · have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
    have h₀ : K.KanComplex := (kanComplex_iff_of_categoricalEquivalences h).2 this
    refine ⟨h₀, (HigherToposTheory.isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (HigherToposTheory.simplicialGeometricWeakEquivalences_of_categoricalEquivalences h)).2 ?_⟩
    exact ((kanComplex_and_isWeaklyContractible_iff (𝟙 (Δ[0] : SSet.{u}))).2
      fun n ↦ inferInstance).2

/-- A quasicategory is a contractible Kan complex if and only if it has an object and its mapping
spaces are weakly contractible. -/
theorem kanComplex_and_isWeaklyContractible_iff_rightMappingSpace :
    K.KanComplex ∧ IsWeaklyContractible K ↔ Nonempty (K _⦋0⦌) ∧
      ∀ x y : K _⦋0⦌, IsWeaklyContractible (rightMappingSpace x y) := by
  refine ⟨fun h ↦ ⟨HigherToposTheory.IsWeaklyContractible.nonempty h.2, fun x y ↦ ?_⟩,
    fun ⟨⟨x⟩, h⟩ ↦ ?_⟩
  · refine (HigherToposTheory.isWeaklyContractible_iff_shared _).2
      (Pointed.isWeaklyContractible_rightMappingSpace_of_isFinal x ?_)
    exact forall_isFinal_of_categoricalEquivalences_toPoint
      (kanComplex_and_isWeaklyContractible_iff_categoricalEquivalences.1 h) y
  · have hf (y : K _⦋0⦌) : IsFinal K y := by
      refine (LeanFormalizations.Quasicategories.isFinal_iff_rlp_monomorphisms_rightMappingSpace
        y).2 fun z ↦ ?_
      have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y
      exact (LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms _).1
        ((HigherToposTheory.isWeaklyContractible_iff_shared _).1 (h z y))
    exact (kanComplex_and_isWeaklyContractible_iff (stdSimplex.isTerminalObj₀.from K)).2
      (hasLiftingProperty_boundary_of_isRelativelyFinal (fun y n f _ _ hy ↦
        (hf y n f hy).imp fun _ hl ↦ ⟨hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
        fun _ ↦ ⟨x, SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩)

end HigherAlgebra.Quasicategory
