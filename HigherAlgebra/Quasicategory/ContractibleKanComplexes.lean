module

public import HigherToposTheory.Chapter1.WeakContractibility
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.RightMappingSpaces
import HigherAlgebra.Operad.Generalized.ObjectsOverZero
import HigherAlgebra.Pointed.ZeroMorphism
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
    refine (kanComplex_and_isWeaklyContractible_iff (stdSimplex.isTerminalObj₀.from K)).2 fun n ↦
      ⟨fun {f g} _ ↦ ?_⟩
    cases n with
    | zero =>
      refine ⟨⟨SSet.const x, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨y, hy⟩
      rw [boundary_zero] at hy
      exact hy.elim
    | succ n =>
      obtain ⟨l, hl⟩ := hf _ n f rfl
      exact ⟨⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

end HigherAlgebra.Quasicategory
