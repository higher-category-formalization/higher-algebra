module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter7.IteratedLoopObjects
import all HigherToposTheory.Chapter7.PresheafToposProducts

/-!
# Final evaluation and excisive equivalences

In [Higher Algebra, Lemma 7.3.1.13](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1285),
the first necessary condition tests an arrow against all constant diagrams.
They are excisive. The constant diagram functor is right adjoint to final evaluation.
The argument works for any indexing quasicategory with a final object.
-/

open CategoryTheory MonoidalClosed SSet HigherToposTheory Opposite
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory.PresheafToposProducts HigherToposTheory.FilteredDiagonalBaseChange
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {A C : SSet.{u}} [A.Quasicategory] [C.Quasicategory] {t : A _⦋0⦌}

/-- Evaluation at a final vertex is left adjoint to the constant diagram functor. -/
public theorem isQuasicategoryLeftAdjoint_evalAtVertex_diagonalFunctor (ht : IsFinal A t) :
    IsQuasicategoryLeftAdjoint (evalAtVertex t C) (diagonalFunctor A C) := by
  let : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory A C
  let : A.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : ((ihom A).obj C).op.Quasicategory := quasicategory_op
  let : ((ihom A.op).obj C.op).Quasicategory :=
    functorSimplicialSet_quasicategory A.op C.op
  let e := FilteredDiagonalBaseChange.functorOpIso A C
  have h := PresheafToposProducts.isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtVertex
    (A := A.op) (X := C.op) (a₀ := opObjEquiv.symm t)
    (LeanFormalizations.Quasicategories.isInitial_op_of_isFinal ht)
  apply isQuasicategoryLeftAdjoint_of_op
  refine h.of_categoricalEquivalences (a := 𝟙 C.op) (b := e.hom) ?_ ?_ ?_ ?_
  · exact categoricalEquivalences.of_isIso _
  · exact categoricalEquivalences.of_isIso _
  · dsimp only [e]
    rw [functorOpIso_diagonalFunctor, Category.id_comp]
    exact AreHomotopic.refl _
  · dsimp only [e]
    rw [Category.comp_id, functorOpIso_evalAtVertex]
    exact AreHomotopic.refl _

/-- Every constant functor into a quasicategory is excisive. -/
public theorem isExcisive_constant {A C : SSet.{u}} [C.Quasicategory] (k : C _⦋0⦌) :
    IsExcisive (SSet.const k : A ⟶ C) := by
  intro σ _
  rw [SSet.comp_const]
  exact isPullbackSquare_const k

/-- Evaluation at a final vertex sends an edge inverted by the excisive reflector to an
equivalence. -/
public theorem isEquivalenceEdge_eval_of_excisiveEquivalence
    {A C : SSet.{u}} [A.Quasicategory] [C.Quasicategory] {t : A _⦋0⦌}
    {L : (ihom A).obj C ⟶ (excisiveFunctors A C : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (excisiveFunctors A C).ι)
    (ht : IsFinal A t) {α : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj C}
    (hα : IsEquivalenceEdge (α ≫ L)) : IsEquivalenceEdge (α ≫ evalAtVertex t C) := by
  let : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory A C
  let : (excisiveFunctors A C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  refine isEquivalenceEdge_comp_of_essImage_rightAdjoint hL
    (f := evalAtVertex t C) (g := diagonalFunctor A C)
    (isQuasicategoryLeftAdjoint_evalAtVertex_diagonalFunctor ht) ?_ hα
  intro y
  let v := (diagonalFunctor A C).app (op ⦋0⦌) y
  have hv : v ∈ (excisiveFunctors A C).obj (op ⦋0⦌) := by
    have hconst : v = functionSpaceVertexEquiv A C (SSet.const y) := by
      change (diagonalFunctor A C).app (op ⦋0⦌) y = _
      rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        ← diagonalFunctor_vertex A C y]
      exact ((functorSimplicialSetVertexEquiv A C).symm_apply_apply v).symm
    rw [hconst, excisiveFunctors, mem_fullSubcategory_obj_zero]
    change IsExcisive ((functionSpaceVertexEquiv A C).symm
      (functionSpaceVertexEquiv A C (SSet.const y)))
    rw [Equiv.symm_apply_apply]
    exact isExcisive_constant y
  exact ⟨⟨v, hv⟩, ⟨Iso.refl _⟩⟩

end HigherAlgebra.Excision
