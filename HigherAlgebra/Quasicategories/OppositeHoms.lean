module

public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
public import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms

/-!
# Maps in the homotopy category of the opposite quasicategory

The equivalence `opHomEquiv` identifies the maps `x ⟶ y` in the homotopy category of a quasicategory
`C` with the maps from `y` to `x` in the homotopy category of the opposite quasicategory. It sends
the class of an edge to the class of the reversed edge and reverses composites. We use it to compare
composites, equalities of classes, bijectivity of composition maps and isomorphisms in the two
categories.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherToposTheory.ToposShape (opHomEquiv opHomEquiv_homMk opHomEquiv_comp)
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {C : SSet.{u}} {x y z : C _⦋0⦌}

/-- Every edge of the opposite simplicial set is a reversed edge. -/
theorem opEdge_surjective : Function.Surjective (opEdge (x := x) (y := y)) := fun f ↦
  ⟨Edge.mk (SSet.opObjEquiv f.edge) (by simp [SSet.δ_opObjEquiv, f.tgt_eq])
    (by simp [SSet.δ_opObjEquiv, f.src_eq]), Edge.ext (Equiv.symm_apply_apply _ _)⟩

variable [C.Quasicategory]

/-- Reversed edges compose to a reversed edge exactly when the original edges compose. -/
theorem homMk_opEdge_comp_iff {f : Edge x y} {g : Edge y z} {h : Edge x z} :
    homMk (opEdge g) ≫ homMk (opEdge f) = homMk (opEdge h) ↔ homMk f ≫ homMk g = homMk h := by
  rw [← opHomEquiv_homMk, ← opHomEquiv_homMk, ← opHomEquiv_homMk, ← opHomEquiv_comp,
    (opHomEquiv x z).apply_eq_iff_eq]

/-- Two edges have the same class in the homotopy category exactly when the reversed edges do. -/
theorem homMk_opEdge_eq_iff {f g : Edge x y} :
    homMk (opEdge f) = homMk (opEdge g) ↔ homMk f = homMk g := by
  rw [← opHomEquiv_homMk, ← opHomEquiv_homMk, (opHomEquiv x y).apply_eq_iff_eq]

/-- There is only one map between two objects of the opposite quasicategory exactly when there is
only one map between the original objects. -/
theorem subsingleton_hom_op_iff :
    Subsingleton (mk (X := C.op) (SSet.opObjEquiv.symm y) ⟶ mk (SSet.opObjEquiv.symm x)) ↔
      Subsingleton (mk x ⟶ mk y) :=
  (opHomEquiv x y).subsingleton_congr.symm

/-- Postcomposition with an edge is bijective exactly when precomposition with the reversed edge
is. -/
theorem bijective_opEdge_comp_iff (f : Edge x y) :
    Function.Bijective (fun φ : mk (X := C.op) (SSet.opObjEquiv.symm x) ⟶
        mk (SSet.opObjEquiv.symm z) ↦ homMk (opEdge f) ≫ φ) ↔
      Function.Bijective (fun φ : mk z ⟶ mk x ↦ φ ≫ homMk f) := by
  rw [← (opHomEquiv z y).comp_bijective, ← (opHomEquiv z x).bijective_comp]
  exact iff_of_eq (congrArg _ (funext fun φ ↦ by simp [opHomEquiv_comp, opHomEquiv_homMk]))

omit [C.Quasicategory] in
/-- Two objects of the opposite quasicategory are isomorphic in the homotopy category exactly when
the original objects are. -/
theorem nonempty_iso_op_iff :
    Nonempty (mk (X := C.op) (SSet.opObjEquiv.symm x) ≅ mk (SSet.opObjEquiv.symm y)) ↔
      Nonempty (mk x ≅ mk y) :=
  ⟨fun ⟨i⟩ ↦ ⟨((opHomotopyToOp C).mapIso i).unop.symm⟩,
    fun ⟨i⟩ ↦ ⟨(opToOpHomotopy C).mapIso i.symm.op⟩⟩

end HigherAlgebra.Quasicategories
