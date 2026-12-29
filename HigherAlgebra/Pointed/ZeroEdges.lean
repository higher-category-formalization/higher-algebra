module

public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import HigherToposTheory.Chapter4.InitialObjectDuality
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Zero edges

An edge of a simplicial set is a zero edge if it is the long edge of a triangle whose middle vertex
is a zero object. A zero object of a quasicategory is a zero object of the homotopy category. The
zero edges of a pointed quasicategory are the edges that represent zero morphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet (Edge)
open SSet.HomotopyCategory (mk homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}}

/-- An edge is a zero edge if it is the long edge of a triangle whose middle vertex is a zero
object. -/
@[expose] def IsZeroEdge {a b : C _⦋0⦌} (e : Edge a b) : Prop :=
  ∃ T : C _⦋2⦌, C.δ 1 T = e.edge ∧
    LeanFormalizations.Quasicategories.IsZero C (C.δ 0 (C.δ 2 T))

variable [C.Quasicategory]

/-- A zero object of a quasicategory is a zero object of the homotopy category. -/
theorem isZero_homotopyCategory_mk {z : C _⦋0⦌}
    (hz : LeanFormalizations.Quasicategories.IsZero C z) : IsZero (mk z) := by
  obtain ⟨a⟩ := ((HigherToposTheory.SimplicialMap.isHInitial_iff_isInitial z).2
    hz.1).isInitial_homotopyCategory
  obtain ⟨b⟩ := ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal z).2
    hz.2).isTerminal_homotopyCategory
  exact ⟨fun X => ⟨⟨⟨a.to X⟩, fun _ => a.hom_ext _ _⟩⟩,
    fun X => ⟨⟨⟨b.from X⟩, fun _ => b.hom_ext _ _⟩⟩⟩

/-- In a pointed quasicategory an edge is a zero edge exactly when it represents a zero morphism of
the homotopy category. -/
theorem isZeroEdge_iff_homMk_eq_zero [HasZeroMorphisms C.HomotopyCategory]
    (hC : LeanFormalizations.Quasicategories.IsPointed C) {a b : C _⦋0⦌} (e : Edge a b) :
    IsZeroEdge e ↔ homMk e = 0 := by
  constructor
  · rintro ⟨T, h₁, hT⟩
    let f : Edge a (C.δ 0 (C.δ 2 T)) := .mk (C.δ 2 T)
      ((SSet.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by decide) T).trans
        ((congrArg (C.δ 1) h₁).trans e.src_eq)) rfl
    let g : Edge (C.δ 0 (C.δ 2 T)) b := .mk (C.δ 0 T)
      (SSet.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by decide) T).symm
      ((SSet.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by decide) T).symm.trans
        ((congrArg (C.δ 0) h₁).trans e.tgt_eq))
    rw [← homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := f) (e₁₂ := g) (e₀₂ := e) T rfl rfl h₁),
      (isZero_homotopyCategory_mk hT).eq_of_tgt (homMk f) 0, zero_comp]
  · intro h
    obtain ⟨z, hz⟩ := hC
    obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom (0 : mk a ⟶ mk z)
    obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom (0 : mk z ⟶ mk b)
    obtain ⟨T⟩ := compStruct_of_homMk_comp_eq (e := f) (f := g) (g := e)
      (((congrArg₂ (· ≫ ·) hf hg).trans comp_zero).trans h.symm)
    refine ⟨T.simplex, T.d₁, ?_⟩
    rwa [T.d₂, f.tgt_eq]

/-- Any two objects of a pointed quasicategory are connected by a zero edge, and all zero edges
between them are homotopic. -/
theorem exists_isZeroEdge (hC : LeanFormalizations.Quasicategories.IsPointed C) (a b : C _⦋0⦌) :
    ∃ e : Edge a b, IsZeroEdge e ∧ ∀ e' : Edge a b, IsZeroEdge e' → homMk e' = homMk e := by
  obtain ⟨z, hz⟩ := id hC
  let := (isZero_homotopyCategory_mk hz).hasZeroMorphisms
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (0 : mk a ⟶ mk b)
  exact ⟨e, (isZeroEdge_iff_homMk_eq_zero hC e).2 he,
    fun e' h => ((isZeroEdge_iff_homMk_eq_zero hC e').1 h).trans he.symm⟩

end HigherAlgebra.Pointed
