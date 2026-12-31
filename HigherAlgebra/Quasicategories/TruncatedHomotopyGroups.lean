module

public import HigherToposTheory.Chapter2.TruncatedKanComplexes
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
import HigherAlgebra.Quasicategories.TruncatedKanComplexes
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres

/-!
# Homotopy groups of truncated Kan complexes

For `k ≥ -1` a Kan complex is `k`-truncated if and only if its simplicial homotopy groups in degrees
greater than `k` are trivial at all base points. The homotopy set of degree zero of a mapping space
of a quasicategory is the set of maps in the homotopy category.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.SimplicialHomotopyGroup
open LeanFormalizations.Quasicategories (cylinderMappingFiber cylinderMappingFiberVertexEquiv
  exists_edge_of_homotopyCategory_hom homMk_eq_iff_nonempty_cylinderMappingFiberEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

/-- The homotopy groups of a `k`-truncated Kan complex in degrees greater than `k` are trivial. -/
theorem subsingleton_homotopyGroup_of_isHomotopyTruncated {K : SSet.{u}} [K.KanComplex] {k : ℤ}
    (h : IsHomotopyTruncated k K) {n : ℕ} (hn : k < n) (o : K _⦋0⦌) :
    Subsingleton (SimplicialHomotopyGroup K n o) := by
  suffices ∀ a : SimplicialHomotopyGroup K n o, 1 = a from ⟨fun a b => (this a).symm.trans (this b)⟩
  intro a
  induction a using SimplicialHomotopyGroup.induction_on with | h p => ?_
  obtain ⟨v, hv, hv'⟩ := exists_pointedSphereMap p
  obtain ⟨b, hb⟩ := h.exists_simplex_extension (n + 1) (by push_cast; lia) (pointedSphereMap v)
  have hδ (j : Fin (n + 2)) : stdSimplex.δ j ≫ b = boundary.ι j ≫ pointedSphereMap v := by
    rw [← hb, ← Category.assoc, boundary.ι_ι]
  exact mk_eq_mk_of_relStruct
    { map := b
      δ_castSucc_map := (hδ _).trans (hv' _)
      δ_succ_map := (hδ _).trans hv
      δ_map_of_lt := fun j hj => by
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (hj.trans (Fin.castSucc_lt_last _)).ne
        exact (hδ _).trans (hv' _)
      δ_map_of_gt := fun j hj => absurd hj (Fin.le_last j).not_gt }

/-- For `k ≥ -1` a Kan complex is `k`-truncated if and only if its homotopy groups in degrees
greater than `k` are trivial at all base points. -/
theorem isHomotopyTruncated_iff_subsingleton {K : SSet.{u}} [K.KanComplex] {k : ℤ} (hk : -1 ≤ k) :
    IsHomotopyTruncated k K ↔
      ∀ n : ℕ, k < n → ∀ o, Subsingleton (SimplicialHomotopyGroup K n o) :=
  ⟨fun h _ hn => subsingleton_homotopyGroup_of_isHomotopyTruncated h hn,
    isHomotopyTruncated_of_subsingleton hk⟩

section Components

variable {C : SSet.{u}} [C.Quasicategory] (x y : C _⦋0⦌) (o : (cylinderMappingFiber x y) _⦋0⦌)

private theorem nonempty_relStruct_iff {x y : C _⦋0⦌} {o : (cylinderMappingFiber x y) _⦋0⦌}
    (p q : (cylinderMappingFiber x y).PtSimplex 0 o) :
    Nonempty (p.RelStruct q (Fin.last 0)) ↔
      homMk (cylinderMappingFiberVertexEquiv x y (yonedaEquiv p.map)) =
        homMk (cylinderMappingFiberVertexEquiv x y (yonedaEquiv q.map)) := by
  rw [eq_comm, homMk_eq_iff_nonempty_cylinderMappingFiberEdge, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  exact PtSimplex.RelStruct₀.equiv₀.nonempty_congr

/-- The homotopy set of degree zero of the mapping space from `x` to `y` is the set of maps from `x`
to `y` in the homotopy category. The base point plays no role. -/
noncomputable def homotopyGroupZeroEquiv :
    SimplicialHomotopyGroup (cylinderMappingFiber x y) 0 o ≃
      (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
  .ofBijective (Quot.lift (fun p => homMk (cylinderMappingFiberVertexEquiv x y (yonedaEquiv p.map)))
    fun p q h => (nonempty_relStruct_iff p q).1 h) (by
      refine ⟨fun a b => ?_, fun f => ?_⟩
      · induction a using SimplicialHomotopyGroup.induction_on with | h p => ?_
        induction b using SimplicialHomotopyGroup.induction_on with | h q => ?_
        exact fun h => Quot.sound ((nonempty_relStruct_iff p q).2 h)
      · obtain ⟨e, rfl⟩ : ∃ e : Edge x y, homMk e = f :=
          exists_edge_of_homotopyCategory_hom f
        refine ⟨.mk ⟨SSet.const ((cylinderMappingFiberVertexEquiv x y).symm e),
          boundary.hom_ext₀⟩, ?_⟩
        change homMk _ = _
        rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])

/-- The bijection `homotopyGroupZeroEquiv` sends the class of a vertex to the class of the edge. -/
@[simp]
theorem homotopyGroupZeroEquiv_mk (p : (cylinderMappingFiber x y).PtSimplex 0 o) :
    homotopyGroupZeroEquiv x y o (.mk p) =
      homMk (cylinderMappingFiberVertexEquiv x y (yonedaEquiv p.map)) := by
  rfl

end Components

end HigherAlgebra.Quasicategories
