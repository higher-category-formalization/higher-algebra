module

public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitFiber
import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

/-!
# Limits of diagrams with one object

A cone on a diagram with one object is an edge. It is a limit relative to a map `p` if and only if
this edge is `p`-Cartesian, and it is a limit if and only if this edge is an equivalence.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsCartesianEdge IsEquivalenceEdge IsLimitDiagram simplicialJoinStdIso
  simplicialLeftCone simplicialLeftConeDiagram)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y : SSet.{u}}

/-- A cone on a diagram with one object is a limit relative to `p` if and only if the corresponding
edge is `p`-Cartesian. -/
theorem isRelativeLimitDiagram_iff_isCartesianEdge (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsRelativeLimitDiagram p ((simplicialJoinStdIso 0 0).hom ≫ e) ↔ IsCartesianEdge p e := by
  have hδ : simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) :=
    (Iso.eq_comp_inv _).1 HigherToposTheory.stdSimplex_δ_zero_joinStdIso_inv.symm
  rw [isRelativeLimitDiagram_iff, HigherToposTheory.isCartesianEdge_iff_shared,
    HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms]
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (HigherToposTheory.simplicialOvercategoryRelativeComparisonIsoShared _ _ _)).trans
    ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparisonIsoOfReindex
        (𝟙 _) (simplicialJoinStdIso 0 0).hom _ _
          ((Category.id_comp _).trans hδ.symm) _ _
            rfl p)).symm

/-- A cone on a diagram with one object is a limit if and only if the corresponding edge is an
equivalence. -/
theorem isLimitDiagram_iff_isEquivalenceEdge [X.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLimitDiagram ((simplicialJoinStdIso 0 0).hom ≫ e) ↔ IsEquivalenceEdge e := by
  have hT := stdSimplex.isTerminalObj₀.{u}
  refine (isRelativeLimitDiagram_iff_isLimitDiagram_of_isTerminal hT (hT.from X) _).symm.trans
    ((isRelativeLimitDiagram_iff_isCartesianEdge _ e).trans ?_)
  refine Iff.trans ?_ (HigherToposTheory.isCartesianEdge_iff_isIso_homMk_of_isTerminal
    (hT.from X) hT (Edge.mk' (SSet.yonedaEquiv e)))
  rw [Edge.mk'_edge, Equiv.symm_apply_apply]

/-- A diagram with one object in an ∞-category has a limit. -/
theorem exists_isLimitDiagram_of_point [X.Quasicategory] (d : (Δ[0] : SSet.{u}) ⟶ X) :
    ∃ c : simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ X,
      simplicialLeftConeDiagram.app Δ[0] ≫ c = d ∧ IsLimitDiagram c := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective d
  refine ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.const x, ?_,
    (isLimitDiagram_iff_isEquivalenceEdge _).2
      (HigherToposTheory.UniversalToposSheafMorphisms.isEquivalenceEdge_const x)⟩
  rw [SSet.yonedaEquiv_symm_zero]
  exact (congrArg _ (SSet.comp_const _ x)).trans (SSet.comp_const _ x)

end HigherAlgebra.Quasicategory
