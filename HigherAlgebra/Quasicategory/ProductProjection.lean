module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import LeanFormalizations.Quasicategories.CartesianComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# The projection of a product of quasicategories

Let `C` and `D` be quasicategories. We describe the coCartesian edges and some relative
limits for the projection `C ⊗ D ⟶ D`.

* An edge of `C ⊗ D` is coCartesian for the projection to `D` if and only if its component in `C` is
  an equivalence (`isCocartesianEdge_snd_iff`).
* A square in `C ⊗ D` is a limit relative to the projection to `D` if two opposite edges of its
  component in `C` are equivalences (`isRelativeLimitDiagram_snd_of_isEquivalenceEdge`).

We also record that coCartesian edges for a composite are detected by the first map if their image
is coCartesian for the second map (`isCocartesianEdge_comp_iff_of_image`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge horn22LeftConeIsoSquare)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C D X S T : SSet.{u}}

/-- Suppose that the image of an edge is coCartesian for the second map. Then the edge is
coCartesian for the composite if and only if it is coCartesian for the first map. One direction is
`HigherAlgebra.Operads.isCocartesianEdge_comp`. There is a private copy of this statement in
`HigherAlgebra.MarkedSimplicialSet.LocalFibrations`. -/
theorem isCocartesianEdge_comp_iff_of_image (p : X ⟶ S) [InnerFibration p] (q : S ⟶ T)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (h : IsCocartesianEdge q (e ≫ p)) :
    IsCocartesianEdge (p ≫ q) e ↔ IsCocartesianEdge p e := by
  refine ⟨fun he ↦ ?_, fun he ↦ Operads.isCocartesianEdge_comp p q e he h⟩
  open LeanFormalizations.Quasicategories in
  have : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations p).1 (mem_innerFibrations p))
  rw [HigherToposTheory.isCocartesianEdge_iff_shared,
    isCocartesianEdge_iff_isCartesianEdge_op] at h he ⊢
  rw [opFunctor.map_comp] at he
  exact (isCartesianEdge_comp_iff _ _ _ (by rwa [← opEdgeMap_comp])).1 he

variable [C.Quasicategory]

/-- An edge of a quasicategory is an equivalence if and only if it is coCartesian over the point. -/
private theorem isCocartesianEdge_point_iff (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsCocartesianEdge (terminal.from C) e ↔ IsEquivalenceEdge e := by
  have : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  have : (⊤_ SSet.{u}).KanComplex := (HigherToposTheory.kanComplex_iff_hornFilling _).2
    fun _ _ _ ↦ ⟨terminal.from _, terminal.hom_ext _ _⟩
  exact (HigherToposTheory.isCocartesianEdge_iff_invStruct_of_kanBase (terminal.from C) e).trans
    (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).symm

omit [C.Quasicategory] in
private theorem isPullback_prod :
    IsPullback (fst C D) (snd C D) (terminal.from C) (terminal.from D) :=
  .of_is_product' (tensorProductIsBinaryProduct C D) terminalIsTerminal

/-- An edge of a product is coCartesian for the second projection if and only if its first component
is an equivalence. -/
theorem isCocartesianEdge_snd_iff (e : (Δ[1] : SSet.{u}) ⟶ C ⊗ D) :
    IsCocartesianEdge (snd C D) e ↔ IsEquivalenceEdge (e ≫ fst C D) := by
  have h : HigherToposTheory.IsCocartesianFibration (terminal.from C) :=
    (HigherToposTheory.isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ terminalIsTerminal)
  rw [HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback h
      isPullback_prod,
    isCocartesianEdge_point_iff]

/-- A square in a product is a limit relative to the second projection if two opposite edges of its
first component are equivalences. -/
theorem isRelativeLimitDiagram_snd_of_isEquivalenceEdge {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C ⊗ D}
    (h₀ : IsEquivalenceEdge (ι₀ ≫ σ ≫ fst C D)) (h₁ : IsEquivalenceEdge (ι₁ ≫ σ ≫ fst C D)) :
    IsRelativeLimitDiagram (snd C D) (horn22LeftConeIsoSquare.hom ≫ σ) := by
  have : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  have h : HigherToposTheory.IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ σ ≫ fst C D) :=
    HigherToposTheory.isPullbackSquare_of_isEquivalenceEdge_ι _ h₀ h₁
  have e : (horn22LeftConeIsoSquare.hom ≫ σ) ≫ fst C D =
    horn22LeftConeIsoSquare.hom ≫ σ ≫ fst C D := Category.assoc _ _ _
  exact isRelativeLimitDiagram_of_isPullback isPullback_prod
    ((HigherToposTheory.isRelativeLimitDiagram_terminal_iff _).2 (e ▸ h))

end HigherAlgebra.Quasicategory
