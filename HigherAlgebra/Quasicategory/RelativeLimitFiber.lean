module

public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import HigherToposTheory.Chapter4.RelativeColimitBaseChange

/-!
# Limits in the fibers of a coCartesian fibration

Let `p : X ⟶ Y` be a coCartesian fibration of ∞-categories. A cone in a fiber of `p` is a limit
in this fiber if and only if it is a limit in `X` relative to `p`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianFibration IsLimitDiagram IsColimitDiagram simplicialLeftCone
  oppositeLimitConeDiagram)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K M X Y : SSet.{u}}

private theorem isRelativeLimitDiagram_iff_op (p : X ⟶ Y) (c : simplicialLeftCone K ⟶ X) :
    IsRelativeLimitDiagram p c ↔ HigherToposTheory.IsRelativeColimitDiagram (opFunctor.map p)
      (oppositeLimitConeDiagram c) :=
  HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits _ _

/-- A limit relative to a map to a terminal object is a limit. For the terminal object `⊤_ SSet`,
this is `HigherToposTheory.isRelativeLimitDiagram_terminal_iff`. -/
theorem isRelativeLimitDiagram_iff_isLimitDiagram_of_isTerminal {T : SSet.{u}}
    (hT : IsTerminal T) (t : M ⟶ T) (c : simplicialLeftCone K ⟶ M) :
    IsRelativeLimitDiagram t c ↔ IsLimitDiagram c := by
  have hT' : IsTerminal (opFunctor.obj T) := hT.isTerminalObj opEquivalence.functor
  rw [isRelativeLimitDiagram_iff_op,
    HigherToposTheory.isLimitDiagram_iff_isColimitDiagram_opposite]
  exact HigherToposTheory.isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hT' _ _

private theorem isColimitDiagram_comp_iso {L X' Y' : SSet.{u}} [X'.Quasicategory]
    (e : X' ≅ Y') (c : HigherToposTheory.simplicialJoin L (Δ[0] : SSet.{u}) ⟶ X')
    (h : IsColimitDiagram c) : IsColimitDiagram (c ≫ e.hom) := by
  have key := HigherToposTheory.isRelativeColimitDiagram_of_isPullback
    (.of_horiz_isIso ⟨terminal.hom_ext _ _⟩ :
      IsPullback e.inv (terminal.from Y') (terminal.from X') (𝟙 _)) (c ≫ e.hom)
  rw [Category.assoc, e.hom_inv_id, Category.comp_id,
    HigherToposTheory.isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal
      terminalIsTerminal,
    HigherToposTheory.isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal
      terminalIsTerminal] at key
  exact key h

/-- A cone in a fiber of a coCartesian fibration is a limit in the fiber if and only if it is a
relative limit. -/
theorem isLimitDiagram_fiber_iff_isRelativeLimitDiagram [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ Y} (hp : IsCocartesianFibration p) (y : Y _⦋0⦌) {j : M ⟶ X}
    {t : M ⟶ (Δ[0] : SSet.{u})} (sq : IsPullback j t p (SSet.const y))
    (c : simplicialLeftCone K ⟶ M) :
    IsLimitDiagram c ↔ IsRelativeLimitDiagram p (c ≫ j) := by
  have hp' : HigherToposTheory.IsCartesianFibration (opFunctor.map p) := hp
  have := hp'.innerFibration
  have : InnerFibration p := (innerFibration_iff p).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).2
      (mem_innerFibrations _))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [HigherToposTheory.isLimitDiagram_iff_isColimitDiagram_opposite] at h
    have : X.op.Quasicategory := HigherToposTheory.quasicategory_op
    have : Y.op.Quasicategory := HigherToposTheory.quasicategory_op
    have : InnerFibration t := (innerFibration_iff t).2
      (MorphismProperty.of_isPullback sq (mem_innerFibrations p))
    have : M.Quasicategory := quasicategory_of_innerFibration t
    have : M.op.Quasicategory := HigherToposTheory.quasicategory_op
    have : PreservesLimit (cospan p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) opFunctor.{u} :=
      inferInstanceAs (PreservesLimit (cospan p _) opEquivalence.functor)
    have sq' := sq.map opFunctor
    let y' : Y.op _⦋0⦌ := opObjEquiv.symm y
    have hT : IsTerminal (opFunctor.obj (Δ[0] : SSet.{u})) :=
      (stdSimplex.isTerminalObj₀.{u}).isTerminalObj opEquivalence.functor
    let e₀ := hT.uniqueUpToIso (stdSimplex.isTerminalObj₀.{u})
    have he : e₀.hom ≫ SSet.const y' = opFunctor.map (SSet.const y) := by
      rw [SSet.comp_const]
      rfl
    have sq'' : IsPullback (opFunctor.map j) (opFunctor.map t ≫ e₀.hom) (opFunctor.map p)
        (SSet.const y') :=
      sq'.of_iso (.refl _) (.refl _) e₀ (.refl _) (by simp) (by simp) (by simp)
        (by simpa using he.symm)
    have key := (HigherToposTheory.isColimitDiagram_fiber_iff_isRelativeColimit _ hp' y' _).1
      (isColimitDiagram_comp_iso sq''.isoPullback _ h)
    replace key : HigherToposTheory.IsRelativeColimit (opFunctor.map p)
        (oppositeLimitConeDiagram c ≫ opFunctor.map j) := by
      convert key using 1
      exact ((Category.assoc _ _ _).trans
        (congrArg (oppositeLimitConeDiagram c ≫ ·) sq''.isoPullback_hom_fst)).symm
    rw [isRelativeLimitDiagram_iff_op, oppositeLimitConeDiagram, Functor.map_comp,
      ← Category.assoc]
    exact key
  · exact (isRelativeLimitDiagram_iff_isLimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ t c).1
      (isRelativeLimitDiagram_of_isPullback sq h)

end HigherAlgebra.Quasicategory
