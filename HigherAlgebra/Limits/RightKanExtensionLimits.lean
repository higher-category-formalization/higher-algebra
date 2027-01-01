module

public import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter1.OppositeTerminal
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.PointwiseKanExtensionColimits
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
-- The original comparison of opposite cones with restriction is file-local.
import all HigherAlgebra.Quasicategory.DiscreteCommaLimits
-- Reuse the pinned extension of the specified colimit cone in the opposite category.
import all HigherToposTheory.Chapter5.PresheafSimplicialResolution

/-!
# Limits of pointwise right Kan extensions

In [HA 2.4.2.11](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=296)
the unary part of the indexing category computes the limit because the
diagram is pointwise right Kan extended. Here the inclusion can be any
full subcategory. Restriction tests a particular cone, and a chosen
limiting cone on the subcategory extends with the same restriction.
-/

public section

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    {T : ObjectProperty B.HomotopyCategory}
    {f : (fullSubcategory B T : SSet.{u}) ⟶ C} {F : B ⟶ C}

/-- The terminal map on the opposite category need only be isomorphic
to the opposite terminal map. Normalize that choice once. -/
private theorem opposite_pointwiseRightKanExtension (h : IsPointwiseRightKanExtension T f F) :
    IsPointwiseRelativeLeftKanExtension (oppositeObjectProperty T)
      (oppositeFullSubcategoryDiagram T f) (terminal.from C.op)
      (terminal.from B.op) (opFunctor.map F) := by
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from C) :=
    (quasicategory_iff_innerFibration C).1 inferInstance
  have hop := (isPointwiseRelativeRightKanExtension_iff_opposite
    T f (terminal.from C) (terminal.from B) F).1 h
  have hleft : IsPointwiseRelativeLeftKanExtension (oppositeObjectProperty T)
      (oppositeFullSubcategoryDiagram T f) (terminal.from C.op)
      (terminal.from B.op) (opFunctor.map F) := by
    refine ⟨hop.prefix_eq, terminalIsTerminal.hom_ext _ _, fun x ↦ ?_⟩
    have hx := hop.pointwise x
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal
        (isTerminalOpOfIsTerminal terminalIsTerminal)] at hx
    exact hx
  exact hleft

/-- A cone on a pointwise right Kan extension is limiting exactly when
its restriction to the given full subcategory is limiting. -/
theorem isLimitDiagram_iff_restrict_of_pointwiseRightKanExtension
    (h : IsPointwiseRightKanExtension T f F)
    (c : simplicialLeftCone B ⟶ C) (hc : simplicialLeftConeDiagram.app B ≫ c = F) :
    IsLimitDiagram c ↔
      IsLimitDiagram (simplicialLeftConeFunctor.map (fullSubcategory B T).ι ≫ c) := by
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  have hleft := opposite_pointwiseRightKanExtension h
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from C.op) :=
    (quasicategory_iff_innerFibration C.op).1 inferInstance
  have hc' : simplicialRightConeDiagram.app B.op ≫ oppositeLimitConeDiagram c =
      opFunctor.map F := by
    rw [oppositeLimitConeDiagram_diagram, hc]
  refine (isLimitDiagram_iff_isColimitDiagram_opposite c).trans ?_
  refine Iff.trans ?_ (isLimitDiagram_iff_isColimitDiagram_opposite
    (simplicialLeftConeFunctor.map (fullSubcategory B T).ι ≫ c)).symm
  rw [HigherAlgebra.Quasicategory.oppositeLimitConeDiagram_map_comp,
    ← fullSubcategoryOppositeIso_hom_ι, Functor.map_comp, Category.assoc]
  refine (isColimitDiagram_iff_isRelativeColimit_of_isTerminal terminalIsTerminal
    (terminal.from C.op) _).trans ?_
  refine (isRelativeColimit_iff_restrict_of_pointwiseRelativeLeftKanExtension hleft _ hc').trans ?_
  refine (isColimitDiagram_iff_isRelativeColimit_of_isTerminal terminalIsTerminal
    (terminal.from C.op) _).symm.trans ?_
  exact isColimitDiagram_restrict_iff (isCofinal_of_isIso (fullSubcategoryOppositeIso T).hom) _

/-- A chosen limit of the original diagram extends to a limit of its
pointwise right Kan extension with exactly the prescribed restriction. -/
theorem exists_limitDiagram_of_pointwiseRightKanExtension
    (h : IsPointwiseRightKanExtension T f F)
    {q : simplicialLeftCone (fullSubcategory B T : SSet.{u}) ⟶ C}
    (hq : simplicialLeftConeDiagram.app _ ≫ q = f) (hlim : IsLimitDiagram q) :
    ∃ r : simplicialLeftCone B ⟶ C, simplicialLeftConeDiagram.app B ≫ r = F ∧
      simplicialLeftConeFunctor.map (fullSubcategory B T).ι ≫ r = q ∧ IsLimitDiagram r := by
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  have hleft := opposite_pointwiseRightKanExtension h
  have hbase : simplicialRightConeDiagram.app _ ≫ oppositeLimitConeDiagram q =
      (fullSubcategoryOppositeIso T).hom ≫ oppositeFullSubcategoryDiagram T f := by
    rw [oppositeLimitConeDiagram_diagram, hq, ← hleft.prefix_eq, ← Category.assoc,
      fullSubcategoryOppositeIso_hom_ι, ← Functor.map_comp, h.prefix_eq]
  let e := fullSubcategoryOppositeIso T
  let s := simplicialRightConeFunctor.map e.inv ≫ oppositeLimitConeDiagram q
  have hs : simplicialRightConeDiagram.app _ ≫ s = oppositeFullSubcategoryDiagram T f := by
    unfold s
    rw [← simplicialRightConeDiagram.naturality_assoc, hbase]
    exact e.inv_hom_id_assoc _
  have hcolim : IsColimitDiagram s :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).mp
      ((isLimitDiagram_iff_isColimitDiagram_opposite q).mp hlim)
  obtain ⟨d, hd, hres, hcolim'⟩ :=
    PresheafSimplicialResolution.exists_extendColimitCone hleft s hs hcolim
  obtain ⟨r, rfl⟩ := (oppositeLimitConeDiagram_bijective B C).2 d
  rw [oppositeLimitConeDiagram_diagram] at hd
  refine ⟨r, opEquivalence.fullyFaithfulFunctor.map_injective hd, ?_,
    (isLimitDiagram_iff_isColimitDiagram_opposite r).2 hcolim'⟩
  apply (oppositeLimitConeDiagram_bijective _ _).1
  rw [HigherAlgebra.Quasicategory.oppositeLimitConeDiagram_map_comp,
    ← fullSubcategoryOppositeIso_hom_ι, Functor.map_comp, Category.assoc, hres]
  unfold s
  rw [← Category.assoc, ← Functor.map_comp, e.hom_inv_id,
    simplicialRightConeFunctor.map_id, Category.id_comp]

end HigherAlgebra.Limits
