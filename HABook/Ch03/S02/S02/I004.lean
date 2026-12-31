module

public import HASpec.Ch03.S02.S02.I004
import HigherAlgebra.Operad.RelativeAlgebraDiagrams
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Limits of diagrams of relative algebras

The specialization of HA 3.2.2.3 to the identity of the base operad has terminal
targets, both for sections and in the strict fibers. Evaluation is the restriction
of the section to a vertex, with its factorization into the strict fiber.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open CategoryTheory.CartesianMonoidalCategory (fst lift)
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (IsLimitDiagram comp_evalAtVertex evalAtVertex
  ihom_map_comp_evalAtVertex oppositeLimitConeDiagram simplicialLeftCone)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (uncurry_functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HABook

noncomputable section

variable {O C D K : SSet.{u}}

private abbrev algebraOver (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O) :=
  mapsOverSubcomplex (𝟙 O) p (IsOperadMap r (p ≫ r))

private abbrev algebraInclusion (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O) :=
  mapsOverInclusion (𝟙 O) p (IsOperadMap r (p ≫ r))

private abbrev strictFiber (p : C ⟶ O) (x : O _⦋0⦌) :=
  pullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ O)

private theorem evaluation_comp (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O)
    (x : O _⦋0⦌) :
    (algebraInclusion r p ≫ evalAtVertex x C) ≫ p = SSet.const x := by
  rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, algebraInclusion,
    mapsOverInclusion_comp_map, comp_evalAtVertex]
  rw [show stdSimplex.isTerminalObj₀.from (algebraOver r p : SSet.{u}) =
    SSet.const (stdSimplex.obj₀Equiv.symm 0) from stdSimplex.isTerminalObj₀.hom_ext _ _]
  rw [uncurry_functionSpaceDiagramPoint, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, Category.comp_id]

/-- Evaluation of an algebra section at a vertex, taking values in its strict fiber. -/
private def algebraEvaluation (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O)
    (x : O _⦋0⦌) : (algebraOver r p : SSet.{u}) ⟶ strictFiber p x :=
  pullback.lift (algebraInclusion r p ≫ evalAtVertex x C) (stdSimplex.isTerminalObj₀.from _)
    ((evaluation_comp r p x).trans (SSet.comp_const _ _).symm)

private theorem algebraEvaluation_fst (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O)
    (x : O _⦋0⦌) :
    algebraEvaluation r p x ≫ pullback.fst p _ = algebraInclusion r p ≫ evalAtVertex x C :=
  pullback.lift_fst _ _ _

private theorem algebraEvaluation_unique (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O)
    (x : O _⦋0⦌) (ev : (algebraOver r p : SSet.{u}) ⟶ strictFiber p x)
    (h : ev ≫ pullback.fst p _ = algebraInclusion r p ≫ evalAtVertex x C) :
    ev = algebraEvaluation r p x :=
  pullback.hom_ext (h.trans (algebraEvaluation_fst r p x).symm)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- An algebra diagram over the identity has the identity section at each parameter. -/
private def isTerminal_algebraOver_id (r : O ⟶ FinitePointed.nerve.{u}) :
    IsTerminal (algebraOver r (𝟙 O) : SSet.{u}) := by
  have h : algebraOver r (𝟙 O) = relativeAlgebraSubcomplex r (𝟙 O) (𝟙 O) := by
    simp only [algebraOver, relativeAlgebraSubcomplex, Category.id_comp]
  rw [h]
  let sectionDiagram (A : SSet.{u}) :
      Over.mk (fst O A) ⟶ Over.mk (𝟙 O) := Over.homMk (fst O A) (Category.comp_id _)
  refine IsTerminal.ofUniqueHom (fun A ↦ (algebraDiagramEquiv r (𝟙 O) A).symm
    ⟨sectionDiagram A, fun a ↦ ?_⟩) (fun A m ↦ ?_)
  · change IsOperadMap r (𝟙 O ≫ r) (lift (𝟙 O) (SSet.const a) ≫ fst O A)
    rw [CartesianMonoidalCategory.lift_fst, Category.id_comp]
    exact IsOperadMap.id r
  · apply (algebraDiagramEquiv r (𝟙 O) A).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply Over.OverMorphism.ext
    have w := Over.w ((algebraDiagramEquiv r (𝟙 O) A m).val)
    change _ ≫ 𝟙 O = fst O A at w
    rw [Category.comp_id] at w
    exact w

private def isTerminal_strictFiber_id (x : O _⦋0⦌) :
    IsTerminal (strictFiber (𝟙 O) x) :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd (𝟙 O) (SSet.const x))).symm

/-- Use HTT 4.3.1.3 on the opposite cone over either terminal target. -/
private theorem relativeLimit_iff_of_isTerminal (hD : IsTerminal D) (q : C ⟶ D)
    (c : simplicialLeftCone K ⟶ C) : IsRelativeLimitDiagram q c ↔ IsLimitDiagram c := by
  let := opEquivalence.{u}.isEquivalence_functor
  have hD' : IsTerminal D.op := hD.isTerminalObj opEquivalence.functor
  exact (HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits
    _ _).trans ((HigherToposTheory.isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal
      hD' (opFunctor.map q) (oppositeLimitConeDiagram c)).trans
      (HigherToposTheory.isLimitDiagram_iff_isColimitDiagram_opposite c).symm)

end

end HABook
