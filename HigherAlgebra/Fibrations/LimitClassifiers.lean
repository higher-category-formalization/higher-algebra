module

public import HigherAlgebra.Fibrations.CocartesianEdgesOver
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# CoCartesian fibrations over a cone that are classified by a limit diagram

A coCartesian fibration over the cone `K◁` has a classifying functor to the ∞-category of small
∞-categories. We define when this functor is a limit diagram and show that the choice of the functor
does not matter.

The base change of an inner fibration along a constant map is always a coCartesian fibration. Over
the cone on a weakly contractible simplicial set it is classified by a constant functor, and this
functor is a limit diagram.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S B K : SSet.{u}}

/-- The map `q : E ⟶ K◁` is a coCartesian fibration that is classified by a limit diagram in the
∞-category of small ∞-categories. The source of the diagram is the cone `K◁` lifted by one
universe. -/
def IsClassifiedByLimitDiagram {E : SSet.{u}} (q : E ⟶ simplicialLeftCone K) : Prop :=
  ∃ χ : simplicialLeftCone (SSet.uliftFunctor.{u + 1, u}.obj K) ⟶ catInfinity.{u},
    ClassifiesCocartesianFibration q ((uliftLeftConeIso.{u, u + 1} K).hom ≫ χ) ∧
      IsLimitDiagram χ

/-- The choice of the classifying functor does not matter: if `q` is classified by a limit diagram,
then every classifying functor of `q` is a limit diagram. -/
theorem isClassifiedByLimitDiagram_iff {E : SSet.{u}} {q : E ⟶ simplicialLeftCone K}
    {χ : simplicialLeftCone (SSet.uliftFunctor.{u + 1, u}.obj K) ⟶ catInfinity.{u}}
    (h : ClassifiesCocartesianFibration q ((uliftLeftConeIso.{u, u + 1} K).hom ≫ χ)) :
    IsClassifiedByLimitDiagram q ↔ IsLimitDiagram χ := by
  refine ⟨?_, fun hχ ↦ ⟨χ, h, hχ⟩⟩
  rintro ⟨χ', h', hχ'⟩
  have H := (h'.areHomotopic h).comp_left (uliftLeftConeIso.{u, u + 1} K).inv
  rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at H
  exact (isLimitDiagram_iff_of_areHomotopic H).1 hχ'

/-- The base change of an inner fibration along a constant map is a coCartesian fibration. -/
theorem isCocartesianFibration_pullback_snd_const (f : X ⟶ S) [InnerFibration f] (s : S _⦋0⦌) :
    IsCocartesianFibration (pullback.snd f (SSet.const s : B ⟶ S)) := by
  let t : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let b : B ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from B
  have hb : (SSet.const s : B ⟶ S) = b ≫ t := (SSet.comp_const _ _).symm
  have : (pullback f t).Quasicategory := quasicategory_of_innerFibration (pullback.snd f t)
  rw [hb]
  refine (isCocartesianFibration_pullback_snd_comp_iff f t b).1
    (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) ?_)
  exact (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _
      stdSimplex.isTerminalObj₀)

/-- Let `K` be weakly contractible. The base change of an inner fibration along a constant map from
`K◁` is classified by a limit diagram. -/
theorem isClassifiedByLimitDiagram_pullback_snd_const (f : X ⟶ S) [InnerFibration f]
    (hK : IsWeaklyContractible K) (s : S _⦋0⦌) :
    IsClassifiedByLimitDiagram (pullback.snd f (SSet.const s : simplicialLeftCone K ⟶ S)) := by
  let t : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let b : simplicialLeftCone K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have : (pullback f t).Quasicategory := quasicategory_of_innerFibration (pullback.snd f t)
  let C : SmallQuasicategory.{u} := ⟨pullback f t, this⟩
  have hC := (classifiesCocartesianFibration_point_iff (pullback f t) C).2
    ⟨𝟙 _, .of_categoricalEquivalences _ (MorphismProperty.id_mem _ _)⟩
  have hw : pullback.fst f (SSet.const s : simplicialLeftCone K ⟶ S) ≫ f =
      (pullback.snd f _ ≫ b) ≫ t := by
    rw [pullback.condition, Category.assoc]
    exact congrArg (pullback.snd f _ ≫ ·) (SSet.comp_const _ _).symm
  have P : IsPullback (pullback.lift (pullback.fst f (SSet.const s : simplicialLeftCone K ⟶ S))
      (pullback.snd f _ ≫ b) hw) (pullback.snd f _) (stdSimplex.isTerminalObj₀.from (pullback f t))
      b := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f t) (h₂₂ := t) (v₁₃ := f) ?_
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [pullback.lift_fst, SSet.comp_const]
      exact IsPullback.of_hasPullback _ _
    · rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from (pullback f t))
        (pullback.snd f t)]
      exact IsPullback.of_hasPullback _ _
  refine ⟨SSet.const (catInfinity.vertexEquiv.symm C), ?_,
    isLimitDiagram_const_of_isWeaklyContractible ((isWeaklyContractible_ulift_iff K).2 hK) _⟩
  have := hC.of_isPullback P
  rw [SSet.comp_const] at this ⊢
  exact this

end HigherAlgebra.Quasicategory
