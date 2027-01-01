module

public import HASpec.Ch04.S05.S01.I005
import all HASpec.Ch04.S05.S01.I001
import all HASpec.Ch04.S05.S01.I003
import HABook.Ch04.S05.S01.I003
import all HABook.Ch04.S05.S01.I004
import HigherAlgebra.Quasicategory.HomotopyPullbackFibers

open CategoryTheory Limits HigherAlgebra HigherToposTheory Opposite SSet
open HASpec.Ch04S05S01
open HigherToposTheory.SimplicialMap (isCategoricalEquivalence_iff_categoricalEquivalences
  isCategoricalFibration_iff_categoricalFibrations)
open scoped Simplicial

universe u

namespace HABook

variable {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})

private theorem point_ext {n : SimplexCategoryᵒᵖ} (a b : (Δ[0] : SSet.{u}).obj n) : a = b :=
  stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The modules over `A` are the fiber over `A` of the category of all modules. -/
private theorem commModulesOver_isPullback (A : (commAlgebras p : SSet.{u}) _⦋0⦌) :
    IsPullback (commModulesOverToCommModules p A) (stdSimplex.isTerminalObj₀.from _)
      (commModulesToCAlg p) (SSet.const A) := by
  refine IsPullback.of_forall_isPullback_app fun n ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    exact x.1.1.2
  · rintro ⟨⟨⟨⟨x, a⟩, hx⟩, t⟩, ht⟩ ⟨⟨⟨⟨y, b⟩, hy⟩, t'⟩, ht'⟩ ⟨h₁, h₂⟩
    have h := congrArg (fun z ↦ z.1) h₁
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    obtain rfl : a = b := point_ext _ _
    rfl
  · intro a b h
    exact ⟨⟨(⟨(a.1.1, b), h⟩, a.1.2), a.2⟩, rfl, point_ext _ _⟩

/-- Higher Algebra, Corollary 4.5.1.5. Modules over a commutative algebra `A` are the left modules
over `A` in the `A∞` sense. This compares the fibers over `A` in the square of 4.5.1.4. -/
public theorem commModulesFiberEquivAInfLeftModules :
    HASpec.commModulesFiberEquivAInfLeftModules.{u} := by
  intro C _ p hp A
  obtain ⟨⟨_⟩, _, _, ⟨_⟩, ⟨_⟩, ⟨_⟩, h⟩ := commModuleToAInfLeftModule C p hp
  have hb := (isCategoricalFibration_iff_categoricalFibrations _).1 h.1
  have hq := (isCategoricalFibration_iff_categoricalFibrations _).1 h.2.1
  have key := HigherAlgebra.Quasicategory.categoricalEquivalences_of_joyalHomotopyPullback
    (commModulesHomotopyPullback C p hp) hb hq (T := Δ[0]) (t := SSet.const A)
    (t' := SSet.const ((calgToAlgAInf p).app (op ⦋0⦌) A))
    (SSet.const_comp _ _) (commModulesOver_isPullback p A) (strictPullback_isPullback _ _)
    (m := commModToLModAInfOver p A) rfl (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (isCategoricalEquivalence_iff_categoricalEquivalences _).2 key

end HABook
