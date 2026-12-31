module

public import HASpec.Ch04.S02.S01.I007
import HigherAlgebra.ColoredOperad.Operators
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.DiscreteCone
import LeanFormalizations.Quasicategories.CocartesianComposition

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
  Limits Opposite SSet
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HABook

/-- The color condition at each ordered fiber is exactly the condition on the two
subsets of module inputs in Notation 4.2.1.6. -/
private theorem leftModuleFiberConditions {S T : FinitePointed.{u}} (f : S ⟶ T)
    (X : ULift.{u} (Fin S.arity) → Bool) (Y : ULift.{u} (Fin T.arity) → Bool)
    (r : ∀ j, FinitePointed.Fiber f j → FinitePointed.Fiber f j → Prop) :
    (∀ j, (Y j = false → ∀ i : FinitePointed.Fiber f j, X i.1 = false) ∧
      (Y j = true → ∃ a : FinitePointed.Fiber f j, X a.1 = true ∧
        (∀ b : FinitePointed.Fiber f j, b ≠ a → X b.1 = false) ∧ ∀ b, r j b a)) ↔
    (∀ i, X i = true → ∀ j, f.toFun (some i) = some j → Y j = true) ∧
      (∀ j, Y j = true → ∃ a : FinitePointed.Fiber f j, X a.1 = true ∧
        (∀ b : FinitePointed.Fiber f j, b ≠ a → X b.1 = false) ∧ ∀ b, r j b a) := by
  constructor
  · intro h
    refine ⟨fun i hi j hij ↦ ?_, fun j ↦ (h j).2⟩
    cases hj : Y j
    · exact Bool.noConfusion (hi.symm.trans ((h j).1 hj ⟨i, hij⟩))
    · rfl
  · intro h j
    refine ⟨fun hj i ↦ ?_, h.2 j⟩
    cases hi : X i.1
    · rfl
    · exact Bool.noConfusion (hj.symm.trans (h.1 i.1 hi j i.2))

/-- A nerve isomorphism over finite pointed sets preserves the operad condition. Its fibers
are terminal, so every comparison between the indicated fibers is an isomorphism. -/
private theorem infinityOperad_comp_iso {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (i : X ⟶ Y) [IsIso i] {q : Y ⟶ FinitePointed.nerve.{u}} (hq : IsInfinityOperad q) :
    IsInfinityOperad (i ≫ q) := by
  have hi := (HigherToposTheory.isCocartesianFibration_iff_shared i).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso i)
  have ht (y : Y _⦋0⦌) : IsTerminal (strictFiber i y) := by
    let g : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const y
    letI := (IsPullback.of_hasPullback i g).isIso_snd_of_isIso
    exact stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd i g)).symm
  refine hq.comp_of_categoricalEquivalences hi fun N y hy ↦ ?_
  obtain ⟨z, e, _, he⟩ := hq.1.exists_isDirectSum hy
  choose F H hH using fun j ↦ exists_isEdgeTransport hi (e j)
  refine ⟨z, e, F, he, fun j ↦ ⟨H j, hH j⟩, ?_⟩
  let P := ∏ᶜ fun j ↦ strictFiber i (z j)
  have hP : IsTerminal P :=
    IsTerminal.ofUniqueHom (fun A ↦ Limits.Pi.lift (fun j ↦ (ht (z j)).from A))
      (fun _ _ ↦ Limits.Pi.hom_ext _ _ fun j ↦ (ht (z j)).hom_ext _ _)
  let : IsIso (Limits.Pi.lift F) :=
    ⟨(ht y).from P, (ht y).hom_ext _ _, hP.hom_ext _ _⟩
  exact MorphismProperty.of_isIso categoricalEquivalences _

/-- The two unary colors give a coproduct of two points. -/
private noncomputable def nerveTwoColors : nerve (Discrete (ULift.{u} Bool)) ≅ (Δ[0] : SSet.{u}) ⨿ Δ[0] := by
  let v := discreteVertex (J := ULift.{u} Bool)
  have hc := (nonempty_isColimit_discreteVertex (ULift.{u} Bool)).some
  let f : nerve (Discrete (ULift.{u} Bool)) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0] :=
    hc.desc (Cofan.mk _ fun j ↦ if j.down then coprod.inr else coprod.inl)
  have hf (j : ULift.{u} Bool) : v j ≫ f = if j.down then coprod.inr else coprod.inl :=
    hc.fac _ ⟨j⟩
  refine ⟨f, coprod.desc (v ⟨false⟩) (v ⟨true⟩), ?_, ?_⟩
  · apply hc.hom_ext
    rintro ⟨⟨_ | _⟩⟩ <;> simp [← Category.assoc _ f, hf, v]
  · apply coprod.hom_ext <;> simp [hf, v]

end HABook
