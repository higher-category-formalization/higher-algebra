module

public import HASpec.Ch01.S01.S02.I007
import HigherAlgebra.Stable.ShiftFunctors
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial

universe u

namespace HABook

private theorem isZeroSquare_iff {C : SSet.{u}}
    (q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) :
    (∃ X Y, IsZeroSquare X Y q) ↔
      IsZero C (((SSet.functionSpaceVertexEquiv _ C).symm q).app (op ⦋0⦌)
        (squareShapeVertex 1 0)) ∧
      IsZero C (((SSet.functionSpaceVertexEquiv _ C).symm q).app (op ⦋0⦌)
        (squareShapeVertex 0 1)) := by
  obtain ⟨σ, rfl⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective q
  rw [Equiv.symm_apply_apply, ← evalAtVertex_app_functionSpaceVertexEquiv,
    ← evalAtVertex_app_functionSpaceVertexEquiv]
  exact ⟨fun ⟨_, _, h⟩ => ⟨h.one_zero, h.zero_one⟩, fun h => ⟨_, _, rfl, rfl, h.1, h.2⟩⟩

/-- Higher Algebra, Notation 1.1.2.7. Suspension squares and loop squares agree in a stable
quasicategory, so suspension and loops are inverse to one another and the shifts are the integer
powers of the suspension functor. -/
theorem shiftFunctors : HASpec.shiftFunctors.{u} := by
  intro C _ Square ZeroCorners Stable Squares square SuspensionFamily LoopFamily SuspensionSection
    LoopSection power shift h
  have hC : IsStable C := by
    refine ⟨h.1, fun f => ⟨?_, ?_⟩, fun σ hσ => and_congr_right fun _ => h.2.2 σ hσ⟩
    · obtain ⟨σ, h₁, h₂, h₃⟩ := (h.2.1 f).1
      exact ⟨σ, ⟨h₁, h₂⟩, h₃⟩
    · obtain ⟨σ, h₁, h₂, h₃⟩ := (h.2.1 f).2
      exact ⟨σ, ⟨h₁, h₂⟩, h₃⟩
  have hs {B : SSet.{u}} (s : B ⟶ Squares) :
      SuspensionFamily s ↔ ∀ x, ∃ X S, IsSuspensionSquare X S (s.app _ x) := by
    refine forall_congr' fun x => ⟨fun ⟨h, h'⟩ => ?_, fun ⟨X, S, h⟩ =>
      ⟨(isZeroSquare_iff _).1 ⟨X, S, h.toIsZeroSquare⟩, h.isPushoutSquare⟩⟩
    obtain ⟨X, S, k⟩ := (isZeroSquare_iff _).2 h
    exact ⟨X, S, k, h'⟩
  have ht {B : SSet.{u}} (t : B ⟶ Squares) :
      LoopFamily t ↔ ∀ x, ∃ L X, IsLoopSquare L X (t.app _ x) := by
    refine forall_congr' fun x => ⟨fun ⟨h, h'⟩ => ?_, fun ⟨L, X, h⟩ =>
      ⟨(isZeroSquare_iff _).1 ⟨L, X, h.toIsZeroSquare⟩, h.isPullbackSquare⟩⟩
    obtain ⟨L, X, k⟩ := (isZeroSquare_iff _).2 h
    exact ⟨L, X, k, h'⟩
  have hs' {s} (h : SuspensionSection s) : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨h.1, fun x => ⟨(h.2 x).1.1, (h.2 x).1.2, (h.2 x).2⟩⟩
  have ht' {t} (h : LoopSection t) : IsLoopSection t :=
    isLoopSection_iff.2 ⟨h.1, fun x => ⟨(h.2 x).1.1, (h.2 x).1.2, (h.2 x).2⟩⟩
  refine ⟨fun A B i _ a b ha w => ?_, fun A B i _ a b ha w => ?_, fun s t h k => ?_⟩
  · obtain ⟨c, hc, h⟩ := exists_extension_isSuspensionSquare hC.1 hC.hasCofiber i a
      ((hs a).1 ha) b w
    exact ⟨c, (hs c).2 hc, h⟩
  · obtain ⟨c, hc, h⟩ := exists_extension_isLoopSquare hC.1 hC.hasFiber i a ((ht a).1 ha) b w
    exact ⟨c, (ht c).2 hc, h⟩
  have h := hs' h
  have k := ht' k
  have e (n : ℤ) : shift s t n = shiftFunctor s t n := rfl
  simp only [e]
  refine ⟨⟨?_, ?_⟩, fun s' t' h' k' => hC.areHomotopic_shiftFunctor h (hs' h') k (ht' k'),
    hC.areHomotopic_shiftFunctor_add h k,
    hC.nonempty_mapHomotopyCategory_shiftFunctor_iso h k,
    hC.isEquivalence_mapHomotopyCategory_shiftFunctor h k⟩
  · rw [shiftFunctor, shiftFunctor, functorZPow_one, functorZPow_neg_one]
    exact hC.areHomotopic_suspension_comp_loopFunctor h k
  · rw [shiftFunctor, shiftFunctor, functorZPow_one, functorZPow_neg_one]
    exact hC.areHomotopic_loopFunctor_comp_suspension h k

end HABook
