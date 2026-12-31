module

public import HigherAlgebra.Quasicategories.AdjointableSquares
public import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints

/-!
# The two markings and left adjointable transition squares

For the morphism test in HA 4.7.4.17(1), consider a map of Cartesian fibrations over a
simplicial set that preserves Cartesian edges. On each edge of the base, the right transitions
fit into a square on homotopy categories by HTT Remark 7.3.1.3. We show that the two fibrations
are also coCartesian and the map preserves coCartesian edges exactly when the right transitions
admit left adjoints and each such square is left adjointable.

The test uses the actual pullbacks to the interval. Whenever a square of quasicategories
induces the correspondence isomorphism, the test there is equivalent to left adjointability
of that square. Identifying the squares supplied by straightening is a separate question.
-/

@[expose] public section

open CategoryTheory Limits SSet HigherToposTheory HigherAlgebra.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

section Interval

variable {M' M : SSet.{u}} (P : M' ⟶ M) (t : M ⟶ Δ[1])

/-- The two right transitions over the interval have left adjoints and the square induced
by the map on their homotopy categories is left adjointable. The source is over the
interval by `P ≫ t`, so its right transition is the top row of the square. -/
def HasLeftAdjointableTransitions : Prop :=
  ∃ (ht : IsCartesianFibration t) (ht' : IsCartesianFibration (P ≫ t))
    (hP : ∀ e : (Δ[1] : SSet.{u}) ⟶ M', IsCartesianEdge (P ≫ t) e → IsCartesianEdge t (e ≫ P))
    (r : correspondenceFiber t 1 ⟶ correspondenceFiber t 0)
    (r' : correspondenceFiber (P ≫ t) 1 ⟶ correspondenceFiber (P ≫ t) 0)
    (hr : (strictIntervalCorrespondence t).IsAssociatedRight r)
    (hr' : (strictIntervalCorrespondence (P ≫ t)).IsAssociatedRight r'),
    (∃ l', IsQuasicategoryLeftAdjoint l' r') ∧ (∃ l, IsQuasicategoryLeftAdjoint l r) ∧
      IsLeftAdjointableSquare (correspondenceMateIso P t ht ht' hr hr' hP)

private theorem fiber_quasicategory (ht : IsCartesianFibration t) (i : Fin 2) :
    (correspondenceFiber t i).Quasicategory := by
  let : InnerFibration t := ht.innerFibration
  exact quasicategory_of_innerFibration
    (pullback.snd t (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)))

private theorem cocartesian_iff_leftAdjoint (ht : IsCartesianFibration t)
    {r : correspondenceFiber t 1 ⟶ correspondenceFiber t 0}
    (hr : (strictIntervalCorrespondence t).IsAssociatedRight r) :
    IsCocartesianFibration t ↔ ∃ l, IsQuasicategoryLeftAdjoint l r := by
  let := fiber_quasicategory t ht 0
  let := fiber_quasicategory t ht 1
  let : IsIso (strictIntervalCorrespondence t).source :=
    show IsIso (𝟙 (correspondenceFiber t 0)) from inferInstance
  exact (strictIntervalCorrespondence t).isCocartesianFibration_iff_exists_leftAdjoint ht hr

variable (ht : IsCartesianFibration t) (ht' : IsCartesianFibration (P ≫ t))
  (hP : ∀ e : (Δ[1] : SSet.{u}) ⟶ M', IsCartesianEdge (P ≫ t) e → IsCartesianEdge t (e ≫ P))
  {r : correspondenceFiber t 1 ⟶ correspondenceFiber t 0}
  {r' : correspondenceFiber (P ≫ t) 1 ⟶ correspondenceFiber (P ≫ t) 0}
  (hr : (strictIntervalCorrespondence t).IsAssociatedRight r)
  (hr' : (strictIntervalCorrespondence (P ≫ t)).IsAssociatedRight r')

private theorem transition_criterion :
    ((∃ l', IsQuasicategoryLeftAdjoint l' r') ∧ (∃ l, IsQuasicategoryLeftAdjoint l r) ∧
      IsLeftAdjointableSquare (correspondenceMateIso P t ht ht' hr hr' hP)) ↔
    IsCocartesianFibration (P ≫ t) ∧ IsCocartesianFibration t ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ M', IsCocartesianEdge (P ≫ t) e → IsCocartesianEdge t (e ≫ P) := by
  rw [← cocartesian_iff_leftAdjoint _ ht' hr', ← cocartesian_iff_leftAdjoint _ ht hr]
  exact and_congr_right fun hc' ↦ and_congr_right fun hc ↦
    isLeftAdjointable_correspondence_iff_preservesCocartesian P t ht hc ht' hc' hr hr' hP

include ht ht' hP in
/-- Over the interval, the transition test characterizes the second marking on objects
and morphisms. -/
theorem hasLeftAdjointableTransitions_iff :
    HasLeftAdjointableTransitions P t ↔
    IsCocartesianFibration (P ≫ t) ∧ IsCocartesianFibration t ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ M', IsCocartesianEdge (P ≫ t) e → IsCocartesianEdge t (e ≫ P) := by
  constructor
  · rintro ⟨_, _, _, r, r', hr, hr', h⟩
    exact (transition_criterion P t ht ht' hP hr hr').1 h
  · intro h
    let := fiber_quasicategory t ht 0
    let := fiber_quasicategory (P ≫ t) ht' 0
    obtain ⟨r, hr⟩ := (strictIntervalCorrespondence t).exists_isAssociatedRight ht
    obtain ⟨r', hr'⟩ := (strictIntervalCorrespondence (P ≫ t)).exists_isAssociatedRight ht'
    exact ⟨ht, ht', hP, r, r', hr, hr', (transition_criterion P t ht ht' hP hr hr').2 h⟩

/-- A square of right transitions inducing the correspondence isomorphism is left
adjointable precisely when the map over the interval passes the transition test.
In particular the test applies to any such choice of associated right functors. -/
theorem leftAdjointable_iff_hasLeftAdjointableTransitions
    [(correspondenceFiber t 0).Quasicategory] [(correspondenceFiber t 1).Quasicategory]
    [(correspondenceFiber (P ≫ t) 0).Quasicategory] [(correspondenceFiber (P ≫ t) 1).Quasicategory]
    (α : functorHomotopyObj (r' ≫ correspondenceFiberMap P t 0) ≅
      functorHomotopyObj (correspondenceFiberMap P t 1 ≫ r))
    (hα : homotopySquareIso α = correspondenceMateIso P t ht ht' hr hr' hP) :
    LeftAdjointable α ↔ HasLeftAdjointableTransitions P t := by
  rw [leftAdjointable_iff, hα, hasLeftAdjointableTransitions_iff P t ht ht' hP]
  exact transition_criterion P t ht ht' hP hr hr'

end Interval

section BaseChange

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y}

private theorem cocartesianEdge_pullback_iff (hp : IsCartesianFibration p)
    (g : (Δ[1] : SSet.{u}) ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ pullback p g) :
    IsCocartesianEdge (pullback.snd p g) e ↔ IsCocartesianEdge p (e ≫ pullback.fst p g) := by
  have pb := IsPullback.of_hasPullback p g
  rw [(isCartesianFibration_of_isPullback pb hp).isCocartesianEdge_iff_isLocallyCocartesianEdge,
    hp.isCocartesianEdge_iff_isLocallyCocartesianEdge, isLocallyCocartesianEdge_iff_of_isPullback pb]

variable (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) (hf : f ≫ q = p)

include hp hq in
private theorem preservesCocartesian_iff :
    (∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ f)) ↔
    ∀ (g : (Δ[1] : SSet.{u}) ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ pullback p g),
      IsCocartesianEdge (pullback.snd p g) e →
        IsCocartesianEdge (pullback.snd q g) (e ≫ baseChangeMap hf g) := by
  simp only [cocartesianEdge_pullback_iff hp, cocartesianEdge_pullback_iff hq, Category.assoc,
    baseChangeMap_fst]
  constructor
  · intro h g e he
    rw [← Category.assoc]
    exact h _ he
  · intro h e he
    have h' := h (e ≫ p) (pullback.lift e (𝟙 _) (Category.id_comp _).symm)
    rw [pullback.lift_fst, pullback.lift_fst_assoc] at h'
    exact h' he

include hp hq in
/-- For a map of Cartesian fibrations preserving Cartesian edges, both fibrations are
coCartesian and the map preserves coCartesian edges exactly when the transition squares
over all edges of the base have the left adjointability property. -/
theorem bicartesianMap_iff_forall_hasLeftAdjointableTransitions
    (hPres : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f)) :
    (IsCocartesianFibration p ∧ IsCocartesianFibration q ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ f)) ↔
    ∀ g : (Δ[1] : SSet.{u}) ⟶ S,
      HasLeftAdjointableTransitions (baseChangeMap hf g) (pullback.snd q g) := by
  rw [hp.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback,
    hq.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback,
    preservesCocartesian_iff hp hq hf, ← forall_and, ← forall_and]
  refine forall_congr' fun g ↦ ?_
  have ht := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q g) hq
  have ht' : IsCartesianFibration (baseChangeMap hf g ≫ pullback.snd q g) := by
    rw [baseChangeMap_snd]
    exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p g) hp
  have hP : ∀ e : (Δ[1] : SSet.{u}) ⟶ pullback p g,
      IsCartesianEdge (baseChangeMap hf g ≫ pullback.snd q g) e →
        IsCartesianEdge (pullback.snd q g) (e ≫ baseChangeMap hf g) := by
    rw [baseChangeMap_snd]
    exact hp.isCartesianEdge_comp_baseChangeMap hf g hPres
  rw [hasLeftAdjointableTransitions_iff _ _ ht ht' hP, baseChangeMap_snd]

end BaseChange

end HigherAlgebra.AdjointableDiagrams
