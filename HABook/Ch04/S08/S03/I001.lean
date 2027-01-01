module

public import HASpec.Ch04.S08.S03.I001
import HigherToposTheory.Chapter2.CartesianFibrations

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (isCocartesianFibration_of_isPullback)
open scoped Simplicial

universe u

namespace HABook

private theorem fiberProjection_isPullback {S O C : SSet.{u}} (q : C ⟶ O ⨯ S)
    (vertex : (Δ[0] : SSet.{u}) ⟶ S) :
    IsPullback (pullback.fst (q ≫ prod.snd) vertex)
      (pullback.fst (q ≫ prod.snd) vertex ≫ q ≫ prod.fst) q
      (prod.lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O ≫ vertex)) := by
  let toPoint := stdSimplex.isTerminalObj₀.from O
  let inclusion : O ⟶ O ⨯ S := prod.lift (𝟙 O) (toPoint ≫ vertex)
  let intoTotal := pullback.fst (q ≫ prod.snd) vertex
  let projection := intoTotal ≫ q ≫ prod.fst
  have base : IsPullback inclusion toPoint prod.snd vertex := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (fst := inclusion) (snd := toPoint) (by simp [inclusion]) (fun c ↦ c.fst ≫ prod.fst) ?_ ?_ ?_)
    · intro c
      have hpoint : (c.fst ≫ prod.fst) ≫ toPoint = c.snd :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      apply prod.hom_ext
      · simp [inclusion]
      · rw [Category.assoc, show inclusion ≫ prod.snd = toPoint ≫ vertex by simp [inclusion],
          ← Category.assoc, hpoint, c.condition]
    · intro c
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro c m hm _
      simpa [inclusion] using hm =≫ prod.fst
  have hpoint : projection ≫ toPoint = pullback.snd (q ≫ prod.snd) vertex :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  change IsPullback intoTotal projection q inclusion
  refine IsPullback.of_bot ?_ ?_ base
  · rw [hpoint]
    exact IsPullback.of_hasPullback _ _
  · apply prod.hom_ext
    · simp [inclusion, projection]
    · calc
        (intoTotal ≫ q) ≫ prod.snd = pullback.snd (q ≫ prod.snd) vertex ≫ vertex := by
          rw [Category.assoc, pullback.condition]
        _ = (projection ≫ inclusion) ≫ prod.snd := by
          rw [Category.assoc, base.w, ← Category.assoc, hpoint]

/-- Higher Algebra, Definition 4.8.3.1. The coCartesian condition on a vertex fiber
follows by base change along the inclusion of the base operad at that vertex. -/
public theorem cocartesianMonoidalFamilyCharacterization :
    HASpec.cocartesianMonoidalFamilyCharacterization.{u} := by
  intro S O C _ r q _
  constructor
  · rintro ⟨hq, hFiber⟩
    exact ⟨hq, fun s ↦ (hFiber s).2⟩
  · rintro ⟨hq, hFiber⟩
    exact ⟨hq, fun s ↦
      ⟨isCocartesianFibration_of_isPullback (fiberProjection_isPullback q (SSet.const s)) hq,
        hFiber s⟩⟩

end HABook
