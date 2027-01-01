module

public import HASpec.Ch03.S02.S03.I002
import HABook.Ch03.S02.S03.I001
import HigherAlgebra.Operad.Examples

open CategoryTheory HigherAlgebra
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Corollary 3.2.3.2. -/
public theorem siftedColimitsOfCommutativeAlgebras :
    HASpec.siftedColimitsOfCommutativeAlgebras.{u} := by
  unfold HASpec.siftedColimitsOfCommutativeAlgebras
  intro inert ρ β operad inertEdge operadMap fib admits preserves K C _ p hK hp
    fiber induced isTensor sliceMap compatible FunComm secMap CAlgC evalOne θ h
  have result := siftedColimitsOfAlgebras K FinitePointed.nerve C (𝟙 _) p hK
    Operad.isInfinityOperad_id hp (by
      refine ⟨fun X hX ↦ ?_, ?_⟩
      · change X = _ at hX
        subst X
        exact h.1
      intro N T' T U g f G hs hf ht i x
      -- Over the identity, the projections and the operation all end at ⟨1⟩.
      have hT : T = ComposableArrows.mk₀ N := hs.1
      have hg (j) : (g j).edge = ComposableArrows.mk₁ (ρ N j) := (hs.2 j).1
      change f.edge = ComposableArrows.mk₁ (β N) at hf
      have hU : U = ComposableArrows.mk₀ (FinitePointed.obj 1) := by
        rw [← f.tgt_eq, hf]
        exact ComposableArrows.ext₀ rfl
      have hT' : T' = fun _ ↦ ComposableArrows.mk₀ (FinitePointed.obj 1) := by
        funext j
        rw [← (g j).tgt_eq, hg]
        exact ComposableArrows.ext₀ rfl
      subst T U T'
      have tensor : isTensor N G := by
        obtain ⟨F, L, hF, hL, he⟩ := ht
        refine ⟨F, L, fun j ↦ ?_, ?_, he⟩
        · obtain ⟨H, h₀, h₁, e, hc⟩ := hF j
          rw [hg] at e
          exact ⟨H, h₀, h₁, e, hc⟩
        · obtain ⟨H, h₀, h₁, e, hc⟩ := hL
          rw [hf] at e
          exact ⟨H, h₀, h₁, e, hc⟩
      convert h.2 N G tensor i x using 2
      congr 1)
  obtain ⟨ex, pointwise, ⟨-, -, stable⟩, detect⟩ := result
  constructor
  · intro d
    obtain ⟨c, hd, hc⟩ := ex (d ≫ CAlgC.ι)
    -- Stability lifts this very section cone, so its pointwise colimits apply to q.
    obtain ⟨q, hq, e⟩ := stable d c hd hc
    refine ⟨q, hq, (detect q).mpr fun X _ ↦ ?_⟩
    have hx := (pointwise c).mp hc X
    rw [← e] at hx
    exact hx
  · intro q
    refine (detect q).trans ⟨fun hq ↦ hq _ rfl, fun hq X hX ↦ ?_⟩
    change X = _ at hX
    subst X
    exact hq

end HABook
