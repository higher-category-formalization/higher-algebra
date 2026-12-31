module

public import HigherAlgebra.Limits.JointReflection
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.PresentableAdjointConverse
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.PresentableSubcategories

/-!
# Detecting right adjoints

A small jointly conservative family of right adjoints out of a presentable
quasicategory detects right adjoints into it. For applications such as
[Higher Algebra, Proposition 1.4.4.4(3)](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=156),
the tests can have different targets.
-/

open CategoryTheory SSet HigherToposTheory
open HigherToposTheory.AdjointPreservationConverse
open scoped Simplicial

universe u v

namespace HigherAlgebra

/-- For a functor between presentable quasicategories, admitting a left
adjoint can be tested after composition with a small jointly conservative
family of right adjoints to presentable quasicategories. -/
public theorem exists_leftAdjoint_iff_of_jointlyReflectsEquivalences
    {I : Type v} [Small.{u} I] {C D : SSet.{u+1}} {E : I → SSet.{u+1}}
    [C.Quasicategory] [D.Quasicategory] [∀ i, (E i).Quasicategory]
    (hc : IsPresentableQuasicategory.{u, u+1} C)
    (hd : IsPresentableQuasicategory.{u, u+1} D)
    (he : ∀ i, IsPresentableQuasicategory.{u, u+1} (E i))
    (F : ∀ i, C ⟶ E i)
    (joint : ∀ f : (Δ[1] : SSet.{u+1}) ⟶ C,
      (∀ i, IsEquivalenceEdge (f ≫ F i)) → IsEquivalenceEdge f)
    (adj : ∀ i, ∃ L, IsQuasicategoryLeftAdjoint L (F i)) (G : D ⟶ C) :
    (∃ L, IsQuasicategoryLeftAdjoint L G) ↔
      ∀ i, ∃ L, IsQuasicategoryLeftAdjoint L (G ≫ F i) := by
  constructor
  · rintro ⟨L, hL⟩ i
    obtain ⟨M, hM⟩ := adj i
    exact ⟨M ≫ L, isQuasicategoryLeftAdjoint_comp _ _ _ _ hM hL⟩
  intro comp
  have hf (i : I) :=
    (exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_inAmbient.{u,0}
      (F i) hc (he i)).mp (adj i)
  have hg (i : I) :=
    (exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_inAmbient.{u,0}
      (G ≫ F i) hd (he i)).mp (comp i)
  apply (exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_inAmbient.{u,0}
    G hd hc).mpr
  constructor
  · -- Bound both families at once. The tests themselves must preserve the
    -- chosen filtered colimit in C to reflect the property back to C.
    choose κ hκ using fun i => (hf i).1
    choose μ hμ using fun i => (hg i).1
    let b (i : I) := max (κ i) (μ i)
    have hb : BddAbove (Set.range b) := by
      have : Small.{u} (Set.range b) := small_range b
      exact Cardinal.bddAbove_of_small
    let τ := Order.succ (max Cardinal.aleph0.{u} (⨆ i, b i))
    have ht : τ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
    have le (i : I) : b i ≤ τ :=
      (le_ciSup hb i).trans ((le_max_right _ _).trans (Order.le_succ _))
    refine ⟨τ, ⟨⟨inferInstance, ht, fun _ q => hd.2 q⟩, inferInstance, fun {K} hk hK q hq => ?_⟩⟩
    obtain ⟨l, hl, col⟩ :=
      hc.2 (K := K) (simplicialRightConeDiagram.app K ≫ (q ≫ G))
    refine Limits.isColimitDiagram_of_jointlyReflectsEquivalences F joint hl.symm col ?_ ?_
    · intro i
      exact ((hκ i).of_le ht ((le_max_left _ _).trans (le i))).preserves_colimit hK l col
    · intro i
      exact (Category.assoc q G (F i)).symm ▸
        ((hμ i).of_le ht ((le_max_right _ _).trans (le i))).preserves_colimit hK q hq
  · intro K hk q hq
    obtain ⟨l, hl, lim⟩ :=
      IsPresentableQuasicategory.exists_limitDiagram.{u,0} hc (K := K)
        (simplicialLeftConeDiagram.app K ≫ (q ≫ G))
    refine Limits.isLimitDiagram_of_jointlyReflectsEquivalences F joint hl.symm lim
      (fun i => (hf i).2 l lim) ?_
    intro i
    exact (Category.assoc q G (F i)).symm ▸ (hg i).2 q hq

end HigherAlgebra
