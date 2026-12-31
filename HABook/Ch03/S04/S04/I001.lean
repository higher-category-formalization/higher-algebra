module

public import HASpec.Ch03.S04.S04.I001
import HigherAlgebra.Operad.TensorFunctorStability
import HigherToposTheory.Chapter6.UniversalColimits

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory Limits Opposite
  SSet
open HigherToposTheory (AreHomotopic IsPresentableQuasicategory isColimitDiagram_iff_of_areHomotopic
  isCocartesianFibration_iff_exists_isCocartesianEdge)
open scoped Simplicial

universe u v

namespace HABook

/-- Higher Algebra, Definition 3.4.4.1. Separate colimit preservation is independent of
the tensor functor chosen, and presentability supplies the small colimits in each fiber. -/
theorem presentableOMonoidal : HASpec.presentableOMonoidal.{u, v} := by
  unfold HASpec.presentableOMonoidal
  intro _ _ _ _ _ _ _ isOperadCocartesianFibration fiber _ _ isSum _ isTensor
    slice preservesSeparately _ _ O C _ _ r q hr _ _
  have hr' : IsInfinityOperad r := hr
  have choice (hp : isOperadCocartesianFibration r q) (K : SSet.{v}) (N : FinitePointed.{v})
      (Xi : ULift.{v} (Fin N.arity) → O _⦋0⦌) (X Y : O _⦋0⦌)
      (g : ∀ i, Edge X (Xi i)) (f : Edge X Y) (hs : isSum r Xi X g) :
      (∃ G, isTensor q g f G ∧ preservesSeparately K G) ↔
        (∀ G, isTensor q g f G → preservesSeparately K G) := by
    have hq : IsInfinityOperad (q ≫ r) := hp.2
    have hs' : IsDirectSum r Xi X g := hs
    have := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hp.1).1
    have := quasicategory_strictFiber (p := q) Y
    let tensorEquiv {G : (∏ᶜ fun i ↦ fiber q (Xi i)) ⟶ fiber q Y} :
        IsTensorFunctor q g f G ↔ isTensor q g f G := isTensorFunctor_iff
    constructor
    · rintro ⟨G, hG, hcolim⟩ G' hG' i x c hc
      have h := hr'.areHomotopic_of_isTensorFunctor hp.1 hq hs'
        (fun i ↦ Edge.CompStruct.idComp (g i)) (Edge.CompStruct.idComp f)
        (tensorEquiv.2 hG) (tensorEquiv.2 hG')
      have hcone : AreHomotopic (c ≫ slice i x ≫ G) (c ≫ slice i x ≫ G') := by
        simpa only [Category.assoc] using h.comp_left (c ≫ slice i x)
      exact (isColimitDiagram_iff_of_areHomotopic (K := K) hcone).1 (hcolim i x c hc)
    · intro h
      obtain ⟨G, hG⟩ := hr'.exists_isTensorFunctor hp.1 hq hs' f
      exact ⟨G, tensorEquiv.1 hG, h G (tensorEquiv.1 hG)⟩
  refine ⟨fun hp K N Xi X Y g f hs _ ↦ choice hp K N Xi X Y g f hs, ?_⟩
  constructor
  · rintro ⟨hp, hcolim, hpres⟩
    exact ⟨hp, hpres, fun K _ N Xi X Y g f hs hf ↦
      (choice hp K N Xi X Y g f hs).1 ((hcolim K).2 N Xi X Y g f hs hf)⟩
  · rintro ⟨hp, hpres, hcolim⟩
    refine ⟨hp, fun K _ ↦ ⟨?_, ?_⟩, hpres⟩
    · intro X hX d
      have presentable : IsPresentableQuasicategory.{u, v} (fiber q X) := hpres X hX
      exact presentable.2 d
    · intro N Xi X Y g f hs hf
      exact (choice hp K N Xi X Y g f hs).2 (hcolim K N Xi X Y g f hs hf)

end HABook
