module

public import HASpec.Ch03.S01.S01.I018
import HigherAlgebra.Operad.TensorFunctorStability
import HigherToposTheory.Chapter6.UniversalColimits

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory Limits Opposite
  SSet
open HigherToposTheory (isColimitDiagram_iff_of_areHomotopic
  isCocartesianFibration_iff_exists_isCocartesianEdge)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Definition 3.1.1.18. Testing all sections and representatives is
equivalent to testing the product slices of one tensor functor for each operation. -/
theorem operadicColimitCompatibilityCriterion :
    HASpec.OperadicColimitCompatibilityCriterion.{u} := by
  unfold HASpec.OperadicColimitCompatibilityCriterion
  intro _ _ β _ _ _ fiber _ _ _ isTensor _ _ _ slice _ O C _ _ r q hr hp K
  have hr' : IsInfinityOperad r := hr
  have hq : IsInfinityOperad (q ≫ r) := hp.2
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    intro N Xi X Y g f hs hf
    have hs' : IsDirectSum r Xi X g := hs
    obtain ⟨G, hG⟩ := hr'.exists_isTensorFunctor hp.1 hq hs' f
    have ht : isTensor q g f G := isTensorFunctor_iff.1 hG
    have hy : EdgeOver r f (β N) := hf
    refine ⟨G, ht, ?_⟩
    intro i x c hc
    refine h N Xi X Y g f (fun j ↦ (hs'.2 j).1.target) hy.target hs hf G ht
      i (slice i x) ?_ ?_ c hc
    · unfold slice
      rw [Pi.lift_comp_π, dite_eq_left rfl, eqToHom_refl]
    · intro j hj
      refine ⟨x j, ?_⟩
      unfold slice
      rw [Pi.lift_comp_π, dite_eq_right hj]
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    intro N Xi X Y g f _ _ hs hf G hG i s hi hj c hc
    obtain ⟨F, hF, hpres⟩ := h N Xi X Y g f hs hf
    have hs' : IsDirectSum r Xi X g := hs
    have := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hp.1).1
    have := quasicategory_strictFiber (p := q) Y
    have he := hr'.areHomotopic_of_isTensorFunctor hp.1 hq hs'
      (fun j ↦ Edge.CompStruct.idComp (g j)) (Edge.CompStruct.idComp f)
      (isTensorFunctor_iff.2 hF) (isTensorFunctor_iff.2 hG)
    -- The cone point supplies a value even for the varying coordinate.
    let a := c.app (op ⦋0⦌) (HigherToposTheory.simplicialRightConeVertex K)
    let A := fun j ↦ fiber q (Xi j)
    have coords (j) : ∃ b : (A j) _⦋0⦌, j ≠ i → s ≫ Pi.π A j = SSet.const b := by
      by_cases e : j = i
      · subst j
        exact ⟨a, fun hne ↦ (hne rfl).elim⟩
      · obtain ⟨b, hb⟩ := hj j e
        exact ⟨b, fun _ ↦ hb⟩
    choose x hx using coords
    have es : s = slice i x := by
      apply Pi.hom_ext
      intro j
      unfold slice
      rw [Pi.lift_comp_π]
      by_cases e : j = i
      · subst j
        rw [dite_eq_left rfl, eqToHom_refl]
        exact hi
      · rw [dite_eq_right e]
        exact hx j e
    rw [es]
    exact (isColimitDiagram_iff_of_areHomotopic ((he.comp_left (slice i x)).comp_left c)).1
      (hpres i x c hc)

end HABook
