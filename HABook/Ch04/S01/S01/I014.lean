module

public import HASpec.Ch04.S01.S01.I014
import HigherAlgebra.Operad.Associative
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.OperadFibration

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianFibration isCocartesianFibration_iff_exists_isCocartesianEdge
  isCocartesianEdge_iff_hasLift_firstOuterHorn)
open LeanFormalizations.Quasicategories (firstOuterHornInitialEdge)
open scoped Simplicial

universe u

namespace HABook

/-- CoCartesian lifts descend across a base map that lifts edges and
simplices with a prescribed first edge. -/
private theorem cocartesianFibration_of_orderedLifts {A S C : SSet.{u}}
    {q : A ⟶ S} {p : C ⟶ S} [InnerFibration p]
    (edges : Function.Surjective (fun (e : (Δ[1] : SSet.{u}) ⟶ A) ↦ e ≫ q))
    (simplices : ∀ (n : ℕ) (c : (Δ[0 + n + 2] : SSet.{u}) ⟶ S)
      (g : (Δ[1] : SSet.{u}) ⟶ A),
      g ≫ q = firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫ c →
      ∃ b : (Δ[0 + n + 2] : SSet.{u}) ⟶ A, b ≫ q = c ∧
        firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫ b = g)
    (hp : IsCocartesianFibration (pullback.fst q p)) : IsCocartesianFibration p := by
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge p).2 ⟨inferInstance, ?_⟩
  intro f x hx
  obtain ⟨g, rfl⟩ := edges f
  let source := stdSimplex.δ (1 : Fin 2) ≫ g
  have hsource : source ≫ q = x ≫ p := (Category.assoc _ _ _).trans hx.symm
  let x' := pullback.lift source x hsource
  obtain ⟨e', he₀, heq, he'⟩ :=
    (isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp |>.2 g x'
      (pullback.lift_fst _ _ _)
  let e := e' ≫ pullback.snd q p
  have he : e ≫ p = g ≫ q := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, heq]
  refine ⟨e, by rw [← Category.assoc, he₀, pullback.lift_snd], he, ?_⟩
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn p e).2
  intro n d c sq hed
  let ι := (horn (0 + n + 2) 0).ι
  obtain ⟨b, hb, hb₀⟩ := simplices n c g (by
    rw [← he, ← sq.w, ← Category.assoc, hed, Category.assoc])
  let d' := pullback.lift (ι ≫ b) d (by rw [Category.assoc, hb, sq.w])
  have sq' : CommSq d' ι (pullback.fst q p) b := ⟨pullback.lift_fst _ _ _⟩
  have hd' : firstOuterHornInitialEdge n ≫ d' = e' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, heq]
      exact hb₀
    · rw [Category.assoc, pullback.lift_snd, hed]
  obtain ⟨lift⟩ :=
    ((isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 he' n sq' hd').exists_lift
  refine CommSq.HasLift.mk' ⟨lift.l ≫ pullback.snd q p, ?_, ?_⟩
  · rw [← Category.assoc, lift.fac_left, pullback.lift_snd]
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, lift.fac_right, hb]

end HABook
