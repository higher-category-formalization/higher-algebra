module

public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherAlgebra.Fibrations.LocallyCocartesianEdges
import HigherAlgebra.Quasicategory.ProductProjection
-- For the private lemma `exists_triangle_of_isCocartesianEdge`, which lifts a triangle of the base.
import all HigherAlgebra.Quasicategory.CocartesianLifts

/-!
# Fiberwise criterion for locally coCartesian fibrations

Let `r : X ⟶ Y` be an inner fibration over `S`, where `p : X ⟶ S` is a coCartesian fibration, and
suppose that `r` preserves the coCartesian edges over `S`. If the map `r` induces on the fiber over
each vertex of `S` is a locally coCartesian fibration, then `r` is a locally coCartesian fibration
(`isLocallyCocartesianFibration_of_fiberwise`). Let an edge of `X` be the composite of a coCartesian
edge over `S` and an edge in a fiber. Then it is locally coCartesian for `r` if and only if the edge
in the fiber is locally coCartesian for the map of fibers
(`isLocallyCocartesianEdge_last_iff_long_of_comp`, `isLocallyCocartesianEdge_baseChangeMap_iff`).

The corresponding statements on locally Cartesian fibrations are in
`HigherToposTheory.Chapter2.LocallyCartesianConsequences`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {r : X ⟶ Y}

private theorem δ_two_comp_σ_one :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
  stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))

private theorem δ_one_comp_σ_one :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
  stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))

private theorem δ_zero_comp_σ_one :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ.{u} (0 : Fin 2) :=
  stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl

/-- An edge of a fiber is locally coCartesian for the map of fibers if and only if it is locally
coCartesian for the map on total spaces. -/
theorem isLocallyCocartesianEdge_baseChangeMap_iff (w : r ≫ q = p) {T : SSet.{u}} (g : T ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ pullback p g) :
    IsLocallyCocartesianEdge (baseChangeMap w g) e ↔
      IsLocallyCocartesianEdge r (e ≫ pullback.fst p g) :=
  isLocallyCocartesianEdge_iff_of_isPullback (isPullback_baseChangeMap w g) e

/-- Let the first edge of a 2-simplex be coCartesian over `S`, and let its image be coCartesian.
Then the last edge is locally coCartesian for `r` if and only if the long edge is. -/
theorem isLocallyCocartesianEdge_last_iff_long_of_comp (w : r ≫ q = p) [InnerFibration r]
    (σ : (Δ[2] : SSet.{u}) ⟶ X) (h : IsCocartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (h' : IsCocartesianEdge q ((stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ r)) :
    IsLocallyCocartesianEdge r (stdSimplex.δ (0 : Fin 3) ≫ σ) ↔
      IsLocallyCocartesianEdge r (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  subst w
  exact isLocallyCocartesianEdge_last_iff_long r σ
    ((isCocartesianEdge_comp_iff_of_image r q _ h').1 h)

/-- Let `r : X ⟶ Y` be an inner fibration over `S` that preserves coCartesian edges, where `X` is
coCartesian over `S`. If the induced map on each fiber is a locally coCartesian fibration, then `r`
is a locally coCartesian fibration. -/
theorem isLocallyCocartesianFibration_of_fiberwise (w : r ≫ q = p) (hp : IsCocartesianFibration p)
    [InnerFibration r]
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ r))
    (hr : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, IsLocallyCocartesianFibration (baseChangeMap w s)) :
    IsLocallyCocartesianFibration r := by
  refine ⟨inferInstance, fun e ↦ (isCocartesianFibration_pullback_snd_iff r e).2 fun x hx ↦ ?_⟩
  -- The coCartesian lift `d` of the image of `e` in `S`, and a triangle `τ` from `r d` to `e`.
  obtain ⟨d, hd₁, hdp, hd⟩ := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).2
    (e ≫ q) x (by rw [← w, ← Category.assoc, hx, Category.assoc])
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := exists_triangle_of_isCocartesianEdge (h d hd) e
    (by rw [← Category.assoc, hd₁, hx]) (stdSimplex.σ (1 : Fin 2) ≫ e ≫ q)
    (by rw [← Category.assoc, δ_two_comp_σ_one, Category.id_comp, Category.assoc, w, hdp])
    (by rw [← Category.assoc, δ_one_comp_σ_one, Category.id_comp])
  -- The last edge of `τ` lifts to a locally coCartesian edge `d'` of the fiber.
  let s : (Δ[0] : SSet.{u}) ⟶ S := stdSimplex.δ 0 ≫ e ≫ q
  have := (hr s).innerFibration
  obtain ⟨d', hd'₁, hd'₂, hd'⟩ := (isCocartesianFibration_pullback_snd_iff (baseChangeMap w s)
    (pullback.lift (stdSimplex.δ 0 ≫ τ) (stdSimplex.σ 0) (by
      rw [Category.assoc, hτ, ← Category.assoc, δ_zero_comp_σ_one, Category.assoc]))).1
    ((hr s).isCocartesianFibration_pullback _)
    (pullback.lift (stdSimplex.δ 0 ≫ d) (𝟙 _) (by rw [Category.assoc, hdp, Category.id_comp])) (by
      apply pullback.hom_ext
      · rw [Category.assoc, baseChangeMap_fst, pullback.lift_fst_assoc, Category.assoc,
          Category.assoc, pullback.lift_fst, ← hτ₂]
        exact congrArg (· ≫ τ) (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide))
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [isLocallyCocartesianEdge_baseChangeMap_iff] at hd'
  -- The composite of `d` and `d'` over `τ`.
  have h₀ : stdSimplex.δ 0 ≫ d = stdSimplex.δ 1 ≫ d' ≫ pullback.fst p s := by
    rw [← Category.assoc, hd'₁, pullback.lift_fst]
  have h₂ : (d' ≫ pullback.fst p s) ≫ r = stdSimplex.δ 0 ≫ τ := by
    rw [Category.assoc, ← baseChangeMap_fst w s, ← Category.assoc, hd'₂, pullback.lift_fst]
  let H := horn₂₁.isPushout.{u}
  have sq : CommSq (H.desc d (d' ≫ pullback.fst p s) h₀) (horn 2 1).ι r τ := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, H.inl_desc, ← hτ₂, ← Category.assoc, horn.ι_ι]
    · rw [← Category.assoc, H.inr_desc, h₂, ← Category.assoc, horn.ι_ι]⟩
  obtain ⟨l⟩ := ((mem_innerFibrations r) _ (horn_ι_mem_innerHornInclusions
    (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < Fin.last 2))).sq_hasLift sq
    |>.exists_lift
  have hl₂ : stdSimplex.δ 2 ≫ l.l = d := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, l.fac_left, H.inl_desc]
  have hl₀ : stdSimplex.δ 0 ≫ l.l = d' ≫ pullback.fst p s := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, l.fac_left, H.inr_desc]
  refine ⟨stdSimplex.δ 1 ≫ l.l, ?_, by rw [Category.assoc, l.fac_right, hτ₁], ?_⟩
  · exact (congrArg (· ≫ l.l) (stdSimplex.δ_comp_δ_self (i := (1 : Fin 2)))).trans
      ((congrArg (_ ≫ ·) hl₂).trans hd₁)
  · rw [← isLocallyCocartesianEdge_last_iff_long_of_comp w l.l (by rwa [hl₂]) (by
      rw [hl₂]
      exact h d hd), hl₀]
    exact hd'

end HigherAlgebra.Quasicategory
