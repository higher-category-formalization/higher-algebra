module

public import HigherAlgebra.Fibrations.LocallyCocartesianEdges

/-!
# CoCartesian edges in base changes

Let `f : X ⟶ S` and `b : B ⟶ S` be maps of simplicial sets. An edge of `X ×_S B` is a pair of an
edge `e` of `X` and an edge `k` of `B` with the same image in `S`. We define when this edge is
coCartesian for the projection to `B`, and we compare this for different `B`.

The main result is a criterion for the projection `X ×_S B ⟶ B` to be a coCartesian fibration. It
uses only the base changes along the edges and 2-simplices of `B`.
-/

@[expose] public section

open CategoryTheory Limits SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S B : SSet.{u}}

/-- The edges `e` of `X` and `k` of `B` have the same image in `S`, and the edge `(e, k)` of
`X ×_S B` is coCartesian for the projection to `B`. -/
def IsCocartesianEdgeOver (f : X ⟶ S) (b : B ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (k : (Δ[1] : SSet.{u}) ⟶ B) : Prop :=
  ∃ w : e ≫ f = k ≫ b, IsCocartesianEdge (pullback.snd f b) (pullback.lift e k w)

/-- An edge of `X ×_S B` is coCartesian for the projection to `B` if and only if its two components
satisfy `IsCocartesianEdgeOver`. -/
theorem isCocartesianEdgeOver_fst_snd_iff (f : X ⟶ S) (b : B ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ pullback f b) :
    IsCocartesianEdgeOver f b (e ≫ pullback.fst f b) (e ≫ pullback.snd f b) ↔
      IsCocartesianEdge (pullback.snd f b) e := by
  have w : (e ≫ pullback.fst f b) ≫ f = (e ≫ pullback.snd f b) ≫ b := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  have he : pullback.lift _ _ w = e := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd]
  exact ⟨fun ⟨_, h⟩ ↦ he ▸ h, fun h ↦ ⟨w, he.symm ▸ h⟩⟩

/-- An edge is locally coCartesian if and only if it is coCartesian in the base change along its
image. -/
theorem isCocartesianEdgeOver_id_iff (f : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdgeOver f (e ≫ f) e (𝟙 _) ↔ IsLocallyCocartesianEdge f e :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(Category.id_comp _).symm, h⟩⟩

/-- An edge of `X` that is coCartesian in a base change is locally coCartesian. -/
theorem IsCocartesianEdgeOver.isLocallyCocartesianEdge {f : X ⟶ S} {b : B ⟶ S}
    {e : (Δ[1] : SSet.{u}) ⟶ X} {k : (Δ[1] : SSet.{u}) ⟶ B} (h : IsCocartesianEdgeOver f b e k) :
    IsLocallyCocartesianEdge f e := by
  obtain ⟨w, h⟩ := h
  have := (isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback f b) _).1
    h.isLocallyCocartesianEdge
  rwa [pullback.lift_fst] at this

/-- If `X ×_S B ⟶ B` is a coCartesian fibration, then the locally coCartesian edges of `X` are
coCartesian in `X ×_S B`. -/
theorem IsCocartesianEdgeOver.of_isLocallyCocartesianEdge {f : X ⟶ S} {b : B ⟶ S}
    (hq : IsCocartesianFibration (pullback.snd f b)) {e : (Δ[1] : SSet.{u}) ⟶ X}
    {k : (Δ[1] : SSet.{u}) ⟶ B} (w : e ≫ f = k ≫ b) (h : IsLocallyCocartesianEdge f e) :
    IsCocartesianEdgeOver f b e k := by
  refine ⟨w, isCocartesianEdge_of_isLocallyCocartesianEdge hq ?_⟩
  rwa [isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback f b),
    pullback.lift_fst]

/-- The base change along `g ≫ b` is the base change along `g` of the base change along `b`. So one
is a coCartesian fibration if and only if the other is. -/
theorem isCocartesianFibration_pullback_snd_comp_iff {B' : SSet.{u}} (f : X ⟶ S) (b : B ⟶ S)
    (g : B' ⟶ B) : IsCocartesianFibration (pullback.snd (pullback.snd f b) g) ↔
      IsCocartesianFibration (pullback.snd f (g ≫ b)) := by
  have P := IsPullback.paste_horiz (IsPullback.of_hasPullback (pullback.snd f b) g)
    (IsPullback.of_hasPullback f b)
  have Q := IsPullback.of_hasPullback f (g ≫ b)
  constructor
  · refine isCocartesianFibration_of_isPullback (q := (Q.isoIsPullback _ _ P).hom) (g := 𝟙 _) ?_
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · refine isCocartesianFibration_of_isPullback (q := (Q.isoIsPullback _ _ P).inv) (g := 𝟙 _) ?_
    exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- Let `f` be an inner fibration and `b : B ⟶ S`. Suppose that the base change of `f` along every
edge of `B` is a coCartesian fibration, and that for every 2-simplex `τ` of `B` a locally
coCartesian edge over the first edge of `τ` is coCartesian in the base change along `τ`. Then
`X ×_S B ⟶ B` is a coCartesian fibration. -/
theorem isCocartesianFibration_pullback_snd_of_triangles (f : X ⟶ S) [InnerFibration f]
    (b : B ⟶ S)
    (h₁ : ∀ k : (Δ[1] : SSet.{u}) ⟶ B, IsCocartesianFibration (pullback.snd f (k ≫ b)))
    (h₂ : ∀ (e : (Δ[1] : SSet.{u}) ⟶ X) (τ : (Δ[2] : SSet.{u}) ⟶ B),
      IsLocallyCocartesianEdge f e → e ≫ f = stdSimplex.δ (2 : Fin 3) ≫ τ ≫ b →
        IsCocartesianEdgeOver f (τ ≫ b) e (stdSimplex.δ (2 : Fin 3))) :
    IsCocartesianFibration (pullback.snd f b) := by
  refine isCocartesianFibration_of_forall_long ⟨inferInstance, fun k ↦
    (isCocartesianFibration_pullback_snd_comp_iff f b k).2 (h₁ k)⟩ fun σ hσ₂ hσ₀ ↦ ?_
  have pb := IsPullback.of_hasPullback f b
  rw [isLocallyCocartesianEdge_iff_of_isPullback pb] at hσ₂ hσ₀ ⊢
  let τ := σ ≫ pullback.snd f b
  have hw : (σ ≫ pullback.fst f b) ≫ f = 𝟙 _ ≫ τ ≫ b := by
    rw [Category.id_comp, Category.assoc, pullback.condition, Category.assoc]
  let σ' : (Δ[2] : SSet.{u}) ⟶ pullback f (τ ≫ b) := pullback.lift (σ ≫ pullback.fst f b) (𝟙 _) hw
  have pb' := IsPullback.of_hasPullback f (τ ≫ b)
  have hi (i : Fin 3) : (stdSimplex.δ i ≫ σ') ≫ pullback.fst f (τ ≫ b) =
      (stdSimplex.δ i ≫ σ) ≫ pullback.fst f b := by
    rw [Category.assoc, pullback.lift_fst, Category.assoc]
  obtain ⟨w, h⟩ := h₂ _ τ hσ₂ (by
    rw [Category.assoc, Category.assoc, pullback.condition]; rfl)
  have h' : IsCocartesianEdge (pullback.snd f (τ ≫ b)) (stdSimplex.δ (2 : Fin 3) ≫ σ') := by
    convert h using 1
    apply pullback.hom_ext
    · rw [hi, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.comp_id]
  have H := isLocallyCocartesianEdge_last_iff_long (pullback.snd f (τ ≫ b)) σ' h'
  rw [isLocallyCocartesianEdge_iff_of_isPullback pb',
    isLocallyCocartesianEdge_iff_of_isPullback pb', hi, hi] at H
  exact H.1 hσ₀

/-- Let `f : X ⟶ S` be an inner fibration whose base change along every edge is a coCartesian
fibration. If for every 2-simplex `σ` of `S` a locally coCartesian edge over the first edge of `σ`
is coCartesian in the base change along `σ`, then `f` is a coCartesian fibration. -/
theorem isCocartesianFibration_of_triangles (f : X ⟶ S) [InnerFibration f]
    (h₁ : ∀ e : (Δ[1] : SSet.{u}) ⟶ S, IsCocartesianFibration (pullback.snd f e))
    (h₂ : ∀ (e : (Δ[1] : SSet.{u}) ⟶ X) (σ : (Δ[2] : SSet.{u}) ⟶ S),
      IsLocallyCocartesianEdge f e → e ≫ f = stdSimplex.δ (2 : Fin 3) ≫ σ →
        IsCocartesianEdgeOver f σ e (stdSimplex.δ (2 : Fin 3))) : IsCocartesianFibration f := by
  have h := isCocartesianFibration_pullback_snd_of_triangles f (𝟙 S) (fun k ↦ h₁ _)
    fun e τ he w ↦ h₂ e _ he w
  have P : IsPullback (𝟙 X) f f (𝟙 S) := IsPullback.of_horiz_isIso ⟨by simp⟩
  refine isCocartesianFibration_of_isPullback
    (q := (P.isoIsPullback _ _ (IsPullback.of_hasPullback f (𝟙 S))).hom) (g := 𝟙 _) ?_ h
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

end HigherAlgebra.Quasicategory
