module

public import HigherAlgebra.Fibrations.LimitClassifiers
public import HigherAlgebra.MarkedSimplicialSet.RestrictedMarking
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter2.Bifibrations

/-!
# Categorical patterns and their fibered objects

A categorical pattern on a simplicial set `S` consists of a set of edges, a set of 2-simplices and a
family of diagrams `K◁ ⟶ S`. The sets contain the degenerate simplices, and the diagrams send edges
and 2-simplices into these sets. We define when a marked simplicial set over `S` is fibered for a
pattern, and we prove the following.

* The base change of a fibered object along a diagram of the pattern is a coCartesian fibration.
* An object is fibered if and only if it has enough locally coCartesian edges, these are the marked
  edges, and three further conditions hold for the 2-simplices and the diagrams.
* A marked simplicial set `X` over `S` carries an induced pattern. It consists of the marked edges,
  the 2-simplices over the chosen 2-simplices of `S`, and the lifts of the diagrams to `X` with
  marked edges.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u w

namespace HigherAlgebra

/-- The edges in `MS`, the 2-simplices in `T` and the diagrams `p α : (K α)◁ ⟶ S` form a categorical
pattern: `MS` and `T` contain the degenerate simplices, and each `p α` sends edges into `MS` and
2-simplices into `T`. -/
def IsCategoricalPattern (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S))
    (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) {A : Type w} (K : A → SSet.{u})
    (p : ∀ α, simplicialLeftCone (K α) ⟶ S) : Prop :=
  (∀ e, SSet.yonedaEquiv e ∈ S.degenerate 1 → e ∈ MS) ∧
  (∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T) ∧
  ∀ α, (∀ e, e ≫ p α ∈ MS) ∧ ∀ σ, σ ≫ p α ∈ T

variable {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}

/-- The conditions on `X` that concern edges and 2-simplices. The map `f : X ⟶ S` is an inner
fibration, its base change along an edge in `MS` is a coCartesian fibration, the marked edges are
the locally coCartesian edges over `MS`, and a marked edge over the first edge of a 2-simplex `σ` in
`T` is coCartesian in the base change along `σ`. -/
def HasCocartesianMarking (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    (X : MarkedSSetOver S) : Prop :=
  InnerFibration X.hom.hom ∧
  (∀ e ∈ MS, IsCocartesianFibration (pullback.snd X.hom.hom e)) ∧
  (∀ e, e ∈ X.left.marked ↔
    e ≫ X.hom.hom ∈ MS ∧ IsCocartesianEdgeOver X.hom.hom (e ≫ X.hom.hom) e (𝟙 _)) ∧
  ∀ e ∈ X.left.marked, ∀ σ ∈ T, e ≫ X.hom.hom = stdSimplex.δ (2 : Fin 3) ≫ σ →
    IsCocartesianEdgeOver X.hom.hom σ e (stdSimplex.δ (2 : Fin 3))

/-- Every coCartesian section of `X ×_S K◁` over the cone `K◁` is a limit relative to `f`. A section
is written as a map `s : K◁ ⟶ X` over `S`. -/
def CocartesianSectionsAreLimits {X K : SSet.{u}} (f : X ⟶ S) (p : simplicialLeftCone K ⟶ S) :
    Prop :=
  ∀ s : simplicialLeftCone K ⟶ X, s ≫ f = p → (∀ e, IsCocartesianEdgeOver f p (e ≫ s) e) →
    IsRelativeLimitDiagram f s

/-- The property `CocartesianSectionsAreLimits` in terms of the simplicial set `cocartesianSections`
of coCartesian sections of the projection `X ×_S K◁ ⟶ K◁`. -/
theorem cocartesianSectionsAreLimits_iff {X K : SSet.{u}} (f : X ⟶ S)
    (p : simplicialLeftCone K ⟶ S) :
    CocartesianSectionsAreLimits f p ↔
      ∀ x ∈ (cocartesianSections (pullback.snd f p)).obj (op ⦋0⦌), IsRelativeLimitDiagram f
        ((PointwiseKanExtension.strictSectionVertexEquiv (pullback.snd f p) (𝟙 _) x).val ≫
          pullback.fst f p) := by
  have key (t : simplicialLeftCone K ⟶ pullback f p) (ht : t ≫ pullback.snd f p = 𝟙 _)
      (e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone K) :
      IsCocartesianEdgeOver f p (e ≫ t ≫ pullback.fst f p) e ↔
        IsCocartesianEdge (pullback.snd f p) (e ≫ t) := by
    rw [← isCocartesianEdgeOver_fst_snd_iff, Category.assoc, Category.assoc, ht, Category.comp_id]
  constructor
  · intro h x hx
    have hx := (mem_cocartesianSections_vertex _ x).1 hx
    generalize PointwiseKanExtension.strictSectionVertexEquiv (pullback.snd f p) (𝟙 _) x = t at hx ⊢
    refine h _ ?_ fun e ↦ (key t.1 t.2 e).2 (hx e)
    rw [Category.assoc, pullback.condition, ← Category.assoc, t.2, Category.id_comp]
  · intro h s hs hc
    let t : { t : simplicialLeftCone K ⟶ pullback f p // t ≫ pullback.snd f p = 𝟙 _ } :=
      ⟨pullback.lift s (𝟙 _) (by rw [hs, Category.id_comp]), pullback.lift_snd _ _ _⟩
    have ht : t.1 ≫ pullback.fst f p = s := pullback.lift_fst _ _ _
    have := h ((PointwiseKanExtension.strictSectionVertexEquiv (pullback.snd f p) (𝟙 _)).symm t)
      ((mem_cocartesianSections_vertex _ _).2 fun e ↦ by
        rw [Equiv.apply_symm_apply]
        exact (key t.1 t.2 e).1 (ht.symm ▸ hc e))
    rwa [Equiv.apply_symm_apply, ht] at this

/-- The object `X` is fibered for the pattern `(MS, T, p)`: it has a coCartesian marking, its base
change along each `p α` is classified by a limit diagram, and the coCartesian sections of this base
change are limits relative to the map `X ⟶ S`. -/
def IsPatternFibered (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    {A : Type w} {K : A → SSet.{u}} (p : ∀ α, simplicialLeftCone (K α) ⟶ S)
    (X : MarkedSSetOver S) : Prop :=
  HasCocartesianMarking MS T X ∧
    (∀ α, IsClassifiedByLimitDiagram (pullback.snd X.hom.hom (p α))) ∧
    ∀ α, CocartesianSectionsAreLimits X.hom.hom (p α)

/-- In an object with a coCartesian marking, the marked edges are the locally coCartesian edges with
image in `MS`. -/
theorem HasCocartesianMarking.marked_eq {X : MarkedSSetOver S} (h : HasCocartesianMarking MS T X) :
    X.left.marked = {e | e ≫ X.hom.hom ∈ MS ∧ IsLocallyCocartesianEdge X.hom.hom e} := by
  ext e
  exact (h.2.2.1 e).trans (and_congr_right fun _ ↦ isCocartesianEdgeOver_id_iff _ e)

/-- An object `X` is fibered if and only if `X ⟶ S` is an inner fibration with enough locally
coCartesian edges over `MS`, the marked edges are the locally coCartesian edges over `MS`, and the
conditions on 2-simplices and on the diagrams hold. -/
theorem isPatternFibered_iff {A : Type w} {K : A → SSet.{u}}
    (p : ∀ α, simplicialLeftCone (K α) ⟶ S) (X : MarkedSSetOver S) :
    IsPatternFibered MS T p X ↔
      (InnerFibration X.hom.hom ∧ ∀ (e : (Δ[1] : SSet.{u}) ⟶ S)
        (x : (Δ[0] : SSet.{u}) ⟶ X.left.obj), e ∈ MS →
        x ≫ X.hom.hom = stdSimplex.δ (1 : Fin 2) ≫ e →
        ∃ e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj, stdSimplex.δ (1 : Fin 2) ≫ e' = x ∧
          e' ≫ X.hom.hom = e ∧ IsLocallyCocartesianEdge X.hom.hom e') ∧
      X.left.marked = {e | e ≫ X.hom.hom ∈ MS ∧ IsLocallyCocartesianEdge X.hom.hom e} ∧
      (∀ e ∈ X.left.marked, ∀ σ ∈ T, e ≫ X.hom.hom = stdSimplex.δ (2 : Fin 3) ≫ σ →
        IsCocartesianEdgeOver X.hom.hom σ e (stdSimplex.δ (2 : Fin 3))) ∧
      (∀ α, IsClassifiedByLimitDiagram (pullback.snd X.hom.hom (p α))) ∧
      ∀ α, CocartesianSectionsAreLimits X.hom.hom (p α) := by
  constructor
  · rintro ⟨h, h₅, h₆⟩
    have := h.1
    exact ⟨⟨h.1, fun e x he ↦
      (isCocartesianFibration_pullback_snd_iff X.hom.hom e).1 (h.2.1 e he) x⟩,
      h.marked_eq, h.2.2.2, h₅, h₆⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄, h₅, h₆⟩
    refine ⟨⟨h₁, fun e he ↦ (isCocartesianFibration_pullback_snd_iff X.hom.hom e).2
      fun x ↦ h₂ e x he, fun e ↦ ?_, h₄⟩, h₅, h₆⟩
    rw [h₃]
    exact and_congr_right fun _ ↦ (isCocartesianEdgeOver_id_iff _ e).symm

/-- The base change of an object with a coCartesian marking along a map `b : B ⟶ S` is a coCartesian
fibration, if `b` sends edges into `MS` and 2-simplices into `T`. -/
theorem HasCocartesianMarking.isCocartesianFibration_pullback_snd {X : MarkedSSetOver S}
    (h : HasCocartesianMarking MS T X) {B : SSet.{u}} (b : B ⟶ S) (h₁ : ∀ e, e ≫ b ∈ MS)
    (h₂ : ∀ σ, σ ≫ b ∈ T) : IsCocartesianFibration (pullback.snd X.hom.hom b) := by
  have := h.1
  refine isCocartesianFibration_pullback_snd_of_triangles X.hom.hom b (fun k ↦ h.2.1 _ (h₁ k))
    fun e τ he hτ ↦ h.2.2.2 e ?_ _ (h₂ τ) hτ
  rw [h.marked_eq]
  refine ⟨?_, he⟩
  rw [hτ, ← Category.assoc]
  exact h₁ _

/-- Let `X` be a marked simplicial set over `S`. A categorical pattern on `S` induces one on `X`. It
consists of the marked edges, the 2-simplices over `T` and the lifts of the diagrams of the pattern
that send all edges to marked edges. -/
theorem IsCategoricalPattern.induced {A : Type w} {K : A → SSet.{u}}
    {p : ∀ α, simplicialLeftCone (K α) ⟶ S} (hp : IsCategoricalPattern S MS T K p)
    (X : MarkedSSetOver S) :
    IsCategoricalPattern X.left.obj X.left.marked {σ | σ ≫ X.hom.hom ∈ T}
      (fun β : Σ α, {q : simplicialLeftCone (K α) ⟶ X.left.obj //
        (∀ e, e ≫ q ∈ X.left.marked) ∧ q ≫ X.hom.hom = p α} ↦ K β.1) fun β ↦ β.2.1 := by
  refine ⟨fun e he ↦ ?_, fun σ hσ ↦ hp.2.1 _ ?_, fun β ↦ ⟨β.2.2.1, fun σ ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (isDegenerateEdge_iff_mem_degenerate e).2 he
    exact X.left.const_mem x
  · rw [SSet.yonedaEquiv_comp]
    exact SSet.degenerate_app_apply hσ X.hom.hom
  · change (σ ≫ β.2.1) ≫ X.hom.hom ∈ T
    rw [Category.assoc, β.2.2.2]
    exact (hp.2.2 β.1).2 σ

end HigherAlgebra
