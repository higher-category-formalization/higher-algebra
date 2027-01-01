module

public import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
public import HigherAlgebra.MarkedSimplicialSet.PatternEquivalences
public import HigherAlgebra.MarkedSimplicialSet.FlatObject
public import HigherAlgebra.Quasicategory.RelativeLimitHomotopies
import HigherAlgebra.MarkedSimplicialSet.MarkedFibrations
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Appendix.TerminalExtension
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
-- The comparison of the last and the long edge of a triangle, `marked_last_iff_long`, and the
-- lemmas on degenerate triangles are private in this file.
import all HigherAlgebra.MarkedSimplicialSet.PatternLifting

/-!
# Homotopies of marked objects over a pattern

Let `S` be a quasicategory, `MS` a set of edges and `T` a set of 2-simplices of `S`. We assume that
`MS` contains the equivalences and that `T` contains the degenerate 2-simplices and the 2-simplices
whose first edge is an equivalence. We study homotopies `B ⊗ coherentIso ⟶ X` in `MarkedOver MS`,
where `coherentIso` is the walking isomorphism and `X` has a coCartesian marking.

## Main results

* `isCategoricalFibration_iff_hasLiftingProperty`: a map between objects with coCartesian markings
  is a categorical fibration if and only if it lifts against the left marked anodyne maps whose
  marked edges lie over equivalences.
* `exists_lift_homotopy`: homotopies lift along categorical fibrations between such objects.
* `hasLiftingProperty_of_homotopicRel`: a cofibration `i : A ⟶ B` lifts against such a categorical
  fibration `X ⟶ Y` if it lifts against `X` and if any two maps `B ⟶ Y` that agree on `A` are
  homotopic relative to `i`.

## Proof

Over an equivalence of `S`, an edge of `X` is marked if and only if it is coCartesian. So the first
result follows from the description of maps between local objects for the left marked anodyne maps,
applied to the marked edges over equivalences. The inclusion of a vertex into the walking
isomorphism is left anodyne. This lifts a homotopy as a map of simplicial sets over `S`. The lift
preserves marked edges by the two-out-of-three property of marked edges in two triangles of a
square.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory HigherAlgebra.SimplicialCategory
open HigherToposTheory (IsEquivalenceEdge MarkedSSet MarkedSSetOver
  lifts_mono_categoricalEquivalence_iff_innerFibration_and_liftsEquivalenceEdges)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

noncomputable section

variable {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}

/-! ### Tensors with the walking isomorphism -/

/-- The inclusion of `X` into `X ⊗ K` at a vertex of `K`. -/
@[expose] def tensorAt (X : MarkedOver MS) {K : SSet.{u}} (k : K _⦋0⦌) :
    X ⟶ ((tensor MS).obj X).obj K :=
  ObjectProperty.homMk (Over.homMk (lift (𝟙 _)
    ((MarkedSSet.sharpHomEquiv _ _).symm (SSet.const k)))
      ((lift_fst_assoc _ _ _).trans (Category.id_comp _)))

/-- The inclusion at a vertex is a section of the projection. -/
@[reassoc (attr := simp)]
theorem tensorAt_fst (X : MarkedOver MS) {K : SSet.{u}} (k : K _⦋0⦌) :
    tensorAt X k ≫ tensorFst X K = 𝟙 X :=
  hom_ext (lift_fst _ _)

/-- The inclusion at a vertex is natural. -/
@[reassoc]
theorem tensorAt_naturality {X Y : MarkedOver MS} (f : X ⟶ Y) {K : SSet.{u}} (k : K _⦋0⦌) :
    tensorAt X k ≫ ((tensor MS).map f).app K = f ≫ tensorAt Y k := by
  apply hom_ext
  change lift (𝟙 _) (SSet.const k) ≫ f.hom.left.hom ▷ K = f.hom.left.hom ≫ lift (𝟙 _) (SSet.const k)
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

/-- The projection `X ⊗ Δ[0] ⟶ X` followed by the inclusion at `k` is the tensor of `X` with `k`. -/
@[reassoc]
theorem tensorFst_tensorAt (X : MarkedOver MS) {K : SSet.{u}} (k : K _⦋0⦌) :
    tensorFst X Δ[0] ≫ tensorAt X k = ((tensor MS).obj X).map (SSet.const k) := by
  apply hom_ext
  change fst X.obj.left.obj Δ[0] ≫ lift (𝟙 _) (SSet.const k) = X.obj.left.obj ◁ SSet.const k
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

/-- The identity of `X` as a map from `X` with degenerate marked edges. -/
private def counit (hMS : ∀ s, SSet.const s ∈ MS) (X : MarkedOver MS) :
    flat hMS X.obj.hom.hom ⟶ X := flatLift hMS (𝟙 _) (Category.id_comp _)

/-! ### Marked edges over equivalences -/

section Restrict

variable [S.Quasicategory]

/-- The set of equivalences of `S`. -/
private abbrev equivEdges (S : SSet.{u}) [S.Quasicategory] : Set ((Δ[1] : SSet.{u}) ⟶ S) :=
  (equivalenceMarking S).marked

private theorem const_mem_equiv : ∀ s : S _⦋0⦌, SSet.const s ∈ equivEdges S :=
  (equivalenceMarking S).const_mem

/-- If an object has a coCartesian marking, then its restriction to the edges over equivalences is
local for the left marked anodyne maps. -/
private theorem isLocal_restrictMarking [HasTerminal (MarkedOver (equivEdges S))]
    {X : MarkedOver MS} (h : HasCocartesianMarking MS T X.obj)
    (hM : ∀ e, IsEquivalenceEdge e → e ∈ MS)
    (hT : ∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T) :
    IsLocal (leftMarkedAnodyneOver (equivEdges S))
      ((restrictMarking const_mem_equiv).obj X.obj) := by
  have := h.1
  have : X.obj.left.obj.Quasicategory := quasicategory_of_innerFibration X.obj.hom.hom
  have key (e : Δ[1] ⟶ X.obj.left.obj) (he : IsEquivalenceEdge (e ≫ X.obj.hom.hom)) :
      e ∈ X.obj.left.marked ↔ HigherToposTheory.IsCocartesianEdge X.obj.hom.hom e := by
    rw [h.mem_iff_isEquivalenceEdge_of_image hM hT e he, isEquivalenceEdge_iff_nonempty_invStruct]
    constructor
    · intro hi
      have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 hi
      have := isCocartesianEdge_of_isIso_homMk X.obj.hom.hom (Edge.mk' (SSet.yonedaEquiv e))
      rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at this
    · intro hc
      refine nonempty_invStruct_of_isCocartesianEdge (p := X.obj.hom.hom) _ ?_ ?_
      · rwa [Edge.mk'_edge, Equiv.symm_apply_apply]
      · obtain ⟨I⟩ := (isEquivalenceEdge_iff_nonempty_invStruct _).1 he
        exact ⟨I.ofEq (SSet.yonedaEquiv_comp _ _)⟩
  refine (isLocal_leftMarkedAnodyneOver_iff_isCocartesianEdge const_mem_equiv).2
    ⟨h.1, ?_, fun x e he hx ↦ ?_⟩
  · ext e
    change e ∈ X.obj.left.marked ∧ IsEquivalenceEdge (e ≫ X.obj.hom.hom) ↔
      IsEquivalenceEdge (e ≫ X.obj.hom.hom) ∧ _
    rw [and_comm]
    exact and_congr_right (key e)
  · obtain ⟨e', h₁, h₂, h₃⟩ := (isCocartesianFibration_pullback_snd_iff X.obj.hom.hom e).1
      (h.2.1 e (hM e he)) x hx.symm
    refine ⟨e', ⟨?_, h₂ ▸ he⟩, h₁, h₂⟩
    rw [h.marked_eq]
    exact ⟨h₂ ▸ hM e he, h₃⟩

/-- The lifting property of the restriction of `F` to the edges over equivalences, in terms of
`F`. -/
private theorem rlp_restrictMarking_iff (hM : ∀ e, IsEquivalenceEdge e → e ∈ MS)
    {X Y : MarkedOver MS} (F : X ⟶ Y) :
    (leftMarkedAnodyneOver (equivEdges S)).rlp ((restrictMarking const_mem_equiv).map F.hom) ↔
      ∀ ⦃U V : MarkedOver MS⦄ (q : U ⟶ V), leftMarkedAnodyneOver MS q →
        (∀ e ∈ V.obj.left.marked, IsEquivalenceEdge (e ≫ V.obj.hom.hom)) →
          HasLiftingProperty q F := by
  constructor
  · intro h U V q hq hV
    let U' : MarkedOver (equivEdges S) := ⟨U.obj, fun e he ↦ by
      have h := hV _ (q.hom.left.map_mem he)
      rw [Category.assoc] at h
      exact (congrArg (fun k ↦ e ≫ k.hom) (Over.w q.hom)) ▸ h⟩
    let V' : MarkedOver (equivEdges S) := ⟨V.obj, hV⟩
    let q' : U' ⟶ V' := ObjectProperty.homMk q.hom
    have H := ((restrictMarkingAdjunction const_mem_equiv).hasLiftingProperty_iff q' F.hom).2
      (h q' hq)
    refine ⟨fun {a b} sq ↦ ?_⟩
    have sq' : CommSq a.hom ((markedEdgesIn (equivEdges S)).ι.map q') F.hom b.hom :=
      ⟨congrArg (fun k ↦ k.hom) sq.w⟩
    exact ⟨⟨⟨ObjectProperty.homMk sq'.lift, ObjectProperty.hom_ext _ sq'.fac_left,
      ObjectProperty.hom_ext _ sq'.fac_right⟩⟩⟩
  · intro h U V q hq
    rw [← (restrictMarkingAdjunction const_mem_equiv).hasLiftingProperty_iff]
    let U' : MarkedOver MS := ⟨U.obj, fun e he ↦ hM _ (U.property e he)⟩
    let V' : MarkedOver MS := ⟨V.obj, fun e he ↦ hM _ (V.property e he)⟩
    let q' : U' ⟶ V' := ObjectProperty.homMk q.hom
    have H := h q' hq V.property
    refine ⟨fun {a b} sq ↦ ?_⟩
    have sq' : CommSq (ObjectProperty.homMk a : U' ⟶ X) q' F (ObjectProperty.homMk b : V' ⟶ Y) :=
      ⟨ObjectProperty.hom_ext _ sq.w⟩
    exact ⟨⟨⟨sq'.lift.hom, congrArg (fun k ↦ k.hom) sq'.fac_left,
      congrArg (fun k ↦ k.hom) sq'.fac_right⟩⟩⟩

/-- Let `X` and `Y` have coCartesian markings. A map `F : X ⟶ Y` is a categorical fibration if and
only if it has the right lifting property for the left marked anodyne maps whose target has all
marked edges over equivalences. -/
theorem isCategoricalFibration_iff_hasLiftingProperty {X Y : MarkedOver MS}
    (hX : HasCocartesianMarking MS T X.obj) (hY : HasCocartesianMarking MS T Y.obj)
    (hM : ∀ e, IsEquivalenceEdge e → e ∈ MS)
    (hT : ∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T) (F : X ⟶ Y) :
    IsCategoricalFibration F.hom.left.hom ↔
      ∀ ⦃U V : MarkedOver MS⦄ (q : U ⟶ V), leftMarkedAnodyneOver MS q →
        (∀ e ∈ V.obj.left.marked, IsEquivalenceEdge (e ≫ V.obj.hom.hom)) →
          HasLiftingProperty q F := by
  have := hasTerminal_markedOver (const_mem_equiv (S := S))
  rw [← rlp_restrictMarking_iff hM]
  refine (leftMarkedAnodyneOver_rlp_iff_isCategoricalFibration const_mem_equiv (fun s t e he ↦ ?_)
    (isLocal_restrictMarking hX hM hT) (isLocal_restrictMarking hY hM hT)
      ((restrictMarking const_mem_equiv).map F.hom)).symm
  refine (isEquivalenceEdge_iff_nonempty_invStruct _).2 ?_
  rw [Equiv.apply_symm_apply]
  exact ⟨he.some.ofEq rfl⟩

end Restrict

/-! ### Marked edges of homotopies -/

private theorem eq_const (K : SSet.{u}) (v : (Δ[0] : SSet.{u}) ⟶ K) :
    v = SSet.const (SSet.yonedaEquiv v) :=
  SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm

/-- Let `g : B × K ⟶ X` be a map over `S` to an object with a coCartesian marking. Suppose that `g`
sends the marked edges of `B × {k₀}` and all edges of `{b} × K` to marked edges. If every vertex of
`K` is the target of an edge from `k₀`, then `g` sends the product of a marked edge of `B` with an
edge of `K` to a marked edge. -/
private theorem lift_comp_mem_marked {X B : MarkedOver MS} (h : HasCocartesianMarking MS T X.obj)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T)
    {K : SSet.{u}} {k₀ : K _⦋0⦌}
    (hK : ∀ k, ∃ κ : (Δ[1] : SSet.{u}) ⟶ K, stdSimplex.δ 1 ≫ κ = SSet.const k₀ ∧
      stdSimplex.δ 0 ≫ κ = SSet.const k)
    (g : B.obj.left.obj ⊗ K ⟶ X.obj.left.obj)
    (hg : g ≫ X.obj.hom.hom = fst _ _ ≫ B.obj.hom.hom)
    (h₀ : ∀ e ∈ B.obj.left.marked, lift e (SSet.const k₀) ≫ g ∈ X.obj.left.marked)
    (h₁ : ∀ (b : B.obj.left.obj _⦋0⦌) (κ : Δ[1] ⟶ K),
      lift (SSet.const b) κ ≫ g ∈ X.obj.left.marked)
    {e : Δ[1] ⟶ B.obj.left.obj} (he : e ∈ B.obj.left.marked) (κ : Δ[1] ⟶ K) :
    lift e κ ≫ g ∈ X.obj.left.marked := by
  have i₁ : stdSimplex.δ 2 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex_comp_eq_id (by decide)
  have i₂ : stdSimplex.δ 1 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex_comp_eq_id (by decide)
  have i₃ : stdSimplex.δ 0 ≫ stdSimplex.σ 1 = stdSimplex.σ 0 ≫ (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) :=
    stdSimplex_comp_eq (by decide)
  have i₄ : stdSimplex.δ 2 ≫ stdSimplex.σ 0 = stdSimplex.σ 0 ≫ (stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]) :=
    stdSimplex_comp_eq (by decide)
  have i₅ : stdSimplex.δ 1 ≫ stdSimplex.σ 0 = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex_comp_eq_id (by decide)
  have i₆ : stdSimplex.δ 0 ≫ stdSimplex.σ 0 = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex_comp_eq_id (by decide)
  have tri (τ : (Δ[2] : SSet.{u}) ⟶ Δ[1]) (ρ : Δ[2] ⟶ K)
      (h₂ : lift (stdSimplex.δ 2 ≫ τ ≫ e) (stdSimplex.δ 2 ≫ ρ) ≫ g ∈ X.obj.left.marked) :
      lift (stdSimplex.δ 0 ≫ τ ≫ e) (stdSimplex.δ 0 ≫ ρ) ≫ g ∈ X.obj.left.marked ↔
        lift (stdSimplex.δ 1 ≫ τ ≫ e) (stdSimplex.δ 1 ≫ ρ) ≫ g ∈ X.obj.left.marked := by
    have hS : (lift (τ ≫ e) ρ ≫ g) ≫ X.obj.hom.hom = τ ≫ e ≫ B.obj.hom.hom := by
      rw [Category.assoc, hg, lift_fst_assoc, Category.assoc]
    have := marked_last_iff_long h (lift (τ ≫ e) ρ ≫ g) (hS ▸ comp_mem_of_edge hT _ _)
      (fun k ↦ by
        rw [hS, ← Category.assoc, ← Category.assoc]
        exact B.property _ (MarkedSSet.stdSimplex_one_comp_mem he _)) (by rwa [comp_lift_assoc])
    rwa [comp_lift_assoc, comp_lift_assoc] at this
  -- Two triangles in the square of `e` and `κ`.
  have long (κ : Δ[1] ⟶ K) {k : K _⦋0⦌} (hk : stdSimplex.δ 1 ≫ κ = SSet.const k)
      (hm : lift e (SSet.const k) ≫ g ∈ X.obj.left.marked) :
      lift e κ ≫ g ∈ X.obj.left.marked := by
    have := tri (stdSimplex.σ 1) (stdSimplex.σ 0 ≫ κ) (by
      rwa [reassoc_of% i₁, reassoc_of% i₄, hk, SSet.comp_const])
    rw [reassoc_of% i₃, reassoc_of% i₂, reassoc_of% i₆, reassoc_of% i₅,
      eq_const _ (stdSimplex.δ 0 ≫ e), SSet.comp_const] at this
    exact this.1 (h₁ _ _)
  have last (κ : Δ[1] ⟶ K) {k : K _⦋0⦌} (hk : stdSimplex.δ 0 ≫ κ = SSet.const k)
      (hm : lift e κ ≫ g ∈ X.obj.left.marked) :
      lift e (SSet.const k) ≫ g ∈ X.obj.left.marked := by
    have := tri (stdSimplex.σ 0) (stdSimplex.σ 1 ≫ κ) (by
      rw [reassoc_of% i₄, reassoc_of% i₁, eq_const _ (stdSimplex.δ 1 ≫ e), SSet.comp_const]
      exact h₁ _ _)
    rw [reassoc_of% i₃, reassoc_of% i₂, reassoc_of% i₆, reassoc_of% i₅, hk, SSet.comp_const] at this
    exact this.2 hm
  obtain ⟨κ', h₁', h₂'⟩ := hK (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ κ))
  exact long κ (eq_const _ _) (last κ' h₂' (long κ' h₁' (h₀ e he)))

/-- Every vertex of the walking isomorphism is the target of an edge that starts at `x₀`. -/
private theorem exists_edge_coherentIso (k : coherentIso.{u} _⦋0⦌) :
    ∃ κ : (Δ[1] : SSet.{u}) ⟶ coherentIso, stdSimplex.δ 1 ≫ κ = SSet.const coherentIso.x₀ ∧
      stdSimplex.δ 0 ≫ κ = SSet.const k := by
  have h {y} (f : Edge coherentIso.x₀.{u} y) :
      ∃ κ : (Δ[1] : SSet.{u}) ⟶ coherentIso, stdSimplex.δ 1 ≫ κ = SSet.const coherentIso.x₀ ∧
        stdSimplex.δ 0 ≫ κ = SSet.const y :=
    ⟨SSet.yonedaEquiv.symm f.edge, by rw [f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero],
      by rw [f.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]⟩
  obtain rfl | rfl := eq_x₀_or_eq_x₁ k
  · exact h (Edge.id _)
  · exact h coherentIso.hom

/-- The edges of the walking isomorphism are equivalences. -/
private theorem isEquivalenceEdge_coherentIso (κ : (Δ[1] : SSet.{u}) ⟶ coherentIso) :
    IsEquivalenceEdge κ := by
  have := HigherToposTheory.coherentIso_kanComplex.{u}
  obtain ⟨g, hg⟩ := (HigherToposTheory.bijective_comp_equivalenceCore_ι coherentIso.{u}
    coherentIso).2 (𝟙 _)
  refine (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
    (Edge.mk' (SSet.yonedaEquiv κ))).1 ?_
  have h := (g.app _ (SSet.yonedaEquiv κ)).2
  rwa [show (g.app _ (SSet.yonedaEquiv κ)).1 = SSet.yonedaEquiv κ from
    congrArg (fun f ↦ f.app _ (SSet.yonedaEquiv κ)) hg] at h

/-! ### Lifting homotopies -/

section Homotopy

variable [S.Quasicategory] (hM : ∀ e, IsEquivalenceEdge e → e ∈ MS)
  (hT : ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T)
  (hT' : ∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T)

include hM in
/-- A set of edges that contains the equivalences contains the constant edges. -/
private theorem const_mem_of_isEquivalenceEdge (s : S _⦋0⦌) : SSet.const s ∈ MS :=
  hM _ ((equivalenceMarking S).const_mem s)

include hM hT hT'

/-- Let `X` have a coCartesian marking. A homotopy over `S`, parametrized by the walking
isomorphism, that starts at a map `s : B ⟶ X` of marked objects is a map `B ⊗ coherentIso ⟶ X` of
marked objects. -/
theorem exists_tensor_hom {X B : MarkedOver MS} (hX : HasCocartesianMarking MS T X.obj) (s : B ⟶ X)
    (g : B.obj.left.obj ⊗ coherentIso ⟶ X.obj.left.obj)
    (hg : g ≫ X.obj.hom.hom = fst _ _ ≫ B.obj.hom.hom)
    (h₀ : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ g = s.hom.left.hom) :
    ∃ l : ((tensor MS).obj B).obj coherentIso ⟶ X, l.hom.left.hom = g := by
  have := hX.1
  have : X.obj.left.obj.Quasicategory := quasicategory_of_innerFibration X.obj.hom.hom
  refine ⟨ObjectProperty.homMk (Over.homMk ⟨g, fun {e} he ↦ ?_⟩ (MarkedSSet.hom_ext hg)), rfl⟩
  have := lift_comp_mem_marked hX hT exists_edge_coherentIso g hg (fun e he ↦ ?_)
    (fun b κ ↦ ?_) he.1 (e ≫ snd _ _)
  · have he : lift (e ≫ fst B.obj.left.obj coherentIso) (e ≫ snd _ _) = e :=
      CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
    exact he ▸ this
  · have := s.hom.left.map_mem he
    rwa [← h₀, comp_lift_assoc, Category.comp_id, SSet.comp_const] at this
  · have h : IsEquivalenceEdge (lift (SSet.const b) κ ≫ g) := by
      have h := (equivalenceMarkingMap (lift (SSet.const b) (𝟙 _) ≫ g)).map_mem
        (isEquivalenceEdge_coherentIso κ)
      change IsEquivalenceEdge (κ ≫ lift (SSet.const b) (𝟙 _) ≫ g) at h
      rwa [comp_lift_assoc, SSet.comp_const, Category.comp_id] at h
    exact (hX.mem_iff_isEquivalenceEdge_of_image hM hT' _
      ((equivalenceMarkingMap X.obj.hom.hom).map_mem h)).2 h

/-- Lifting of homotopies. Let `F : X ⟶ Y` be a categorical fibration between objects with
coCartesian markings, and let `i : A ⟶ B` be a cofibration. Let `h` be a homotopy of maps from `B`
to `Y`, parametrized by the walking isomorphism. A lift of its start `B ⟶ X` and a compatible lift
of its restriction to `A` extend to a lift of `h`. -/
theorem exists_lift_homotopy {X Y A B : MarkedOver MS} (hX : HasCocartesianMarking MS T X.obj)
    (hY : HasCocartesianMarking MS T Y.obj) (F : X ⟶ Y)
    (hF : IsCategoricalFibration F.hom.left.hom) (i : A ⟶ B) (hi : cofibrations MS i)
    (s : B ⟶ X) (k : ((tensor MS).obj A).obj coherentIso ⟶ X)
    (h : ((tensor MS).obj B).obj coherentIso ⟶ Y) (w₀ : tensorAt B coherentIso.x₀ ≫ h = s ≫ F)
    (w₁ : ((tensor MS).map i).app coherentIso ≫ h = k ≫ F)
    (w₂ : i ≫ s = tensorAt A coherentIso.x₀ ≫ k) :
    ∃ l : ((tensor MS).obj B).obj coherentIso ⟶ X, tensorAt B coherentIso.x₀ ≫ l = s ∧
      ((tensor MS).map i).app coherentIso ≫ l = k ∧ l ≫ F = h := by
  have hMS := const_mem_of_isEquivalenceEdge hM
  have := isLocallyPresentable hMS
  let i' : flat hMS A.obj.hom.hom ⟶ flat hMS B.obj.hom.hom :=
    flatLift hMS i.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w i.hom))
  have hc : i' ≫ counit hMS B = counit hMS A ≫ i :=
    hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  let P := Functor.PushoutObjObj.ofHasPushout (tensor MS) i' coherentIso.sourceInclusion
  have hP : HasLiftingProperty P.ι F :=
    (isCategoricalFibration_iff_hasLiftingProperty hX hY hM hT' F).1 hF _
      (leftMarkedAnodyneOver_pushoutObjObj' hMS (i := i') hi
        LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource P) (by
        rintro e ⟨⟨x, hx⟩, -⟩
        have h := (equivalenceMarking S).const_mem (B.obj.hom.hom.app _ x)
        rw [← SSet.const_comp, hx] at h
        exact h)
  have hδ (Z : MarkedOver MS) : ((tensor MS).obj Z).map coherentIso.sourceInclusion =
      tensorFst Z Δ[0] ≫ tensorAt Z coherentIso.x₀ := by
    rw [tensorFst_tensorAt, coherentIso.sourceInclusion_eq_const]
  have hc' : ((tensor MS).map i').app coherentIso ≫
      ((tensor MS).map (counit hMS B)).app coherentIso =
        ((tensor MS).map (counit hMS A)).app coherentIso ≫ ((tensor MS).map i).app coherentIso := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, hc, Functor.map_comp, NatTrans.comp_app]
  let a : P.pt ⟶ X := P.isPushout.desc (tensorFst _ _ ≫ counit hMS B ≫ s)
    (((tensor MS).map (counit hMS A)).app _ ≫ k) (by
      rw [tensor_map_app_comp_tensorFst_assoc, reassoc_of% hc, hδ, Category.assoc,
        tensorAt_naturality_assoc, w₂])
  have sq : CommSq a P.ι F (((tensor MS).map (counit hMS B)).app _ ≫ h) := ⟨by
    apply P.isPushout.hom_ext
    · rw [P.isPushout.inl_desc_assoc, P.inl_ι_assoc, hδ, Category.assoc, Category.assoc,
        Category.assoc, tensorAt_naturality_assoc, w₀]
    · rw [P.isPushout.inr_desc_assoc, P.inr_ι_assoc, reassoc_of% hc', w₁, Category.assoc]⟩
  let l₀ : B.obj.left.obj ⊗ coherentIso ⟶ X.obj.left.obj := sq.lift.hom.left.hom
  have h₀ : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ l₀ = s.hom.left.hom := by
    have := congrArg (P.inl ≫ ·) sq.fac_left
    dsimp only at this
    rw [P.inl_ι_assoc, P.isPushout.inl_desc, hδ, Category.assoc, cancel_epi] at this
    exact (congrArg (fun k ↦ k.hom.left.hom) this).trans (Category.id_comp _)
  have h₁ : i.hom.left.hom ▷ coherentIso ≫ l₀ = k.hom.left.hom := by
    have := congrArg (P.inr ≫ ·) sq.fac_left
    dsimp only at this
    rw [P.inr_ι_assoc, P.isPushout.inr_desc] at this
    exact (congrArg (fun k ↦ k.hom.left.hom) this).trans
      ((congrArg (· ≫ k.hom.left.hom) (id_whiskerRight _ coherentIso)).trans (Category.id_comp _))
  have h₂ : l₀ ≫ F.hom.left.hom = h.hom.left.hom :=
    (congrArg (fun k ↦ k.hom.left.hom) sq.fac_right).trans
      ((congrArg (· ≫ h.hom.left.hom) (id_whiskerRight _ coherentIso)).trans (Category.id_comp _))
  have hl : l₀ ≫ X.obj.hom.hom = fst _ _ ≫ B.obj.hom.hom :=
    congrArg MarkedSSet.Hom.hom (Over.w sq.lift.hom)
  obtain ⟨l, hl⟩ := exists_tensor_hom hM hT hT' hX s l₀ hl h₀
  exact ⟨l, hom_ext ((congrArg (_ ≫ ·) hl).trans h₀), hom_ext ((congrArg (_ ≫ ·) hl).trans h₁),
    hom_ext ((congrArg (· ≫ _) hl).trans h₂)⟩

omit hT in
/-- An inner fibration between objects with coCartesian markings is a categorical fibration if every
marked edge of the target lifts to a marked edge with a given source. -/
theorem isCategoricalFibration_of_exists_marked {X Y : MarkedOver MS}
    (hX : HasCocartesianMarking MS T X.obj) (hY : HasCocartesianMarking MS T Y.obj) (F : X ⟶ Y)
    (hF : InnerFibration F.hom.left.hom)
    (H : ∀ (x : Δ[0] ⟶ X.obj.left.obj), ∀ e ∈ Y.obj.left.marked,
      x ≫ F.hom.left.hom = stdSimplex.δ 1 ≫ e → ∃ e' ∈ X.obj.left.marked,
        stdSimplex.δ 1 ≫ e' = x ∧ e' ≫ F.hom.left.hom = e) :
    IsCategoricalFibration F.hom.left.hom := by
  have := hY.1
  have : Y.obj.left.obj.Quasicategory := quasicategory_of_innerFibration Y.obj.hom.hom
  intro A B i _ hi
  refine (lifts_mono_categoricalEquivalence_iff_innerFibration_and_liftsEquivalenceEdges _).2
    ⟨hF, fun x e hx he ↦ ?_⟩ i hi
  have hS : IsEquivalenceEdge (e ≫ Y.obj.hom.hom) :=
    (equivalenceMarkingMap Y.obj.hom.hom).map_mem he
  obtain ⟨e', hm, h₁, h₂⟩ := H x e ((hY.mem_iff_isEquivalenceEdge_of_image hM hT' _ hS).2 he) hx
  have h₃ : e' ≫ X.obj.hom.hom = e ≫ Y.obj.hom.hom := by
    rw [← h₂, Category.assoc]
    exact congrArg (fun k ↦ e' ≫ MarkedSSet.Hom.hom k) (Over.w F.hom).symm
  exact ⟨e', h₁, h₂, (hX.mem_iff_isEquivalenceEdge_of_image hM hT' _ (h₃ ▸ hS)).1 hm⟩

omit hM hT' [S.Quasicategory] in
/-- The terminal object of `MarkedOver MS` has a coCartesian marking. -/
theorem hasCocartesianMarking_base (hMS : ∀ s, SSet.const s ∈ MS) :
    HasCocartesianMarking MS T (base hMS).obj := by
  have := hasTerminal_markedOver hMS
  have hp : IsCategoricalPattern S MS T (A := PEmpty.{1}) (K := fun _ ↦ (Δ[0] : SSet.{u}))
      fun α ↦ α.elim :=
    ⟨fun e he ↦ by
      obtain ⟨x, rfl⟩ := (HigherToposTheory.isDegenerateEdge_iff_mem_degenerate e).2 he
      exact hMS x, hT, fun α ↦ α.elim⟩
  have : IsIso (terminal.from (base hMS)) :=
    ((isTerminalBase hMS).uniqueUpToIso terminalIsTerminal).isIso_hom
  exact ((isLocal_patternAnodyne_iff_hasCocartesianMarking hp _).1
    (MorphismProperty.rlp_of_isIso _ _)).1

/-- The map from an object with a coCartesian marking to the terminal object is a categorical
fibration. -/
theorem isCategoricalFibration_toBase (hMS : ∀ s, SSet.const s ∈ MS) {X : MarkedOver MS}
    (hX : HasCocartesianMarking MS T X.obj)
    (F : X ⟶ base hMS) : IsCategoricalFibration F.hom.left.hom := by
  have hF := hom_base hMS F
  apply isCategoricalFibration_of_exists_marked hM hT' hX (hasCocartesianMarking_base hT hMS) F
    (hF ▸ hX.1)
  intro x e he hx
  have := hX.1
  rw [hF] at hx ⊢
  obtain ⟨e', h₁, h₂, h₃⟩ := (isCocartesianFibration_pullback_snd_iff X.obj.hom.hom e).1
    (hX.2.1 e he) x hx
  refine ⟨e', ?_, h₁, h₂⟩
  rw [hX.marked_eq]
  exact ⟨h₂ ▸ he, h₃⟩

end Homotopy

section Extension

/-- Two maps `u` and `v` from `B` to `Y` are homotopic relative to `i : A ⟶ B` if they are the two
ends of a homotopy, parametrized by the walking isomorphism, that is constant on `A`. -/
@[expose] def HomotopicRel {A B Y : MarkedOver MS} (i : A ⟶ B) (u v : B ⟶ Y) : Prop :=
  ∃ h : ((tensor MS).obj B).obj coherentIso ⟶ Y, tensorAt B coherentIso.x₀ ≫ h = u ∧
    tensorAt B coherentIso.x₁ ≫ h = v ∧
      ((tensor MS).map i).app coherentIso ≫ h = tensorFst A coherentIso ≫ i ≫ u

variable [S.Quasicategory] (hM : ∀ e, IsEquivalenceEdge e → e ∈ MS)
  (hT : ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T)
  (hT' : ∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T)
  [HasTerminal (MarkedOver MS)]

include hM hT hT'

/-- Let `F : X ⟶ Y` be a categorical fibration between objects with coCartesian markings, and let
`i : A ⟶ B` be a cofibration that lifts against `X`. If any two maps `B ⟶ Y` that agree on `A` are
homotopic relative to `i`, then `i` lifts against `F`. -/
theorem hasLiftingProperty_of_homotopicRel {X Y A B : MarkedOver MS}
    (hX : HasCocartesianMarking MS T X.obj) (hY : HasCocartesianMarking MS T Y.obj) (F : X ⟶ Y)
    (hF : IsCategoricalFibration F.hom.left.hom) (i : A ⟶ B) (hi : cofibrations MS i)
    (h₁ : HasLiftingProperty i (terminal.from X))
    (h₂ : ∀ u v : B ⟶ Y, i ≫ u = i ≫ v → HomotopicRel i u v) : HasLiftingProperty i F := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  have sq' : CommSq a i (terminal.from X) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨h, h₀, h₁, hA⟩ := h₂ (sq'.lift ≫ F) b (by rw [sq'.fac_left_assoc, sq.w])
  obtain ⟨l, hl, hl', hl''⟩ := exists_lift_homotopy hM hT hT' hX hY F hF i hi sq'.lift
    (tensorFst A coherentIso ≫ a) h h₀ (by rw [hA, sq'.fac_left_assoc, Category.assoc])
    (by rw [sq'.fac_left, tensorAt_fst_assoc])
  refine ⟨⟨⟨tensorAt B coherentIso.x₁ ≫ l, ?_, ?_⟩⟩⟩
  · rw [← tensorAt_naturality_assoc, hl', tensorAt_fst_assoc]
  · rw [Category.assoc, hl'', h₁]

/-- Let `X` have a coCartesian marking. If a cofibration `i` lifts against `X`, then so does the
tensor of `i` with the walking isomorphism. -/
theorem hasLiftingProperty_tensor_coherentIso {X A B : MarkedOver MS}
    (hX : HasCocartesianMarking MS T X.obj) (i : A ⟶ B) (hi : cofibrations MS i)
    (h : HasLiftingProperty i (terminal.from X)) :
    HasLiftingProperty (((tensor MS).map i).app coherentIso) (terminal.from X) := by
  have hMS := const_mem_of_isEquivalenceEdge hM
  refine ⟨fun {k _} sq ↦ ?_⟩
  have sq' : CommSq (tensorAt A coherentIso.x₀ ≫ k) i (terminal.from X) (terminal.from B) :=
    ⟨terminal.hom_ext _ _⟩
  let t (Z : MarkedOver MS) : Z ⟶ base hMS := (isTerminalBase hMS).from Z
  obtain ⟨l, -, hl, -⟩ := exists_lift_homotopy hM hT hT' hX (hasCocartesianMarking_base hT hMS)
    (t X) (isCategoricalFibration_toBase hM hT hT' hMS hX _) i hi sq'.lift k (t _)
    ((isTerminalBase hMS).hom_ext _ _) ((isTerminalBase hMS).hom_ext _ _) sq'.fac_left
  exact ⟨⟨⟨l, hl, terminal.hom_ext _ _⟩⟩⟩

end Extension

/-! ### The two ends of a homotopy -/

section Endpoints

/-- `X ⊗ (Δ[0] ⨿ Δ[0])` is the coproduct of two copies of `X ⊗ Δ[0]`. -/
private def isColimitTwo (X : MarkedOver MS) : IsColimit (BinaryCofan.mk
    (((tensor MS).obj X).map (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]))
      (((tensor MS).obj X).map coprod.inr)) :=
  have := ((tensorHomAdjunction MS).adj X).isLeftAdjoint
  mapIsColimitOfPreservesOfIsColimit _ _ _ (coprodIsCoprod _ _)

private theorem two_hom_ext {X Z : MarkedOver MS}
    {a b : ((tensor MS).obj X).obj ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ Z}
    (h₀ : ((tensor MS).obj X).map coprod.inl ≫ a = ((tensor MS).obj X).map coprod.inl ≫ b)
    (h₁ : ((tensor MS).obj X).map coprod.inr ≫ a = ((tensor MS).obj X).map coprod.inr ≫ b) :
    a = b :=
  BinaryCofan.IsColimit.hom_ext (isColimitTwo X) h₀ h₁

private theorem exists_two {X Z : MarkedOver MS} (u v : ((tensor MS).obj X).obj Δ[0] ⟶ Z) :
    ∃ w : ((tensor MS).obj X).obj ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ Z,
      ((tensor MS).obj X).map coprod.inl ≫ w = u ∧ ((tensor MS).obj X).map coprod.inr ≫ w = v :=
  have ⟨w, h⟩ := BinaryCofan.IsColimit.desc' (isColimitTwo X) u v
  ⟨w, h⟩

/-- If `i` lifts against `p`, then so does the tensor of `i` with two points. -/
theorem hasLiftingProperty_tensor_coprod {A B E D : MarkedOver MS} (i : A ⟶ B) (p : E ⟶ D)
    [HasLiftingProperty i p] :
    HasLiftingProperty (((tensor MS).map i).app ((Δ[0] : SSet.{u}) ⨿ Δ[0])) p := by
  have : HasLiftingProperty (((tensor MS).map i).app Δ[0]) p := by
    let e (X : MarkedOver MS) : ((tensor MS).obj X).obj Δ[0] ≅ X := asIso (tensorFst X Δ[0])
    exact (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoMk (e A) (e B) (tensor_map_app_comp_tensorFst i Δ[0]).symm) p).2 ‹_›
  refine ⟨fun {a b} sq ↦ ?_⟩
  have sq' (c : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) : CommSq (((tensor MS).obj A).map c ≫ a)
      (((tensor MS).map i).app Δ[0]) p (((tensor MS).obj B).map c ≫ b) := ⟨by
    rw [Category.assoc, sq.w, NatTrans.naturality_assoc]⟩
  obtain ⟨l, h₀, h₁⟩ := exists_two (sq' coprod.inl).lift (sq' coprod.inr).lift
  refine ⟨⟨⟨l, two_hom_ext ?_ ?_, two_hom_ext ?_ ?_⟩⟩⟩
  · rw [NatTrans.naturality_assoc, h₀, (sq' _).fac_left]
  · rw [NatTrans.naturality_assoc, h₁, (sq' _).fac_left]
  · rw [reassoc_of% h₀, (sq' _).fac_right]
  · rw [reassoc_of% h₁, (sq' _).fac_right]

/-- If the pushout tensor of `i : A ⟶ B` with the endpoints of the walking isomorphism lifts against
`Z`, then two maps `B ⟶ Z` that agree on `A` are homotopic relative to `i`. -/
theorem homotopicRel_of_hasLiftingProperty [HasTerminal (MarkedOver MS)]
    [HasFiniteColimits (MarkedOver MS)] (hMS : ∀ s, SSet.const s ∈ MS) {A B Z : MarkedOver MS}
    (i : A ⟶ B) (h : HasLiftingProperty (pushoutTensor (tensorCotensor hMS) i coherentIsoEndpoints)
      (terminal.from Z)) (u v : B ⟶ Z) (huv : i ≫ u = i ≫ v) : HomotopicRel i u v := by
  let P := Functor.PushoutObjObj.ofHasPushout (tensor MS) i coherentIsoEndpoints
  have h : HasLiftingProperty P.ι (terminal.from Z) := h
  have e₀ (X : MarkedOver MS) : ((tensor MS).obj X).map coprod.inl ≫
      ((tensor MS).obj X).map coherentIsoEndpoints =
        tensorFst X Δ[0] ≫ tensorAt X coherentIso.x₀ := by
    rw [← Functor.map_comp, coprod.inl_desc, tensorFst_tensorAt]
  have e₁ (X : MarkedOver MS) : ((tensor MS).obj X).map coprod.inr ≫
      ((tensor MS).obj X).map coherentIsoEndpoints =
        tensorFst X Δ[0] ≫ tensorAt X coherentIso.x₁ := by
    rw [← Functor.map_comp, coprod.inr_desc, tensorFst_tensorAt]
  obtain ⟨w, h₀, h₁⟩ := exists_two (tensorFst B Δ[0] ≫ u) (tensorFst B Δ[0] ≫ v)
  let a : P.pt ⟶ Z := P.isPushout.desc w (tensorFst A coherentIso ≫ i ≫ u) (by
    apply two_hom_ext
    · rw [NatTrans.naturality_assoc, h₀, tensor_map_app_comp_tensorFst_assoc, reassoc_of% e₀,
        tensorAt_fst_assoc]
    · rw [NatTrans.naturality_assoc, h₁, tensor_map_app_comp_tensorFst_assoc, reassoc_of% e₁,
        tensorAt_fst_assoc, huv])
  have sq : CommSq a P.ι (terminal.from Z) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have hl : ((tensor MS).obj B).map coherentIsoEndpoints ≫ sq.lift = w := by
    rw [← P.inl_ι_assoc, sq.fac_left, P.isPushout.inl_desc]
  refine ⟨sq.lift, ?_, ?_, ?_⟩
  · rw [← cancel_epi (tensorFst B Δ[0]), ← h₀, ← hl, reassoc_of% e₀]
  · rw [← cancel_epi (tensorFst B Δ[0]), ← h₁, ← hl, reassoc_of% e₁]
  · rw [← P.inr_ι_assoc, sq.fac_left, P.isPushout.inr_desc]

/-- Let `Z`, `Z ^ L` and `Z ^ K` have coCartesian markings. Restriction along a monomorphism
`K ⟶ L` is a categorical fibration `Z ^ L ⟶ Z ^ K`. -/
theorem isCategoricalFibration_cotensorMap [S.Quasicategory] [HasTerminal (MarkedOver MS)]
    [HasFiniteColimits (MarkedOver MS)]
    (hMS : ∀ s : S _⦋0⦌, SSet.const s ∈ MS)
    (hM : ∀ e, IsEquivalenceEdge e → e ∈ MS)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T)
    (hT' : ∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T)
    {Z : MarkedOver MS} (hZ : HasCocartesianMarking MS T Z.obj) {K L : SSet.{u}} (j : K ⟶ L)
    [Mono j] (hL : HasCocartesianMarking MS T (cotensor hMS L Z).obj)
    (hK : HasCocartesianMarking MS T (cotensor hMS K Z).obj) :
    IsCategoricalFibration (cotensorMap hMS j Z).hom.left.hom := by
  refine (isCategoricalFibration_iff_hasLiftingProperty hL hK hM hT' _).2 fun U V q hq hV ↦ ?_
  rw [← hasLiftingProperty_pushoutTensor_iff]
  let t := (isTerminalBase hMS).from Z
  refine (HigherToposTheory.TerminalExtension.hasLiftingProperty_iff_of_isTerminal _ _ t
    terminalIsTerminal (isTerminalBase hMS)).2 ?_
  refine (isCategoricalFibration_iff_hasLiftingProperty hZ (hasCocartesianMarking_base hT hMS)
    hM hT' t).1
    (isCategoricalFibration_toBase hM hT hT' hMS hZ t) _
      (leftMarkedAnodyneOver_pushoutObjObj hMS hq _) fun e he ↦ ?_
  exact hV _ he.1

end Endpoints

end

end HigherAlgebra.MarkedOver
