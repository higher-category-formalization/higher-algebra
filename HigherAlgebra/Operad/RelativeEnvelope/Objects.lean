module

public import HigherAlgebra.Operad.RelativeEnvelope.Basic
import HigherAlgebra.ColoredOperad.SingleColor
-- The square for an active map to a singleton is also used for the symmetric envelope.
import all HigherAlgebra.Operad.MonoidalEnvelope
import HigherAlgebra.Operad.SmashPattern
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.MappingSpaceComponents
-- Use the description of both horizontal faces of a curried square.
import all HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Direct sums in the relative monoidal envelope

For HA 2.2.4.4, assemble the inputs of the given active arrows over the disjoint
union of their arities. The Segal equivalence for mapping spaces in the base
operad produces an arrow over the specified active partition and the triangles
on all its output projections. These triangles supply the squares in the
pullback that defines the envelope.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Quasicategory
open HigherAlgebra.FinitePointed (IsInert ρ)
open HigherAlgebra.Operad.SmashPattern (Decomposition ordinary)
open HigherToposTheory (evalAtVertex fullSubcategory
  IsCocartesianEdge nerveEdge edgeSource edgeTarget)
open HigherToposTheory.ColimitCompletion (edgeSource_yonedaEquiv_symm edgeTarget_yonedaEquiv_symm)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.RelativeEnvelope

noncomputable section

-- The ordinary elements of the new source are the pairs (output, input).
private theorem blocks {N : FinitePointed.{u}} {K : ordinary N → FinitePointed.{u}}
    (b : ∀ i, K i ⟶ FinitePointed.obj 1) (hb : ∀ i, (b i).toFun ⁻¹' {none} = {none}) :
    ∃ (M : FinitePointed.{u}) (β : M ⟶ N) (γ : ∀ i, M ⟶ K i),
      β.toFun ⁻¹' {none} = {none} ∧ Decomposition γ ∧ ∀ i, γ i ≫ b i = β ≫ ρ N i := by
  let M := FinitePointed.obj.{u} (∑ i : Fin N.arity, (K ⟨i⟩).arity)
  let σ : (Σ i, ordinary (K i)) ≃ ordinary M :=
    ColoredOperad.finBlocks (fun i : Fin N.arity ↦ (K ⟨i⟩).arity)
  let β : M ⟶ N := ⟨fun x ↦ x.map fun k ↦ (σ.symm k).1, rfl⟩
  let γ (i : ordinary N) : M ⟶ K i :=
    ⟨fun x ↦ x.bind fun k ↦ if h : (σ.symm k).1 = i then some (h ▸ (σ.symm k).2) else none, rfl⟩
  have value (i : ordinary N) (j : ordinary (K i)) :
      (γ i).toFun (some (σ ⟨i, j⟩)) = some j := by
    change (if h : (σ.symm (σ ⟨i, j⟩)).1 = i then some (h ▸ (σ.symm (σ ⟨i, j⟩)).2)
      else none) = some j
    rw [σ.symm_apply_apply]
    simp
  refine ⟨M, β, γ, ?_, ⟨?_, σ, fun t ↦ value t.1 t.2⟩, ?_⟩
  · ext (_ | k)
    · exact iff_of_true rfl rfl
    · exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)
  · intro i j
    refine ⟨some (σ ⟨i, j⟩), value i j, ?_⟩
    rintro (_ | k) hk
    · exact absurd hk (Option.some_ne_none j).symm
    · change (if h : (σ.symm k).1 = i then some (h ▸ (σ.symm k).2) else none) = some j at hk
      split_ifs at hk with h
      have hpair : σ.symm k = ⟨i, j⟩ :=
        MonoidalEnvelope.sigma_eq_of_eqRec h (Option.some.inj hk)
      exact congrArg some (σ.symm.injective (hpair.trans (σ.symm_apply_apply _).symm))
  · intro i
    have support (x : Option (ordinary M)) :
        (γ i).toFun x = none ↔ β.toFun x ≠ some i := by
      cases x with
      | none => simp [γ, β]
      | some k =>
        change (if h : (σ.symm k).1 = i then some (h ▸ (σ.symm k).2) else none) = none ↔
          some (σ.symm k).1 ≠ some i
        split_ifs with h <;> simp [h]
    simpa using MonoidalEnvelope.active_square_to_one rfl β (γ i) (b i) (hb i) i support

variable {C O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O}

local notation "ev₀" => evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) O
local notation "ev₁" => evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) O

private abbrev src (z : (obj r p) _⦋0⦌) := (source r p).app (op ⦋0⦌) z
private abbrev tgt (z : (obj r p) _⦋0⦌) := (proj r p).app (op ⦋0⦌) z
private abbrev arr (z : (obj r p) _⦋0⦌) := (arrows r p).app (op ⦋0⦌) z

private def operation (z : (obj r p) _⦋0⦌) : Edge (p.app (op ⦋0⦌) (src z)) (tgt z) := by
  let E := functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O
  let e := Edge.mk' (SSet.yonedaEquiv (E.symm (arr z).val))
  have h : SSet.yonedaEquiv.symm e.edge = E.symm (arr z).val := Equiv.symm_apply_apply _ _
  have he (i : Fin 2) := HigherToposTheory.evalAtVertex_app_functionSpaceVertexEquiv
    (E.symm (arr z).val) (stdSimplex.obj₀Equiv.symm i)
  change ∀ i : Fin 2, (evalAtVertex (stdSimplex.obj₀Equiv.symm i) O).app _
    (E (E.symm (arr z).val)) = _ at he
  simp only [Equiv.apply_symm_apply] at he
  refine Edge.mk e.edge (e.src_eq.trans ?_) (e.tgt_eq.trans ?_)
  · have h₀ : p.app (op ⦋0⦌) (src z) = (ev₀).app _ (arr z).val :=
      ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := p) (g := (activeArrows r).ι ≫ ev₀)) _) z
    rw [h₀, he, ← h, Equiv.apply_symm_apply]
    exact (edgeSource_yonedaEquiv_symm e).symm
  · change _ = (ev₁).app _ (arr z).val
    rw [he, ← h, Equiv.apply_symm_apply]
    exact (edgeTarget_yonedaEquiv_symm e).symm

private theorem operation_eq (z : (obj r p) _⦋0⦌) :
    SSet.yonedaEquiv.symm (operation z).edge =
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O).symm (arr z).val :=
  Equiv.symm_apply_apply _ _

private theorem operation_over (z : (obj r p) _⦋0⦌)
    (hz : r.app (op ⦋0⦌) (tgt z) = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    ∃ (K : FinitePointed.{u}) (b : K ⟶ FinitePointed.obj 1),
      EdgeOver r (operation z) b ∧ b.toFun ⁻¹' {none} = {none} := by
  obtain ⟨K, N, b, h, hb⟩ := prop_fullSubcategory (arr z)
  have he : EdgeOver r (operation z) b := by
    rw [← symm_edge_comp_eq_nerveEdge_iff, operation_eq]
    exact h
  obtain rfl : N = FinitePointed.obj 1 :=
    congrArg (fun G : ComposableArrows FinitePointed.{u} 0 ↦ G.left) (he.target.symm.trans hz)
  exact ⟨K, b, he, hb⟩

private theorem exists_object {x : C _⦋0⦌} {y : O _⦋0⦌}
    (g : Edge (p.app (op ⦋0⦌) x) y) {M N : FinitePointed.{u}} {β : M ⟶ N}
    (hg : EdgeOver r g β) (hβ : β.toFun ⁻¹' {none} = {none}) :
    ∃ z : (obj r p) _⦋0⦌, src z = x ∧ tgt z = y ∧
      (arr z).val = functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O (SSet.yonedaEquiv.symm g.edge) := by
  let u := functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O (SSet.yonedaEquiv.symm g.edge)
  have hu : u ∈ (activeArrows r).obj (op ⦋0⦌) := by
    unfold activeArrows
    rw [HigherToposTheory.mem_fullSubcategory_obj_zero]
    refine ⟨M, N, β, ?_, hβ⟩
    change (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O).symm u ≫ r = _
    unfold u
    rw [Equiv.symm_apply_apply, symm_edge_comp_eq_nerveEdge_iff]
    exact hg
  let a : (activeArrows r : SSet.{u}) _⦋0⦌ := ⟨u, hu⟩
  have h : SSet.yonedaEquiv.symm x ≫ p =
      SSet.yonedaEquiv.symm a ≫ (activeArrows r).ι ≫ ev₀ := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    apply congrArg SSet.yonedaEquiv.symm
    change _ = (ev₀).app _ u
    unfold u
    rw [HigherToposTheory.evalAtVertex_app_functionSpaceVertexEquiv]
    exact (edgeSource_yonedaEquiv_symm g).symm
  let z : (obj r p) _⦋0⦌ := SSet.yonedaEquiv (pullback.lift _ _ h)
  have ha : arr z = a := by
    unfold arr z arrows
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  refine ⟨z, ?_, ?_, by rw [ha]⟩
  · unfold src z source
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · change (ev₁).app _ (arr z).val = _
    rw [ha]
    change (ev₁).app _ u = _
    unfold u
    rw [HigherToposTheory.evalAtVertex_app_functionSpaceVertexEquiv]
    exact edgeTarget_yonedaEquiv_symm g

-- The triangles around the common composite are the two halves of the
-- required edge in the full subcategory of active arrows.
private theorem square {x y : (obj r p) _⦋0⦌} {c : C _⦋0⦌} {o : O _⦋0⦌}
    (g : Edge (p.app (op ⦋0⦌) c) o)
    (hx : (arr x).val = functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O
      (SSet.yonedaEquiv.symm g.edge))
    (a : Edge c (src y)) (k : Edge o (tgt y)) {d : Edge (p.app (op ⦋0⦌) c) (tgt y)}
    (ta : Edge.CompStruct (a.map p) (operation y) d)
    (tk : Edge.CompStruct g k d) :
    ∃ l : Edge (arr x) (arr y),
      (SSet.yonedaEquiv.symm l.edge ≫ (activeArrows r).ι ≫ ev₀ =
        SSet.yonedaEquiv.symm a.edge ≫ p) ∧
      SSet.yonedaEquiv.symm l.edge ≫ (activeArrows r).ι ≫ ev₁ =
        SSet.yonedaEquiv.symm k.edge := by
  let t := SSet.yonedaEquiv.symm tk.simplex
  let s := SSet.yonedaEquiv.symm ta.simplex
  have diagonal : stdSimplex.δ 1 ≫ t = stdSimplex.δ 1 ≫ s := by
    unfold s t
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, tk.d₁, ta.d₁]
  let α := curry (glue t s diagonal)
  have ha : edgeSource α = (arr x).val := by
    unfold edgeSource α
    rw [HigherToposTheory.edgeVertex_curry, hx]
    simp only [ite_true, horizontal0_glue, t, stdSimplex.δ_comp_yonedaEquiv_symm, tk.d₂]
    rfl
  have hb : edgeTarget α = (arr y).val := by
    unfold edgeTarget α
    rw [HigherToposTheory.edgeVertex_curry]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, horizontal1_glue, s,
      stdSimplex.δ_comp_yonedaEquiv_symm, ta.d₀, operation_eq]
    exact (functionSpaceVertexEquiv _ O).apply_symm_apply (arr y).val
  let e := Edge.mk' (SSet.yonedaEquiv α)
  have hsrc := edgeSource_yonedaEquiv_symm e
  have htgt := edgeTarget_yonedaEquiv_symm e
  rw [show SSet.yonedaEquiv.symm e.edge = α from Equiv.symm_apply_apply _ _] at hsrc htgt
  obtain ⟨l, hl⟩ := exists_fullSubcategory_edge (x := arr x) (y := arr y)
    (Edge.mk e.edge (e.src_eq.trans (hsrc.symm.trans ha)) (e.tgt_eq.trans (htgt.symm.trans hb)))
  have hl' : SSet.yonedaEquiv.symm l.edge ≫ (activeArrows r).ι = α := by
    rw [SSet.yonedaEquiv_symm_comp, show (activeArrows r).ι.app _ l.edge = e.edge from
      congrArg Edge.edge hl]
    exact Equiv.symm_apply_apply _ _
  refine ⟨l, ?_, ?_⟩
  · rw [← Category.assoc, hl', HigherToposTheory.comp_evalAtVertex]
    unfold α
    erw [uncurry_curry, vertical0_glue]
    unfold s
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ta.d₂, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [← Category.assoc, hl', HigherToposTheory.comp_evalAtVertex]
    unfold α
    erw [uncurry_curry, vertical1_glue]
    unfold t
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, tk.d₀]

-- Join an input edge to the square in the arrow category. Both sides are
-- prescribed as edges, so the resulting lift has the specified target.
private theorem leg {x y : (obj r p) _⦋0⦌} {c : C _⦋0⦌} {o : O _⦋0⦌}
    (hx : src x = c) (a : Edge c (src y)) (k : Edge o (tgt y))
    (l : Edge (arr x) (arr y))
    (hl : SSet.yonedaEquiv.symm l.edge ≫ (activeArrows r).ι ≫ ev₀ =
        SSet.yonedaEquiv.symm a.edge ≫ p)
    (hk : SSet.yonedaEquiv.symm l.edge ≫ (activeArrows r).ι ≫ ev₁ =
        SSet.yonedaEquiv.symm k.edge) :
    ∃ e : Edge x y, SSet.yonedaEquiv.symm e.edge ≫ source r p = SSet.yonedaEquiv.symm a.edge ∧
      SSet.yonedaEquiv.symm e.edge ≫ proj r p = SSet.yonedaEquiv.symm k.edge := by
  let m : (Δ[1] : SSet.{u}) ⟶ obj r p := pullback.lift _ _ hl.symm
  have hm : m ≫ source r p = SSet.yonedaEquiv.symm a.edge := pullback.lift_fst _ _ _
  have hn : m ≫ arrows r p = SSet.yonedaEquiv.symm l.edge := pullback.lift_snd _ _ _
  refine ⟨Edge.mk (SSet.yonedaEquiv m) ?_ ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst, a.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm hx.symm
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_snd, l.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
  · apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst, a.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_snd, l.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
  · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv m) ≫ source r p = _
    rwa [Equiv.symm_apply_apply]
  · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv m) ≫ proj r p = _
    rw [Equiv.symm_apply_apply, proj, ← Category.assoc, hn, hk]

/-- The relative envelope has the required family of inert projections
for any prescribed tuple of outputs, including the empty tuple. -/
public theorem hasSegalObjects [C.Quasicategory] [O.Quasicategory]
    {s : C ⟶ FinitePointed.nerve.{u}} (hr : IsInfinityOperad r) (hs : IsInfinityOperad s)
    (hp : p ≫ r = s)
    (test : ∀ e, IsInertEdge s (e ≫ source r p) → IsCocartesianEdge (proj r p) e) :
    HasSegalObjects (proj r p ≫ r) := by
  intro N z hz
  -- Write each object as a source with an active arrow to its output in O.
  choose K b hb using fun i ↦ operation_over (z i) (hz i)
  obtain ⟨M, β, γ, hβ, hγ, hsq⟩ := blocks b fun i ↦ (hb i).2
  have hsrc (i : ordinary N) : s.app (op ⦋0⦌) (src (z i)) = ComposableArrows.mk₀ (K i) := by
    rw [← hp]
    exact (hb i).1.source
  obtain ⟨c, a, hc, ha⟩ := hγ.lift hs _ hsrc
  obtain ⟨o, k, ho, hk⟩ := hr.2.2 N (fun i ↦ tgt (z i)) hz
  have hc' : r.app (op ⦋0⦌) (p.app (op ⦋0⦌) c) = ComposableArrows.mk₀ M := by
    change (p ≫ r).app _ _ = _
    rw [hp, hc]
  -- The Segal condition in O supplies a single operation with the chosen components.
  choose d hd using fun i ↦ exists_compStruct ((a i).map p) (operation (z i))
  have hover (i : ordinary N) : EdgeOver r (d i) (β ≫ ρ N i) := by
    have h : EdgeOver r ((a i).map p) (γ i) := by
      change EdgeOver (p ≫ r) (a i) _
      rw [hp]
      exact (ha i).1
    rw [← hsq i]
    exact h.comp (hd i).some (hb i).1
  obtain ⟨g, hg, ht⟩ :=
    (hr.2.1 M N β _ o hc' ho (fun i ↦ tgt (z i)) k hk).exists_edge d hover
  obtain ⟨x, hx, hxo, hxa⟩ := exists_object (x := c) g hg hβ
  have lift (i : ordinary N) : ∃ e : Edge x (z i),
      IsCocartesianLift (proj r p ≫ r) e (ρ N i) := by
    obtain ⟨l, hl, hl'⟩ := square (x := x) (y := z i) g hxa (a i) (k i) (hd i).some (ht i).some
    obtain ⟨e, he, he'⟩ := leg hx (a i) (k i) l hl hl'
    refine ⟨e, ?_, Operads.isCocartesianEdge_comp _ _ _ (test _ ?_) ?_⟩
    · rw [← symm_edge_comp_eq_nerveEdge_iff, ← Category.assoc, he', symm_edge_comp_eq_nerveEdge_iff]
      exact (hk i).1
    · rw [he]
      exact isInertEdge_iff.mpr ⟨M, K i, γ i, hγ.1 i, ha i⟩
    · rw [he']
      exact (hk i).2
  choose e he using lift
  refine ⟨x, e, ?_, he⟩
  change r.app (op ⦋0⦌) (tgt x) = _
  rw [hxo, ho]

end
end HigherAlgebra.Operad.RelativeEnvelope
