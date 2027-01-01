module

public import HigherAlgebra.Operad.UnaryCommaComparison
public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherAlgebra.Quasicategory.InitialObjectUndercategory
import HigherAlgebra.Operad.UnaryComma
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.InitialCommaTarget
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
-- Assemble a diagram of unary inert pairs from its two projections, and use the identity
-- as initial inert arrow. Both constructions are private there.
import all HigherAlgebra.Operad.UnaryCommaComparison
-- Identify the two definitions of the join comparison on standard simplices.
import all HigherToposTheory.Chapter1.SimplicialJoin

/-!
# Prescribed projections in the unary comma category

Let `f : E ⟶ O` be a categorical fibration inducing an equivalence on unary fibers and let `a`
be an object of `O` with arity `n`. Choose coCartesian lifts `a ⟶ aᵢ` of the `n` projections and
objects `yᵢ` of `E` over the `aᵢ`. As in the proof of
[HA 2.4.2.11, p. 296](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=296), the pairs
`(yᵢ, a ⟶ aᵢ)` give a map from a discrete category with `n` objects to the category of inert pairs
with unary target, and its opposite is cofinal.

The map is constructed so that its arrows and objects are equal to the given ones. We first treat
the identity of `O`, where the identity of `a` is initial among the inert arrows. The general case
follows, since forgetting the object of `E` is a trivial Kan fibration.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

noncomputable section

variable {E O : SSet.{u}} {p : O ⟶ FinitePointed.nerve.{u}} {f : E ⟶ O}

/-- Every diagram in the unary fiber of `O` lifts to `E`. -/
public theorem exists_lift_diagram_over_unary (hf : categoricalFibrations f)
    (he : categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)))
    {L : SSet.{u}} (v : L ⟶ O)
    (hv : v ≫ p = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) :
    ∃ l : L ⟶ E, l ≫ f = v := by
  have hZ : Limits.IsInitial ((⊥ : L.Subcomplex) : SSet.{u}) := Subcomplex.isInitialBot
  obtain ⟨l, -, hl⟩ := exists_lift_over_unary hf he (⊥ : L.Subcomplex).ι (hZ.to E) v
    (hZ.hom_ext _ _) hv
  exact ⟨l, hl⟩

/-- An arrow `e` with source `a` is the target of an edge of the undercategory of `a` that starts
at the identity and projects to `e`. This edge is a degenerate triangle. -/
private theorem exists_edge_from_id {a : O _⦋0⦌} (e : (Δ[1] : SSet.{u}) ⟶ O)
    (hs : stdSimplex.δ 1 ≫ e = SSet.const a) :
    ∃ t : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a),
      stdSimplex.δ 1 ≫ t = SSet.const (simplicialUndercategoryIdVertex a) ∧
      t ≫ simplicialUndercategoryProjection _ = e ∧
      undercategoryArrow (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ t)) = e := by
  let x : (Δ[0] : SSet.{u}) ⟶ O := SSet.const a
  let t := (simplicialUndercategoryHomEquiv x Δ[1]).symm
    ⟨joinPointEdgeCollapse ≫ e, by rw [simplicialJoinInl_joinPointEdgeCollapse_assoc, hs]⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv x Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    have h := congrArg (· ≫ e) (joinPointEdgeCollapse_source.{u})
    simp only [Category.assoc, hs, SSet.comp_const] at h
    refine h.trans ?_
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val,
      simplicialUndercategoryIdVertex, Equiv.apply_symm_apply]
  · rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply,
      simplicialJoinInr_joinPointEdgeCollapse_assoc]
  · rw [undercategoryArrow, Equiv.symm_apply_apply, simplicialUndercategoryHomEquiv_naturality,
      Equiv.apply_symm_apply]
    have h := congrArg (· ≫ e) (joinPointEdgeCollapse_target.{u})
    simp only [Category.assoc] at h
    exact (congrArg (_ ≫ ·) h).trans (Iso.inv_hom_id_assoc _ _)

variable [O.Quasicategory]

/-- An inert arrow `e` with source `a` is the target of an edge from the identity in the category of
inert arrows out of `a`. The edge lies over `e` and is locally coCartesian over the arity nerve. -/
private theorem exists_inertEdge_from_id {a : O _⦋0⦌}
    (b : (inertCommaSubcomplex p (𝟙 O) (SSet.const a) : SSet.{u}) _⦋0⦌)
    (hb : (pullback.snd (𝟙 O) (simplicialUndercategoryProjection (SSet.const a))).app (op ⦋0⦌)
      b.val = simplicialUndercategoryIdVertex a)
    (e : (Δ[1] : SSet.{u}) ⟶ O) (hs : stdSimplex.δ 1 ≫ e = SSet.const a)
    (he : IsInertEdge p e) :
    let x : (Δ[0] : SSet.{u}) ⟶ O := SSet.const a
    let A := inertCommaSubcomplex p (𝟙 O) x
    let π := simplicialUndercategoryProjection x
    ∃ l : (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u}), stdSimplex.δ 1 ≫ l = SSet.const b ∧
      l ≫ inertCommaForget p (𝟙 O) x = e ∧
      undercategoryArrow (SSet.yonedaEquiv
        (stdSimplex.δ 0 ≫ l ≫ A.ι ≫ pullback.snd (𝟙 O) π)) = e ∧
      IsLocallyCocartesianEdge (inertCommaForget p (𝟙 O) x ≫ 𝟙 O ≫ p) l := by
  intro x A π
  obtain ⟨t, ht₁, ht, ht₀⟩ := exists_edge_from_id e hs
  let d := pullback.lift e t ((Category.comp_id e).trans ht.symm)
  have hd : stdSimplex.δ 1 ≫ d = SSet.const b ≫ A.ι := by
    rw [← cancel_mono (pullback.snd (𝟙 O) π), Category.assoc, pullback.lift_snd, ht₁,
      Category.assoc, SSet.const_comp]
    exact congrArg SSet.const hb.symm
  have h₁ : (pullback (𝟙 O) π).δ 1 (SSet.yonedaEquiv d) ∈ A.obj (op ⦋0⦌) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hd, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact b.property
  have h₀ : (pullback (𝟙 O) π).δ 0 (SSet.yonedaEquiv d) ∈ A.obj (op ⦋0⦌) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine (mem_fullSubcategory_obj_zero _ _).mpr ?_
    have h : IsInertEdge p (undercategoryArrow (SSet.yonedaEquiv
        ((stdSimplex.δ 0 ≫ d) ≫ pullback.snd (𝟙 O) π))) := by
      rw [Category.assoc, pullback.lift_snd, ht₀]
      exact he
    rw [SSet.yonedaEquiv_comp, undercategoryArrow,
      ← simplicialUndercategoryVertexEquiv_apply_val] at h
    exact h
  obtain ⟨l, hl⟩ := exists_fullSubcategory_edge (x := (⟨_, h₁⟩ : (A : SSet.{u}) _⦋0⦌))
    (y := ⟨_, h₀⟩) (Edge.mk' (SSet.yonedaEquiv d))
  let m : (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u}) := SSet.yonedaEquiv.symm l.edge
  have hm : m ≫ A.ι = d := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_comp _ A.ι).trans
      ((congrArg (A.ι.app (op ⦋1⦌)) (SSet.yonedaEquiv.apply_symm_apply l.edge)).trans
        (congrArg Edge.edge hl))
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · rw [← cancel_mono A.ι, Category.assoc, hm, hd]
  · rw [inertCommaForget, ← Category.assoc, hm, pullback.lift_fst]
  · rw [← Category.assoc m A.ι, hm, pullback.lift_snd, ht₀]
  · have hp := LeanFormalizations.Quasicategories.leftFibrations.pullback_fst (𝟙 O) π
      ((isLeftFibration_iff_leftFibrations π).mp
        (isLeftFibration_simplicialUndercategoryProjection x))
    rw [inertCommaForget, Category.assoc, Category.id_comp]
    apply isLocallyCocartesianEdge_comp _ _ _ (isCocartesianEdge_fullSubcategory_ι _)
    apply isLocallyCocartesianEdge_comp _ _ _ ((isCocartesianEdge_iff_shared _ _).mpr
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations _ hp _))
    change IsLocallyCocartesianEdge p ((m ≫ A.ι) ≫ pullback.fst (𝟙 O) π)
    rw [hm, pullback.lift_fst]
    exact he.2.isLocallyCocartesianEdge

variable {a : O _⦋0⦌} {N : FinitePointed.{u}} (hn : p.app (op ⦋0⦌) a = nerveVertex N)
  {e : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ O)}
  (hs : ∀ i, stdSimplex.δ 1 ≫ e i = SSet.const a)
  (ho : ∀ i, e i ≫ p = nerveEdge (FinitePointed.ρ N i))
  (hc : ∀ i, IsCocartesianEdge p (e i))

include hn hs ho hc

/-- The given coCartesian projections form a cofinal family among the unary inert arrows
out of `a`. -/
private theorem exists_cofinal_projections :
    let x : (Δ[0] : SSet.{u}) ⟶ O := SSet.const a
    ∃ j : nerve (Discrete (ULift.{u} (Fin N.arity))) ⟶ (unaryInertComma p (𝟙 O) x : SSet.{u}),
      IsCofinal (opFunctor.map j) ∧
      (∀ i, undercategoryArrow (SSet.yonedaEquiv
        (discreteVertex i ≫ j ≫ unaryInertCommaToUnder p (𝟙 O) x)) = e i) ∧
      ∀ i, discreteVertex i ≫ j ≫ unaryInertCommaToSource p (𝟙 O) x = stdSimplex.δ 0 ≫ e i := by
  intro x
  let π := simplicialUndercategoryProjection x
  let A := inertCommaSubcomplex p (𝟙 O) x
  obtain ⟨b, hb, hc'⟩ := identityVertex p a
  have hπ : (inertCommaForget p (𝟙 O) x ≫ 𝟙 O ≫ p).app (op ⦋0⦌) b = nerveVertex N := by
    change ((pullback.fst (𝟙 O) π ≫ 𝟙 O) ≫ p).app (op ⦋0⦌) b.val = _
    rw [pullback.condition, NatTrans.comp_app_apply, NatTrans.comp_app_apply, hc',
      simplicialUndercategoryProjection_app_idVertex, hn]
  choose l hsrc hpr hleg hloc using fun i ↦ exists_inertEdge_from_id b hc' (e i) (hs i)
    ⟨⟨_, _, _, ho i, FinitePointed.isInert_ρ N i⟩, hc i⟩
  have hover (i) : l i ≫ inertCommaForget p (𝟙 O) x ≫ 𝟙 O ≫ p =
      nerveEdge (FinitePointed.ρ N i) := by
    rw [← Category.assoc, hpr, Category.id_comp, ho]
  obtain ⟨j, hj, hj'⟩ := (isLeftAnodyneFamily_overOne (range_inertCommaProjection p (𝟙 O) x)
    hπ hsrc hover hloc).exists_isCofinal_op_of_isInitial hb
  refine ⟨j, hj, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h := congrArg (· ≫ A.ι ≫ pullback.snd (𝟙 O) π) (hj' i)
    simp only [Category.assoc] at h
    simp only [unaryInertCommaToUnder, Category.assoc]
    exact (congrArg (fun z ↦ undercategoryArrow (SSet.yonedaEquiv z)) h).trans (hleg i)
  · have h := congrArg (· ≫ inertCommaForget p (𝟙 O) x) (hj' i)
    simp only [Category.assoc] at h
    simp only [unaryInertCommaToSource, Category.assoc]
    exact h.trans (congrArg (stdSimplex.δ 0 ≫ ·) (hpr i))

/-- Choose coCartesian lifts `e i` of the projections of `a` and objects `y i` of `E` over their
targets. Then there is a map from a discrete category to the unary inert pairs under `a` whose
pairs are exactly `(y i, e i)`. Its opposite is cofinal, so the pairs `(y i, e i)` suffice to
compute limits over the unary inert pairs. -/
public theorem exists_isCofinal_op_unaryInertComma (hf : categoricalFibrations f)
    (he : categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)))
    {y : ULift.{u} (Fin N.arity) → E _⦋0⦌}
    (hy : ∀ i, SSet.const (y i) ≫ f = stdSimplex.δ 0 ≫ e i) :
    let x : (Δ[0] : SSet.{u}) ⟶ O := SSet.const a
    ∃ k : nerve (Discrete (ULift.{u} (Fin N.arity))) ⟶ (unaryInertComma p f x : SSet.{u}),
      IsCofinal (opFunctor.map k) ∧
      (∀ i, undercategoryArrow (SSet.yonedaEquiv
        (discreteVertex i ≫ k ≫ unaryInertCommaToUnder p f x)) = e i) ∧
      ∀ i, discreteVertex i ≫ k ≫ unaryInertCommaToSource p f x = SSet.const (y i) := by
  intro x
  obtain ⟨j, hj, har, ht⟩ := exists_cofinal_projections hn hs ho hc
  obtain ⟨m, hm, hm', htr⟩ := exists_trivialKanFibrations_unaryInertComma p f x hf he
  let hcol := (nonempty_isColimit_discreteVertex (ULift.{u} (Fin N.arity))).some
  let v := Cofan.IsColimit.desc hcol (fun i ↦ SSet.const (y i))
  have hv (i) : discreteVertex i ≫ v = SSet.const (y i) :=
    Cofan.IsColimit.fac hcol (fun t ↦ SSet.const (y t)) i
  have hvf : v ≫ f = j ≫ unaryInertCommaToSource p (𝟙 O) x := by
    apply Cofan.IsColimit.hom_ext hcol
    intro i
    change discreteVertex i ≫ _ = discreteVertex i ≫ _
    rw [← Category.assoc, hv, hy]
    exact (ht i).symm
  have hu := unitProj p (𝟙 O) x
  rw [Category.id_comp] at hu
  obtain ⟨k, hk, hk'⟩ := assembleUnit p f x v (j ≫ unaryInertCommaToUnder p (𝟙 O) x)
    (by rw [hvf, Category.assoc, ← squareProj, Category.comp_id])
    (by rw [← Category.assoc, hvf, Category.assoc, hu, SSet.comp_const])
    (fun _ ↦ inertProj p (𝟙 O) x _)
  have hkj : k ≫ m = j := unitExt p (𝟙 O) x
    (by rw [Category.assoc, hm, ← Category.assoc, hk, hvf])
    (by rw [Category.assoc, hm', hk'])
  have hme : categoricalEquivalences m := categoricalEquivalence_of_rlp_monomorphisms
    (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms])
  refine ⟨k, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine (isCofinal_comp_iff_of_isCategoricalEquivalence _
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        ((categoricalEquivalences_op_iff m).mpr hme))).mp ?_
    rwa [← opFunctor.map_comp, hkj]
  · rw [hk']
    exact har i
  · rw [hk, hv]

end

end HigherAlgebra.Operad
