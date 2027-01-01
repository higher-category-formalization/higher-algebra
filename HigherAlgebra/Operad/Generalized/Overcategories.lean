module

public import HigherAlgebra.Operad.Generalized.Basic
public import HigherAlgebra.Operad.OperadMap
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter1.SimplicialOvercategories
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.Generalized.ContractibleZero
import HigherAlgebra.Operad.Generalized.RightFibrations
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter4.StrongRetractionColimit
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter6.GeneralizedHypercoverings
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps

/-!
# Overcategories of generalized ∞-operads

Let `q : X ⟶ N(Fin∗)` be a generalized ∞-operad whose fiber over `⟨0⟩` is a Kan complex, and let `x`
be an object over `⟨0⟩`. We show that the overcategory `X_{/x}` with its map to `N(Fin∗)` is an
∞-operad (`isInfinityOperad_overcategory`).

Let `a ⟶ x` be an object of `X_{/x}`. Since `⟨0⟩` is a final object of `Fin∗`, each coCartesian edge
of `X` with source `a` lifts to a coCartesian edge of `X_{/x}` with source `a ⟶ x`. So the general
result on right fibrations shows that `X_{/x}` is a generalized ∞-operad. If `a` lies over `⟨0⟩`,
then `a ⟶ x` is an edge of a Kan complex. So it is an equivalence, and it is a final object of
`X_{/x}`. Hence the fiber of `X_{/x}` over `⟨0⟩` is contractible.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsWeaklyContractible simplicialOvercategory
  simplicialOvercategoryPostcomp simplicialOvercategoryPostcomp_projection
  simplicialOvercategoryProjection)
open HigherAlgebra.Quasicategories (exists_edge_yonedaEquiv_symm)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- Two maps to `N(Fin∗)` that send all vertices to `⟨0⟩` are equal. -/
private theorem hom_ext_of_zero {K : SSet.{u}} {f g : K ⟶ FinitePointed.nerve.{u}}
    (hf : ∀ v, f.app (op ⦋0⦌) v = ComposableArrows.mk₀ (FinitePointed.obj 0))
    (hg : ∀ v, g.app (op ⦋0⦌) v = ComposableArrows.mk₀ (FinitePointed.obj 0)) : f = g := by
  refine nerve_hom_ext_of_edges fun e ↦ ?_
  obtain ⟨m, hm⟩ := exists_edgeOver (Edge.mk' e) (hf _) (hf _)
  obtain ⟨m', hm'⟩ := exists_edgeOver (Edge.mk' e) (hg _) (hg _)
  rw [FinitePointed.zero_isZero_obj.isTerminal.hom_ext m' m] at hm'
  exact hm.trans hm'.symm

variable {X : SSet.{u}}

/-- If the objects over `⟨0⟩` are final and there is such an object, then the fiber over `⟨0⟩` is a
contractible Kan complex. -/
theorem kanComplex_and_isWeaklyContractible_nerveFiber_zero {p : X ⟶ FinitePointed.nerve.{u}}
    (h : ∀ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) → IsFinal X x)
    (h₀ : ∃ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    (nerveFiber p (FinitePointed.obj 0)).KanComplex ∧
      IsWeaklyContractible (nerveFiber p (FinitePointed.obj 0)) := by
  refine (kanComplex_and_isWeaklyContractible_iff (stdSimplex.isTerminalObj₀.from _)).2 fun n ↦
    ⟨fun {f g} _ ↦ ?_⟩
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := h₀
    obtain ⟨y, -⟩ := exists_nerveFiber_vertex hx
    refine ⟨⟨SSet.const y, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨y, hy⟩
    rw [boundary_zero] at hy
    exact hy.elim
  | succ n =>
    obtain ⟨l, hl⟩ := h _ (nerveFiber_over _) n (f ≫ nerveFiberι p _) rfl
    have hl' : l ≫ p = stdSimplex.isTerminalObj₀.from _ ≫
        SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0)) := by
      refine hom_ext_of_zero (fun v ↦ ?_) fun v ↦ rfl
      let v' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
        ⟨v, by rw [boundary_obj_eq_univ 0 (n + 1) n.succ_pos]; trivial⟩
      exact (congrArg (p.app (op ⦋0⦌))
        (ConcreteCategory.congr_hom (congr_app hl (op ⦋0⦌)) v')).trans (nerveFiber_over _)
    refine ⟨⟨pullback.lift l _ hl', ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    exact pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hl])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)

section

variable {q : X ⟶ FinitePointed.nerve.{u}} {x : X _⦋0⦌}

private theorem isIso_projection
    (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    IsIso (simplicialOvercategoryProjection ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ q)) := by
  rw [SSet.const_comp, hx]
  exact HigherToposTheory.isIso_simplicialOvercategoryProjection_nerve_of_isTerminal
    FinitePointed.zero_isZero_obj.isTerminal

/-- An edge of `X_{/x}` is coCartesian relative to `N(Fin∗)` if its image in `X` is. -/
private theorem isCocartesianEdge_projection
    (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0))
    {e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)}
    (he : IsCocartesianEdge q (e ≫ simplicialOvercategoryProjection _)) :
    IsCocartesianEdge (simplicialOvercategoryProjection _ ≫ q) e := by
  have := isIso_projection hx
  rw [← simplicialOvercategoryPostcomp_projection]
  refine HigherToposTheory.isCocartesianEdge_of_isPullback (a := 𝟙 _)
    (g := inv (simplicialOvercategoryProjection (SSet.const x ≫ q)))
    (p := simplicialOvercategoryPostcomp (SSet.const x) q) (IsPullback.of_horiz_isIso ⟨?_⟩) e ?_
  · rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Category.comp_id]
    exact (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2 <|
      HigherToposTheory.isCocartesianEdge_simplicialOvercategoryPostcomp_of_isCocartesianEdge
        _ _ _ ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 he)

variable [X.Quasicategory]

/-- The overcategory of a generalized ∞-operad over an object over `⟨0⟩` is a generalized ∞-operad,
and the projection is a map of ∞-operads. -/
theorem IsGeneralizedOperad.overcategory (hq : IsGeneralizedOperad q)
    (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    IsGeneralizedOperad
      (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ q) ∧
    IsOperadMap (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ q) q
      (simplicialOvercategoryProjection _) := by
  have := HigherToposTheory.quasicategory_simplicialOvercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  have := isIso_projection hx
  refine hq.comp_of_isRightFibration
    (HigherToposTheory.isRightFibration_simplicialOvercategoryProjection _) ?_ ?_
  · intro M N f hf z hz
    obtain ⟨y, g, hg⟩ := hq.1 M N f hf _ hz
    obtain ⟨e, he₁, -, he⟩ :=
      HigherToposTheory.exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge
        (SSet.const x) q (SSet.const z) (SSet.yonedaEquiv.symm g.edge ≫ q ≫
          inv (simplicialOvercategoryProjection (SSet.const x ≫ q)))
        ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 hg.2)
        (by rw [g.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp]; rfl)
        (by rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
        (by
          rw [← cancel_mono (simplicialOvercategoryProjection (SSet.const x ≫ q)),
            Category.assoc, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id,
            Category.comp_id, simplicialOvercategoryPostcomp_projection,
            ← Category.assoc (stdSimplex.δ 1), g.δ_one_yonedaEquiv_symm,
            SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.const_comp]
          rfl)
    obtain ⟨e', he'⟩ := exists_edge_yonedaEquiv_symm e (a := z) (b := _) (by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at he₁
      exact SSet.yonedaEquiv.symm.injective
        ((SSet.yonedaEquiv_symm_zero _).trans (he₁.trans (SSet.yonedaEquiv_symm_zero _).symm))) rfl
    have h : (simplicialOvercategoryProjection _).app (op ⦋1⦌) e'.edge = g.edge := by
      rw [← he', SSet.yonedaEquiv_symm_comp] at he
      exact SSet.yonedaEquiv.symm.injective he
    exact ⟨_, e', (congrArg _ h).trans hg.1,
      (congrArg (fun s ↦ IsCocartesianEdge q (SSet.yonedaEquiv.symm s)) h).mpr hg.2⟩
  · intro y z e M N f he
    refine ⟨he.1, isCocartesianEdge_projection hx ?_⟩
    rw [SSet.yonedaEquiv_symm_comp]
    exact he.2

/-- **Overcategories of generalized ∞-operads.** Let `q` be a generalized ∞-operad whose fiber over
`⟨0⟩` is a Kan complex, and let `x` be an object over `⟨0⟩`. Then the overcategory `X_{/x}` is an
∞-operad. -/
theorem isInfinityOperad_overcategory (hq : IsGeneralizedOperad q)
    (h₀ : (nerveFiber q (FinitePointed.obj 0)).KanComplex)
    (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    have := HigherToposTheory.quasicategory_simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
    IsInfinityOperad
      (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ q) := by
  intro
  refine isInfinityOperad_iff_isGeneralizedOperad.2 ⟨(hq.overcategory hx).1,
    kanComplex_and_isWeaklyContractible_nerveFiber_zero (fun z hz ↦ ?_)
      ⟨HigherToposTheory.overcategoryVertex (Edge.id x), ?_⟩⟩
  · obtain ⟨c, g, rfl⟩ := HigherToposTheory.exists_overcategoryVertex_eq z
    rw [HigherToposTheory.isFinal_overcategoryVertex_iff]
    have hc : q.app (op ⦋0⦌) c = ComposableArrows.mk₀ (FinitePointed.obj 0) := (congrArg _
      (HigherToposTheory.simplicialOvercategoryProjection_overcategoryVertex g)).symm.trans hz
    obtain ⟨f, hf⟩ := exists_edgeOver g hc hx
    rw [FinitePointed.zero_isZero_obj.isTerminal.hom_ext f (𝟙 _)] at hf
    obtain ⟨c, rfl⟩ := exists_nerveFiber_vertex hc
    obtain ⟨x, rfl⟩ := exists_nerveFiber_vertex hx
    obtain ⟨l, hl⟩ := exists_nerveFiber_edge g hf
    obtain rfl : l.map (nerveFiberι q _) = g := Edge.ext hl
    have : IsGroupoid (nerveFiber q (FinitePointed.obj 0)).HomotopyCategory :=
      HigherToposTheory.homotopyCategory_isGroupoid_of_kanComplex
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact Functor.map_isIso _ _
  · exact (congrArg _
      (HigherToposTheory.simplicialOvercategoryProjection_overcategoryVertex _)).trans hx

end

end HigherAlgebra.Operad
