module

public import HigherAlgebra.Operad.CoproductDiagramLifting
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.FirstOuterHornEquivalences

/-!
# CoCartesian edges of the family of coproduct diagrams

Let `C` be a quasicategory. We show that the total space of the family of coproduct diagrams with
values in `C` is a quasicategory. An edge of the family over an inert map of pointed sets is
coCartesian if all its components are equivalences (`isCocartesianEdge_of_components`).

A vertex of the family over a pointed set `M` is the same as a family of vertices of `C` indexed by
the ordinary elements of `M` (`vertex_ext`, `exists_vertex`). It follows that inert maps have
coCartesian lifts with given source (`exists_inert_lift`), and that each family of vertices over
`⟨1⟩` consists of the targets of coCartesian edges with a common source (`exists_segal_vertex`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge)
open HigherToposTheory.NerveSimplices (point edge)
open LeanFormalizations.Quasicategories (exists_firstOuterHornExtension_of_invStruct)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed (ChosenInput IsInert ρ)
open FinitePointed.ChosenInput

variable {C : SSet.{u}}

private theorem apply_last_of_mem_range {n d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌)
    (h : Fin.last n ∈ Set.range x) : x (Fin.last d) = Fin.last n := by
  obtain ⟨i, hi⟩ := h
  exact le_antisymm (Fin.le_last _) (hi ▸ stdSimplex.monotone_apply x (Fin.le_last i))

private theorem apply_zero_of_mem_range {n d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌)
    (h : 0 ∈ Set.range x) : x 0 = 0 := by
  obtain ⟨i, hi⟩ := h
  exact le_antisymm (hi ▸ stdSimplex.monotone_apply x (Fin.zero_le i)) (Fin.zero_le _)

/-- The total space of the family of diagrams in a quasicategory is a quasicategory. -/
instance quasicategory_family [C.Quasicategory] : (family C).left.Quasicategory where
  hornFilling' n k f h₀ hn := by
    obtain ⟨b, hb⟩ := Quasicategory.hornFilling h₀ hn (f ≫ (family C).hom)
    have key (g : Δ[n + 2] ⟶ nerve ChosenInput.{u}) (hg : b = g ≫ nerveMap projection) :
        ∃ G : Δ[n + 2] ⟶ C, component f (Λ[n + 2, k].ι ≫ g) (by rw [hb, hg, Category.assoc]) =
          Λ[n + 2, k].ι ≫ G :=
      Quasicategory.hornFilling h₀ hn _
    choose G hG using key
    suffices H : _ from
      let ⟨l, hl, _⟩ := exists_lift_stdSimplex Λ[n + 2, k].ι b f hb H G hG
      ⟨l, hl.symm⟩
    · intro d x
      refine (em (x ∈ Λ[n + 2, k].obj _)).imp (fun h ↦ ⟨⟨x, h⟩, rfl⟩) fun h ↦ ?_
      have h' (j) (hj : j ≠ k) : j ∈ Set.range x := by
        by_contra hx
        exact h ((mem_horn_iff_notMem_range x k).2 ⟨j, hj, hx⟩)
      refine ⟨apply_last_of_mem_range x (h' _ hn.ne'), ?_⟩
      rw [apply_zero_of_mem_range x (h' _ h₀.ne)]
      exact isInert_initialArrow_zero b

private theorem isInert_of_nerveEdge_eq {M N M' N' : FinitePointed.{u}} {α : M ⟶ N} {β : M' ⟶ N'}
    (h : ComposableArrows.mk₁ α = ComposableArrows.mk₁ β) (hα : IsInert α) : IsInert β := by
  have h' : Arrow.mk α = Arrow.mk β := ComposableArrows.arrowEquiv.symm.injective h
  cases h'
  exact hα

/-- An edge over an inert morphism whose components are equivalences is coCartesian. -/
theorem isCocartesianEdge_of_components [C.Quasicategory] {M N : FinitePointed.{u}} {α : M ⟶ N}
    (hα : IsInert α) (e : Δ[1] ⟶ (family C).left)
    (he : e ≫ (family C).hom = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α))
    (H : ∀ (g : Δ[1] ⟶ nerve ChosenInput.{u})
      (hg : e ≫ (family C).hom = g ≫ nerveMap projection), IsEquivalenceEdge (component e g hg)) :
    IsCocartesianEdge (family C).hom e := by
  rw [HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn]
  intro n f b sq hf
  let j := (horn.{u} (0 + n + 2) 0).ι
  let ε : (Δ[1] : SSet.{u}) ⟶ Δ[0 + n + 2] :=
    stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + n + 3)) 1 (Fin.zero_le _))
  let ε' := LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} n
  have hε : ε' ≫ j = ε := LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι n
  have hb : ε ≫ b = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α) := by
    rw [← hε, Category.assoc, ← sq.w, ← he, ← hf, Category.assoc]
  have key (g : Δ[0 + n + 2] ⟶ nerve ChosenInput.{u}) (hg : b = g ≫ nerveMap projection) :
      ∃ G : Δ[0 + n + 2] ⟶ C, component f (j ≫ g) (by rw [sq.w, hg, Category.assoc]) = j ≫ G := by
    have h := H (ε' ≫ j ≫ g) (by
      rw [← hf, Category.assoc, sq.w, hg]
      simp only [Category.assoc]
      rfl)
    obtain ⟨l, hl⟩ := exists_firstOuterHornExtension_of_invStruct n
      (component f (j ≫ g) (by rw [sq.w, hg, Category.assoc])) (by
        rw [comp_component, component_congr hf rfl]
        exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 h)
    exact ⟨l, hl.symm⟩
  choose G hG using key
  suffices H : _ from
    let ⟨l, hl, hl', _⟩ := exists_lift_stdSimplex j b f sq.w H G hG
    ⟨⟨⟨l, hl, hl'⟩⟩⟩
  intro d x
  refine (em (x ∈ (horn.{u} (0 + n + 2) 0).obj _)).imp (fun h ↦ ⟨⟨x, h⟩, rfl⟩) fun h ↦ ?_
  have h' (j) (hj : j ≠ 0) : j ∈ Set.range x := by
    by_contra hx
    exact h ((mem_horn_iff_notMem_range x 0).2 ⟨j, hj, hx⟩)
  refine ⟨apply_last_of_mem_range x (h' _ (Fin.last_pos).ne'), ?_⟩
  obtain h₀ | h₁ : x 0 = 0 ∨ x 0 = 1 := by
    obtain ⟨i, hi⟩ := h' 1 (by simp)
    have : x 0 ≤ 1 := hi ▸ stdSimplex.monotone_apply x (Fin.zero_le i)
    rw [Fin.le_def] at this
    simp only [Fin.ext_iff]
    have h1 : ((1 : Fin (0 + n + 2 + 1)) : ℕ) = 1 := by simp
    have h0 : ((0 : Fin (0 + n + 2 + 1)) : ℕ) = 0 := by simp
    omega
  · rw [h₀]
    exact isInert_initialArrow_zero b
  · rw [h₁]
    refine isInert_of_nerveEdge_eq (Eq.trans (SSet.yonedaEquiv.symm.injective
      ((SSet.yonedaEquiv_symm_naturality_left (X := FinitePointed.nerve.{u}) _ _).symm.trans
        ((congrArg (ε ≫ ·) (SSet.yonedaEquiv.symm_apply_apply b)).trans hb))).symm ?_) hα
    exact ComposableArrows.ext₁ rfl rfl rfl

/-- Two vertices of the family over `M` with the same components are equal. -/
theorem vertex_ext {M : FinitePointed.{u}} {x y : (Δ[0] : SSet.{u}) ⟶ (family C).left}
    (hx : x ≫ (family C).hom = point.{u, u} M) (hy : y ≫ (family C).hom = point.{u, u} M)
    (h : ∀ i, component x (vertex M i) (hx.trans (vertex_projection M i).symm) =
      component y (vertex M i) (hy.trans (vertex_projection M i).symm)) : x = y := by
  refine hom_ext (hx.trans hy.symm) fun n t γ hγ ↦ ?_
  obtain ⟨g, ⟨hg, rfl⟩, -⟩ := existsUnique_section (point.{u, u} M) t
    (Subsingleton.elim (α := Fin 1) _ _) (by
      rw [Subsingleton.elim (α := Fin 1) (SSet.yonedaEquiv t 0) 0]
      exact isInert_initialArrow_zero _) γ (by rw [← hx, ← hγ, Category.assoc])
  obtain ⟨i, rfl⟩ := exists_eq_vertex hg
  rw [← comp_component _ _ _ (hx.trans (vertex_projection M i).symm),
    ← comp_component _ _ _ (hy.trans (vertex_projection M i).symm), h]

/-- Each family of vertices of `C` indexed by the ordinary elements of `M` consists of the
components of a vertex over `M`. -/
theorem exists_vertex (M : FinitePointed.{u})
    (c : ULift.{u} (Fin M.arity) → ((Δ[0] : SSet.{u}) ⟶ C)) :
    ∃ (x : (Δ[0] : SSet.{u}) ⟶ (family C).left) (hx : x ≫ (family C).hom = point.{u, u} M),
      ∀ i, component x (vertex M i) (hx.trans (vertex_projection M i).symm) = c i := by
  choose i hi using fun (g : (Δ[0] : SSet.{u}) ⟶ nerve ChosenInput.{u})
    (hg : point.{u, u} M = g ≫ nerveMap projection) ↦ exists_eq_vertex hg
  have : Mono (initial.to (Δ[0] : SSet.{u})) := inferInstanceAs (Mono (initial.to _))
  obtain ⟨x, -, hx, H⟩ := exists_lift_stdSimplex (C := C) (initial.to (Δ[0] : SSet.{u}))
    (point.{u, u} M) (initial.to _) (initialIsInitial.hom_ext _ _)
    (fun d x ↦ .inr ⟨Subsingleton.elim (α := Fin 1) _ _, by
      rw [Subsingleton.elim (α := Fin 1) (x 0) 0]
      exact isInert_initialArrow_zero _⟩) (fun g hg ↦ c (i g hg))
    (fun g hg ↦ initialIsInitial.hom_ext _ _)
  refine ⟨x, hx, fun k ↦ ?_⟩
  have hk := (vertex_projection M k).symm
  rw [H _ hk, ← vertex_injective M (hi _ hk)]

/-- The degenerate edge on a vertex is an equivalence. -/
theorem isEquivalenceEdge_σ_comp [C.Quasicategory] (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (stdSimplex.σ 0 ≫ x) := by
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  exact HigherToposTheory.isEquivalenceEdge_const v

/-- Each inert morphism has a coCartesian lift with given source and constant components. -/
theorem exists_inert_lift [C.Quasicategory] {M N : FinitePointed.{u}} {α : M ⟶ N}
    (hα : IsInert α) (x : (Δ[0] : SSet.{u}) ⟶ (family C).left)
    (hx : x ≫ (family C).hom = point.{u, u} M) :
    ∃ (e : (Δ[1] : SSet.{u}) ⟶ (family C).left) (he : e ≫ (family C).hom = edge.{u, u} α),
      stdSimplex.δ 1 ≫ e = x ∧ IsCocartesianEdge (family C).hom e ∧
      ∀ (g : Δ[1] ⟶ nerve ChosenInput.{u}) (hg : edge.{u, u} α = g ≫ nerveMap projection),
        component e g (he.trans hg) = stdSimplex.σ 0 ≫ component x (stdSimplex.δ 1 ≫ g) (by
          rw [hx, Category.assoc, ← hg, HigherToposTheory.NerveSimplices.edge_source]) := by
  have hx' (g : Δ[1] ⟶ nerve ChosenInput.{u}) (hg : edge.{u, u} α = g ≫ nerveMap projection) :
      x ≫ (family C).hom = (stdSimplex.δ 1 ≫ g) ≫ nerveMap projection := by
    rw [hx, Category.assoc, ← hg, HigherToposTheory.NerveSimplices.edge_source]
  have hj (d : ℕ) (y : (Δ[1] : SSet.{u}) _⦋d⦌) :
      y ∈ Set.range ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _) ∨
        y (Fin.last d) = Fin.last 1 ∧ IsInert (initialArrow (edge.{u, u} α) (y 0)) := by
    by_cases hy : y (Fin.last d) = Fin.last 1
    · refine .inr ⟨hy, ?_⟩
      generalize y 0 = k
      match k with
      | 0 => exact isInert_initialArrow_zero _
      | 1 => exact hα
    · refine .inl ⟨stdSimplex.const 0 0 _, stdSimplex.ext _ _ fun i ↦ ?_⟩
      have h₀ : y (Fin.last d) = 0 := by
        generalize y (Fin.last d) = k at hy ⊢
        match k with
        | 0 => rfl
        | 1 => exact (hy rfl).elim
      have h₁ : y i = 0 := le_antisymm
        (h₀ ▸ stdSimplex.monotone_apply y (Fin.le_last i)) (Fin.zero_le _)
      rw [h₁]
      rfl
  obtain ⟨e, he₁, he, H⟩ := exists_lift_stdSimplex (stdSimplex.δ (1 : Fin 2)) (edge.{u, u} α) x
    (by rw [hx, HigherToposTheory.NerveSimplices.edge_source]) hj
    (fun g hg ↦ stdSimplex.σ 0 ≫ component x (stdSimplex.δ 1 ≫ g) (hx' g hg))
    (fun g hg ↦ (Category.id_comp _).symm.trans ((congrArg (· ≫ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.assoc _ _ _)))
  refine ⟨e, he, he₁, ?_, H⟩
  refine isCocartesianEdge_of_components hα e he fun g hg ↦ ?_
  rw [H g (he.symm.trans hg)]
  exact isEquivalenceEdge_σ_comp _

/-- Vertices of the family over `⟨1⟩` are the targets of coCartesian edges with a common source. -/
theorem exists_segal_vertex [C.Quasicategory] (N : FinitePointed.{u})
    (z : ULift.{u} (Fin N.arity) → ((Δ[0] : SSet.{u}) ⟶ (family C).left))
    (hz : ∀ i, z i ≫ (family C).hom = point.{u, u} (FinitePointed.obj 1)) :
    ∃ (y : (Δ[0] : SSet.{u}) ⟶ (family C).left)
      (e : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ (family C).left)),
      y ≫ (family C).hom = point.{u, u} N ∧ ∀ i, stdSimplex.δ 1 ≫ e i = y ∧
        stdSimplex.δ 0 ≫ e i = z i ∧ e i ≫ (family C).hom = edge.{u, u} (ρ N i) ∧
          IsCocartesianEdge (family C).hom (e i) := by
  obtain ⟨y, hy, H⟩ := exists_vertex N fun i ↦ component (z i) (vertex (FinitePointed.obj 1) ⟨0⟩)
    ((hz i).trans (vertex_projection _ _).symm)
  choose e he h₁ hc h using fun i ↦ exists_inert_lift (FinitePointed.isInert_ρ N i) y hy
  refine ⟨y, e, hy, fun i ↦ ⟨h₁ i, ?_, he i, hc i⟩⟩
  have h₀ : (stdSimplex.δ 0 ≫ e i) ≫ (family C).hom = point.{u, u} (FinitePointed.obj 1) := by
    rw [Category.assoc, he, HigherToposTheory.NerveSimplices.edge_target]
  refine vertex_ext h₀ (hz i) fun j ↦ ?_
  obtain rfl : j = ⟨0⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  have hi : (ρ N i).toFun (some i) = some ⟨0⟩ := by simp [FinitePointed.ρ_toFun]
  rw [component_congr rfl (δ_zero_inputEdge _ hi).symm,
    ← comp_component _ _ _ ((he i).trans (inputEdge_projection _ hi).symm),
    h _ _ (inputEdge_projection _ hi).symm, component_congr rfl (δ_one_inputEdge _ hi), H,
    ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 0 ≫ stdSimplex.σ 0) (𝟙 _),
    Category.id_comp]

end HigherAlgebra.Operad.CoproductDiagrams
