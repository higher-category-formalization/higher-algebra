module

public import HigherAlgebra.Operad.CoproductDiagramCartesian
public import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import HigherAlgebra.Operad.InertEdgeTriangles
import HigherAlgebra.Quasicategories.Triangles
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.CartesianTriangleCancellation
-- We use the private lemma `component_eq`, which describes components by the evaluation map.
import all HigherAlgebra.Operad.CoproductDiagramAlgebras

/-!
# Inert edges with inert components

Let `q : Y ⟶ N(Fin⁎)` be an ∞-operad. We consider the edges of the family of diagrams in `Y` that
lie over an inert morphism and whose components are inert edges of `Y` (`HasInertComponents`). We
show that these edges have the properties of a marking by coCartesian edges, in particular that two
of the edges of a triangle determine the third in the cases that are needed for the construction of
mapping objects.

The basic facts are that a coCartesian edge over an inert morphism has components that are
equivalences, and that the same holds for Cartesian edges over all morphisms. Moreover the source
of a Cartesian edge has final components at all elements that go to the basepoint.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (isInertEdge_of_isEquivalenceEdge)
open HigherToposTheory (IsCartesianEdge IsCocartesianEdge IsEquivalenceEdge MarkedSSet)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.NerveSimplices (point edge triangle)
open HigherAlgebra.Quasicategories (IsTriangle)
open LeanFormalizations.Quasicategories (IsFinal
  isCartesianEdge_first_iff_long_of_isCartesianEdge_last)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed (ChosenInput IsInert)
open FinitePointed.ChosenInput

variable {C : SSet.{u}}

/-! ### Choices of elements over triangles -/

section Triangle

variable {L M N : FinitePointed.{u}} (α : L ⟶ M) (β : M ⟶ N)

/-- A choice of elements over a triangle from a choice over its two short edges. -/
private theorem exists_section {i : ULift.{u} (Fin L.arity)}
    {j : ULift.{u} (Fin M.arity)} {k : ULift.{u} (Fin N.arity)} (h : α.toFun (some i) = some j)
    (h' : β.toFun (some j) = some k) :
    ∃ G : (Δ[2] : SSet.{u}) ⟶ nerve ChosenInput.{u}, G ≫ nerveMap projection = triangle α β ∧
      stdSimplex.δ 2 ≫ G = inputEdge α h ∧ stdSimplex.δ 0 ≫ G = inputEdge β h' ∧
        stdSimplex.δ 1 ≫ G = inputEdge (α ≫ β) ((congrArg β.toFun h).trans h') :=
  let A : ChosenInput.{u} := ⟨L, i⟩
  let B : ChosenInput.{u} := ⟨M, j⟩
  let D : ChosenInput.{u} := ⟨N, k⟩
  let f : A ⟶ B := ⟨α, h⟩
  let g : B ⟶ D := ⟨β, h'⟩
  ⟨triangle f g, HigherToposTheory.NerveSimplices.triangle_map projection f g,
    HigherToposTheory.NerveSimplices.triangle_face01 f g,
    HigherToposTheory.NerveSimplices.triangle_face12 f g,
    HigherToposTheory.NerveSimplices.triangle_face02 f g⟩

end Triangle

/-- The edge given by `α` is marked if and only if `α` is inert. -/
theorem edge_mem_inertEdges_iff {M N : FinitePointed.{u}} {α : M ⟶ N} :
    edge.{u, u} α ∈ inertEdges.{u} ↔ IsInert α := by
  refine ⟨fun ⟨M', N', f, h, hf⟩ ↦ ?_, fun h ↦ ⟨M, N, α, rfl, h⟩⟩
  have h' : Arrow.mk α = Arrow.mk f := HigherToposTheory.NerveSimplices.arrow_eq_of_edge_eq h
  cases h'
  exact hf

/-! ### Components of coCartesian and Cartesian edges -/

section Components

variable [C.Quasicategory]

/-- The components of an inert edge of the family are equivalences. -/
theorem isEquivalenceEdge_component_of_isInertEdge {e : Δ[1] ⟶ (family C).left}
    (he : IsInertEdge (family C).hom e) (g : Δ[1] ⟶ nerve ChosenInput.{u})
    (hg : e ≫ (family C).hom = g ≫ nerveMap projection) :
    IsEquivalenceEdge (component e g hg) := by
  obtain ⟨⟨M, N, α, hα, hi⟩, hc⟩ := he
  obtain ⟨i, j, h, rfl⟩ := exists_eq_inputEdge (hα.symm.trans hg)
  let A : ChosenInput.{u} := ⟨M, i⟩
  let B : ChosenInput.{u} := ⟨N, j⟩
  let f : A ⟶ B := ⟨α, h⟩
  let l := pullback.lift e (inputEdge α h) hg
  let E := Edge.mk' (SSet.yonedaEquiv l)
  have hE : SSet.yonedaEquiv.symm E.edge = l := Equiv.symm_apply_apply _ _
  have h₁ : SSet.yonedaEquiv.symm (E.map (pullback.fst _ _)).edge = e := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hE, pullback.lift_fst]
  have h₂ : SSet.yonedaEquiv.symm E.edge ≫ pullback.snd _ _ = inputEdge α h := by
    rw [hE, pullback.lift_snd]
  have := isIso_homMk_map_evaluation (e := E) (f := f) hi
    (SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans h₂))
    ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 (h₁.symm ▸ hα), h₁.symm ▸ hc⟩
  have H := (isEquivalenceEdge_edge_iff _).2 this
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hE] at H
  exact (component_eq e _ hg).symm ▸ H

omit [C.Quasicategory] in
private theorem component_face {σ : (Δ[2] : SSet.{u}) ⟶ (family C).left}
    {G : (Δ[2] : SSet.{u}) ⟶ nerve ChosenInput.{u}} (hG : σ ≫ (family C).hom =
      G ≫ nerveMap projection) (i : Fin 3) {g : (Δ[1] : SSet.{u}) ⟶ nerve ChosenInput.{u}}
    (h : stdSimplex.δ i ≫ G = g) (hg) :
    component (stdSimplex.δ i ≫ σ) g hg = stdSimplex.δ i ≫ component σ G hG := by
  subst h
  exact (comp_component _ _ _ _).symm

/-- A Cartesian edge differs by an equivalence from the lift with constant components. -/
private theorem exists_comparison {c : C _⦋0⦌} (hc : IsFinal C c) {M N : FinitePointed.{u}}
    {α : M ⟶ N} {e : Δ[1] ⟶ (family C).left} (he : IsCartesianEdge (family C).hom e)
    (hα : e ≫ (family C).hom = edge.{u, u} α) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ (family C).left, stdSimplex.δ 1 ≫ σ = e ∧
      σ ≫ (family C).hom = stdSimplex.σ 0 ≫ edge.{u, u} α ∧
      IsInertEdge (family C).hom (stdSimplex.δ 2 ≫ σ) ∧
      (∀ g hg, IsEquivalenceEdge (component (stdSimplex.δ 0 ≫ σ) g hg)) ∧
      ∀ i, α.toFun (some i) = none → ∀ h, component (stdSimplex.δ 1 ≫ stdSimplex.δ 0 ≫ σ)
        (vertex M i) h = SSet.yonedaEquiv.symm c := by
  have : InnerFibration (family C).hom :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  obtain ⟨e', he', ht, hc', h₁, h₂⟩ := exists_cartesian_lift hc α (stdSimplex.δ 0 ≫ e)
    (by rw [Category.assoc, hα, HigherToposTheory.NerveSimplices.edge_target])
  have hσ₀ : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_self stdSimplex (i := 0)
  have hσ₁ : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 0)
  have hσ₂ : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
    CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide)
  obtain ⟨σ, hσe', hσe, hσ⟩ := hc'.exists_triangle e ht.symm (stdSimplex.σ 0 ≫ edge.{u, u} α)
    (by rw [reassoc_of% hσ₀, he']) (by rw [reassoc_of% hσ₁, hα])
  refine ⟨σ, hσe, hσ, ?_, fun g hg ↦ ?_, fun i hi h ↦ ?_⟩
  · have hk := (isCartesianEdge_first_iff_long_of_isCartesianEdge_last
      (family C).hom σ
      (by rw [hσe']; exact (HigherToposTheory.isCartesianEdge_iff_shared _ _).1 hc')).2
      (by rw [hσe]; exact (HigherToposTheory.isCartesianEdge_iff_shared _ _).1 he)
    have hk' : IsEquivalenceEdge ((stdSimplex.δ 2 ≫ σ) ≫ (family C).hom) := by
      rw [Category.assoc, hσ, reassoc_of% hσ₂]
      exact isEquivalenceEdge_σ_comp _
    refine isInertEdge_of_isEquivalenceEdge ?_
    generalize stdSimplex.δ 2 ≫ σ = k at hk hk'
    obtain ⟨d, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = k :=
      SSet.yonedaEquiv.symm.surjective k
    rw [SSet.yonedaEquiv_symm_comp] at hk'
    refine (isEquivalenceEdge_edge_iff _).2
      ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
      ((LeanFormalizations.Quasicategories.invStruct_iff_isCartesianEdge_and_invStruct_map _ _).2
        ⟨hk, (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1
          ((isEquivalenceEdge_edge_iff ((Edge.mk' d).map (family C).hom)).1 hk')⟩))
  · have hg' : edge.{u, u} α = g ≫ nerveMap projection := by rw [← he', ← hσe', hg]
    rw [component_congr hσe' rfl, h₁ g hg']
    exact isEquivalenceEdge_σ_comp _
  · rw [component_congr (congrArg (stdSimplex.δ 1 ≫ ·) hσe') rfl]
    exact h₂ i hi _

/-- The components of a Cartesian edge of the family are equivalences if `C` has a final
object. -/
theorem isEquivalenceEdge_component_of_isCartesianEdge {c : C _⦋0⦌} (hc : IsFinal C c)
    {e : Δ[1] ⟶ (family C).left} (he : IsCartesianEdge (family C).hom e)
    (g : Δ[1] ⟶ nerve ChosenInput.{u}) (hg : e ≫ (family C).hom = g ≫ nerveMap projection) :
    IsEquivalenceEdge (component e g hg) := by
  obtain ⟨M, N, α, hα⟩ := HigherToposTheory.NerveSimplices.edge_exists (e ≫ (family C).hom)
  obtain ⟨σ, rfl, hσ, h₂, h₀, -⟩ := exists_comparison hc he hα.symm
  have hG : σ ≫ (family C).hom = (stdSimplex.σ 0 ≫ g) ≫ nerveMap projection := by
    rw [hσ, Category.assoc, ← hg, hα]
  have hg' : stdSimplex.δ 1 ≫ stdSimplex.σ 0 ≫ g = g := by
    have h : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
      CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 0)
    rw [reassoc_of% h]
  have hG' (i : Fin 3) : (stdSimplex.δ i ≫ σ) ≫ (family C).hom =
      (stdSimplex.δ i ≫ stdSimplex.σ 0 ≫ g) ≫ nerveMap projection := by
    rw [Category.assoc, hG, Category.assoc, Category.assoc, Category.assoc]
  rw [component_face hG 1 hg']
  refine IsTriangle.isEquivalenceEdge_comp ⟨_, rfl, rfl, rfl⟩ ?_ ?_
  · rw [← component_face hG 2 rfl (hG' 2)]
    exact isEquivalenceEdge_component_of_isInertEdge h₂ _ _
  · rw [← component_face hG 0 rfl (hG' 0)]
    exact h₀ _ _

/-- The source of a Cartesian edge over `α` has final components at all elements that `α` sends to
the basepoint. -/
theorem isFinal_component_of_isCartesianEdge {c : C _⦋0⦌} (hc : IsFinal C c)
    {M N : FinitePointed.{u}} {α : M ⟶ N} {e : Δ[1] ⟶ (family C).left}
    (he : IsCartesianEdge (family C).hom e) (hα : e ≫ (family C).hom = edge.{u, u} α)
    (i : ULift.{u} (Fin M.arity)) (hi : α.toFun (some i) = none) (h) :
    IsFinal C (SSet.yonedaEquiv (component (stdSimplex.δ 1 ≫ e) (vertex M i) h)) := by
  obtain ⟨σ, rfl, hσ, h₂, -, H⟩ := exists_comparison hc he hα
  have hσ₂ : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
    CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide)
  have hk : (stdSimplex.δ 2 ≫ σ) ≫ (family C).hom =
      (stdSimplex.σ 0 ≫ vertex M i) ≫ nerveMap projection := by
    rw [Category.assoc, hσ, reassoc_of% hσ₂, Category.assoc, vertex_projection,
      HigherToposTheory.NerveSimplices.edge_source]
  have hε := isEquivalenceEdge_component_of_isInertEdge h₂ _ hk
  have hδ (j : Fin 2) : stdSimplex.δ.{u} j ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hs : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
    (CosimplicialObject.δ_comp_δ_self stdSimplex (i := (1 : Fin 2))).symm
  have ht : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
    CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 1) (by decide)
  have h₁ : stdSimplex.δ 1 ≫ component (stdSimplex.δ 2 ≫ σ) _ hk =
      component (stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ σ) (vertex M i) h := by
    rw [comp_component]
    exact component_congr (by rw [reassoc_of% hs]) (by rw [reassoc_of% hδ]) _
  have h₀ : stdSimplex.δ 0 ≫ component (stdSimplex.δ 2 ≫ σ) _ hk =
      SSet.yonedaEquiv.symm c := by
    rw [comp_component, ← H i hi (by rw [← reassoc_of% ht, Category.assoc, Category.assoc, hσ,
      reassoc_of% hσ₂, reassoc_of% hδ, vertex_projection,
      HigherToposTheory.NerveSimplices.edge_source])]
    exact component_congr (by rw [reassoc_of% ht]) (by rw [reassoc_of% hδ]) _
  generalize component (stdSimplex.δ 2 ≫ σ) _ hk = ε at hε h₁ h₀
  rw [← h₁, stdSimplex.yonedaEquiv_δ_comp]
  have hc' : C.δ 0 (SSet.yonedaEquiv ε) = c := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv ε))) := hε
  exact (HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal _).1
    ((HigherToposTheory.SimplicialMap.isHFinal_iff_of_homotopyCategoryIso
      (asIso (homMk (Edge.mk' (SSet.yonedaEquiv ε))))).2
        ((HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal _).2 (hc'.symm ▸ hc)))

end Components

/-! ### Edges with inert components -/

section Marking

variable {Y : SSet.{u}} (q : Y ⟶ FinitePointed.nerve.{u})

/-- An edge of the family of diagrams in `Y` that lies over an inert morphism and whose components
are inert. -/
@[expose] def HasInertComponents (e : Δ[1] ⟶ (family Y).left) : Prop :=
  e ≫ (family Y).hom ∈ inertEdges ∧ ∀ (g : Δ[1] ⟶ nerve ChosenInput.{u})
    (hg : e ≫ (family Y).hom = g ≫ nerveMap projection), IsInertEdge q (component e g hg)

variable {q} [Y.Quasicategory]

/-- Inert edges of the family have inert components. -/
theorem hasInertComponents_of_isInertEdge {e : Δ[1] ⟶ (family Y).left}
    (he : IsInertEdge (family Y).hom e) : HasInertComponents q e :=
  ⟨he.1, fun g hg ↦ isInertEdge_of_isEquivalenceEdge
    (isEquivalenceEdge_component_of_isInertEdge he g hg)⟩

/-- Consider a triangle in the family whose first edge has inert components. Then the last edge has
inert components if and only if the long edge has inert components. -/
theorem hasInertComponents_last_iff_long (σ : (Δ[2] : SSet.{u}) ⟶ (family Y).left)
    (h : HasInertComponents q (stdSimplex.δ 2 ≫ σ)) :
    HasInertComponents q (stdSimplex.δ 0 ≫ σ) ↔ HasInertComponents q (stdSimplex.δ 1 ≫ σ) := by
  obtain ⟨L, M, N, α, β, hσ⟩ := HigherToposTheory.NerveSimplices.triangle_exists
    (σ ≫ (family Y).hom)
  have h₂ : (stdSimplex.δ 2 ≫ σ) ≫ (family Y).hom = edge α := by
    rw [Category.assoc, ← hσ, HigherToposTheory.NerveSimplices.triangle_face01]
  have h₁ : (stdSimplex.δ 1 ≫ σ) ≫ (family Y).hom = edge (α ≫ β) := by
    rw [Category.assoc, ← hσ, HigherToposTheory.NerveSimplices.triangle_face02]
  have h₀ : (stdSimplex.δ 0 ≫ σ) ≫ (family Y).hom = edge β := by
    rw [Category.assoc, ← hσ, HigherToposTheory.NerveSimplices.triangle_face12]
  have hα : IsInert α := edge_mem_inertEdges_iff.1 (h₂ ▸ h.1)
  have H {i j k} (hij : α.toFun (some i) = some j) (hjk : β.toFun (some j) = some k) (hg₀ hg₁) :
      IsInertEdge q (component (stdSimplex.δ 0 ≫ σ) (inputEdge β hjk) hg₀) ↔
        IsInertEdge q (component (stdSimplex.δ 1 ≫ σ)
          (inputEdge (α ≫ β) ((congrArg β.toFun hij).trans hjk)) hg₁) := by
    obtain ⟨G, hG, hG₂, hG₀, hG₁⟩ := exists_section α β hij hjk
    have hG' := hσ.symm.trans hG.symm
    rw [component_face hG' 0 hG₀, component_face hG' 1 hG₁]
    refine isInertEdge_last_iff_long _ ?_
    rw [← component_face hG' 2 hG₂ (h₂.trans (inputEdge_projection α hij).symm)]
    exact h.2 _ _
  refine ⟨fun h' ↦ ⟨?_, fun g hg ↦ ?_⟩, fun h' ↦ ⟨?_, fun g hg ↦ ?_⟩⟩
  · rw [h₁, edge_mem_inertEdges_iff, FinitePointed.isInert_comp_iff hα]
    exact edge_mem_inertEdges_iff.1 (h₀ ▸ h'.1)
  · obtain ⟨i, k, hik, rfl⟩ := exists_eq_inputEdge (h₁.symm.trans hg)
    obtain ⟨j, hj⟩ := FinitePointed.exists_eq_some β hik
    have hjk : β.toFun (some j) = some k := (congrArg β.toFun hj).symm.trans hik
    exact (H hj hjk (h₀.trans (inputEdge_projection β hjk).symm) hg).1 (h'.2 _ _)
  · rw [h₀, edge_mem_inertEdges_iff, ← FinitePointed.isInert_comp_iff hα]
    exact edge_mem_inertEdges_iff.1 (h₁ ▸ h'.1)
  · obtain ⟨j, k, hjk, rfl⟩ := exists_eq_inputEdge (h₀.symm.trans hg)
    obtain ⟨x, hx, -⟩ := hα j
    obtain ⟨i, rfl⟩ := FinitePointed.exists_eq_some α hx
    exact (H hx hjk hg (h₁.trans (inputEdge_projection (α ≫ β) _).symm)).2 (h'.2 _ _)

/-- Consider a triangle in the family of diagrams in an ∞-operad whose last edge is Cartesian, and
suppose that its first and last edges lie over inert morphisms. Then the first edge has inert
components if and only if the long edge has inert components. -/
theorem hasInertComponents_first_iff_long (hq : IsInfinityOperad q)
    (σ : (Δ[2] : SSet.{u}) ⟶ (family Y).left)
    (h : IsCartesianEdge (family Y).hom (stdSimplex.δ 0 ≫ σ))
    (h₀' : (stdSimplex.δ 0 ≫ σ) ≫ (family Y).hom ∈ inertEdges)
    (h₂' : (stdSimplex.δ 2 ≫ σ) ≫ (family Y).hom ∈ inertEdges) :
    HasInertComponents q (stdSimplex.δ 2 ≫ σ) ↔ HasInertComponents q (stdSimplex.δ 1 ≫ σ) := by
  obtain ⟨c, -, hc⟩ := (finalObjectsOfOperad Y q hq).2
  obtain ⟨L, M, N, α, β, hσ⟩ := HigherToposTheory.NerveSimplices.triangle_exists
    (σ ≫ (family Y).hom)
  have h₂ : (stdSimplex.δ 2 ≫ σ) ≫ (family Y).hom = edge α := by
    rw [Category.assoc, ← hσ, HigherToposTheory.NerveSimplices.triangle_face01]
  have h₁ : (stdSimplex.δ 1 ≫ σ) ≫ (family Y).hom = edge (α ≫ β) := by
    rw [Category.assoc, ← hσ, HigherToposTheory.NerveSimplices.triangle_face02]
  have h₀ : (stdSimplex.δ 0 ≫ σ) ≫ (family Y).hom = edge β := by
    rw [Category.assoc, ← hσ, HigherToposTheory.NerveSimplices.triangle_face12]
  have hα : IsInert α := edge_mem_inertEdges_iff.1 (h₂ ▸ h₂')
  have hβ : IsInert β := edge_mem_inertEdges_iff.1 (h₀ ▸ h₀')
  have H {i j k} (hij : α.toFun (some i) = some j) (hjk : β.toFun (some j) = some k) (hg₂ hg₁) :
      IsInertEdge q (component (stdSimplex.δ 2 ≫ σ) (inputEdge α hij) hg₂) ↔
        IsInertEdge q (component (stdSimplex.δ 1 ≫ σ)
          (inputEdge (α ≫ β) ((congrArg β.toFun hij).trans hjk)) hg₁) := by
    obtain ⟨G, hG, hG₂, hG₀, hG₁⟩ := exists_section α β hij hjk
    have hG' := hσ.symm.trans hG.symm
    rw [component_face hG' 2 hG₂, component_face hG' 1 hG₁]
    refine isInertEdge_first_iff_long _ ?_
    rw [← component_face hG' 0 hG₀ (h₀.trans (inputEdge_projection β hjk).symm)]
    exact isEquivalenceEdge_component_of_isCartesianEdge hc h _ _
  refine ⟨fun h' ↦ ⟨?_, fun g hg ↦ ?_⟩, fun h' ↦ ⟨h₂', fun g hg ↦ ?_⟩⟩
  · rw [h₁, edge_mem_inertEdges_iff, FinitePointed.isInert_comp_iff hα]
    exact hβ
  · obtain ⟨i, k, hik, rfl⟩ := exists_eq_inputEdge (h₁.symm.trans hg)
    obtain ⟨j, hj⟩ := FinitePointed.exists_eq_some β hik
    have hjk : β.toFun (some j) = some k := (congrArg β.toFun hj).symm.trans hik
    exact (H hj hjk (h₂.trans (inputEdge_projection α hj).symm) hg).1 (h'.2 _ _)
  · obtain ⟨i, j, hij, rfl⟩ := exists_eq_inputEdge (h₂.symm.trans hg)
    cases hjk : β.toFun (some j) with
    | some k => exact (H hij hjk hg (h₁.trans (inputEdge_projection (α ≫ β) _).symm)).2 (h'.2 _ _)
    | none =>
      -- The target is the component of the source of a Cartesian edge at a lost element.
      refine hq.isInertEdge_of_isFinal ?_
      have hs : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
        CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 1) (by decide)
      have hj : (stdSimplex.δ 1 ≫ stdSimplex.δ 0 ≫ σ) ≫ (family Y).hom =
          vertex M j ≫ nerveMap projection := by
        rw [Category.assoc, h₀, HigherToposTheory.NerveSimplices.edge_source, vertex_projection]
      rw [comp_component, component_congr (by rw [reassoc_of% hs]) (δ_zero_inputEdge α hij)]
      exact isFinal_component_of_isCartesianEdge hc h h₀ j hjk hj

end Marking

end HigherAlgebra.Operad.CoproductDiagrams
