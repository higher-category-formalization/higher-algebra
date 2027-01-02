module

public import HigherAlgebra.FinitePointed.DisjointMaps
public import HigherAlgebra.Operad.CommutativeAlgebraCoproducts.AlgebraOperad
public import HigherAlgebra.Operad.UnitalInclusions
public import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.Smash
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.ProductEdges
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter6.CartesianConeTransport

/-!
# Coherent edges and evaluation bifunctoriality on `CAlg(C)^⊗`

Let `D : CommutativeAlgebraOperad p` be the symmetric monoidal ∞-category of commutative algebras
in `p : C ⟶ N(Fin∗)`. This module records basic identities for `FinitePointed.inclusion` and
`FinitePointed.collapse`, defines the vertex and edge operations induced by the universal
evaluation `D.eval` and the coherent functor `D.coherent`, establishes their coCartesian-lift and
bifunctoriality properties, and deduces existence and homotopy-category uniqueness of
`collapse`-morphism edges in `D.total` from
`IsInfinityOperad.isWeaklyContractible_mappingSpaceOver_zero`.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.FinitePointed HigherAlgebra.Operad
open HigherAlgebra.Operad.SmashPattern HigherAlgebra.Quasicategory Limits MonoidalCategory
open Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration nerveEdge nerveVertex
  yonedaEquiv_symm_id_edge)
open HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraCoproducts

/-! ### Finite pointed set identities -/

/-- The `i`-th inclusion followed by the active fold `allToOne M` is the identity on `⟨1⟩`. -/
theorem inclusion_comp_allToOne (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    inclusion M i ≫ allToOne M = 𝟙 (FinitePointed.obj 1) := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact (inclusion M i ≫ allToOne M).map_point
  | some j =>
    obtain rfl : j = ⟨0⟩ := ULift.down_injective (Subsingleton.elim _ _)
    rfl

/-- `collapse M` is the unique morphism factoring through the zero object `⟨0⟩`. -/
theorem collapse_eq_zero_comp (M : FinitePointed.{u}) :
    collapse M = zero_isZero_obj.{u}.from_ M ≫ zero_isZero_obj.{u}.to_ (FinitePointed.obj 1) := by
  apply Pointed.Hom.ext
  funext x
  change none = (zero_isZero_obj.{u}.to_ (FinitePointed.obj 1)).toFun
    ((zero_isZero_obj.{u}.from_ M).toFun x)
  cases h : (zero_isZero_obj.{u}.from_ M).toFun x with
  | none => exact (zero_isZero_obj.{u}.to_ _).map_point.symm
  | some y => exact y.down.elim0

/-- Composing `ρ M i` with `collapse ⟨1⟩` yields `collapse M`. -/
theorem ρ_comp_collapse (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    ρ M i ≫ collapse (FinitePointed.obj 1) = collapse M := by
  apply Pointed.Hom.ext
  funext x
  rfl

private theorem yonedaEquiv_nerveEdge {M N : FinitePointed.{u}} (f : M ⟶ N) :
    SSet.yonedaEquiv (nerveEdge f) = (ComposableArrows.mk₁ f : FinitePointed.nerve.{u} _⦋1⦌) := by
  let s : FinitePointed.nerve.{u} _⦋1⦌ := ComposableArrows.mk₁ f
  exact Equiv.apply_symm_apply SSet.yonedaEquiv s

/-! ### Evaluation and coherent edges on `CommutativeAlgebraOperad` -/

namespace CommutativeAlgebraOperad

variable {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}} (D : CommutativeAlgebraOperad p)

/-- The vertex `D.eval(x, K)` of `C`. -/
noncomputable def evalVertex (x : D.total _⦋0⦌) (K : FinitePointed.{u}) : C _⦋0⦌ :=
  SSet.yonedaEquiv (lift (SSet.const x) (SSet.const (nerveVertex K)) ≫ D.eval)

/-- The edge `D.eval(e, g)` of `C` for an edge `e` of `D.total` and a morphism `g` of `Fin∗`. -/
@[expose] noncomputable def evalEdge {x y : D.total _⦋0⦌} (e : Edge x y)
    {K K' : FinitePointed.{u}} (g : K ⟶ K') :
    Edge (D.evalVertex x K) (D.evalVertex y K') :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm e.edge) (nerveEdge g) ≫ D.eval))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift,
        e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, δ_one_nerveEdge]
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift,
        e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, δ_zero_nerveEdge]
      rfl)

/-- The vertex `D.coherent(a, K)` of `D.total`. -/
@[expose] noncomputable def coherentVertex (a : D.fiber _⦋0⦌) (K : FinitePointed.{u}) :
    D.total _⦋0⦌ :=
  SSet.yonedaEquiv (lift (SSet.const a) (SSet.const (nerveVertex K)) ≫ D.coherent)

/-- The edge `D.coherent(a, g)` of `D.total`. -/
@[expose] noncomputable def coherentEdge (a : D.fiber _⦋0⦌) {K K' : FinitePointed.{u}}
    (g : K ⟶ K') : Edge (D.coherentVertex a K) (D.coherentVertex a K') :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const a) (nerveEdge g) ≫ D.coherent))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, SSet.comp_const,
        δ_one_nerveEdge]
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, SSet.comp_const,
        δ_zero_nerveEdge]
      rfl)

/-- Evaluating at `⟨1⟩` agrees with `D.evalOne`. -/
theorem evalVertex_one (x : D.total _⦋0⦌) :
    D.evalVertex x (FinitePointed.obj 1) = D.evalOne.app (op ⦋0⦌) x := by
  unfold evalVertex
  rw [← SSet.yonedaEquiv_const (D.evalOne.app (op ⦋0⦌) x), ← SSet.const_comp]
  congr 1
  have h1 := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·)
    (D.lift_const_one_eval (SSet.const x : (Δ[1] : SSet.{u}) ⟶ D.total))
  rw [← Category.assoc, comp_lift, SSet.comp_const, SSet.comp_const,
    ← Category.assoc, SSet.comp_const] at h1
  exact h1

/-- At `⟨1⟩`, the coherent vertex of `a` equals `D.fiberι a`. -/
theorem coherentVertex_one (a : D.fiber _⦋0⦌) :
    D.coherentVertex a (FinitePointed.obj 1) = D.fiberι.app (op ⦋0⦌) a := by
  unfold coherentVertex
  have h : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D.fiber) ≫
      (lift (𝟙 D.fiber) (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫ D.coherent) =
      (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D.fiber) ≫ D.fiberι :=
    congrArg ((SSet.const a : (Δ[0] : SSet.{u}) ⟶ D.fiber) ≫ ·) D.coherent_one
  rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const] at h
  rw [← SSet.yonedaEquiv_const (D.fiberι.app (op ⦋0⦌) a), ← SSet.const_comp, ← h]

/-- Applying `D.evalOne` to `D.coherentVertex a K` gives `D.evalVertex (D.fiberι a) K`. -/
theorem evalOne_coherentVertex (a : D.fiber _⦋0⦌) (K : FinitePointed.{u}) :
    D.evalOne.app (op ⦋0⦌) (D.coherentVertex a K) =
      D.evalVertex (D.fiberι.app (op ⦋0⦌) a) K := by
  unfold coherentVertex evalVertex
  rw [← SSet.yonedaEquiv_comp, Category.assoc, D.coherent_comp_evalOne, lift_whiskerRight_assoc,
    SSet.const_comp]

private theorem evalEdge_symm_edge {x y : D.total _⦋0⦌} (e : Edge x y)
    {K K' : FinitePointed.{u}} (g : K ⟶ K') :
    SSet.yonedaEquiv.symm (D.evalEdge e g).edge =
      lift (SSet.yonedaEquiv.symm e.edge) (nerveEdge g) ≫ D.eval :=
  Equiv.symm_apply_apply SSet.yonedaEquiv _

private theorem coherentEdge_symm_edge (a : D.fiber _⦋0⦌) {K K' : FinitePointed.{u}} (g : K ⟶ K') :
    SSet.yonedaEquiv.symm (D.coherentEdge a g).edge =
      lift (SSet.const a) (nerveEdge g) ≫ D.coherent :=
  Equiv.symm_apply_apply SSet.yonedaEquiv _

/-- `D.evalEdge e g` lies over the smash product of the base morphisms of `e` and `g`. -/
theorem evalEdge_over {x y : D.total _⦋0⦌} {e : Edge x y} {M M' K K' : FinitePointed.{u}}
    {f : M ⟶ M'} (hf : EdgeOver D.proj e f) (g : K ⟶ K') :
    EdgeOver p (D.evalEdge e g) (smashFunctor.map (CategoryTheory.Prod.mkHom f g)) := by
  rw [← symm_edge_comp_eq_nerveEdge_iff, D.evalEdge_symm_edge]
  rw [Category.assoc, D.universal.comp_eq, lift_whiskerRight_assoc,
    (symm_edge_comp_eq_nerveEdge_iff e f).2 hf]
  exact baseMap_lift_nerveEdge f g

/-- `D.evalVertex x K` lies over `M ∧ K` when `x` lies over `M`. -/
theorem evalVertex_proj {x : D.total _⦋0⦌} {M : FinitePointed.{u}}
    (hx : D.proj.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) (K : FinitePointed.{u}) :
    p.app (op ⦋0⦌) (D.evalVertex x K) = ComposableArrows.mk₀ (smashFunctor.obj (M, K)) :=
  (D.evalEdge_over (EdgeOver.id hx) (𝟙 K)).source

/-- The coherent vertex `D.coherentVertex a K` lies over `K`. -/
theorem coherentVertex_proj (a : D.fiber _⦋0⦌) (K : FinitePointed.{u}) :
    D.proj.app (op ⦋0⦌) (D.coherentVertex a K) = ComposableArrows.mk₀ K := by
  unfold coherentVertex
  rw [← SSet.yonedaEquiv_comp, Category.assoc, D.coherent_proj, lift_snd, SSet.yonedaEquiv_const]
  rfl

/-- The coherent edge `D.coherentEdge a g` lies over `g`. -/
theorem coherentEdge_over (a : D.fiber _⦋0⦌) {K K' : FinitePointed.{u}} (g : K ⟶ K') :
    EdgeOver D.proj (D.coherentEdge a g) g := by
  rw [← symm_edge_comp_eq_nerveEdge_iff, D.coherentEdge_symm_edge, Category.assoc,
    D.coherent_proj, lift_snd]

/-- The edge `D.coherent(a, g)` when `g : K ⟶ ⟨1⟩`, targeting `D.fiberι a` directly. -/
@[expose] noncomputable def coherentEdgeToFiber (a : D.fiber _⦋0⦌) {K : FinitePointed.{u}}
    (g : K ⟶ FinitePointed.obj 1) :
    Edge (D.coherentVertex a K) (D.fiberι.app (op ⦋0⦌) a) :=
  Edge.mk (D.coherentEdge a g).edge (D.coherentEdge a g).src_eq
    ((D.coherentEdge a g).tgt_eq.trans (D.coherentVertex_one a))

/-- The coherent edge `D.coherentEdgeToFiber a g` lies over `g`. -/
theorem coherentEdgeToFiber_over (a : D.fiber _⦋0⦌) {K : FinitePointed.{u}}
    (g : K ⟶ FinitePointed.obj 1) :
    EdgeOver D.proj (D.coherentEdgeToFiber a g) g :=
  D.coherentEdge_over a g

/-- For an inert morphism `g : K ⟶ ⟨1⟩`, `D.coherentEdgeToFiber a g` is `D.proj`-coCartesian. -/
theorem coherentEdgeToFiber_isCocartesianLift [C.Quasicategory] (hp : IsInfinityOperad p)
    (a : D.fiber _⦋0⦌) {K : FinitePointed.{u}} (g : K ⟶ FinitePointed.obj 1) (hg : IsInert g) :
    IsCocartesianLift D.proj (D.coherentEdgeToFiber a g) g := by
  refine ⟨D.coherentEdgeToFiber_over a g, ?_⟩
  change IsCocartesianEdge D.proj (SSet.yonedaEquiv.symm (D.coherentEdge a g).edge)
  rw [D.coherentEdge_symm_edge]
  have hβ : IsInertEdge (𝟙 FinitePointed.nerve.{u}) (nerveEdge g) :=
    ⟨⟨K, FinitePointed.obj 1, g, Category.comp_id _, hg⟩, isCocartesianEdge_id _⟩
  exact (D.isInertEdge_coherent hp a (nerveEdge g) hβ).2

/-- The edge `D.eval(e, g)` when `g : K ⟶ ⟨1⟩`, targeting `D.evalOne y` directly. -/
@[expose] noncomputable def evalEdgeToOne {x y : D.total _⦋0⦌} (e : Edge x y)
    {K : FinitePointed.{u}} (g : K ⟶ FinitePointed.obj 1) :
    Edge (D.evalVertex x K) (D.evalOne.app (op ⦋0⦌) y) :=
  Edge.mk (D.evalEdge e g).edge (D.evalEdge e g).src_eq
    ((D.evalEdge e g).tgt_eq.trans (D.evalVertex_one y))

/-- The edge `D.eval(e, g)` when `K = ⟨1⟩`, starting at `D.evalOne x` directly. -/
@[expose] noncomputable def evalEdgeFromOne {x y : D.total _⦋0⦌} (e : Edge x y)
    {K' : FinitePointed.{u}} (g : FinitePointed.obj 1 ⟶ K') :
    Edge (D.evalOne.app (op ⦋0⦌) x) (D.evalVertex y K') :=
  Edge.mk (D.evalEdge e g).edge
    ((D.evalEdge e g).src_eq.trans (D.evalVertex_one x))
    (D.evalEdge e g).tgt_eq

/-- Evaluating `D.evalEdge e (𝟙 ⟨1⟩)` agrees with `e.map D.evalOne`. -/
theorem evalEdge_one_eq_map_evalOne {x y : D.total _⦋0⦌} (e : Edge x y) :
    (D.evalEdge e (𝟙 (FinitePointed.obj 1))).edge = (e.map D.evalOne).edge := by
  change SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm e.edge) (nerveEdge (𝟙 _)) ≫ D.eval) =
    D.evalOne.app (op ⦋1⦌) e.edge
  rw [← const_nerveVertex_eq_nerveEdge_id (FinitePointed.obj 1)]
  change SSet.yonedaEquiv
      (lift (SSet.yonedaEquiv.symm e.edge)
        (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫ D.eval) =
    D.evalOne.app (op ⦋1⦌) e.edge
  rw [D.lift_const_one_eval, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Mapping `D.coherentEdge a g` along `D.evalOne` yields `D.evalEdge (Edge.id (fiberι a)) g`. -/
theorem coherentEdge_map_evalOne_edge (a : D.fiber _⦋0⦌) {K K' : FinitePointed.{u}}
    (g : K ⟶ K') :
    ((D.coherentEdge a g).map D.evalOne).edge =
      (D.evalEdge (Edge.id (D.fiberι.app (op ⦋0⦌) a)) g).edge := by
  change D.evalOne.app (op ⦋1⦌)
      (SSet.yonedaEquiv (lift (SSet.const a) (nerveEdge g) ≫ D.coherent)) =
    SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm (Edge.id _).edge) (nerveEdge g) ≫ D.eval)
  rw [← SSet.yonedaEquiv_comp, Category.assoc, D.coherent_comp_evalOne, lift_whiskerRight_assoc,
    SSet.const_comp, yonedaEquiv_symm_id_edge]

/-- An inert edge `e` of `D.total` and an inert morphism `g : K ⟶ ⟨1⟩` produce a `p`-coCartesian
edge `D.evalEdgeToOne e g`. -/
theorem evalEdgeToOne_isCocartesianLift [C.Quasicategory] (hp : IsInfinityOperad p)
    {x y : D.total _⦋0⦌} {e : Edge x y} {M M' K : FinitePointed.{u}} {f : M ⟶ M'} (hf : IsInert f)
    (he : IsCocartesianLift D.proj e f) (g : K ⟶ FinitePointed.obj 1) (hg : IsInert g) :
    IsCocartesianLift p (D.evalEdgeToOne e g)
      (smashFunctor.map (CategoryTheory.Prod.mkHom f g)) := by
  refine ⟨D.evalEdge_over he.1 g, ?_⟩
  change IsCocartesianEdge p (SSet.yonedaEquiv.symm (D.evalEdge e g).edge)
  rw [D.evalEdge_symm_edge]
  have hBif := D.universal.isOperadBifunctor isInfinityOperad_id isInfinityOperad_id hp
    isOperadBifunctor_baseMap_smash hp.isOperadFibration
  have hα : IsInertEdge (D.proj ≫ 𝟙 FinitePointed.nerve.{u}) (SSet.yonedaEquiv.symm e.edge) := by
    rw [Category.comp_id]
    exact isInertEdge_iff.2 ⟨M, M', f, hf, he⟩
  have hβ : IsInertEdge (𝟙 FinitePointed.nerve.{u}) (nerveEdge g) :=
    ⟨⟨K, FinitePointed.obj 1, g, Category.comp_id _, hg⟩, isCocartesianEdge_id _⟩
  exact (hBif.2 _ _ hα hβ).2

/-! ### Bifunctoriality of `evalEdge` -/

/-- Functoriality triangle for `D.evalEdge (Edge.id x)` in the `Fin∗` variable. -/
noncomputable def evalEdge_id_compStruct (x : D.total _⦋0⦌) {K₀ K₁ K₂ : FinitePointed.{u}}
    (g₁ : K₀ ⟶ K₁) (g₂ : K₁ ⟶ K₂) :
    Edge.CompStruct (D.evalEdge (Edge.id x) g₁) (D.evalEdge (Edge.id x) g₂)
      (D.evalEdge (Edge.id x) (g₁ ≫ g₂)) := by
  let s₂ : FinitePointed.nerve.{u} _⦋2⦌ := ComposableArrows.mk₂ g₁ g₂
  let τ : (Δ[2] : SSet.{u}) ⟶ C :=
    lift (SSet.const x) (SSet.yonedaEquiv.symm s₂) ≫ D.eval
  refine Edge.CompStruct.mk (SSet.yonedaEquiv τ) ?_ ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    rw [← Category.assoc, comp_lift, SSet.comp_const, ← yonedaEquiv_symm_id_edge]
    congr 3
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_nerveEdge]
    exact nerve.δ₂_mk₂_eq g₁ g₂
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    rw [← Category.assoc, comp_lift, SSet.comp_const, ← yonedaEquiv_symm_id_edge]
    congr 3
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    rw [← Category.assoc, comp_lift, SSet.comp_const, ← yonedaEquiv_symm_id_edge]
    congr 3
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_nerveEdge]
    exact nerve.δ₁_mk₂_eq g₁ g₂

/-- `D.evalEdge (Edge.id x) (𝟙 K)` is the degenerate edge at `D.evalVertex x K`. -/
theorem evalEdge_id_id (x : D.total _⦋0⦌) (K : FinitePointed.{u}) :
    D.evalEdge (Edge.id x) (𝟙 K) = Edge.id (D.evalVertex x K) := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [D.evalEdge_symm_edge, yonedaEquiv_symm_id_edge, yonedaEquiv_symm_id_edge,
    ← const_nerveVertex_eq_nerveEdge_id K]
  have h1 : (SSet.const (D.evalVertex x K) : (Δ[1] : SSet.{u}) ⟶ C) =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫
        (lift (SSet.const x) (SSet.const (nerveVertex K)) ≫ D.eval) := by
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1])]
    congr 1
    unfold evalVertex
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [h1, ← Category.assoc]
  congr 1

private theorem tensor_map_eval_eq {x y : D.total _⦋0⦌} (e : Edge x y)
    {K K' : FinitePointed.{u}} (g : K ⟶ K') :
    (Edge.map (X := D.total ⊗ FinitePointed.nerve.{u})
        (e.tensor (nerve.edgeMk g : Edge (X := FinitePointed.nerve.{u}) _ _)) D.eval).edge =
      (D.evalEdge e g).edge := by
  apply SSet.yonedaEquiv.symm.injective
  exact (symm_tensor_map D.eval e
    (nerve.edgeMk g : Edge (X := FinitePointed.nerve.{u}) _ _)).trans
    (D.evalEdge_symm_edge e g).symm

private theorem tensor_id_map_eval_eq {x y : D.total _⦋0⦌} (e : Edge x y) (K : FinitePointed.{u}) :
    (Edge.map (X := D.total ⊗ FinitePointed.nerve.{u})
        (e.tensor (Edge.id (nerveVertex K))) D.eval).edge =
      (D.evalEdge e (𝟙 K)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  refine (symm_tensor_map D.eval e (Edge.id (nerveVertex K))).trans ?_
  rw [yonedaEquiv_symm_id_edge, const_nerveVertex_eq_nerveEdge_id K, D.evalEdge_symm_edge]

/-- Upper-right bifunctoriality triangle `D.eval(e, 𝟙 K) ≫ D.eval(id y, g) ~ D.eval(e, g)`. -/
noncomputable def evalEdge_bifunctor_compStruct_left {x y : D.total _⦋0⦌} (e : Edge x y)
    {K K' : FinitePointed.{u}} (g : K ⟶ K') :
    Edge.CompStruct (D.evalEdge e (𝟙 K)) (D.evalEdge (Edge.id y) g) (D.evalEdge e g) :=
  let gEdge : Edge (X := FinitePointed.nerve.{u}) (nerveVertex K) (nerveVertex K') :=
    nerve.edgeMk g
  let τ := Edge.CompStruct.map (X := D.total ⊗ FinitePointed.nerve.{u})
    ((Edge.CompStruct.compId e).tensor (Edge.CompStruct.idComp gEdge)) D.eval
  Edge.CompStruct.mk τ.simplex
    (τ.d₂.trans (D.tensor_id_map_eval_eq e K))
    (τ.d₀.trans (D.tensor_map_eval_eq (Edge.id y) g))
    (τ.d₁.trans (D.tensor_map_eval_eq e g))

/-- Lower-left bifunctoriality triangle `D.eval(id x, g) ≫ D.eval(e, 𝟙 K') ~ D.eval(e, g)`. -/
noncomputable def evalEdge_bifunctor_compStruct_right {x y : D.total _⦋0⦌} (e : Edge x y)
    {K K' : FinitePointed.{u}} (g : K ⟶ K') :
    Edge.CompStruct (D.evalEdge (Edge.id x) g) (D.evalEdge e (𝟙 K')) (D.evalEdge e g) :=
  let gEdge : Edge (X := FinitePointed.nerve.{u}) (nerveVertex K) (nerveVertex K') :=
    nerve.edgeMk g
  let τ := Edge.CompStruct.map (X := D.total ⊗ FinitePointed.nerve.{u})
    ((Edge.CompStruct.idComp e).tensor (Edge.CompStruct.compId gEdge)) D.eval
  Edge.CompStruct.mk τ.simplex
    (τ.d₂.trans (D.tensor_map_eval_eq (Edge.id x) g))
    (τ.d₀.trans (D.tensor_id_map_eval_eq e K'))
    (τ.d₁.trans (D.tensor_map_eval_eq e g))

/-! ### Fiber lifts and `collapse`-morphism edges in `CAlg(C)^⊗` -/

/-- Lift an edge between fiber vertices over `𝟙 ⟨1⟩` to an edge of `D.fiber`. -/
theorem exists_edge_fiber_of_edgeOver_id {a b : D.fiber _⦋0⦌}
    (e : Edge (D.fiberι.app (op ⦋0⦌) a) (D.fiberι.app (op ⦋0⦌) b))
    (he : EdgeOver D.proj e (𝟙 (FinitePointed.obj 1))) :
    ∃ e' : Edge a b, e'.map D.fiberι = e := by
  have heProj : SSet.yonedaEquiv.symm e.edge ≫ D.proj =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫
        SSet.const (nerveVertex (FinitePointed.obj.{u} 1)) := by
    rw [(symm_edge_comp_eq_nerveEdge_iff e (𝟙 _)).2 he, SSet.comp_const]
    exact (const_nerveVertex_eq_nerveEdge_id (FinitePointed.obj 1)).symm
  let l : (Δ[1] : SSet.{u}) ⟶ D.fiber :=
    pullback.lift (SSet.yonedaEquiv.symm e.edge) (stdSimplex.isTerminalObj₀.from Δ[1]) heProj
  have hl_ι : l ≫ D.fiberι = SSet.yonedaEquiv.symm e.edge := pullback.lift_fst _ _ _
  have hmono : Function.Injective (D.fiberι.app (op ⦋0⦌)) := fun x y hxy ↦
    const_vertex_injective (pullback.hom_ext
      (by rw [SSet.const_comp, SSet.const_comp, hxy])
      (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hsrc : D.fiber.δ 1 (SSet.yonedaEquiv l) = a := by
    apply hmono
    rw [SSet.δ_naturality_apply D.fiberι 1, ← SSet.yonedaEquiv_comp, hl_ι, Equiv.apply_symm_apply]
    exact e.src_eq
  have htgt : D.fiber.δ 0 (SSet.yonedaEquiv l) = b := by
    apply hmono
    rw [SSet.δ_naturality_apply D.fiberι 0, ← SSet.yonedaEquiv_comp, hl_ι, Equiv.apply_symm_apply]
    exact e.tgt_eq
  refine ⟨Edge.mk (SSet.yonedaEquiv l) hsrc htgt, Edge.ext ?_⟩
  change D.fiberι.app (op ⦋1⦌) (SSet.yonedaEquiv l) = e.edge
  rw [← SSet.yonedaEquiv_comp, hl_ι, Equiv.apply_symm_apply]

variable [C.Quasicategory]

/-- From any object `x` of `D.total` over `M` to any `D.fiberι b`, there exists an edge over
`collapse M : M ⟶ ⟨1⟩`. -/
theorem exists_edge_collapse (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p)
    {M : FinitePointed.{u}} {x : D.total _⦋0⦌}
    (hx : D.proj.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) (b : D.fiber _⦋0⦌) :
    ∃ e : Edge x (D.fiberι.app (op ⦋0⦌) b), EdgeOver D.proj e (collapse M) := by
  have hwc := D.isInfinityOperad.isWeaklyContractible_mappingSpaceOver_zero
    (D.isInitial_of_proj_zero hp hp') hx (D.fiberι_proj b)
  obtain ⟨a⟩ := HigherToposTheory.IsWeaklyContractible.nonempty
    ((HigherToposTheory.isWeaklyContractible_iff_shared _).2 hwc)
  refine ⟨rightMappingSpaceVertexEquiv _ _ ((mappingSpaceOver _ _ _ _).ι.app _ a), ?_⟩
  rw [collapse_eq_zero_comp]
  exact mem_mappingSpaceOver_zero.1 a.2

/-- Any two edges in `D.total` from `x` to `D.fiberι b` over `collapse M : M ⟶ ⟨1⟩` represent the
same morphism in `D.total.HomotopyCategory`. -/
theorem homMk_eq_of_edgeOver_collapse (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p)
    {M : FinitePointed.{u}} {x : D.total _⦋0⦌} {b : D.fiber _⦋0⦌}
    {e₁ e₂ : Edge x (D.fiberι.app (op ⦋0⦌) b)}
    (h₁ : EdgeOver D.proj e₁ (collapse M)) (h₂ : EdgeOver D.proj e₂ (collapse M)) :
    homMk e₁ = homMk e₂ := by
  let f₀ := zero_isZero_obj.{u}.from_ M ≫ zero_isZero_obj.{u}.to_ (FinitePointed.obj 1)
  have hwc := D.isInfinityOperad.isWeaklyContractible_mappingSpaceOver_zero
    (D.isInitial_of_proj_zero hp hp') h₁.source (D.fiberι_proj b)
  have hW := (HigherToposTheory.isWeaklyContractible_iff_shared _).2 hwc
  have hbij : Function.Bijective (SSet.mapπ₀ (stdSimplex.isTerminalObj₀.from
      (mappingSpaceOver D.proj x (D.fiberι.app (op ⦋0⦌) b) f₀ : SSet.{u}))) :=
    (isIso_iff_bijective _).1
      (HigherToposTheory.simplicialGeometricWeakEquivalences_invertedBy_components _ hW)
  have hsub : Subsingleton (π₀ (Δ[0] : SSet.{u})) := ⟨fun u v ↦ by
    induction u using π₀.rec with | mk u =>
    induction v using π₀.rec with | mk v =>
    exact congrArg π₀.mk (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))⟩
  let v₁ : (mappingSpaceOver D.proj x (D.fiberι.app (op ⦋0⦌) b) f₀ : SSet.{u}) _⦋0⦌ :=
    ⟨(rightMappingSpaceVertexEquiv _ _).symm e₁, mem_mappingSpaceOver_zero.2 (by
      rw [Equiv.apply_symm_apply]; dsimp only [f₀]; rw [← collapse_eq_zero_comp]; exact h₁)⟩
  let v₂ : (mappingSpaceOver D.proj x (D.fiberι.app (op ⦋0⦌) b) f₀ : SSet.{u}) _⦋0⦌ :=
    ⟨(rightMappingSpaceVertexEquiv _ _).symm e₂, mem_mappingSpaceOver_zero.2 (by
      rw [Equiv.apply_symm_apply]; dsimp only [f₀]; rw [← collapse_eq_zero_comp]; exact h₂)⟩
  have hπ : π₀.mk v₁ = π₀.mk v₂ := hbij.1 (Subsingleton.elim _ _)
  have hι := congrArg (SSet.mapπ₀ (mappingSpaceOver D.proj x (D.fiberι.app (op ⦋0⦌) b) f₀).ι) hπ
  simp only [SSet.mapπ₀_mk, π₀_mk_eq_iff_homMk_eq] at hι
  change homMk (rightMappingSpaceVertexEquiv _ _ v₁.1) =
    homMk (rightMappingSpaceVertexEquiv _ _ v₂.1) at hι
  simpa only [v₁, v₂, Equiv.apply_symm_apply] using hι

end CommutativeAlgebraOperad

end HigherAlgebra.Operad.CommutativeAlgebraCoproducts
