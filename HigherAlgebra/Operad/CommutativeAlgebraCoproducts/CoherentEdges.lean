module

public import HigherAlgebra.Operad.CommutativeAlgebraCoproducts.AlgebraOperad
public import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.Smash
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.InitialObjectDuality
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Coherent edges and evaluation bifunctoriality on `CAlg(C)^⊗`

Let `D : CommutativeAlgebraOperad p` be the symmetric monoidal ∞-category of commutative algebras
in `p : C ⟶ N(Fin∗)`. This module defines the standard pointed-set morphisms (`pointInclusion`,
`zeroEndomorphism`, `diagonal`, `zeroHom`), the vertex and edge operations induced by the
universal evaluation `D.eval` and the coherent functor `D.coherent`, their coCartesian-lift and
bifunctoriality properties, and the existence and homotopy-category uniqueness of zero-morphism
edges in `D.total`.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.FinitePointed HigherAlgebra.Operad
open HigherAlgebra.Operad.SmashPattern HigherAlgebra.Quasicategory Limits MonoidalCategory
open Opposite SSet
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (const_eq_yonedaEquiv_symm_edgeId)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration nerveEdge nerveVertex)
open HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories (IsInitial exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraCoproducts

/-! ### Finite pointed set morphisms and identities -/

/-- The pointed map `⟨1⟩ ⟶ ⟨n⟩` sending the unique ordinary element to `i`. -/
@[expose] def pointInclusion (n : ℕ) (i : ULift.{u} (Fin n)) :
    FinitePointed.obj.{u} 1 ⟶ FinitePointed.obj.{u} n :=
  ⟨Option.map fun _ ↦ i, rfl⟩

/-- The zero endomorphism `⟨1⟩ ⟶ ⟨1⟩` sending every element to the basepoint. -/
@[expose] def zeroEndomorphism : FinitePointed.obj.{u} 1 ⟶ FinitePointed.obj.{u} 1 :=
  ⟨fun _ ↦ none, rfl⟩

/-- The diagonal map `⟨n⟩ ⟶ ⟨n⟩ ∧ ⟨n⟩` sending `i` to `(i, i)`. -/
@[expose] def diagonal (n : ℕ) :
    FinitePointed.obj.{u} n ⟶
      smashFunctor.obj (FinitePointed.obj.{u} n, FinitePointed.obj.{u} n) :=
  ⟨Option.map fun i ↦ smashPair (i, i), rfl⟩

/-- The unique zero morphism from `M` to `N` in `Fin∗`. -/
@[expose] def zeroHom (M N : FinitePointed.{u}) : M ⟶ N :=
  ⟨fun _ ↦ none, rfl⟩

/-- The `i`-th inclusion followed by the `i`-th projection is the identity on `⟨1⟩`. -/
theorem pointInclusion_comp_ρ_self (n : ℕ) (i : ULift.{u} (Fin n)) :
    pointInclusion n i ≫ ρ (FinitePointed.obj n) i = 𝟙 (FinitePointed.obj 1) := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact (pointInclusion n i ≫ ρ (FinitePointed.obj n) i).map_point
  | some j =>
    obtain rfl : j = ⟨0⟩ := ULift.down_injective (Subsingleton.elim _ _)
    change (if some i = some i then some (⟨0⟩ : ULift.{u} (Fin 1)) else none) = some ⟨0⟩
    simp

/-- The `i`-th inclusion followed by a distinct `k`-th projection is the zero endomorphism. -/
theorem pointInclusion_comp_ρ_ne {n : ℕ} {i k : ULift.{u} (Fin n)} (h : i ≠ k) :
    pointInclusion n i ≫ ρ (FinitePointed.obj n) k = zeroEndomorphism := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact (pointInclusion n i ≫ ρ (FinitePointed.obj n) k).map_point
  | some j =>
    change (if some i = some k then some (⟨0⟩ : ULift.{u} (Fin 1)) else none) = none
    simp [h]

/-- The `i`-th inclusion followed by the active fold `allToOne ⟨n⟩` is the identity on `⟨1⟩`. -/
theorem pointInclusion_comp_allToOne (n : ℕ) (i : ULift.{u} (Fin n)) :
    pointInclusion n i ≫ allToOne (FinitePointed.obj n) = 𝟙 (FinitePointed.obj 1) := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact (pointInclusion n i ≫ allToOne (FinitePointed.obj n)).map_point
  | some j =>
    obtain rfl : j = ⟨0⟩ := ULift.down_injective (Subsingleton.elim _ _)
    rfl

/-- The smash product of two inert projections `ρ M i` and `ρ K k` is `ρ (M ∧ K) (i, k)`. -/
theorem smash_ρ_ρ (M K : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity))
    (k : ULift.{u} (Fin K.arity)) :
    smashFunctor.map (CategoryTheory.Prod.mkHom (ρ M i) (ρ K k)) =
      ρ (smashFunctor.obj (M, K)) (smashPair (i, k)) := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact (smashFunctor.map (CategoryTheory.Prod.mkHom (ρ M i) (ρ K k))).map_point
  | some p =>
    obtain ⟨⟨a, b⟩, rfl⟩ := smashPair.surjective p
    change (smashFunctor.map (CategoryTheory.Prod.mkHom (ρ M i) (ρ K k))).toFun
        (some (smashPair (a, b))) =
      if some (smashPair (a, b)) = some (smashPair (i, k)) then
        some (⟨0⟩ : ULift.{u} (Fin 1))
      else none
    rw [smashFunctor_map_pair]
    simp only [ρ_toFun]
    by_cases ha : a = i <;> by_cases hb : b = k
    · subst ha hb
      simp only [↓reduceIte, Option.bind_some, Option.map_some]
      exact congrArg some (ULift.down_injective (Fin.ext (by simp [smashPair, finProdFinEquiv])))
    · simp [ha, hb]; rfl
    · simp [ha, hb]; rfl
    · simp [ha, hb]; rfl

/-- Smashing `𝟙 ⟨1⟩` with `ρ K k` gives `ρ (⟨1⟩ ∧ K) (0, k)`. -/
theorem smash_id_one_ρ (K : FinitePointed.{u}) (k : ULift.{u} (Fin K.arity)) :
    smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 (FinitePointed.obj 1)) (ρ K k)) =
      ρ (smashFunctor.obj (FinitePointed.obj 1, K)) (smashPair (⟨0⟩, k)) := by
  have h1 : 𝟙 (FinitePointed.obj.{u} 1) = ρ (FinitePointed.obj 1) ⟨0⟩ := by
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some j =>
      obtain rfl : j = ⟨0⟩ := ULift.down_injective (Subsingleton.elim _ _)
      rfl
  rw [h1]
  exact smash_ρ_ρ (FinitePointed.obj 1) K ⟨0⟩ k

/-- The diagonal followed by a diagonal inert projection `ρ (i, i)` is `ρ i`. -/
theorem diagonal_comp_ρ_self (n : ℕ) (i : ULift.{u} (Fin n)) :
    diagonal n ≫ ρ (smashFunctor.obj (FinitePointed.obj n, FinitePointed.obj n))
      (smashPair (i, i)) = ρ (FinitePointed.obj n) i := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none =>
    exact (diagonal n ≫ ρ (smashFunctor.obj (FinitePointed.obj n, FinitePointed.obj n))
      (smashPair (i, i))).map_point
  | some j =>
    change (if some (smashPair (j, j)) = some (smashPair (i, i)) then
        some (⟨0⟩ : ULift.{u} (Fin 1)) else none) =
      if some j = some i then some (⟨0⟩ : ULift.{u} (Fin 1)) else none
    by_cases h : j = i
    · subst h; simp
    · have hne : smashPair (j, j) ≠ smashPair (i, i) := fun hc ↦
        h (congrArg Prod.fst (smashPair.injective hc))
      simp [h, hne]

/-- The diagonal followed by an off-diagonal inert projection `ρ (i, k)` is `ρ k ≫ zero`. -/
theorem diagonal_comp_ρ_ne {n : ℕ} {i k : ULift.{u} (Fin n)} (h : i ≠ k) :
    diagonal n ≫ ρ (smashFunctor.obj (FinitePointed.obj n, FinitePointed.obj n))
      (smashPair (i, k)) = ρ (FinitePointed.obj n) k ≫ zeroEndomorphism := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none =>
    exact (diagonal n ≫ ρ (smashFunctor.obj (FinitePointed.obj n, FinitePointed.obj n))
      (smashPair (i, k))).map_point.trans
      (ρ (FinitePointed.obj n) k ≫ zeroEndomorphism).map_point.symm
  | some j =>
    have hne : smashPair (j, j) ≠ smashPair (i, k) := fun hc ↦ by
      have hp := smashPair.injective hc
      exact h ((congrArg Prod.fst hp).symm.trans (congrArg Prod.snd hp))
    change (if some (smashPair (j, j)) = some (smashPair (i, k)) then
        some (⟨0⟩ : ULift.{u} (Fin 1)) else none) = none
    simp [hne]

/-- The left unit equality `⟨1⟩ ∧ M = M` sends `(0, j)` to `j`. -/
theorem eqToHom_smash_left_pair (M : FinitePointed.{u}) (j : ULift.{u} (Fin M.arity)) :
    (eqToHom (smash_obj_one_left M)).toFun
      (some (smashPair (m := (FinitePointed.obj.{u} 1).arity) (n := M.arity) (⟨0⟩, j))) =
      some j := by
  have h := eqToHom_toFun_some (smash_obj_one_left M)
    (smashPair (m := (FinitePointed.obj.{u} 1).arity) (n := M.arity) (⟨0⟩, j))
  refine h.trans (congrArg some (ULift.down_injective (Fin.ext ?_)))
  change (finProdFinEquiv ((0 : Fin 1), j.down)).val = j.down.val
  simp [finProdFinEquiv]

/-- The right unit equality `M ∧ ⟨1⟩ = M` sends `(i, 0)` to `i`. -/
theorem eqToHom_smash_right_pair (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    (eqToHom (smash_obj_one_right M)).toFun
      (some (smashPair (m := M.arity) (n := (FinitePointed.obj.{u} 1).arity) (i, ⟨0⟩))) =
      some i := by
  have h := eqToHom_toFun_some (smash_obj_one_right M)
    (smashPair (m := M.arity) (n := (FinitePointed.obj.{u} 1).arity) (i, ⟨0⟩))
  refine h.trans (congrArg some (ULift.down_injective (Fin.ext ?_)))
  change (finProdFinEquiv (i.down, (0 : Fin 1))).val = i.down.val
  simp [finProdFinEquiv]

/-- Composing `ρ M i` with `zeroEndomorphism` yields `zeroHom M ⟨1⟩`. -/
theorem ρ_comp_zeroEndomorphism (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    ρ M i ≫ zeroEndomorphism = zeroHom M (FinitePointed.obj 1) := by
  apply Pointed.Hom.ext
  funext x
  rfl

private theorem zeroHom_eq_comp_zero (M N : FinitePointed.{u}) :
    zeroHom M N = zeroHom M (FinitePointed.obj 0) ≫ zeroHom (FinitePointed.obj 0) N := by
  apply Pointed.Hom.ext
  funext x
  rfl

private theorem zeroHom_obj_zero_one :
    zeroHom (FinitePointed.obj.{u} 0) (FinitePointed.obj 1) = allToOne (FinitePointed.obj 0) :=
  zero_isZero_obj.isInitial.hom_ext _ _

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
    (hp' : IsCocartesianFibration p) (a : D.fiber _⦋0⦌) {K : FinitePointed.{u}}
    (g : K ⟶ FinitePointed.obj 1) (hg : IsInert g) :
    IsCocartesianLift D.proj (D.coherentEdgeToFiber a g) g := by
  refine ⟨D.coherentEdgeToFiber_over a g, ?_⟩
  change IsCocartesianEdge D.proj (SSet.yonedaEquiv.symm (D.coherentEdge a g).edge)
  rw [D.coherentEdge_symm_edge]
  have hβ : IsInertEdge (𝟙 FinitePointed.nerve.{u}) (nerveEdge g) :=
    ⟨⟨K, FinitePointed.obj 1, g, Category.comp_id _, hg⟩, isCocartesianEdge_id_finitePointed _⟩
  exact (D.isInertEdge_coherent hp hp' a (nerveEdge g) hβ).2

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
    SSet.const_comp, const_eq_yonedaEquiv_symm_edgeId]

/-- An inert edge `e` of `D.total` and an inert morphism `g : K ⟶ ⟨1⟩` produce a `p`-coCartesian
edge `D.evalEdgeToOne e g`. -/
theorem evalEdgeToOne_isCocartesianLift [C.Quasicategory] (hp : IsInfinityOperad p)
    (hp' : IsCocartesianFibration p) {x y : D.total _⦋0⦌} {e : Edge x y}
    {M M' K : FinitePointed.{u}} {f : M ⟶ M'} (hf : IsInert f)
    (he : IsCocartesianLift D.proj e f) (g : K ⟶ FinitePointed.obj 1) (hg : IsInert g) :
    IsCocartesianLift p (D.evalEdgeToOne e g)
      (smashFunctor.map (CategoryTheory.Prod.mkHom f g)) := by
  refine ⟨D.evalEdge_over he.1 g, ?_⟩
  change IsCocartesianEdge p (SSet.yonedaEquiv.symm (D.evalEdge e g).edge)
  rw [D.evalEdge_symm_edge]
  have hBif := D.universal.isOperadBifunctor isInfinityOperad_id isInfinityOperad_id hp
    isOperadBifunctor_baseMap_smash (isOperadFibration_of_isCocartesianFibration hp')
  have hα : IsInertEdge (D.proj ≫ 𝟙 FinitePointed.nerve.{u}) (SSet.yonedaEquiv.symm e.edge) := by
    rw [Category.comp_id]
    exact isInertEdge_iff.2 ⟨M, M', f, hf, he⟩
  have hβ : IsInertEdge (𝟙 FinitePointed.nerve.{u}) (nerveEdge g) :=
    ⟨⟨K, FinitePointed.obj 1, g, Category.comp_id _, hg⟩, isCocartesianEdge_id_finitePointed _⟩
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
  have hconst : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ D.total) =
      SSet.yonedaEquiv.symm (Edge.id x).edge := const_eq_yonedaEquiv_symm_edgeId x
  refine Edge.CompStruct.mk (SSet.yonedaEquiv τ) ?_ ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    rw [← Category.assoc, comp_lift, SSet.comp_const, hconst]
    congr 3
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_nerveEdge]
    exact nerve.δ₂_mk₂_eq g₁ g₂
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    rw [← Category.assoc, comp_lift, SSet.comp_const, hconst]
    congr 3
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    rw [← Category.assoc, comp_lift, SSet.comp_const, hconst]
    congr 3
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_nerveEdge]
    exact nerve.δ₁_mk₂_eq g₁ g₂

/-- `D.evalEdge (Edge.id x) (𝟙 K)` is the degenerate edge at `D.evalVertex x K`. -/
theorem evalEdge_id_id (x : D.total _⦋0⦌) (K : FinitePointed.{u}) :
    D.evalEdge (Edge.id x) (𝟙 K) = Edge.id (D.evalVertex x K) := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [D.evalEdge_symm_edge, ← const_eq_yonedaEquiv_symm_edgeId,
    ← const_eq_yonedaEquiv_symm_edgeId, ← const_nerveVertex_eq_nerveEdge_id K]
  have h1 : (SSet.const (D.evalVertex x K) : (Δ[1] : SSet.{u}) ⟶ C) =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫
        (lift (SSet.const x) (SSet.const (nerveVertex K)) ≫ D.eval) := by
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1])]
    congr 1
    unfold evalVertex
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [h1, ← Category.assoc]
  congr 1

/-- Upper-right bifunctoriality triangle `D.eval(e, 𝟙 K) ≫ D.eval(id y, g) ~ D.eval(e, g)`. -/
noncomputable def evalEdge_bifunctor_compStruct_left {x y : D.total _⦋0⦌} (e : Edge x y)
    {K K' : FinitePointed.{u}} (g : K ⟶ K') :
    Edge.CompStruct (D.evalEdge e (𝟙 K)) (D.evalEdge (Edge.id y) g) (D.evalEdge e g) := by
  let eMap : (Δ[1] : SSet.{u}) ⟶ D.total := SSet.yonedaEquiv.symm e.edge
  let gMap : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := nerveEdge g
  let sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C := (eMap ⊗ₘ gMap) ≫ D.eval
  let f₁ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.σ 1) (stdSimplex.σ 0)
  have he₀ : stdSimplex.δ (0 : Fin 2) ≫ eMap = SSet.const y := by
    rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hg₁ : stdSimplex.δ (1 : Fin 2) ≫ gMap = SSet.const (nerveVertex K) := δ_one_nerveEdge g
  have hconst_y : (SSet.const y : (Δ[1] : SSet.{u}) ⟶ D.total) =
      SSet.yonedaEquiv.symm (Edge.id y).edge := const_eq_yonedaEquiv_symm_edgeId y
  refine Edge.CompStruct.mk (SSet.yonedaEquiv (f₁ ≫ sq)) ?_ ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have h : stdSimplex.δ (2 : Fin 3) ≫ f₁ =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [f₁, Category.assoc, lift_fst, stdSimplex_δ_comp_σ, ← stdSimplex.map_id]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
      · simp only [f₁, Category.assoc, lift_snd, stdSimplex_δ_comp_σ, stdSimplex_const_eq_map]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
    rw [h]; dsimp only [sq]
    rw [← Category.assoc, lift_map, Category.id_comp, const_endpoint_comp_edge gMap 0,
      show (0 : Fin 2).rev = 1 from rfl, hg₁, SSet.yonedaEquiv_const,
      const_nerveVertex_eq_nerveEdge_id K]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have h : stdSimplex.δ (0 : Fin 3) ≫ f₁ =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [f₁, Category.assoc, lift_fst, stdSimplex_δ_comp_σ, stdSimplex_const_eq_map]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
      · simp only [f₁, Category.assoc, lift_snd, stdSimplex_δ_comp_σ, ← stdSimplex.map_id]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
    rw [h]; dsimp only [sq]
    rw [← Category.assoc, lift_map, Category.id_comp, const_endpoint_comp_edge eMap 1,
      show (1 : Fin 2).rev = 0 from rfl, he₀, SSet.yonedaEquiv_const, hconst_y]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have h : stdSimplex.δ (1 : Fin 3) ≫ f₁ = lift (𝟙 _) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [f₁, Category.assoc, lift_fst, stdSimplex_δ_comp_σ, ← stdSimplex.map_id]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
      · simp only [f₁, Category.assoc, lift_snd, stdSimplex_δ_comp_σ, ← stdSimplex.map_id]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
    rw [h]; dsimp only [sq]
    rw [← Category.assoc, lift_map, Category.id_comp, Category.id_comp]
    rfl

/-- Lower-left bifunctoriality triangle `D.eval(id x, g) ≫ D.eval(e, 𝟙 K') ~ D.eval(e, g)`. -/
noncomputable def evalEdge_bifunctor_compStruct_right {x y : D.total _⦋0⦌} (e : Edge x y)
    {K K' : FinitePointed.{u}} (g : K ⟶ K') :
    Edge.CompStruct (D.evalEdge (Edge.id x) g) (D.evalEdge e (𝟙 K')) (D.evalEdge e g) := by
  let eMap : (Δ[1] : SSet.{u}) ⟶ D.total := SSet.yonedaEquiv.symm e.edge
  let gMap : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := nerveEdge g
  let sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C := (eMap ⊗ₘ gMap) ≫ D.eval
  let f₀ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.σ 0) (stdSimplex.σ 1)
  have he₁ : stdSimplex.δ (1 : Fin 2) ≫ eMap = SSet.const x := by
    rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hg₀ : stdSimplex.δ (0 : Fin 2) ≫ gMap = SSet.const (nerveVertex K') := δ_zero_nerveEdge g
  have hconst_x : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ D.total) =
      SSet.yonedaEquiv.symm (Edge.id x).edge := const_eq_yonedaEquiv_symm_edgeId x
  refine Edge.CompStruct.mk (SSet.yonedaEquiv (f₀ ≫ sq)) ?_ ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have h : stdSimplex.δ (2 : Fin 3) ≫ f₀ =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [f₀, Category.assoc, lift_fst, stdSimplex_δ_comp_σ, stdSimplex_const_eq_map]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
      · simp only [f₀, Category.assoc, lift_snd, stdSimplex_δ_comp_σ, ← stdSimplex.map_id]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
    rw [h]; dsimp only [sq]
    rw [← Category.assoc, lift_map, Category.id_comp, const_endpoint_comp_edge eMap 0,
      show (0 : Fin 2).rev = 1 from rfl, he₁, SSet.yonedaEquiv_const, hconst_x]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have h : stdSimplex.δ (0 : Fin 3) ≫ f₀ =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [f₀, Category.assoc, lift_fst, stdSimplex_δ_comp_σ, ← stdSimplex.map_id]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
      · simp only [f₀, Category.assoc, lift_snd, stdSimplex_δ_comp_σ, stdSimplex_const_eq_map]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
    rw [h]; dsimp only [sq]
    rw [← Category.assoc, lift_map, Category.id_comp, const_endpoint_comp_edge gMap 1,
      show (1 : Fin 2).rev = 0 from rfl, hg₀, SSet.yonedaEquiv_const,
      const_nerveVertex_eq_nerveEdge_id K']
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have h : stdSimplex.δ (1 : Fin 3) ≫ f₀ = lift (𝟙 _) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [f₀, Category.assoc, lift_fst, stdSimplex_δ_comp_σ, ← stdSimplex.map_id]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
      · simp only [f₀, Category.assoc, lift_snd, stdSimplex_δ_comp_σ, ← stdSimplex.map_id]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
    rw [h]; dsimp only [sq]
    rw [← Category.assoc, lift_map, Category.id_comp, Category.id_comp]
    rfl

/-! ### Fiber lifts and zero-morphism edges in `CAlg(C)^⊗` -/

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

/-- Every object of `D.total` over `M` has a `D.proj`-coCartesian lift of the zero morphism
`M ⟶ ⟨1⟩` whose target is an initial object of `D.fiber`. -/
private theorem exists_cocartesian_zero_to_initial (hp : IsInfinityOperad p)
    (hp' : IsCocartesianFibration p) {M : FinitePointed.{u}} {x : D.total _⦋0⦌}
    (hx : D.proj.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
    ∃ (u₀ : D.fiber _⦋0⦌) (c : Edge x (D.fiberι.app (op ⦋0⦌) u₀)),
      IsInitial D.fiber u₀ ∧ IsCocartesianLift D.proj c (zeroHom M (FinitePointed.obj 1)) := by
  have : InnerFibration D.proj :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory D.proj).2 inferInstance
  obtain ⟨z₀, c₁, hc₁⟩ := exists_cocartesian_edge D.isCocartesianFibration
    (nerve.edgeMk (zeroHom M (FinitePointed.obj 0))) hx
  have hc₁Over : EdgeOver D.proj c₁ (zeroHom M (FinitePointed.obj 0)) := hc₁.1
  obtain ⟨w, c₂, hc₂⟩ := exists_cocartesian_edge D.isCocartesianFibration
    (nerve.edgeMk (allToOne (FinitePointed.obj 0))) hc₁Over.target
  have hc₂Over : EdgeOver D.proj c₂ (allToOne (FinitePointed.obj 0)) := hc₂.1
  obtain ⟨u₀, hu₀Eq⟩ := exists_nerveFiber_vertex (p := D.proj) hc₂Over.target
  subst hu₀Eq
  have hu₀ : IsInitial D.fiber u₀ := D.isInitial_of_isCocartesianEdge_unit hp hp' c₂ hc₂Over hc₂.2
  obtain ⟨c, ⟨τ⟩⟩ := exists_compStruct c₁ c₂
  have hcOver : EdgeOver D.proj c (zeroHom M (FinitePointed.obj 1)) := by
    have hcomp := hc₁Over.comp τ hc₂Over
    rwa [← zeroHom_obj_zero_one, ← zeroHom_eq_comp_zero] at hcomp
  have hcCocart : IsCocartesianEdge D.proj (SSet.yonedaEquiv.symm c.edge) :=
    (isCocartesianEdge_iff_of_compStruct τ hc₁.2).1 hc₂.2
  exact ⟨u₀, c, hu₀, hcOver, hcCocart⟩

/-- From any object `x` of `D.total` over `M` to any `D.fiberι b`, there exists an edge over the
zero morphism `M ⟶ ⟨1⟩`. -/
theorem exists_edge_zeroHom (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p)
    {M : FinitePointed.{u}} {x : D.total _⦋0⦌}
    (hx : D.proj.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) (b : D.fiber _⦋0⦌) :
    ∃ e : Edge x (D.fiberι.app (op ⦋0⦌) b),
      EdgeOver D.proj e (zeroHom M (FinitePointed.obj 1)) := by
  have : D.fiber.Quasicategory := D.fiber_quasicategory
  obtain ⟨u₀, c, hu₀, hc⟩ := D.exists_cocartesian_zero_to_initial hp hp' hx
  obtain ⟨t⟩ := ((HigherToposTheory.SimplicialMap.isHInitial_iff_isInitial u₀).2
    hu₀).isInitial_homotopyCategory
  obtain ⟨g₀, -⟩ := exists_edge_of_homotopyCategory_hom (t.to (HomotopyCategory.mk b))
  let g : Edge u₀ b := Edge.mk g₀.edge g₀.src_eq g₀.tgt_eq
  have hgOver : EdgeOver D.proj (g.map D.fiberι) (𝟙 (FinitePointed.obj 1)) := by
    rw [← symm_edge_comp_eq_nerveEdge_iff]
    change SSet.yonedaEquiv.symm (D.fiberι.app (op ⦋1⦌) g.edge) ≫ D.proj = _
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc]
    let c1 : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
      SSet.const (nerveVertex (FinitePointed.obj.{u} 1))
    have hproj : D.fiberι ≫ D.proj = stdSimplex.isTerminalObj₀.from D.fiber ≫ c1 :=
      (pullback.condition (f := D.proj) (g := c1)).trans (by
        congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hproj, ← Category.assoc, SSet.comp_const]
    exact const_nerveVertex_eq_nerveEdge_id (FinitePointed.obj 1)
  obtain ⟨e, ⟨τ⟩⟩ := exists_compStruct c (g.map D.fiberι)
  exact ⟨e, by simpa using hc.1.comp τ hgOver⟩

/-- Any two edges in `D.total` from `x` to `D.fiberι b` over the zero morphism `M ⟶ ⟨1⟩` represent
the same morphism in `D.total.HomotopyCategory`. -/
theorem homMk_eq_of_edgeOver_zeroHom (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p)
    {M : FinitePointed.{u}} {x : D.total _⦋0⦌} {b : D.fiber _⦋0⦌}
    {e₁ e₂ : Edge x (D.fiberι.app (op ⦋0⦌) b)}
    (h₁ : EdgeOver D.proj e₁ (zeroHom M (FinitePointed.obj 1)))
    (h₂ : EdgeOver D.proj e₂ (zeroHom M (FinitePointed.obj 1))) :
    homMk e₁ = homMk e₂ := by
  have : InnerFibration D.proj :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory D.proj).2 inferInstance
  have : D.fiber.Quasicategory := D.fiber_quasicategory
  obtain ⟨u₀, c, hu₀, hc⟩ := D.exists_cocartesian_zero_to_initial hp hp' h₁.source
  obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff (zeroHom M (FinitePointed.obj 1))
    (𝟙 (FinitePointed.obj 1)) (zeroHom M (FinitePointed.obj 1))).2 (Category.comp_id _)
  obtain ⟨g₁, hg₁, ⟨τ₁⟩⟩ := exists_edge_of_compStruct hc.2 e₁ σ hc.1 h₁
  obtain ⟨g₂, hg₂, ⟨τ₂⟩⟩ := exists_edge_of_compStruct hc.2 e₂ σ hc.1 h₂
  obtain ⟨g₁', rfl⟩ := D.exists_edge_fiber_of_edgeOver_id g₁ hg₁
  obtain ⟨g₂', rfl⟩ := D.exists_edge_fiber_of_edgeOver_id g₂ hg₂
  obtain ⟨t⟩ := ((HigherToposTheory.SimplicialMap.isHInitial_iff_isInitial u₀).2
    hu₀).isInitial_homotopyCategory
  have htotal : homMk (g₁'.map D.fiberι) = homMk (g₂'.map D.fiberι) :=
    congrArg (SSet.mapHomotopyCategory D.fiberι).map (t.hom_ext (homMk g₁') (homMk g₂'))
  rw [← homMk_comp_homMk τ₁, ← homMk_comp_homMk τ₂, htotal]

end CommutativeAlgebraOperad

end HigherAlgebra.Operad.CommutativeAlgebraCoproducts
