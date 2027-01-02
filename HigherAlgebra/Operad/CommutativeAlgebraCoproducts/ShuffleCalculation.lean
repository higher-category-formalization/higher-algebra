module

public import HigherAlgebra.Operad.CommutativeAlgebraCoproducts.CoherentEdges
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.Smash
import HigherAlgebra.FinitePointed.SmashLaws
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Shuffle calculation for commutative algebra coproducts

Let `D : CommutativeAlgebraOperad p` be the symmetric monoidal ∞-category of commutative algebras
in a symmetric monoidal ∞-category `p : C ⟶ N(Fin∗)`, with underlying ∞-category `E = D.fiber`
and coherent algebra functor `L = D.coherent : E ⊗ N(Fin∗) ⟶ D.total`.

Given `n : ℕ` and objects `a : ULift (Fin n) → E _⦋0⦌`, we construct a `CoproductSetup n a`:
an object `Y` over `⟨n⟩` with inert projections `r i : Y ⟶ D.fiberι (a i)`, a coCartesian lift
`q : Y ⟶ D.fiberι P` of `allToOne ⟨n⟩`, lifts `uTilde i` of `inclusion ⟨n⟩ i`, coproduct legs
`fiberLeg i : a i ⟶ P`, and a map `alpha : Y ⟶ L(P, ⟨n⟩)` over `𝟙 ⟨n⟩`. The theorem
`exists_coproductSetup` proves via the diagonal map `⟨n⟩ ⟶ ⟨n⟩ ∧ ⟨n⟩` and the universal
evaluation `D.eval` that `h = alpha ≫ L(P, allToOne ⟨n⟩)` is `D.proj`-coCartesian.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.FinitePointed HigherAlgebra.Operad
open HigherAlgebra.Quasicategories (yonedaEquiv_symm_edge_map)
open HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraCoproducts

namespace CommutativeAlgebraOperad

variable {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}} (D : CommutativeAlgebraOperad p)

/-- The data and coherence relations for the coproduct candidate `P` of a finite family
`a : ULift (Fin n) → D.fiber _⦋0⦌`, including the coCartesian comparison edge `h : Y ⟶ D.fiberι P`
factoring through `D.coherent(P, ⟨n⟩)`. -/
structure CoproductSetup (n : ℕ) (a : ULift.{u} (Fin n) → D.fiber _⦋0⦌) where
  /-- The object of `CAlg(C)^⊗` over `⟨n⟩` representing the tuple `a`. -/
  Y : D.total _⦋0⦌
  /-- `Y` lies over `⟨n⟩`. -/
  Y_proj : D.proj.app (op ⦋0⦌) Y = ComposableArrows.mk₀ (FinitePointed.obj n)
  /-- Inert projections `Y ⟶ D.fiberι (a i)` over `ρ ⟨n⟩ i`. -/
  r : ∀ i, Edge Y (D.fiberι.app (op ⦋0⦌) (a i))
  /-- Each `r i` is a coCartesian lift of `ρ ⟨n⟩ i`. -/
  r_cocart : ∀ i, IsCocartesianLift D.proj (r i) (ρ (FinitePointed.obj n) i)
  /-- The coproduct candidate `P` in `D.fiber`. -/
  P : D.fiber _⦋0⦌
  /-- CoCartesian lift `Y ⟶ D.fiberι P` of `allToOne ⟨n⟩`. -/
  q : Edge Y (D.fiberι.app (op ⦋0⦌) P)
  /-- `q` is a coCartesian lift of `allToOne ⟨n⟩`. -/
  q_cocart : IsCocartesianLift D.proj q (allToOne (FinitePointed.obj n))
  /-- Lifts `D.fiberι (a i) ⟶ Y` of `inclusion ⟨n⟩ i`. -/
  uTilde : ∀ i, Edge (D.fiberι.app (op ⦋0⦌) (a i)) Y
  /-- Each `uTilde i` lies over `inclusion ⟨n⟩ i`. -/
  uTilde_over : ∀ i, EdgeOver D.proj (uTilde i) (inclusion (FinitePointed.obj n) i)
  /-- `uTilde i ≫ r i` is the identity in the homotopy category. -/
  uTilde_r_self : ∀ i, Nonempty (Edge.CompStruct (uTilde i) (r i)
    (Edge.id (D.fiberι.app (op ⦋0⦌) (a i))))
  /-- Composite legs `D.fiberι (a i) ⟶ D.fiberι P` over `𝟙 ⟨1⟩`. -/
  leg : ∀ i, Edge (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) P)
  /-- Witness that `leg i` is a composite of `uTilde i` and `q`. -/
  leg_comp : ∀ i, Nonempty (Edge.CompStruct (uTilde i) q (leg i))
  /-- Each `leg i` lies over `𝟙 ⟨1⟩`. -/
  leg_over : ∀ i, EdgeOver D.proj (leg i) (𝟙 (FinitePointed.obj 1))
  /-- The coproduct legs in `D.fiber`. -/
  fiberLeg : ∀ i, Edge (a i) P
  /-- `fiberLeg i` maps to `leg i` under `D.fiberι`. -/
  fiberLeg_map : ∀ i, (fiberLeg i).map D.fiberι = leg i
  /-- Comparison edge `Y ⟶ D.coherent(P, ⟨n⟩)` over `𝟙 ⟨n⟩`. -/
  alpha : Edge Y (D.coherentVertex P (FinitePointed.obj n))
  /-- `alpha` lies over `𝟙 ⟨n⟩`. -/
  alpha_over : EdgeOver D.proj alpha (𝟙 (FinitePointed.obj n))
  /-- Inert components of `alpha` match `r i ≫ leg i`. -/
  alpha_ρ : ∀ i, homMk alpha ≫ homMk (D.coherentEdgeToFiber P (ρ (FinitePointed.obj n) i)) =
    homMk (r i) ≫ homMk (leg i)
  /-- Composite edge `h = alpha ≫ D.coherent(P, allToOne ⟨n⟩)`. -/
  h : Edge Y (D.fiberι.app (op ⦋0⦌) P)
  /-- Witness that `h` is a composite of `alpha` and `D.coherent(P, allToOne ⟨n⟩)`. -/
  h_comp : Nonempty (Edge.CompStruct alpha
    (D.coherentEdgeToFiber P (allToOne (FinitePointed.obj n))) h)
  /-- `h` is a `D.proj`-coCartesian lift of `allToOne ⟨n⟩`. -/
  h_cocart : IsCocartesianLift D.proj h (allToOne (FinitePointed.obj n))

/-! ### Finite pointed set helpers for the diagonal calculation -/

private def diagonal (n : ℕ) :
    FinitePointed.obj.{u} n ⟶
      smashFunctor.obj (FinitePointed.obj.{u} n, FinitePointed.obj.{u} n) :=
  ⟨Option.map fun i ↦ smashPair (i, i), rfl⟩

private theorem smash_obj_one_left (M : FinitePointed.{u}) :
    smashFunctor.obj (FinitePointed.obj 1, M) = M :=
  congrArg (fun F : FinitePointed.{u} ⥤ FinitePointed.{u} ↦ F.obj M) smashFunctor_strict.2.1

private theorem smash_obj_one_right (M : FinitePointed.{u}) :
    smashFunctor.obj (M, FinitePointed.obj 1) = M :=
  congrArg (fun F : FinitePointed.{u} ⥤ FinitePointed.{u} ↦ F.obj M) smashFunctor_strict.2.2

private theorem smash_ρ_ρ (M K : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity))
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

private theorem smash_id_one_ρ (K : FinitePointed.{u}) (k : ULift.{u} (Fin K.arity)) :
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

private theorem diagonal_comp_ρ_self (n : ℕ) (i : ULift.{u} (Fin n)) :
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

private theorem diagonal_comp_ρ_ne {n : ℕ} {i k : ULift.{u} (Fin n)} (h : i ≠ k) :
    diagonal n ≫ ρ (smashFunctor.obj (FinitePointed.obj n, FinitePointed.obj n))
      (smashPair (i, k)) = ρ (FinitePointed.obj n) k ≫ collapse (FinitePointed.obj 1) := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none =>
    exact (diagonal n ≫ ρ (smashFunctor.obj (FinitePointed.obj n, FinitePointed.obj n))
      (smashPair (i, k))).map_point.trans
      (ρ (FinitePointed.obj n) k ≫ collapse (FinitePointed.obj 1)).map_point.symm
  | some j =>
    have hne : smashPair (j, j) ≠ smashPair (i, k) := fun hc ↦ by
      have hp := smashPair.injective hc
      exact h ((congrArg Prod.fst hp).symm.trans (congrArg Prod.snd hp))
    change (if some (smashPair (j, j)) = some (smashPair (i, k)) then
        some (⟨0⟩ : ULift.{u} (Fin 1)) else none) = none
    simp [hne]

private theorem eqToHom_toFun_some {M N : FinitePointed.{u}} (e : M = N)
    (x : ULift.{u} (Fin M.arity)) :
    (eqToHom e).toFun (some x) = some ⟨x.down.cast (congrArg FinitePointed.arity e)⟩ := by
  subst e
  rfl

private theorem eqToHom_smash_left_pair (M : FinitePointed.{u}) (j : ULift.{u} (Fin M.arity)) :
    (eqToHom (smash_obj_one_left M)).toFun
      (some (smashPair (m := (FinitePointed.obj.{u} 1).arity) (n := M.arity) (⟨0⟩, j))) =
      some j := by
  refine (eqToHom_toFun_some (smash_obj_one_left M) _).trans
    (congrArg some (ULift.down_injective (Fin.ext ?_)))
  change (finProdFinEquiv ((0 : Fin 1), j.down)).val = j.down.val
  simp [finProdFinEquiv]

private theorem eqToHom_smash_right_pair (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    (eqToHom (smash_obj_one_right M)).toFun
      (some (smashPair (m := M.arity) (n := (FinitePointed.obj.{u} 1).arity) (i, ⟨0⟩))) =
      some i := by
  refine (eqToHom_toFun_some (smash_obj_one_right M) _).trans
    (congrArg some (ULift.down_injective (Fin.ext ?_)))
  change (finProdFinEquiv (i.down, (0 : Fin 1))).val = i.down.val
  simp [finProdFinEquiv]

/-! ### Helper lemmas for the shuffle calculation -/

private theorem homMk_eq_of_edge_eq {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    {e₁ e₂ : Edge x y} (h : e₁.edge = e₂.edge) : homMk e₁ = homMk e₂ := by
  cases Edge.ext h
  rfl

private theorem homMk_comp_of_edge_eq {X : SSet.{u}} [X.Quasicategory]
    {x y z x' y' z' : X _⦋0⦌}
    {e₁ : Edge x y} {e₂ : Edge y z} {e₃ : Edge x z}
    {f₁ : Edge x' y'} {f₂ : Edge y' z'} {f₃ : Edge x' z'}
    (τ : Edge.CompStruct e₁ e₂ e₃)
    (hx : x = x') (hy : y = y') (hz : z = z')
    (h₁ : e₁.edge = f₁.edge) (h₂ : e₂.edge = f₂.edge) (h₃ : e₃.edge = f₃.edge) :
    homMk f₁ ≫ homMk f₂ = homMk f₃ := by
  subst hx hy hz
  cases Edge.ext h₁
  cases Edge.ext h₂
  cases Edge.ext h₃
  exact homMk_comp_homMk τ

private theorem evalOne_proj (x : D.total _⦋0⦌) {M : FinitePointed.{u}}
    (hx : D.proj.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
    p.app (op ⦋0⦌) (D.evalOne.app (op ⦋0⦌) x) = ComposableArrows.mk₀ M :=
  (ConcreteCategory.congr_hom (congr_app D.evalOne_comp (op ⦋0⦌)) x).trans hx

private theorem edgeOver_map_evalOne {x y : D.total _⦋0⦌} {e : Edge x y}
    {M M' : FinitePointed.{u}} {f : M ⟶ M'} (he : EdgeOver D.proj e f) :
    EdgeOver p (e.map D.evalOne) f := by
  have he' : D.proj.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f := he
  exact (ConcreteCategory.congr_hom (congr_app D.evalOne_comp (op ⦋1⦌)) e.edge).trans he'

private theorem edgeOver_transport_tgt {x y : C _⦋0⦌} {e : Edge x y}
    {M N N' : FinitePointed.{u}} {f : M ⟶ N} {g : M ⟶ N'}
    (he : EdgeOver p e f) (hN : N = N') (hfg : f ≫ eqToHom hN = g) :
    EdgeOver p e g := by
  refine he.trans (ComposableArrows.ext₁ rfl hN ?_)
  simp only [eqToHom_refl, Category.id_comp]
  have h := congrArg (· ≫ eqToHom hN.symm) hfg
  rwa [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h

variable [C.Quasicategory]

private theorem comp_eval_left {x y : D.total _⦋0⦌} (e : Edge x y) {K : FinitePointed.{u}}
    (g : K ⟶ FinitePointed.obj 1) :
    homMk (D.evalEdge e (𝟙 K)) ≫ homMk (D.evalEdgeToOne (Edge.id y) g) =
      homMk (D.evalEdgeToOne e g) :=
  homMk_comp_of_edge_eq (D.evalEdge_bifunctor_compStruct_left e g)
    rfl rfl (D.evalVertex_one y) rfl rfl rfl

private theorem comp_eval_right {x y : D.total _⦋0⦌} (e : Edge x y) {K : FinitePointed.{u}}
    (g : K ⟶ FinitePointed.obj 1) :
    homMk (D.evalEdgeToOne (Edge.id x) g) ≫ homMk (e.map D.evalOne) =
      homMk (D.evalEdgeToOne e g) :=
  homMk_comp_of_edge_eq (D.evalEdge_bifunctor_compStruct_right e g)
    rfl (D.evalVertex_one x) (D.evalVertex_one y) rfl (D.evalEdge_one_eq_map_evalOne e) rfl

private theorem comp_eval_id_toOne (x : D.total _⦋0⦌) {K : FinitePointed.{u}}
    (g₁ : FinitePointed.obj 1 ⟶ K) (g₂ : K ⟶ FinitePointed.obj 1) :
    homMk (D.evalEdgeFromOne (Edge.id x) g₁) ≫ homMk (D.evalEdgeToOne (Edge.id x) g₂) =
      homMk (Edge.mk (D.evalEdge (Edge.id x) (g₁ ≫ g₂)).edge
        ((D.evalEdge (Edge.id x) (g₁ ≫ g₂)).src_eq.trans (D.evalVertex_one x))
        ((D.evalEdge (Edge.id x) (g₁ ≫ g₂)).tgt_eq.trans (D.evalVertex_one x))) :=
  homMk_comp_of_edge_eq (D.evalEdge_id_compStruct x g₁ g₂)
    (D.evalVertex_one x) rfl (D.evalVertex_one x) rfl rfl rfl

omit [C.Quasicategory] in
/-- Construct the lift `uTilde i : D.fiberι (a i) ⟶ Y` of `inclusion ⟨n⟩ i` whose inert
projections are `id` at `i` and `z0 i k` at `k ≠ i`. -/
private theorem exists_inclusion_lift {n : ℕ} {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌}
    {Y : D.total _⦋0⦌} (hY : D.proj.app (op ⦋0⦌) Y = ComposableArrows.mk₀ (FinitePointed.obj n))
    {r : ∀ k, Edge Y (D.fiberι.app (op ⦋0⦌) (a k))}
    (hr : ∀ k, IsCocartesianLift D.proj (r k) (ρ (FinitePointed.obj n) k))
    {z0 : ∀ i k, Edge (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) (a k))}
    (hz0 : ∀ i k, EdgeOver D.proj (z0 i k) (collapse (FinitePointed.obj 1)))
    (i : ULift.{u} (Fin n)) :
    ∃ u : Edge (D.fiberι.app (op ⦋0⦌) (a i)) Y,
      EdgeOver D.proj u (inclusion (FinitePointed.obj n) i) ∧
      Nonempty (Edge.CompStruct u (r i) (Edge.id (D.fiberι.app (op ⦋0⦌) (a i)))) ∧
      ∀ k, i ≠ k → Nonempty (Edge.CompStruct u (r k) (z0 i k)) := by
  let N := FinitePointed.obj.{u} n
  have hprod := D.isInfinityOperad.2.1 (FinitePointed.obj 1) N (inclusion N i)
    (D.fiberι.app (op ⦋0⦌) (a i)) Y (D.fiberι_proj (a i)) hY
    (fun k ↦ D.fiberι.app (op ⦋0⦌) (a k)) r hr
  let d : ∀ k, Edge (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) (a k)) :=
    fun k ↦ if h : k = i then h ▸ Edge.id (D.fiberι.app (op ⦋0⦌) (a i)) else z0 i k
  have hd : ∀ k, EdgeOver D.proj (d k) (inclusion N i ≫ ρ N k) := fun k ↦ by
    dsimp only [d]
    split_ifs with h
    · subst h
      rw [inclusion_comp_ρ_self]
      exact EdgeOver.id (D.fiberι_proj (a k))
    · rw [inclusion_comp_ρ_of_ne (Ne.symm h), ← collapse_eq_zero_comp]
      exact hz0 i k
  obtain ⟨u, huOver, huComp⟩ := hprod.exists_edge d hd
  refine ⟨u, huOver, ?_, fun k hik ↦ ?_⟩
  · simpa [d] using huComp i
  · simpa [d, Ne.symm hik] using huComp k

/-- Construct the diagonal lift `β : D.evalOne Y ⟶ D.evalVertex Y ⟨n⟩` over `diagonal n` whose
grid projections are `r i` on the diagonal and `r k ≫ z0 k i` off the diagonal. -/
private theorem exists_diagonal_lift (hp : IsInfinityOperad p)
    {n : ℕ} {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌}
    {Y : D.total _⦋0⦌} (hY : D.proj.app (op ⦋0⦌) Y = ComposableArrows.mk₀ (FinitePointed.obj n))
    {r : ∀ k, Edge Y (D.fiberι.app (op ⦋0⦌) (a k))}
    (hr : ∀ k, IsCocartesianLift D.proj (r k) (ρ (FinitePointed.obj n) k))
    {z0 : ∀ i k, Edge (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) (a k))}
    (hz0 : ∀ i k, EdgeOver D.proj (z0 i k) (collapse (FinitePointed.obj 1))) :
    ∃ β : Edge (D.evalOne.app (op ⦋0⦌) Y) (D.evalVertex Y (FinitePointed.obj n)),
      EdgeOver p β (diagonal n) ∧
      (∀ i, homMk β ≫ homMk (D.evalEdgeToOne (r i) (ρ (FinitePointed.obj n) i)) =
        homMk ((r i).map D.evalOne)) ∧
      (∀ {i k}, i ≠ k →
        homMk β ≫ homMk (D.evalEdgeToOne (r i) (ρ (FinitePointed.obj n) k)) =
          homMk ((r k).map D.evalOne) ≫ homMk ((z0 k i).map D.evalOne)) := by
  let N := FinitePointed.obj.{u} n
  let NN := smashFunctor.obj (N, N)
  let eGrid : ∀ idx : ULift.{u} (Fin NN.arity),
      Edge (D.evalVertex Y N)
        (D.evalOne.app (op ⦋0⦌) (D.fiberι.app (op ⦋0⦌) (a (smashPair.symm idx).1))) :=
    fun idx ↦ D.evalEdgeToOne (r (smashPair.symm idx).1) (ρ N (smashPair.symm idx).2)
  have heGrid_cocart (idx : ULift.{u} (Fin NN.arity)) :
      IsCocartesianLift p (eGrid idx) (ρ NN idx) := by
    obtain ⟨⟨i, k⟩, rfl⟩ := smashPair.surjective idx
    have h1 := D.evalEdgeToOne_isCocartesianLift hp (isInert_ρ N i) (hr i)
      (ρ N k) (isInert_ρ N k)
    rw [smash_ρ_ρ N N i k] at h1
    have hsymm : smashPair.symm (smashPair (m := N.arity) (n := N.arity) (i, k)) = (i, k) :=
      Equiv.symm_apply_apply _ _
    dsimp only [eGrid]; rw [hsymm]; exact h1
  choose rz hrzComp using fun k i ↦
    exists_compStruct ((r k).map D.evalOne) ((z0 k i).map D.evalOne)
  have hβProd := hp.2.1 N NN (diagonal n) (D.evalOne.app (op ⦋0⦌) Y) (D.evalVertex Y N)
    (D.evalOne_proj Y hY) (D.evalVertex_proj hY N) _ eGrid heGrid_cocart
  let dGrid : ∀ idx : ULift.{u} (Fin NN.arity),
      Edge (D.evalOne.app (op ⦋0⦌) Y)
        (D.evalOne.app (op ⦋0⦌) (D.fiberι.app (op ⦋0⦌) (a (smashPair.symm idx).1))) :=
    fun idx ↦ if (smashPair.symm idx).1 = (smashPair.symm idx).2 then
      ((r (smashPair.symm idx).1).map D.evalOne)
    else
      rz (smashPair.symm idx).2 (smashPair.symm idx).1
  have hdGrid_over (idx : ULift.{u} (Fin NN.arity)) :
      EdgeOver p (dGrid idx) (diagonal n ≫ ρ NN idx) := by
    obtain ⟨⟨i, k⟩, rfl⟩ := smashPair.surjective idx
    have hsymm : smashPair.symm (smashPair (m := N.arity) (n := N.arity) (i, k)) = (i, k) :=
      Equiv.symm_apply_apply _ _
    dsimp only [dGrid]; rw [hsymm]
    split_ifs with hik
    · cases hik; rw [diagonal_comp_ρ_self]; exact D.edgeOver_map_evalOne (hr i).1
    · rw [diagonal_comp_ρ_ne hik]
      exact (D.edgeOver_map_evalOne (hr k).1).comp (hrzComp k i).some
        (D.edgeOver_map_evalOne (hz0 k i))
  obtain ⟨β, hβOver, hβComp⟩ := hβProd.exists_edge dGrid hdGrid_over
  refine ⟨β, hβOver, fun i ↦ ?_, fun {i k} hik ↦ ?_⟩
  · have hc := homMk_comp_homMk (hβComp (smashPair (i, i))).some
    have hsymm : smashPair.symm (smashPair (m := N.arity) (n := N.arity) (i, i)) = (i, i) :=
      Equiv.symm_apply_apply _ _
    dsimp only [eGrid, dGrid] at hc
    rw [hsymm] at hc
    simpa only [↓reduceIte] using hc
  · have hc := homMk_comp_homMk (hβComp (smashPair (i, k))).some
    have hsymm : smashPair.symm (smashPair (m := N.arity) (n := N.arity) (i, k)) = (i, k) :=
      Equiv.symm_apply_apply _ _
    dsimp only [eGrid, dGrid] at hc
    rw [hsymm, ite_eq_right hik] at hc
    exact hc.trans (homMk_comp_homMk (hrzComp k i).some).symm

/-- Off-diagonal zero edges agree in `C.HomotopyCategory` with `D.eval(id, collapse ⟨1⟩)`. -/
private theorem homMk_zero_eq_evalZero (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p)
    {n : ℕ} {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌} {Y : D.total _⦋0⦌}
    {r : ∀ k, Edge Y (D.fiberι.app (op ⦋0⦌) (a k))}
    (hr : ∀ k, IsCocartesianLift D.proj (r k) (ρ (FinitePointed.obj n) k))
    {z0 : ∀ i k, Edge (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) (a k))}
    (hz0 : ∀ i k, EdgeOver D.proj (z0 i k) (collapse (FinitePointed.obj 1)))
    {i k : ULift.{u} (Fin n)} :
    homMk ((r k).map D.evalOne) ≫ homMk ((z0 k i).map D.evalOne) =
      homMk ((r i).map D.evalOne) ≫
        homMk (Edge.mk
          (D.evalEdge (Edge.id (D.fiberι.app (op ⦋0⦌) (a i))) (collapse (FinitePointed.obj 1))).edge
          ((D.evalEdge (Edge.id _) (collapse _)).src_eq.trans (D.evalVertex_one _))
          ((D.evalEdge (Edge.id _) (collapse _)).tgt_eq.trans (D.evalVertex_one _))) := by
  let N := FinitePointed.obj.{u} n
  obtain ⟨w₁, ⟨τ₁⟩⟩ := exists_compStruct (r k) (z0 k i)
  let cohZ : Edge (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) (a i)) :=
    Edge.mk (D.coherentEdge (a i) (collapse (FinitePointed.obj 1))).edge
      ((D.coherentEdge (a i) (collapse _)).src_eq.trans (D.coherentVertex_one (a i)))
      ((D.coherentEdge (a i) (collapse _)).tgt_eq.trans (D.coherentVertex_one (a i)))
  obtain ⟨w₂, ⟨τ₂⟩⟩ := exists_compStruct (r i) cohZ
  have hw₁ : EdgeOver D.proj w₁ (collapse N) := by
    have h1 := (hr k).1.comp τ₁ (hz0 k i)
    rwa [ρ_comp_collapse] at h1
  have hw₂ : EdgeOver D.proj w₂ (collapse N) := by
    have h1 := (hr i).1.comp τ₂ (D.coherentEdge_over (a i) (collapse (FinitePointed.obj 1)))
    rwa [ρ_comp_collapse] at h1
  have hEqTotal : homMk (r k) ≫ homMk (z0 k i) = homMk (r i) ≫ homMk cohZ := by
    rw [homMk_comp_homMk τ₁, homMk_comp_homMk τ₂]
    exact D.homMk_eq_of_edgeOver_collapse hp hp' hw₁ hw₂
  have hEqC := congrArg (SSet.mapHomotopyCategory D.evalOne).map hEqTotal
  simp only [Functor.map_comp] at hEqC
  exact hEqC.trans (congrArg (homMk ((r i).map D.evalOne) ≫ ·)
    (homMk_eq_of_edge_eq (D.coherentEdge_map_evalOne_edge (a i) (collapse (FinitePointed.obj 1)))))

/-- Shuffle identity (a): `β ≫ D.eval(r i, 𝟙 N) = (r i).map D.evalOne ≫ D.eval(id, ι_i)`. -/
private theorem homMk_diagonal_comp_evalEdge_r_id (hp : IsInfinityOperad p)
    (hp' : IsCocartesianFibration p) {n : ℕ} {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌}
    {Y : D.total _⦋0⦌} (hY : D.proj.app (op ⦋0⦌) Y = ComposableArrows.mk₀ (FinitePointed.obj n))
    {r : ∀ k, Edge Y (D.fiberι.app (op ⦋0⦌) (a k))}
    (hr : ∀ k, IsCocartesianLift D.proj (r k) (ρ (FinitePointed.obj n) k))
    {z0 : ∀ i k, Edge (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) (a k))}
    (hz0 : ∀ i k, EdgeOver D.proj (z0 i k) (collapse (FinitePointed.obj 1)))
    {β : Edge (D.evalOne.app (op ⦋0⦌) Y) (D.evalVertex Y (FinitePointed.obj n))}
    (hβOver : EdgeOver p β (diagonal n))
    (hβ_self : ∀ i, homMk β ≫ homMk (D.evalEdgeToOne (r i) (ρ (FinitePointed.obj n) i)) =
      homMk ((r i).map D.evalOne))
    (hβ_ne : ∀ {i k}, i ≠ k →
      homMk β ≫ homMk (D.evalEdgeToOne (r i) (ρ (FinitePointed.obj n) k)) =
        homMk ((r k).map D.evalOne) ≫ homMk ((z0 k i).map D.evalOne))
    (i : ULift.{u} (Fin n)) :
    homMk β ≫ homMk (D.evalEdge (r i) (𝟙 (FinitePointed.obj n))) =
      homMk ((r i).map D.evalOne) ≫ homMk (D.evalEdgeFromOne
        (Edge.id (D.fiberι.app (op ⦋0⦌) (a i))) (inclusion (FinitePointed.obj n) i)) := by
  let N := FinitePointed.obj.{u} n
  have : InnerFibration D.proj :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory D.proj).2 inferInstance
  obtain ⟨lhs, ⟨τL⟩⟩ := exists_compStruct β (D.evalEdge (r i) (𝟙 N))
  obtain ⟨rhs, ⟨τR⟩⟩ := exists_compStruct ((r i).map D.evalOne)
    (D.evalEdgeFromOne (Edge.id (D.fiberι.app (op ⦋0⦌) (a i))) (inclusion N i))
  rw [homMk_comp_homMk τL, homMk_comp_homMk τR]
  let oneN := smashFunctor.obj (FinitePointed.obj 1, N)
  let eOneN : ∀ k : ULift.{u} (Fin oneN.arity),
      Edge (D.evalVertex (D.fiberι.app (op ⦋0⦌) (a i)) N)
        (D.evalOne.app (op ⦋0⦌) (D.fiberι.app (op ⦋0⦌) (a i))) :=
    fun k ↦ D.evalEdgeToOne (Edge.id (D.fiberι.app (op ⦋0⦌) (a i))) (ρ N (smashPair.symm k).2)
  have heOneN_cocart (k : ULift.{u} (Fin oneN.arity)) :
      IsCocartesianLift p (eOneN k) (ρ oneN k) := by
    obtain ⟨⟨z, j⟩, rfl⟩ := smashPair.surjective k
    obtain rfl : z = ⟨0⟩ := ULift.down_injective (Subsingleton.elim _ _)
    have : IsIso (homMk (Edge.id (D.fiberι.app (op ⦋0⦌) (a i)))) := by
      rw [HomotopyCategory.homMk_id]; infer_instance
    have h1 := D.evalEdgeToOne_isCocartesianLift hp
      (FinitePointed.isInert_of_isIso (𝟙 (FinitePointed.obj 1)))
      ⟨EdgeOver.id (D.fiberι_proj (a i)), isCocartesianEdge_of_isIso_homMk D.proj (Edge.id _)⟩
      (ρ N j) (isInert_ρ N j)
    rw [smash_id_one_ρ N j] at h1
    have hsymm : smashPair.symm
        (smashPair (m := (FinitePointed.obj.{u} 1).arity) (n := N.arity) (⟨0⟩, j)) = (⟨0⟩, j) :=
      Equiv.symm_apply_apply _ _
    dsimp only [eOneN]; rw [hsymm]; exact h1
  have hfEq : diagonal n ≫ smashFunctor.map (CategoryTheory.Prod.mkHom (ρ N i) (𝟙 N)) =
      ρ N i ≫ smashFunctor.map
        (CategoryTheory.Prod.mkHom (𝟙 (FinitePointed.obj 1)) (inclusion N i)) := by
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none =>
      exact (diagonal n ≫
        smashFunctor.map (CategoryTheory.Prod.mkHom (ρ N i) (𝟙 N))).map_point.trans
        (ρ N i ≫ smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 (FinitePointed.obj 1))
          (inclusion N i))).map_point.symm
    | some j =>
      change (smashFunctor.map (CategoryTheory.Prod.mkHom (ρ N i) (𝟙 N))).toFun
          (some (smashPair (j, j))) =
        (smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 (FinitePointed.obj 1))
          (inclusion N i))).toFun ((ρ N i).toFun (some j))
      rw [smashFunctor_map_pair, ρ_toFun]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, Option.bind_some]
        change some (smashPair (m := 1) (n := N.arity) (⟨0⟩, j)) =
          (smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 (FinitePointed.obj 1))
            (inclusion N j))).toFun (some (⟨0⟩ : ULift.{u} (Fin 1)))
        have h0 : (⟨0⟩ : ULift.{u} (Fin 1)) = smashPair (m := 1) (n := 1) (⟨0⟩, ⟨0⟩) :=
          ULift.down_injective (Fin.ext (by simp [smashPair, finProdFinEquiv]))
        rw [h0]
        exact (smashFunctor_map_pair (𝟙 (FinitePointed.obj 1)) (inclusion N j) ⟨0⟩ ⟨0⟩).symm
      · simp [hji]
        exact (smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 (FinitePointed.obj 1))
          (inclusion N i))).map_point.symm
  have hlhsOver : EdgeOver p lhs
      (diagonal n ≫ smashFunctor.map (CategoryTheory.Prod.mkHom (ρ N i) (𝟙 N))) :=
    hβOver.comp τL (D.evalEdge_over (hr i).1 (𝟙 N))
  have hrhsOver : EdgeOver p rhs
      (diagonal n ≫ smashFunctor.map (CategoryTheory.Prod.mkHom (ρ N i) (𝟙 N))) := by
    rw [hfEq]
    exact (D.edgeOver_map_evalOne (hr i).1).comp τR
      (D.evalEdge_over (EdgeOver.id (D.fiberι_proj (a i))) (inclusion N i))
  have hprod := hp.2.1 N oneN
    (diagonal n ≫ smashFunctor.map (CategoryTheory.Prod.mkHom (ρ N i) (𝟙 N)))
    (D.evalOne.app (op ⦋0⦌) Y) (D.evalVertex (D.fiberι.app (op ⦋0⦌) (a i)) N)
    (D.evalOne_proj Y hY) (D.evalVertex_proj (D.fiberι_proj (a i)) N) _ eOneN heOneN_cocart
  refine hprod.homMk_eq hlhsOver hrhsOver fun idx ↦ ?_
  obtain ⟨⟨z, k⟩, rfl⟩ := smashPair.surjective idx
  obtain rfl : z = ⟨0⟩ := ULift.down_injective (Subsingleton.elim _ _)
  simp only [eOneN, Equiv.symm_apply_apply]
  rw [← homMk_comp_homMk τL, ← homMk_comp_homMk τR, Category.assoc, Category.assoc,
    D.comp_eval_left (r i) (ρ N k),
    D.comp_eval_id_toOne (D.fiberι.app (op ⦋0⦌) (a i)) (inclusion N i) (ρ N k)]
  by_cases hik : i = k
  · subst hik
    rw [hβ_self i]
    have hid : (D.evalEdge (Edge.id (D.fiberι.app (op ⦋0⦌) (a i)))
        (inclusion N i ≫ ρ N i)).edge =
        (Edge.id (D.evalOne.app (op ⦋0⦌) (D.fiberι.app (op ⦋0⦌) (a i)))).edge := by
      rw [inclusion_comp_ρ_self, D.evalEdge_id_id, D.evalVertex_one]
    rw [homMk_eq_of_edge_eq (e₂ := Edge.id _) hid, HomotopyCategory.homMk_id, Category.comp_id]
  · rw [hβ_ne hik, D.homMk_zero_eq_evalZero hp hp' hr hz0]
    congr 1
    apply homMk_eq_of_edge_eq
    rw [inclusion_comp_ρ_of_ne hik, ← collapse_eq_zero_comp]

/-- Shuffle identity (b): `β ≫ D.eval(id Y, allToOne ⟨n⟩) = 𝟙 (D.evalOne Y)`. -/
private theorem homMk_diagonal_comp_evalEdge_allToOne (hp : IsInfinityOperad p)
    {n : ℕ} {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌}
    {Y : D.total _⦋0⦌} (hY : D.proj.app (op ⦋0⦌) Y = ComposableArrows.mk₀ (FinitePointed.obj n))
    {r : ∀ k, Edge Y (D.fiberι.app (op ⦋0⦌) (a k))}
    (hrU_cocart : ∀ k, IsCocartesianLift p ((r k).map D.evalOne) (ρ (FinitePointed.obj n) k))
    {β : Edge (D.evalOne.app (op ⦋0⦌) Y) (D.evalVertex Y (FinitePointed.obj n))}
    (hβOver : EdgeOver p β (diagonal n))
    (hβ_r_id : ∀ i, homMk β ≫ homMk (D.evalEdge (r i) (𝟙 (FinitePointed.obj n))) =
      homMk ((r i).map D.evalOne) ≫ homMk (D.evalEdgeFromOne
        (Edge.id (D.fiberι.app (op ⦋0⦌) (a i))) (inclusion (FinitePointed.obj n) i))) :
    homMk β ≫ homMk (D.evalEdgeToOne (Edge.id Y) (allToOne (FinitePointed.obj n))) =
      𝟙 (HomotopyCategory.mk (D.evalOne.app (op ⦋0⦌) Y)) := by
  let N := FinitePointed.obj.{u} n
  obtain ⟨lhs, ⟨τL⟩⟩ := exists_compStruct β (D.evalEdgeToOne (Edge.id Y) (allToOne N))
  rw [homMk_comp_homMk τL, ← HomotopyCategory.homMk_id]
  have hlhsOver : EdgeOver p lhs (𝟙 N) :=
    edgeOver_transport_tgt (hβOver.comp τL (D.evalEdge_over (EdgeOver.id hY) (allToOne N)))
      (smash_obj_one_right N) (by
        apply Pointed.Hom.ext; funext x
        cases x with
        | none =>
          exact (diagonal n ≫ smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 N) (allToOne N)) ≫
            eqToHom (smash_obj_one_right N)).map_point
        | some i =>
          change (eqToHom (smash_obj_one_right N)).toFun
            ((smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 N) (allToOne N))).toFun
              (some (smashPair (i, i)))) = some i
          rw [smashFunctor_map_pair]
          exact eqToHom_smash_right_pair N i)
  have hprod := hp.2.1 N N (𝟙 N) (D.evalOne.app (op ⦋0⦌) Y) (D.evalOne.app (op ⦋0⦌) Y)
    (D.evalOne_proj Y hY) (D.evalOne_proj Y hY)
    (fun i ↦ D.evalOne.app (op ⦋0⦌) (D.fiberι.app (op ⦋0⦌) (a i)))
    (fun i ↦ (r i).map D.evalOne) hrU_cocart
  refine hprod.homMk_eq hlhsOver (EdgeOver.id (D.evalOne_proj Y hY)) fun i ↦ ?_
  rw [HomotopyCategory.homMk_id, Category.id_comp, ← homMk_comp_homMk τL, Category.assoc,
    D.comp_eval_right (r i) (allToOne N), ← D.comp_eval_left (r i) (allToOne N),
    ← Category.assoc, hβ_r_id i, Category.assoc,
    D.comp_eval_id_toOne (D.fiberι.app (op ⦋0⦌) (a i)) (inclusion N i) (allToOne N)]
  have hid : (D.evalEdge (Edge.id (D.fiberι.app (op ⦋0⦌) (a i)))
      (inclusion N i ≫ allToOne N)).edge =
      (Edge.id (D.evalOne.app (op ⦋0⦌) (D.fiberι.app (op ⦋0⦌) (a i)))).edge := by
    rw [inclusion_comp_allToOne, D.evalEdge_id_id, D.evalVertex_one]
  rw [homMk_eq_of_edge_eq (e₂ := Edge.id _) hid, HomotopyCategory.homMk_id, Category.comp_id]

/-- Shuffle identity (c): `β ≫ D.eval(id Y, ρ ⟨n⟩ k) = (r k ≫ uTilde k).map D.evalOne`. -/
private theorem homMk_diagonal_comp_evalEdge_ρ (hp : IsInfinityOperad p)
    {n : ℕ} {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌}
    {Y : D.total _⦋0⦌} (hY : D.proj.app (op ⦋0⦌) Y = ComposableArrows.mk₀ (FinitePointed.obj n))
    {r : ∀ k, Edge Y (D.fiberι.app (op ⦋0⦌) (a k))}
    (hr : ∀ k, IsCocartesianLift D.proj (r k) (ρ (FinitePointed.obj n) k))
    (hrU_cocart : ∀ k, IsCocartesianLift p ((r k).map D.evalOne) (ρ (FinitePointed.obj n) k))
    {z0 : ∀ i k, Edge (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) (a k))}
    {uTilde : ∀ i, Edge (D.fiberι.app (op ⦋0⦌) (a i)) Y}
    (huTildeOver : ∀ i, EdgeOver D.proj (uTilde i) (inclusion (FinitePointed.obj n) i))
    (huTildeSelf : ∀ i, Nonempty (Edge.CompStruct (uTilde i) (r i)
      (Edge.id (D.fiberι.app (op ⦋0⦌) (a i)))))
    (huTildeNe : ∀ i k, i ≠ k → Nonempty (Edge.CompStruct (uTilde i) (r k) (z0 i k)))
    {β : Edge (D.evalOne.app (op ⦋0⦌) Y) (D.evalVertex Y (FinitePointed.obj n))}
    (hβOver : EdgeOver p β (diagonal n))
    (hβ_self : ∀ i, homMk β ≫ homMk (D.evalEdgeToOne (r i) (ρ (FinitePointed.obj n) i)) =
      homMk ((r i).map D.evalOne))
    (hβ_ne : ∀ {i k}, i ≠ k →
      homMk β ≫ homMk (D.evalEdgeToOne (r i) (ρ (FinitePointed.obj n) k)) =
        homMk ((r k).map D.evalOne) ≫ homMk ((z0 k i).map D.evalOne))
    (k : ULift.{u} (Fin n)) :
    homMk β ≫ homMk (D.evalEdgeToOne (Edge.id Y) (ρ (FinitePointed.obj n) k)) =
      homMk ((r k).map D.evalOne) ≫ homMk ((uTilde k).map D.evalOne) := by
  let N := FinitePointed.obj.{u} n
  obtain ⟨lhs, ⟨τL⟩⟩ := exists_compStruct β (D.evalEdgeToOne (Edge.id Y) (ρ N k))
  obtain ⟨rhs, ⟨τR⟩⟩ := exists_compStruct ((r k).map D.evalOne) ((uTilde k).map D.evalOne)
  rw [homMk_comp_homMk τL, homMk_comp_homMk τR]
  have hlhsOver : EdgeOver p lhs (ρ N k ≫ inclusion N k) :=
    edgeOver_transport_tgt (hβOver.comp τL (D.evalEdge_over (EdgeOver.id hY) (ρ N k)))
      (smash_obj_one_right N) (by
        apply Pointed.Hom.ext; funext x
        cases x with
        | none =>
          exact (diagonal n ≫ smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 N) (ρ N k)) ≫
            eqToHom (smash_obj_one_right N)).map_point.trans
            (ρ N k ≫ inclusion N k).map_point.symm
        | some j =>
          change (eqToHom (smash_obj_one_right N)).toFun
            ((smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 N) (ρ N k))).toFun
              (some (smashPair (j, j)))) = (inclusion N k).toFun ((ρ N k).toFun (some j))
          rw [smashFunctor_map_pair, ρ_toFun]
          by_cases hjk : j = k
          · subst hjk
            simp only [↓reduceIte, Option.map_some]
            exact eqToHom_smash_right_pair N j
          · simp only [Option.some.injEq, hjk, ↓reduceIte, Option.map_none, Option.bind_fun_none]
            exact (eqToHom (smash_obj_one_right N)).map_point)
  have hrhsOver : EdgeOver p rhs (ρ N k ≫ inclusion N k) :=
    (D.edgeOver_map_evalOne (hr k).1).comp τR (D.edgeOver_map_evalOne (huTildeOver k))
  have hprod := hp.2.1 N N (ρ N k ≫ inclusion N k)
    (D.evalOne.app (op ⦋0⦌) Y) (D.evalOne.app (op ⦋0⦌) Y)
    (D.evalOne_proj Y hY) (D.evalOne_proj Y hY)
    (fun i ↦ D.evalOne.app (op ⦋0⦌) (D.fiberι.app (op ⦋0⦌) (a i)))
    (fun i ↦ (r i).map D.evalOne) hrU_cocart
  refine hprod.homMk_eq hlhsOver hrhsOver fun i ↦ ?_
  rw [← homMk_comp_homMk τL, ← homMk_comp_homMk τR, Category.assoc, Category.assoc,
    D.comp_eval_right (r i) (ρ N k)]
  by_cases hik : i = k
  · subst hik
    rw [hβ_self i]
    have hself : homMk ((uTilde i).map D.evalOne) ≫ homMk ((r i).map D.evalOne) =
        𝟙 (HomotopyCategory.mk (D.evalOne.app (op ⦋0⦌) (D.fiberι.app (op ⦋0⦌) (a i)))) := by
      simpa [Edge.map_id, HomotopyCategory.homMk_id] using
        homMk_comp_homMk ((huTildeSelf i).some.map D.evalOne)
    rw [hself, Category.comp_id]
  · rw [hβ_ne hik, homMk_comp_homMk ((huTildeNe k i (Ne.symm hik)).some.map D.evalOne)]

/-- Shuffle identity (d): `β ≫ D.eval(q, 𝟙 ⟨n⟩) = alpha.map D.evalOne`. -/
private theorem homMk_diagonal_comp_evalEdge_q_id (hp : IsInfinityOperad p)
    (hp' : IsCocartesianFibration p) {n : ℕ} {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌}
    {Y : D.total _⦋0⦌} (hY : D.proj.app (op ⦋0⦌) Y = ComposableArrows.mk₀ (FinitePointed.obj n))
    {r : ∀ k, Edge Y (D.fiberι.app (op ⦋0⦌) (a k))}
    {P : D.fiber _⦋0⦌} {q : Edge Y (D.fiberι.app (op ⦋0⦌) P)}
    (hq : IsCocartesianLift D.proj q (allToOne (FinitePointed.obj n)))
    {uTilde : ∀ i, Edge (D.fiberι.app (op ⦋0⦌) (a i)) Y}
    {leg : ∀ i, Edge (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) P)}
    (hlegComp : ∀ i, Nonempty (Edge.CompStruct (uTilde i) q (leg i)))
    {alpha : Edge Y (D.coherentVertex P (FinitePointed.obj n))}
    (halphaOver : EdgeOver D.proj alpha (𝟙 (FinitePointed.obj n)))
    (halpha_ρ : ∀ i, homMk alpha ≫ homMk (D.coherentEdgeToFiber P (ρ (FinitePointed.obj n) i)) =
      homMk (r i) ≫ homMk (leg i))
    {β : Edge (D.evalOne.app (op ⦋0⦌) Y) (D.evalVertex Y (FinitePointed.obj n))}
    (hβOver : EdgeOver p β (diagonal n))
    (hβ_id_ρ : ∀ k, homMk β ≫ homMk (D.evalEdgeToOne (Edge.id Y) (ρ (FinitePointed.obj n) k)) =
      homMk ((r k).map D.evalOne) ≫ homMk ((uTilde k).map D.evalOne)) :
    homMk β ≫ homMk (Edge.mk (D.evalEdge q (𝟙 (FinitePointed.obj n))).edge
      (D.evalEdge q (𝟙 (FinitePointed.obj n))).src_eq
      ((D.evalEdge q (𝟙 (FinitePointed.obj n))).tgt_eq.trans
        (D.evalOne_coherentVertex P (FinitePointed.obj n)).symm)) =
      homMk (alpha.map D.evalOne) := by
  let N := FinitePointed.obj.{u} n
  let qN : Edge (D.evalVertex Y N) (D.evalOne.app (op ⦋0⦌) (D.coherentVertex P N)) :=
    Edge.mk (D.evalEdge q (𝟙 N)).edge (D.evalEdge q (𝟙 N)).src_eq
      ((D.evalEdge q (𝟙 N)).tgt_eq.trans (D.evalOne_coherentVertex P N).symm)
  obtain ⟨lhs, ⟨τL⟩⟩ := exists_compStruct β qN
  rw [homMk_comp_homMk τL]
  have hlhsOver : EdgeOver p lhs (𝟙 N) :=
    edgeOver_transport_tgt (hβOver.comp τL (D.evalEdge_over hq.1 (𝟙 N)))
      (smash_obj_one_left N) (by
        apply Pointed.Hom.ext; funext x
        cases x with
        | none =>
          exact (diagonal n ≫ smashFunctor.map (CategoryTheory.Prod.mkHom (allToOne N) (𝟙 N)) ≫
            eqToHom (smash_obj_one_left N)).map_point
        | some j =>
          change (eqToHom (smash_obj_one_left N)).toFun
            ((smashFunctor.map (CategoryTheory.Prod.mkHom (allToOne N) (𝟙 N))).toFun
              (some (smashPair (j, j)))) = some j
          rw [smashFunctor_map_pair]
          exact eqToHom_smash_left_pair N j)
  have hprod := hp.2.1 N N (𝟙 N) (D.evalOne.app (op ⦋0⦌) Y)
    (D.evalOne.app (op ⦋0⦌) (D.coherentVertex P N))
    (D.evalOne_proj Y hY) (D.evalOne_proj _ (D.coherentVertex_proj P N))
    (fun _ ↦ D.evalOne.app (op ⦋0⦌) (D.fiberι.app (op ⦋0⦌) P))
    (fun k ↦ (D.coherentEdgeToFiber P (ρ N k)).map D.evalOne)
    (fun k ↦ ⟨D.edgeOver_map_evalOne (D.coherentEdgeToFiber_over P (ρ N k)), by
      rw [yonedaEquiv_symm_edge_map]
      exact (D.isCocartesianEdge_iff_evalOne hp hp' _).1
        (D.coherentEdgeToFiber_isCocartesianLift hp P (ρ N k) (isInert_ρ N k)).2⟩)
  refine hprod.homMk_eq hlhsOver (D.edgeOver_map_evalOne halphaOver) fun k ↦ ?_
  rw [← homMk_comp_homMk τL, Category.assoc]
  have hqN_ρ : homMk qN ≫ homMk ((D.coherentEdgeToFiber P (ρ N k)).map D.evalOne) =
      homMk (D.evalEdgeToOne q (ρ N k)) :=
    homMk_comp_of_edge_eq (D.evalEdge_bifunctor_compStruct_left q (ρ N k))
      rfl (D.evalOne_coherentVertex P N).symm (D.evalVertex_one _)
      rfl (D.coherentEdge_map_evalOne_edge P (ρ N k)).symm rfl
  rw [hqN_ρ, ← D.comp_eval_right q (ρ N k), ← Category.assoc, hβ_id_ρ k, Category.assoc,
    homMk_comp_homMk ((hlegComp k).some.map D.evalOne)]
  have halphaU := congrArg (SSet.mapHomotopyCategory D.evalOne).map (halpha_ρ k)
  simp only [Functor.map_comp] at halphaU
  exact halphaU.symm

/-- Construct a `CoproductSetup` for any finite family `a : ULift (Fin n) → D.fiber _⦋0⦌`, proving
by the shuffle calculation that `h = alpha ≫ D.coherent(P, allToOne ⟨n⟩)` is coCartesian. -/
theorem exists_coproductSetup (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p)
    (n : ℕ) (a : ULift.{u} (Fin n) → D.fiber _⦋0⦌) :
    Nonempty (D.CoproductSetup n a) := by
  let N := FinitePointed.obj.{u} n
  obtain ⟨Y, r, hY, hr⟩ := D.isInfinityOperad.2.2 N (fun i ↦ D.fiberι.app (op ⦋0⦌) (a i))
    (fun i ↦ D.fiberι_proj (a i))
  obtain ⟨wP, q, hq⟩ := exists_cocartesian_edge D.isCocartesianFibration
    (nerve.edgeMk (allToOne N)) hY
  have hqOver : EdgeOver D.proj q (allToOne N) := hq.1
  obtain ⟨P, hPEq⟩ := exists_nerveFiber_vertex (p := D.proj) hqOver.target
  subst hPEq
  have hq : IsCocartesianLift D.proj q (allToOne N) := ⟨hqOver, hq.2⟩
  choose z0 hz0 using fun i k ↦ D.exists_edge_collapse hp hp' (D.fiberι_proj (a i)) (a k)
  choose uTilde huTildeOver huTildeSelf huTildeNe using fun i ↦
    D.exists_inclusion_lift hY hr hz0 i
  choose leg hlegComp using fun i ↦ exists_compStruct (uTilde i) q
  have hlegOver (i) : EdgeOver D.proj (leg i) (𝟙 (FinitePointed.obj 1)) := by
    have h := (huTildeOver i).comp (hlegComp i).some hq.1
    rwa [inclusion_comp_allToOne] at h
  choose fiberLeg hfiberLeg using fun i ↦ D.exists_edge_fiber_of_edgeOver_id (leg i) (hlegOver i)
  choose rl hrlComp using fun i ↦ exists_compStruct (r i) (leg i)
  have hrlOver (i) : EdgeOver D.proj (rl i) (𝟙 N ≫ ρ N i) := by
    rw [Category.id_comp]
    have h := (hr i).1.comp (hrlComp i).some (hlegOver i)
    rwa [Category.comp_id] at h
  have halphaProd := D.isInfinityOperad.2.1 N N (𝟙 N) Y (D.coherentVertex P N) hY
    (D.coherentVertex_proj P N) (fun _ ↦ D.fiberι.app (op ⦋0⦌) P)
    (fun i ↦ D.coherentEdgeToFiber P (ρ N i))
    (fun i ↦ D.coherentEdgeToFiber_isCocartesianLift hp P (ρ N i) (isInert_ρ N i))
  obtain ⟨alpha, halphaOver, halphaComp⟩ := halphaProd.exists_edge rl hrlOver
  have halpha_ρ (i) :
      homMk alpha ≫ homMk (D.coherentEdgeToFiber P (ρ N i)) = homMk (r i) ≫ homMk (leg i) := by
    rw [homMk_comp_homMk (halphaComp i).some, ← homMk_comp_homMk (hrlComp i).some]
  obtain ⟨h, ⟨hhComp⟩⟩ := exists_compStruct alpha (D.coherentEdgeToFiber P (allToOne N))
  have hhOver : EdgeOver D.proj h (allToOne N) := by
    have h1 := halphaOver.comp hhComp (D.coherentEdgeToFiber_over P (allToOne N))
    rwa [Category.id_comp] at h1
  have hrU_cocart (i) : IsCocartesianLift p ((r i).map D.evalOne) (ρ N i) :=
    ⟨D.edgeOver_map_evalOne (hr i).1, by
      rw [yonedaEquiv_symm_edge_map]; exact (D.isCocartesianEdge_iff_evalOne hp hp' _).1 (hr i).2⟩
  obtain ⟨β, hβOver, hβ_self, hβ_ne⟩ := D.exists_diagonal_lift hp hY hr hz0
  have hβ_r_id (i) := D.homMk_diagonal_comp_evalEdge_r_id hp hp' hY hr hz0 hβOver hβ_self hβ_ne i
  have hβ_allToOne := D.homMk_diagonal_comp_evalEdge_allToOne hp hY hrU_cocart hβOver hβ_r_id
  have hβ_id_ρ (k) := D.homMk_diagonal_comp_evalEdge_ρ hp hY hr hrU_cocart huTildeOver huTildeSelf
    huTildeNe hβOver hβ_self hβ_ne k
  have hβ_q_id := D.homMk_diagonal_comp_evalEdge_q_id hp hp' hY hq hlegComp halphaOver halpha_ρ
    hβOver hβ_id_ρ
  have hh_eq_q : homMk (h.map D.evalOne) = homMk (q.map D.evalOne) := by
    have hhU : homMk (h.map D.evalOne) =
        homMk (alpha.map D.evalOne) ≫
          homMk ((D.coherentEdgeToFiber P (allToOne N)).map D.evalOne) :=
      (homMk_comp_homMk (hhComp.map D.evalOne)).symm
    rw [hhU, ← hβ_q_id, Category.assoc]
    have hqN_m :
        homMk (Edge.mk (D.evalEdge q (𝟙 N)).edge (D.evalEdge q (𝟙 N)).src_eq
          ((D.evalEdge q (𝟙 N)).tgt_eq.trans (D.evalOne_coherentVertex P N).symm)) ≫
          homMk ((D.coherentEdgeToFiber P (allToOne N)).map D.evalOne) =
          homMk (D.evalEdgeToOne q (allToOne N)) :=
      homMk_comp_of_edge_eq (D.evalEdge_bifunctor_compStruct_left q (allToOne N))
        rfl (D.evalOne_coherentVertex P N).symm (D.evalVertex_one _)
        rfl (D.coherentEdge_map_evalOne_edge P (allToOne N)).symm rfl
    rw [hqN_m, ← D.comp_eval_right q (allToOne N), ← Category.assoc, hβ_allToOne, Category.id_comp]
  have hhCocart : IsCocartesianLift D.proj h (allToOne N) := by
    refine ⟨hhOver, (D.isCocartesianEdge_iff_evalOne hp hp' _).2 ?_⟩
    have : InnerFibration p :=
      (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
    have hqU : IsCocartesianEdge p (SSet.yonedaEquiv.symm (q.map D.evalOne).edge) := by
      rw [yonedaEquiv_symm_edge_map]
      exact (D.isCocartesianEdge_iff_evalOne hp hp' _).1 hq.2
    obtain ⟨τ⟩ := nonempty_compStruct_iff.2 (by
      rw [HomotopyCategory.homMk_id, Category.id_comp]
      exact hh_eq_q.symm :
        homMk (Edge.id (D.evalOne.app (op ⦋0⦌) Y)) ≫ homMk (q.map D.evalOne) =
          homMk (h.map D.evalOne))
    have : IsIso (homMk (Edge.id (D.evalOne.app (op ⦋0⦌) Y))) := by
      rw [HomotopyCategory.homMk_id]; infer_instance
    have hres := (isCocartesianEdge_iff_of_compStruct τ
      (isCocartesianEdge_of_isIso_homMk p (Edge.id (D.evalOne.app (op ⦋0⦌) Y)))).1 hqU
    rwa [yonedaEquiv_symm_edge_map] at hres
  exact ⟨{
    Y := Y, Y_proj := hY, r := r, r_cocart := hr, P := P, q := q, q_cocart := hq,
    uTilde := uTilde, uTilde_over := huTildeOver, uTilde_r_self := huTildeSelf,
    leg := leg, leg_comp := hlegComp, leg_over := hlegOver,
    fiberLeg := fiberLeg, fiberLeg_map := hfiberLeg,
    alpha := alpha, alpha_over := halphaOver, alpha_ρ := halpha_ρ,
    h := h, h_comp := ⟨hhComp⟩, h_cocart := hhCocart
  }⟩

end CommutativeAlgebraOperad

end HigherAlgebra.Operad.CommutativeAlgebraCoproducts
