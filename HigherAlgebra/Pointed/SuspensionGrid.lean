module

public import HigherAlgebra.Pointed.SuspensionFunctor
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-!
# Suspension grids

A suspension grid is a diagram `H` on `Δ[n] ⊗ Δ[n]` that is a zero object at `(i, j)` for `i ≠ j`,
and for which the squares on the vertices `k, k + 1` in both directions are pushouts. So these
squares are suspension squares, and the value at `(n, n)` is the `n`-fold suspension of the value at
`(0, 0)`.

Every functorial choice of suspension squares and every object `X` have such a grid, with the chosen
squares and with `X` at `(0, 0)` (`IsSuspensionSection.exists_isSuspensionGrid`). We construct it by
induction on `n`. To extend a grid `H` from `n` to `n + 1`, we apply the choice of squares to `H`
and obtain a diagram on `(Δ[1] ⊗ Δ[1]) ⊗ (Δ[n] ⊗ Δ[n])`. We restrict it along the map that sends a
number `t ≤ n` to `(0, t)` and `n + 1` to `(1, n)` in both directions.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open MonoidalClosed (uncurry)
open LeanFormalizations.Quasicategories (IsZero)
open SSet (functionSpaceVertexEquiv stdSimplex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} {n : ℕ}

/-- The vertex `(i, j)` of `Δ[n] ⊗ Δ[n]`. -/
abbrev gridVertex (i j : Fin (n + 1)) : ((Δ[n] : SSet.{u}) ⊗ Δ[n]) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

/-- The square on the vertices `k` and `k + 1` in both directions of `Δ[n] ⊗ Δ[n]`. -/
noncomputable abbrev gridSquare (k : Fin n) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) ⊗ Δ[n] :=
  stdSimplex.map (SimplexCategory.mkOfSucc k) ⊗ₘ stdSimplex.map (SimplexCategory.mkOfSucc k)

/-- A diagram on `Δ[n] ⊗ Δ[n]` is a suspension grid if it is a zero object at `(i, j)` for `i ≠ j`,
and the squares on the vertices `k, k + 1` in both directions are pushouts. -/
structure IsSuspensionGrid (H : (Δ[n] : SSet.{u}) ⊗ Δ[n] ⟶ C) : Prop where
  isZero (i j : Fin (n + 1)) : i ≠ j → IsZero C (H.app _ (gridVertex i j))
  isPushoutSquare (k : Fin n) : IsPushoutSquare (gridSquare k ≫ H)

/-! ### The extension of a grid -/

/-- The map that sends the last vertex to `1` and all other vertices to `0`. -/
private def isLast (n : ℕ) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun t ↦ if t = Fin.last _ then 1 else 0, fun a b h ↦ by
    dsimp only
    split_ifs with h₁ h₂
    exacts [le_rfl, absurd (Fin.last_le_iff.1 (h₁ ▸ h)) h₂, Fin.zero_le _, le_rfl]⟩

/-- The map that sends the last two vertices to the last vertex. -/
private abbrev collapse (n : ℕ) : ⦋n + 1⦌ ⟶ ⦋n⦌ := SimplexCategory.σ (Fin.last n)

private abbrev initial (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ (Fin.last (n + 1))

private theorem isLast_castSucc (t : Fin (n + 1)) : (isLast n).toOrderHom t.castSucc = 0 :=
  ite_eq_right (Fin.castSucc_ne_last t)

private theorem isLast_last : (isLast n).toOrderHom (Fin.last (n + 1)) = 1 := ite_eq_left rfl

private theorem collapse_castSucc (t : Fin (n + 1)) :
    (collapse n).toOrderHom t.castSucc = t := Fin.predAbove_last_castSucc

private theorem collapse_last : (collapse n).toOrderHom (Fin.last (n + 1)) = Fin.last n :=
  Fin.predAbove_right_last

private theorem initial_isLast : initial n ≫ isLast n = SimplexCategory.const _ _ 0 := by
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦
    (congrArg (isLast n).toOrderHom (Fin.succAbove_last_apply t)).trans (isLast_castSucc t)))

private theorem mkOfSucc_isLast :
    SimplexCategory.mkOfSucc (Fin.last n) ≫ isLast n = 𝟙 _ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ ?_))
  fin_cases t
  exacts [isLast_castSucc _, isLast_last]

private theorem mkOfSucc_collapse :
    SimplexCategory.mkOfSucc (Fin.last n) ≫ collapse n =
      SimplexCategory.const _ _ (Fin.last n) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ ?_))
  fin_cases t
  exacts [collapse_castSucc _, collapse_last]

private theorem mkOfSucc_initial (k : Fin n) :
    SimplexCategory.mkOfSucc k ≫ initial n = SimplexCategory.mkOfSucc k.castSucc := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ ?_))
  fin_cases t
  exacts [Fin.succAbove_last_apply _, Fin.succAbove_last_apply _]

/-- The diagonal map `Δ[m] ⊗ Δ[m] ⟶ Δ[n] ⊗ Δ[n]` of a map `[m] → [n]`. -/
private noncomputable abbrev double {m n : ℕ} (p : ⦋m⦌ ⟶ ⦋n⦌) :
    (Δ[m] : SSet.{u}) ⊗ Δ[m] ⟶ (Δ[n] : SSet.{u}) ⊗ Δ[n] :=
  stdSimplex.map p ⊗ₘ stdSimplex.map p

private theorem double_const (m n : ℕ) (i : Fin (n + 1)) :
    double.{u} (SimplexCategory.const ⦋m⦌ ⦋n⦌ i) = SSet.const (gridVertex i i) := rfl

private theorem double_id (n : ℕ) : double.{u} (𝟙 ⦋n⦌) = 𝟙 _ := by
  rw [double, CategoryTheory.Functor.map_id, id_tensorHom_id]

private theorem double_comp {m n k : ℕ} (p : ⦋m⦌ ⟶ ⦋n⦌) (q : ⦋n⦌ ⟶ ⦋k⦌) :
    double.{u} (p ≫ q) = double p ≫ double q := by
  rw [double, stdSimplex.map_comp, ← tensorHom_comp_tensorHom]

/-- The extension of a diagram by one step in each direction. -/
private noncomputable def extend (s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (H : (Δ[n] : SSet.{u}) ⊗ Δ[n] ⟶ C) : (Δ[n + 1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ C :=
  lift (double (isLast n)) (double (collapse n)) ≫ uncurry (H ≫ s)

variable {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
  (H : (Δ[n] : SSet.{u}) ⊗ Δ[n] ⟶ C)

private theorem double_extend {m : ℕ} (p : ⦋m⦌ ⟶ ⦋n + 1⦌) : double p ≫ extend s H =
    lift (double (p ≫ isLast n)) (double (p ≫ collapse n)) ≫ uncurry (H ≫ s) := by
  rw [extend, ← Category.assoc, CartesianMonoidalCategory.comp_lift, double_comp, double_comp]

private theorem double_initial_extend (hs : IsSuspensionSection s) :
    double (initial n) ≫ extend s H = H := by
  rw [double_extend, initial_isLast, double_const,
    show initial n ≫ collapse n = 𝟙 _ from SimplexCategory.δ_comp_σ_succ, double_id]
  refine (comp_evalAtVertex _ (H ≫ s)).symm.trans ?_
  exact (congrArg (H ≫ ·) hs.comp_evalAtVertex_zero_zero).trans (Category.comp_id _)

private theorem gridSquare_last_extend : gridSquare (Fin.last n) ≫ extend s H =
    (functionSpaceVertexEquiv _ C).symm
      (s.app _ (H.app _ (gridVertex (Fin.last n) (Fin.last n)))) := by
  refine (double_extend H _).trans ?_
  rw [mkOfSucc_isLast, mkOfSucc_collapse, double_const, double_id]
  exact (LocalEquivalences.functionSpaceVertexEquiv_symm_app (H ≫ s) _).symm

private theorem extend_app (i j : Fin (n + 2)) : (extend s H).app _ (gridVertex i j) =
    ((functionSpaceVertexEquiv _ C).symm (s.app _ (H.app _
      (gridVertex ((collapse n).toOrderHom i) ((collapse n).toOrderHom j))))).app _
        (squareShapeVertex ((isLast n).toOrderHom i) ((isLast n).toOrderHom j)) := by
  have h := LocalEquivalences.functionSpaceVertexEquiv_symm_app (H ≫ s)
    (gridVertex ((collapse n).toOrderHom i) ((collapse n).toOrderHom j))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).symm

private theorem extend_app_castSucc (hs : IsSuspensionSection s) (i j : Fin (n + 1)) :
    (extend s H).app _ (gridVertex i.castSucc j.castSucc) = H.app _ (gridVertex i j) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (double_initial_extend H hs)
    (op ⦋0⦌)) (gridVertex i j))
  refine congrArg ((extend s H).app _) (Prod.ext ?_ ?_)
  all_goals
    exact congrArg stdSimplex.obj₀Equiv.symm (Fin.succAbove_last_apply _).symm

private theorem const_app {K : SSet.{u}} (x : C _⦋0⦌) (k : K _⦋0⦌) :
    (SSet.const x : K ⟶ C).app _ k = x := by
  simp [SSet.const, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]

/-- For every functorial choice `s` of suspension squares and every object `X` there is a suspension
grid with `X` at `(0, 0)` whose squares are the chosen squares of the values at `(k, k)`. Its value
at `(n, n)` is the value at `X` of the `n`th power of the suspension functor. -/
theorem IsSuspensionSection.exists_isSuspensionGrid (hs : IsSuspensionSection s) (X : C _⦋0⦌)
    (n : ℕ) : ∃ H : (Δ[n] : SSet.{u}) ⊗ Δ[n] ⟶ C, IsSuspensionGrid H ∧
      (∀ k : Fin n, gridSquare k ≫ H = (functionSpaceVertexEquiv _ C).symm
        (s.app _ (H.app _ (gridVertex k.castSucc k.castSucc)))) ∧
      H.app _ (gridVertex 0 0) = X ∧ H.app _ (gridVertex (Fin.last n) (Fin.last n)) =
        ((fun G ↦ G ≫ suspension s)^[n] (𝟙 C)).app _ X := by
  obtain ⟨-, hs'⟩ := isSuspensionSection_iff.1 hs
  suffices h : ∃ H : (Δ[n] : SSet.{u}) ⊗ Δ[n] ⟶ C,
      (∀ i j : Fin (n + 1), i ≠ j → IsZero C (H.app _ (gridVertex i j))) ∧
      (∀ k : Fin n, gridSquare k ≫ H = (functionSpaceVertexEquiv _ C).symm
        (s.app _ (H.app _ (gridVertex k.castSucc k.castSucc)))) ∧
      H.app _ (gridVertex 0 0) = X ∧ H.app _ (gridVertex (Fin.last n) (Fin.last n)) =
        ((fun G ↦ G ≫ suspension s)^[n] (𝟙 C)).app _ X by
    obtain ⟨H, h₁, h₂, h⟩ := h
    exact ⟨H, ⟨h₁, fun k ↦ h₂ k ▸ (hs' _).2.2⟩, h₂, h⟩
  induction n with
  | zero =>
    refine ⟨SSet.const X, fun i j h ↦ absurd (Subsingleton.elim (α := Fin 1) i j) h,
      fun k ↦ k.elim0, ?_, ?_⟩
    all_goals exact const_app _ _
  | succ n ih =>
    obtain ⟨H, h₁, h₂, h₃, h₄⟩ := ih
    refine ⟨extend s H, fun i j hij ↦ ?_, fun k ↦ ?_,
      (extend_app_castSucc H hs 0 0).trans h₃, ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j =>
          rw [extend_app, isLast_last, isLast_castSucc]
          exact (hs' _).1
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [extend_app, isLast_last, isLast_castSucc]
          exact (hs' _).2.1
        | cast j =>
          rw [extend_app_castSucc H hs]
          exact h₁ i j fun h ↦ hij (by rw [h])
    · induction k using Fin.lastCases with
      | last => rw [gridSquare_last_extend, extend_app_castSucc H hs]
      | cast k =>
        rw [extend_app_castSucc H hs, ← h₂, gridSquare, ← mkOfSucc_initial]
        exact (congrArg (· ≫ _) (double_comp _ _)).trans ((Category.assoc _ _ _).trans
          (congrArg _ (double_initial_extend H hs)))
    · rw [extend_app, isLast_last, collapse_last, h₄, Function.iterate_succ_apply']
      exact (evalAtVertex_app_functionSpaceVertexEquiv _ _).symm.trans
        (congrArg _ (Equiv.apply_symm_apply _ _))

end HigherAlgebra.Pointed
