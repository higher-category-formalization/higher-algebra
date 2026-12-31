module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Limits.ConeComparison
import HigherAlgebra.Limits.SquareMaps
import HigherAlgebra.Limits.SquareReplacement
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.SuspensionFunctor
import HigherAlgebra.Pointed.ZeroObjects
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Looped excision comparison

Higher Algebra, Lemma 1.4.2.15 (September 2017, pp. 144–145). Given a reduced
functor `F : C ⟶ D` from a pointed ∞-category with finite colimits to a pointed
∞-category with finite limits, and a pushout square `τ` in `C`, we choose
coherent suspension squares `s` over `τ` and coherent loop squares `r` over
`s ≫ F`. Comparing `τ` to `s` via the pointwise-maximum family of pushout
squares `maxSquare ≫ τ` yields the pullback square `A` in `Fun(Δ¹, D)` and the
factorization `P(Fτ) ⟶ ΩF(ΣW)` of both the comparison at `W` and the induced map
`P(Fτ) ⟶ P(ΩF(Στ))`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SSet HigherToposTheory
open HigherToposTheory.SliceClassification
open HigherAlgebra.Limits HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsZero IsPointed IsFinal arrowEndpoint
  leftCylinderEndpoint exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing (triangle10 triangle01 δ₁_triangle10
  δ₁_triangle01)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Excision

noncomputable section

private abbrev I : SSet.{u} := (Δ[1] : SSet.{u})
private abbrev Q : SSet.{u} := I ⊗ I

private abbrev cospanBase : (Λ[2, 2] : SSet.{u}) ⟶ Q :=
  simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.{u}.hom

private abbrev ComparisonProp {D : SSet.{u}} (σ ρ : Q.{u} ⟶ D) (a : I.{u} ⟶ D) : Prop :=
  let q := horn22LeftConeIsoSquare.hom ≫ σ
  let p := simplicialJoinInr Δ[0] _ ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  ∃ l, IsInfinityLimit p l ∧
    horn22LeftConeIsoSquare.hom ≫ ρ = (simplicialOvercategoryVertexEquiv p l).val ∧
    ∃ e : Edge c l, SSet.yonedaEquiv a = (e.map (simplicialOvercategoryProjection p)).edge

private abbrev CompositeProp {D : SSet.{u}} (f g h : I.{u} ⟶ D) : Prop :=
  ∃ δ : (Δ[2] : SSet.{u}) ⟶ D, stdSimplex.δ 2 ≫ δ = f ∧
    stdSimplex.δ 0 ≫ δ = g ∧ stdSimplex.δ 1 ≫ δ = h

private theorem hom_ext_elements {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : X.obj d), f.app d x = g.app d x) : f = g :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ (h d)

private theorem const_app_zero {K D : SSet.{u}} (x : D _⦋0⦌) (v : K _⦋0⦌) :
    (SSet.const (X := K) x).app (op ⦋0⦌) v = x := by
  have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm v) x)
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h

private theorem square_vertex_cases (v : Q.{u} _⦋0⦌) :
    ∃ i j : Fin 2, v = squareShapeVertex i j :=
  ⟨stdSimplex.obj₀Equiv v.1, stdSimplex.obj₀Equiv v.2,
    Prod.ext (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm⟩

private theorem arrowEndpoint_eq_eval {X : SSet.{u}} (i : Fin 2) :
    arrowEndpoint X i = evalAtVertex (stdSimplex.obj₀Equiv.symm i) X := by
  rw [← Category.id_comp (arrowEndpoint X i), ← curry_uncurry (𝟙 ((ihom I.{u}).obj X)),
    LeanFormalizations.Quasicategories.curry_arrowEndpoint,
    ← Category.id_comp (evalAtVertex (stdSimplex.obj₀Equiv.symm i) X), comp_evalAtVertex]
  rfl

private theorem cospanBase_app_cases (y : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    cospanBase.app (op ⦋0⦌) y = squareShapeVertex 1 0 ∨
      cospanBase.app (op ⦋0⦌) y = squareShapeVertex 0 1 ∨
      cospanBase.app (op ⦋0⦌) y = squareShapeVertex 1 1 := by
  have hy : y = horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ∨
      y = horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ∨
      y = horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    have hval (z : (Λ[2, 2] : SSet.{u}) _⦋0⦌)
        (h : stdSimplex.obj₀Equiv y.val = stdSimplex.obj₀Equiv z.val) : y = z :=
      Subtype.ext (stdSimplex.obj₀Equiv.injective h)
    generalize hi : stdSimplex.obj₀Equiv y.val = i at hval
    fin_cases i
    · exact Or.inl (hval _ rfl)
    · exact Or.inr (Or.inl (hval _ rfl))
    · exact Or.inr (Or.inr (hval _ rfl))
  have h1 := (squareComparison (𝟙 Q.{u})).2.2.1
  have h2 := squareRightEdge (𝟙 Q.{u})
  rcases hy with rfl | rfl | rfl
  · left
    have e := ConcreteCategory.congr_hom (congr_app h2 (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    change ((horn₂₂.ι₀₂ ≫ simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.hom ≫ 𝟙 Q.{u}).app
      (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) = _ at e
    rw [Category.comp_id] at e
    exact e
  · right; left
    change ((simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.hom ≫ 𝟙 Q.{u}).app (op ⦋0⦌)) _ =
      squareShapeVertex 0 1 at h1
    rw [Category.comp_id] at h1
    exact h1
  · right; right
    have e := ConcreteCategory.congr_hom (congr_app h2 (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
    change ((horn₂₂.ι₀₂ ≫ simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.hom ≫ 𝟙 Q.{u}).app
      (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1) = _ at e
    rw [Category.comp_id] at e
    exact e

private theorem cospanBase_vertex_eq {X : SSet.{u}} (σ ρ : Q.{u} ⟶ X)
    (h : cospanBase ≫ ρ = cospanBase ≫ σ) :
    ρ.app (op ⦋0⦌) (squareShapeVertex 1 0) = σ.app (op ⦋0⦌) (squareShapeVertex 1 0) ∧
    ρ.app (op ⦋0⦌) (squareShapeVertex 0 1) = σ.app (op ⦋0⦌) (squareShapeVertex 0 1) ∧
    ρ.app (op ⦋0⦌) (squareShapeVertex 1 1) = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
  have h1 := squareComparison σ
  have h2 := squareComparison ρ
  have h3 := squareRightEdge σ
  have h4 := squareRightEdge ρ
  have hR : StronglySaturatedClasses.squareRightEdge ρ =
      StronglySaturatedClasses.squareRightEdge σ := by
    rw [← h4, ← h3]
    exact congrArg (horn₂₂.ι₀₂ ≫ ·) h
  refine ⟨?_, ?_, ?_⟩
  · exact ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  · have e := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌))
      (horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    exact h2.2.2.1.symm.trans (e.trans h1.2.2.1)
  · exact ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)

private theorem finite_horn22 : (Λ[2, 2] : SSet.{u}).Finite :=
  inferInstance

private theorem isLimitDiagram_of_finiteLimits {D : SSet.{u}}
    (hD : ∀ (K : SSet.{u}) [K.Finite] (g : K ⟶ D), ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = g ∧ IsLimitDiagram q)
    (g : (Λ[2, 2] : SSet.{u}) ⟶ D) :
    ∃ q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ D,
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ q = g ∧ IsLimitDiagram q :=
  @hD (Λ[2, 2] : SSet.{u}) finite_horn22 g

private theorem isZero_of_isPointed_of_isFinal {D : SSet.{u}} [D.Quasicategory]
    (hD : IsPointed D) {x : D _⦋0⦌} (hx : IsFinal D x) : IsZero D x := by
  obtain ⟨z, hz⟩ := hD
  exact isZero_of_isFinal hz hx

/-! ### Pointwise maximum family of squares -/

private def maxSimplex {n : SimplexCategoryᵒᵖ} (x y : I.{u}.obj n) : I.{u}.obj n :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k => max (stdSimplex.asOrderHom x k) (stdSimplex.asOrderHom y k),
      fun _ _ hij => max_le_max ((stdSimplex.asOrderHom x).monotone hij)
        ((stdSimplex.asOrderHom y).monotone hij)⟩)

private def maxSquare : Q.{u} ⊗ Q.{u} ⟶ Q.{u} where
  app _ := ↾fun z => (maxSimplex z.1.1 z.2.1, maxSimplex z.1.2 z.2.2)
  naturality _ _ _ := rfl

private theorem braiding_maxSquare : (β_ Q.{u} Q.{u}).hom ≫ maxSquare = maxSquare := by
  refine hom_ext_elements fun d z => Prod.ext ?_ ?_ <;>
    exact stdSimplex.ext _ _ fun k => max_comm _ _

private theorem maxSquare_zero_zero :
    lift (𝟙 Q.{u}) (SSet.const (squareShapeVertex 0 0)) ≫ maxSquare = 𝟙 Q.{u} := by
  refine hom_ext_elements fun d z => Prod.ext ?_ ?_ <;>
    exact stdSimplex.ext _ _ fun k => max_eq_left (Fin.zero_le _)

private theorem maxSquare_one_zero :
    lift (𝟙 Q.{u}) (SSet.const (squareShapeVertex 1 0)) ≫ maxSquare =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (snd I.{u} I.{u}) := by
  refine hom_ext_elements fun d z => Prod.ext ?_ ?_
  · exact stdSimplex.ext _ _ fun k => max_eq_right (Fin.le_last _)
  · exact stdSimplex.ext _ _ fun k => max_eq_left (Fin.zero_le _)

private theorem maxSquare_zero_one :
    lift (𝟙 Q.{u}) (SSet.const (squareShapeVertex 0 1)) ≫ maxSquare =
      lift (fst I.{u} I.{u}) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
  refine hom_ext_elements fun d z => Prod.ext ?_ ?_
  · exact stdSimplex.ext _ _ fun k => max_eq_left (Fin.zero_le _)
  · exact stdSimplex.ext _ _ fun k => max_eq_right (Fin.le_last _)

private theorem maxSquare_one_one :
    lift (𝟙 Q.{u}) (SSet.const (squareShapeVertex 1 1)) ≫ maxSquare =
      SSet.const (squareShapeVertex 1 1) := by
  refine hom_ext_elements fun d z => Prod.ext ?_ ?_ <;>
    exact stdSimplex.ext _ _ fun k => max_eq_right (Fin.le_last _)

private def maxFamily {X : SSet.{u}} (τ : Q.{u} ⟶ X) : Q.{u} ⟶ (ihom Q.{u}).obj X :=
  curry (maxSquare ≫ τ)

private theorem swapFamily_maxFamily {X : SSet.{u}} (τ : Q.{u} ⟶ X) :
    swapFamily (maxFamily τ) = maxFamily τ := by
  rw [swapFamily, maxFamily, uncurry_curry, ← Category.assoc, braiding_maxSquare]

private theorem maxFamily_evalAtVertex {X : SSet.{u}} (τ : Q.{u} ⟶ X) (i j : Fin 2) :
    maxFamily τ ≫ evalAtVertex (squareShapeVertex i j) X =
      lift (𝟙 Q.{u}) (SSet.const (squareShapeVertex i j)) ≫ maxSquare ≫ τ := by
  rw [comp_evalAtVertex, maxFamily, uncurry_curry, ← Category.assoc, ← braiding_maxSquare,
    ← Category.assoc, lift_braiding_hom, Category.assoc, braiding_maxSquare]

private theorem maxFamily_eval_zero_zero {X : SSet.{u}} (τ : Q.{u} ⟶ X) :
    maxFamily τ ≫ evalAtVertex (squareShapeVertex 0 0) X = τ := by
  rw [maxFamily_evalAtVertex, ← Category.assoc, maxSquare_zero_zero, Category.id_comp]

private theorem isPushout_and_isPullback_of_one_zero {X : SSet.{u}} [X.Quasicategory]
    (τ : Q.{u} ⟶ X) :
    let σ := maxFamily τ ≫ evalAtVertex (squareShapeVertex 1 0) X
    IsPushoutSquare σ ∧ IsPullbackSquare σ := by
  intro σ
  have hσ : σ = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (snd I.{u} I.{u}) ≫ τ := by
    change maxFamily τ ≫ evalAtVertex (squareShapeVertex 1 0) X = _
    rw [maxFamily_evalAtVertex, ← Category.assoc, maxSquare_one_zero]
  have h0 : SSet.ι₀ ≫ σ = SSet.const (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
    rw [hσ, ← Category.assoc]
    have hc : SSet.ι₀ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (snd I.{u} I.{u}) =
        SSet.const (squareShapeVertex 1 0) :=
      hom_ext_elements fun _ _ => Prod.ext (stdSimplex.ext _ _ fun _ => rfl)
        (stdSimplex.ext _ _ fun _ => rfl)
    rw [hc, SSet.const_comp]
  have h1 : SSet.ι₁ ≫ σ = SSet.const (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    rw [hσ, ← Category.assoc]
    have hc : SSet.ι₁ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (snd I.{u} I.{u}) =
        SSet.const (squareShapeVertex 1 1) :=
      hom_ext_elements fun _ _ => Prod.ext (stdSimplex.ext _ _ fun _ => rfl)
        (stdSimplex.ext _ _ fun _ => rfl)
    rw [hc, SSet.const_comp]
  exact ⟨isPushoutSquare_of_isEquivalenceEdge_ι σ (h0 ▸ isEquivalenceEdge_const _)
      (h1 ▸ isEquivalenceEdge_const _),
    isPullbackSquare_of_isEquivalenceEdge_ι σ (h0 ▸ isEquivalenceEdge_const _)
      (h1 ▸ isEquivalenceEdge_const _)⟩

private theorem isPushout_and_isPullback_of_zero_one {X : SSet.{u}} [X.Quasicategory]
    (τ : Q.{u} ⟶ X) :
    let σ := maxFamily τ ≫ evalAtVertex (squareShapeVertex 0 1) X
    IsPushoutSquare σ ∧ IsPullbackSquare σ := by
  intro σ
  have hσ : σ = lift (fst I.{u} I.{u}) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ τ := by
    change maxFamily τ ≫ evalAtVertex (squareShapeVertex 0 1) X = _
    rw [maxFamily_evalAtVertex, ← Category.assoc, maxSquare_zero_one]
  have h0 : leftCylinderEndpoint 0 I.{u} ≫ σ =
      SSet.const (τ.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
    rw [hσ, ← Category.assoc]
    have hc : leftCylinderEndpoint 0 I.{u} ≫
        lift (fst I.{u} I.{u}) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
        SSet.const (squareShapeVertex 0 1) :=
      hom_ext_elements fun _ _ => Prod.ext (stdSimplex.ext _ _ fun _ => rfl)
        (stdSimplex.ext _ _ fun _ => rfl)
    rw [hc, SSet.const_comp]
  have h1 : leftCylinderEndpoint 1 I.{u} ≫ σ =
      SSet.const (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    rw [hσ, ← Category.assoc]
    have hc : leftCylinderEndpoint 1 I.{u} ≫
        lift (fst I.{u} I.{u}) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
        SSet.const (squareShapeVertex 1 1) :=
      hom_ext_elements fun _ _ => Prod.ext (stdSimplex.ext _ _ fun _ => rfl)
        (stdSimplex.ext _ _ fun _ => rfl)
    rw [hc, SSet.const_comp]
  exact ⟨isPushoutSquare_of_isEquivalenceEdge_leftCylinderEndpoint σ
      (h0 ▸ isEquivalenceEdge_const _) (h1 ▸ isEquivalenceEdge_const _),
    isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint σ
      (h0 ▸ isEquivalenceEdge_const _) (h1 ▸ isEquivalenceEdge_const _)⟩

private theorem isPushout_and_isPullback_of_one_one {X : SSet.{u}} [X.Quasicategory]
    (τ : Q.{u} ⟶ X) :
    let σ := maxFamily τ ≫ evalAtVertex (squareShapeVertex 1 1) X
    IsPushoutSquare σ ∧ IsPullbackSquare σ := by
  intro σ
  have hconst : σ = SSet.const (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    change maxFamily τ ≫ evalAtVertex (squareShapeVertex 1 1) X = _
    rw [maxFamily_evalAtVertex, ← Category.assoc, maxSquare_one_one, SSet.const_comp]
  have h0 : SSet.ι₀ ≫ σ = SSet.const (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    rw [hconst, SSet.comp_const]
  have h1 : SSet.ι₁ ≫ σ = SSet.const (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    rw [hconst, SSet.comp_const]
  exact ⟨isPushoutSquare_of_isEquivalenceEdge_ι σ (h0 ▸ isEquivalenceEdge_const _)
      (h1 ▸ isEquivalenceEdge_const _),
    isPullbackSquare_of_isEquivalenceEdge_ι σ (h0 ▸ isEquivalenceEdge_const _)
      (h1 ▸ isEquivalenceEdge_const _)⟩

private theorem isPushoutSquare_maxFamily {C : SSet.{u}} [C.Quasicategory]
    (τ : Q.{u} ⟶ C) (hτ : IsPushoutSquare τ) : IsPushoutSquare (maxFamily τ) := by
  have hpt (v : Q.{u} _⦋0⦌) : IsColimitDiagram ((horn20RightConeIsoSquare.hom ≫ maxFamily τ) ≫
      evalAtVertex v C) := by
    obtain ⟨i, j, rfl⟩ := square_vertex_cases v
    rw [Category.assoc]
    match i, j with
    | 0, 0 => rw [maxFamily_eval_zero_zero]; exact hτ
    | 0, 1 => exact (isPushout_and_isPullback_of_zero_one τ).1
    | 1, 0 => exact (isPushout_and_isPullback_of_one_zero τ).1
    | 1, 1 => exact (isPushout_and_isPullback_of_one_one τ).1
  exact (isColimitDiagram_functorSimplicialSet_iff _ fun v =>
    ⟨_, (Category.assoc _ _ _).symm, hpt v⟩).mpr hpt

/-! ### Pullback families with strict endpoint projections -/

private theorem fixedBase {T B Q' D : SSet.{u}} (i : B ⟶ Q')
    (s : T ⟶ (ihom Q').obj D) (ρ : Q' ⟶ (ihom T).obj D)
    (h : i ≫ ρ = i ≫ swapFamily s) :
    i ▷ T ≫ uncurry (swapFamily ρ) = i ▷ T ≫ uncurry s := by
  have he : swapFamily ρ ≫ (pre i).app D = s ≫ (pre i).app D := by
    apply_fun swapFamily at h
    rwa [← swapFamily_swapFamily ρ, comp_swapFamily, comp_swapFamily,
      swapFamily_swapFamily, swapFamily_swapFamily] at h
  rw [← uncurry_pre_app, ← uncurry_pre_app, he]

private theorem evaluateCone {K X D : SSet.{u}} (p : K ⟶ X)
    (c l : (simplicialOvercategory p) _⦋0⦌) (e : Edge c l) (f : X ⟶ D) :
    ∃ x y : (simplicialOvercategory (p ≫ f)) _⦋0⦌,
      (simplicialOvercategoryVertexEquiv (p ≫ f) x).val =
        (simplicialOvercategoryVertexEquiv p c).val ≫ f ∧
      (simplicialOvercategoryVertexEquiv (p ≫ f) y).val =
        (simplicialOvercategoryVertexEquiv p l).val ≫ f ∧
      ∃ d : Edge x y, SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm (e.map (simplicialOvercategoryProjection p)).edge ≫ f) =
        (d.map (simplicialOvercategoryProjection (p ≫ f))).edge := by
  refine ⟨_, _, simplicialOvercategoryVertexEquiv_postcomp p f c,
    simplicialOvercategoryVertexEquiv_postcomp p f l,
    e.map (simplicialOvercategoryPostcomp p f), ?_⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom
    (congr_app (simplicialOvercategoryPostcomp_projection p f).symm (op ⦋1⦌)) e.edge

private theorem exists_pullbackFamily_comparison_strict {T D : SSet.{u}} [D.Quasicategory]
    (s : T ⟶ (ihom Q.{u}).obj D)
    (h : ∀ t : T _⦋0⦌,
      let σ := (functionSpaceVertexEquiv Q.{u} D).symm (s.app (op ⦋0⦌) t)
      ∃ q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ D,
        simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ q =
          cospanBase ≫ σ ∧ IsLimitDiagram q) :
    ∃ (r : T ⟶ (ihom Q.{u}).obj D) (η : T ⟶ (ihom I.{u}).obj D),
      cospanBase ▷ T ≫ uncurry r = cospanBase ▷ T ≫ uncurry s ∧
      η ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D =
        s ≫ evalAtVertex (squareShapeVertex 0 0) D ∧
      η ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D =
        r ≫ evalAtVertex (squareShapeVertex 0 0) D ∧
      IsPullbackSquare (swapFamily r) ∧
      ∀ t : T _⦋0⦌,
        let σ := (functionSpaceVertexEquiv Q.{u} D).symm (s.app (op ⦋0⦌) t)
        let ρ := (functionSpaceVertexEquiv Q.{u} D).symm (r.app (op ⦋0⦌) t)
        let a := (functionSpaceVertexEquiv I.{u} D).symm (η.app (op ⦋0⦌) t)
        IsPullbackSquare ρ ∧ ComparisonProp σ ρ a := by
  let q := horn22LeftConeIsoSquare.hom ≫ swapFamily s
  let p := simplicialJoinInr Δ[0] _ ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have pt (t : T _⦋0⦌) : ∃ d : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ D,
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ d = p ≫ evalAtVertex t D ∧
        IsLimitDiagram d := by
    simpa only [p, q, cospanBase, Category.assoc, swapFamily_evaluation] using h t
  obtain ⟨d, hd, hlim, point⟩ := exists_pointwiseLimitDiagram p pt
  let l := (simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩
  have hl : IsInfinityLimit p l := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    simpa only [l, Equiv.apply_symm_apply] using hlim
  obtain ⟨e, hs, ht⟩ := LeanFormalizations.Quasicategories.IsFinal.exists_hom hl c
  let E : Edge c l := Edge.mk e hs ht
  let ρ := horn22LeftConeIsoSquare.inv ≫ d
  have hρ : horn22LeftConeIsoSquare.hom ≫ ρ = d := Iso.hom_inv_id_assoc _ _
  let a : I.{u} ⟶ (ihom T).obj D :=
    SSet.yonedaEquiv.symm (E.map (simplicialOvercategoryProjection p)).edge
  have ha0 : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      functionSpaceVertexEquiv T D (s ≫ evalAtVertex (squareShapeVertex 0 0) D) := by
    have hsrc := (E.map (simplicialOvercategoryProjection p)).src_eq
    have h0 : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        ((ihom T).obj D).δ 1 (E.map (simplicialOvercategoryProjection p)).edge := by
      have hh := stdSimplex.yonedaEquiv_δ_comp a (1 : Fin 2)
      rw [Equiv.apply_symm_apply, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const] at hh
      exact hh
    rw [h0, hsrc]
    change (simplicialOvercategoryProjection p).app (op ⦋0⦌) c = _
    rw [squareCone_projection (swapFamily s), swapFamily_app]
  have ha1 : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      functionSpaceVertexEquiv T D (swapFamily ρ ≫ evalAtVertex (squareShapeVertex 0 0) D) := by
    have htgt := (E.map (simplicialOvercategoryProjection p)).tgt_eq
    have h1 : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        ((ihom T).obj D).δ 0 (E.map (simplicialOvercategoryProjection p)).edge := by
      have hh := stdSimplex.yonedaEquiv_δ_comp a (0 : Fin 2)
      rw [Equiv.apply_symm_apply, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const] at hh
      exact hh
    rw [h1, htgt]
    have hproj : (simplicialOvercategoryProjection p).app (op ⦋0⦌) l =
        ρ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
      have hs := (squareOfCone_spec (swapFamily s) l).2.2.1
      have hρ_eq : horn22LeftConeIsoSquare.inv ≫ (simplicialOvercategoryVertexEquiv p l).val = ρ := by
        simp only [l, Equiv.apply_symm_apply, ρ]
      exact (hρ_eq ▸ hs).symm
    rw [hproj, ← swapFamily_swapFamily ρ, swapFamily_app, swapFamily_swapFamily]
  refine ⟨swapFamily ρ, swapFamily a, fixedBase cospanBase s ρ ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [cospanBase]
    rw [Category.assoc, hρ, Category.assoc]
    exact hd
  · rw [swapFamily_evaluation, ha0, Equiv.symm_apply_apply]
  · rw [swapFamily_evaluation, ha1, Equiv.symm_apply_apply]
  · rw [swapFamily_swapFamily, IsPullbackSquare, hρ]
    exact hlim
  · intro t
    have ev := evaluateCone p c l E (evalAtVertex t D)
    have hp : p ≫ evalAtVertex t D =
        simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.hom ≫
          swapFamily s ≫ evalAtVertex t D := by
      simp only [p, q, Category.assoc]
    rw [hp] at ev
    simp only [c, l, Equiv.apply_symm_apply, q, Category.assoc] at ev
    obtain ⟨x, y, hx, hy, he⟩ := ev
    rw [← swapFamily_evaluation s t, ← swapFamily_evaluation (swapFamily ρ) t,
      ← swapFamily_evaluation (swapFamily a) t, swapFamily_swapFamily, swapFamily_swapFamily]
    have hx' := congrArg (simplicialOvercategoryVertexEquiv _).symm
      (Subtype.ext hx : simplicialOvercategoryVertexEquiv _ x = ⟨_, rfl⟩)
    rw [Equiv.symm_apply_apply] at hx'
    subst x
    refine ⟨?_, y, ?_, ?_, ?_⟩
    · rw [IsPullbackSquare, ← Category.assoc, hρ]
      exact point t
    · rw [isInfinityLimit_iff_isLimitDiagram, hy]
      exact point t
    · rw [hy, ← Category.assoc, hρ]
    · exact he

/-! ### Pullback of equivalence edges is an equivalence edge -/

private theorem δ₂_triangle10_eq :
    stdSimplex.δ (2 : Fin 3) ≫ triangle10.{u} = SSet.ι₀ :=
  SSet.yonedaEquiv.injective (Prod.ext
    (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
    (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))

private theorem δ₀_triangle01_eq :
    stdSimplex.δ (0 : Fin 3) ≫ triangle01.{u} = SSet.ι₁ :=
  SSet.yonedaEquiv.injective (Prod.ext
    (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
    (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))

private theorem δ₂_triangle01_eq :
    stdSimplex.δ (2 : Fin 3) ≫ triangle01.{u} = leftCylinderEndpoint 0 I.{u} :=
  SSet.yonedaEquiv.injective (Prod.ext
    (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
    (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))

private theorem δ₀_triangle10_eq :
    stdSimplex.δ (0 : Fin 3) ≫ triangle10.{u} = leftCylinderEndpoint 1 I.{u} :=
  SSet.yonedaEquiv.injective (Prod.ext
    (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
    (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))

private theorem isEquivalenceEdge_of_isPullbackSquare_arrow {D : SSet.{u}} [D.Quasicategory]
    (σ : Q.{u} ⟶ (ihom I.{u}).obj D)
    (h0 : IsPullbackSquare (σ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D))
    (h1 : IsPullbackSquare (σ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D))
    (h10 : IsEquivalenceEdge ((functionSpaceVertexEquiv I.{u} D).symm
      (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))))
    (h01 : IsEquivalenceEdge ((functionSpaceVertexEquiv I.{u} D).symm
      (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))))
    (h11 : IsEquivalenceEdge ((functionSpaceVertexEquiv I.{u} D).symm
      (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    IsEquivalenceEdge ((functionSpaceVertexEquiv I.{u} D).symm
      (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
  have : InnerFibration (arrowEndpoint D 1) := arrowTarget_innerFibration
  have := quasicategory_ihom I.{u} D
  let S : Q.{u} ⟶ (ihom I.{u}).obj D :=
    curry (lift (snd I.{u} Q.{u} ≫ snd I.{u} I.{u})
      (lift (snd I.{u} Q.{u} ≫ fst I.{u} I.{u}) (fst I.{u} Q.{u})) ≫ uncurry σ)
  have hS0 : SSet.ι₀ ≫ S =
      horizontalArrowDiagram (σ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D) := by
    apply uncurry_injective
    apply (cancel_epi (β_ I.{u} I.{u}).hom).1
    rw [uncurry_horizontalArrowDiagram, uncurry_natural_left, uncurry_curry, comp_evalAtVertex]
    simp only [← Category.assoc]
    congr 1
  have hS1 : SSet.ι₁ ≫ S =
      horizontalArrowDiagram (σ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D) := by
    apply uncurry_injective
    apply (cancel_epi (β_ I.{u} I.{u}).hom).1
    rw [uncurry_horizontalArrowDiagram, uncurry_natural_left, uncurry_curry, comp_evalAtVertex]
    simp only [← Category.assoc]
    congr 1
  have hS_vert (a b : Fin 2) :
      leftCylinderEndpoint a I.{u} ≫ S ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm b) D =
        (functionSpaceVertexEquiv I.{u} D).symm (σ.app (op ⦋0⦌) (squareShapeVertex a b)) := by
    rw [← swapFamily_evaluation σ (squareShapeVertex a b), comp_evalAtVertex, swapFamily,
      comp_evalAtVertex, uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc,
      ← Category.assoc]
    congr 1
  have hc0 : IsPCartesianEdge (arrowEndpoint D 1) (SSet.ι₀ ≫ S) := by
    rw [hS0]
    exact (isCartesianEdge_horizontalArrowDiagram_iff _).2 h0
  have hc1 : IsPCartesianEdge (arrowEndpoint D 1) (SSet.ι₁ ≫ S) := by
    rw [hS1]
    exact (isCartesianEdge_horizontalArrowDiagram_iff _).2 h1
  have heq_right : IsEquivalenceEdge (leftCylinderEndpoint 1 I.{u} ≫ S) := by
    rw [isEquivalenceEdge_iff_pointwise]
    intro v
    obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    rw [← comp_evalAtVertex, Category.assoc, hS_vert 1 b]
    fin_cases b
    · exact h10
    · exact h11
  have hc_right : IsPCartesianEdge (arrowEndpoint D 1) (leftCylinderEndpoint 1 I.{u} ≫ S) := by
    have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint D 1)
      (Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 1 I.{u} ≫ S)))).1 heq_right).1
    simpa only [Edge.mk'_edge, Equiv.symm_apply_apply] using h
  have hdiag : IsPCartesianEdge (arrowEndpoint D 1) ((stdSimplex.δ (1 : Fin 3) ≫ triangle10) ≫ S) := by
    have h := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint D 1)
      (triangle10 ≫ S) (by rw [← Category.assoc, δ₀_triangle10_eq]; exact hc_right)).1
      (by rw [← Category.assoc, δ₂_triangle10_eq]; exact hc0)
    rwa [← Category.assoc] at h
  have hc_left : IsPCartesianEdge (arrowEndpoint D 1) (leftCylinderEndpoint 0 I.{u} ≫ S) := by
    have h := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint D 1)
      (triangle01 ≫ S) (by rw [← Category.assoc, δ₀_triangle01_eq]; exact hc1)).2
      (by rw [← Category.assoc, δ₁_triangle01, ← δ₁_triangle10]; exact hdiag)
    rwa [← Category.assoc, δ₂_triangle01_eq] at h
  have h_end (b : Fin 2) :
      (leftCylinderEndpoint 0 I.{u} ≫ S) ≫ arrowEndpoint D b =
        (functionSpaceVertexEquiv I.{u} D).symm (σ.app (op ⦋0⦌) (squareShapeVertex 0 b)) := by
    rw [Category.assoc, arrowEndpoint_eq_eval]
    exact hS_vert 0 b
  have h_tgt : IsEquivalenceEdge ((leftCylinderEndpoint 0 I.{u} ≫ S) ≫ arrowEndpoint D 1) := by
    rw [h_end 1]; exact h01
  have h_src := (isCartesianEdge_arrowTarget_iff_isEquivalenceEdge _ h_tgt).1 hc_left
  rwa [h_end 0] at h_src

private theorem isEquivalenceEdge_pullback_family {D : SSet.{u}} [D.Quasicategory]
    (hDlim : ∀ (K : SSet.{u}) [K.Finite] (g : K ⟶ D), ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = g ∧ IsLimitDiagram q)
    {S P : I.{u} ⟶ (ihom Q.{u}).obj ((ihom I.{u}).obj D)}
    (hbase : cospanBase ▷ I.{u} ≫ uncurry P = cospanBase ▷ I.{u} ≫ uncurry S)
    (hP_pt : ∀ w : I.{u} _⦋0⦌,
      IsPullbackSquare ((functionSpaceVertexEquiv Q.{u} ((ihom I.{u}).obj D)).symm (P.app (op ⦋0⦌) w)))
    (hS_cospan : ∀ i j : Fin 2, (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) →
      IsEquivalenceEdge (S ≫ evalAtVertex (squareShapeVertex i j) ((ihom I.{u}).obj D))) :
    IsEquivalenceEdge (P ≫ evalAtVertex (squareShapeVertex 0 0) ((ihom I.{u}).obj D)) := by
  let Y := (ihom I.{u}).obj D
  have : Y.Quasicategory := quasicategory_ihom I.{u} D
  rw [isEquivalenceEdge_iff_pointwise]
  intro v
  obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  rw [← comp_evalAtVertex, Category.assoc]
  let evb := evalAtVertex (stdSimplex.obj₀Equiv.symm b) D
  let σb : Q.{u} ⟶ (ihom I.{u}).obj D := swapFamily P ≫ (ihom I.{u}).map evb
  have hσb_ev (w : Fin 2) : σb ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm w) D =
      (functionSpaceVertexEquiv Q.{u} Y).symm (P.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm w)) ≫ evb := by
    dsimp only [σb]
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, swapFamily_evaluation]
  have hσb_pb (w : Fin 2) : IsPullbackSquare (σb ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm w) D) := by
    rw [hσb_ev w]
    exact (isLimitDiagram_functor_iff (horn22LeftConeIsoSquare.hom ≫ _) fun _ =>
      isLimitDiagram_of_finiteLimits hDlim _).1 (hP_pt (stdSimplex.obj₀Equiv.symm w))
      (stdSimplex.obj₀Equiv.symm b)
  have hσb_vert (i j : Fin 2) :
      (functionSpaceVertexEquiv I.{u} D).symm (σb.app (op ⦋0⦌) (squareShapeVertex i j)) =
        P ≫ evalAtVertex (squareShapeVertex i j) Y ≫ evb := by
    apply (functionSpaceVertexEquiv I.{u} D).injective
    rw [Equiv.apply_symm_apply]
    dsimp only [σb]
    change ((ihom I.{u}).map evb).app (op ⦋0⦌) ((swapFamily P).app (op ⦋0⦌) (squareShapeVertex i j)) = _
    rw [swapFamily_app, functionSpaceVertexEquiv_post, Category.assoc]
  have hbase_swap : cospanBase ≫ swapFamily P = cospanBase ≫ swapFamily S := by
    rw [comp_swapFamily, comp_swapFamily]
    congr 1
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_pre_app, hbase]
  have hcorners := cospanBase_vertex_eq (swapFamily S) (swapFamily P) hbase_swap
  have hσb_cospan (i j : Fin 2) (hij : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1)) :
      IsEquivalenceEdge ((functionSpaceVertexEquiv I.{u} D).symm (σb.app (op ⦋0⦌) (squareShapeVertex i j))) := by
    rw [hσb_vert i j]
    have hPS : P ≫ evalAtVertex (squareShapeVertex i j) Y =
        S ≫ evalAtVertex (squareShapeVertex i j) Y := by
      apply (functionSpaceVertexEquiv I.{u} Y).injective
      rw [← swapFamily_app, ← swapFamily_app]
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcorners.1
      · exact hcorners.2.1
      · exact hcorners.2.2
    rw [← Category.assoc, hPS]
    have hS := (isEquivalenceEdge_iff_pointwise _).1 (hS_cospan i j hij) (stdSimplex.obj₀Equiv.symm b)
    rwa [← comp_evalAtVertex] at hS
  have hres := isEquivalenceEdge_of_isPullbackSquare_arrow σb (hσb_pb 0) (hσb_pb 1)
    (hσb_cospan 1 0 (Or.inl ⟨rfl, rfl⟩)) (hσb_cospan 0 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    (hσb_cospan 1 1 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  rwa [hσb_vert 0 0, ← Category.assoc] at hres

/-! ### Homotopy-category utilities -/

private def edgeOfArrowAt {D : SSet.{u}} {x y : D _⦋0⦌} (f : I.{u} ⟶ D)
    (hx : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x)
    (hy : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y) : Edge x y :=
  Edge.mk (SSet.yonedaEquiv f)
    (by
      have h := stdSimplex.yonedaEquiv_δ_comp f (1 : Fin 2)
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h
      exact h.symm.trans hx)
    (by
      have h := stdSimplex.yonedaEquiv_δ_comp f (0 : Fin 2)
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h
      exact h.symm.trans hy)

private theorem composite_of_homMk_eq {D : SSet.{u}} [D.Quasicategory]
    {x y z : D _⦋0⦌} {f g h : I.{u} ⟶ D}
    {hf0 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x}
    {hf1 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y}
    {hg0 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y}
    {hg1 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = z}
    {hh0 : h.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x}
    {hh1 : h.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = z}
    (heq : homMk (edgeOfArrowAt f hf0 hf1) ≫ homMk (edgeOfArrowAt g hg0 hg1) =
      homMk (edgeOfArrowAt h hh0 hh1)) :
    CompositeProp f g h := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq heq
  refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]; exact Equiv.symm_apply_apply _ _
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]; exact Equiv.symm_apply_apply _ _
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]; exact Equiv.symm_apply_apply _ _

private theorem homMk_square_comm_edges {D : SSet.{u}} [D.Quasicategory] (σ : Q.{u} ⟶ D)
    {x00 x10 x01 x11 : D _⦋0⦌}
    {e01 : Edge x00 x10} {e12 : Edge x10 x11} {d01 : Edge x00 x01} {d12 : Edge x01 x11}
    (h01 : SSet.yonedaEquiv (SSet.ι₀ ≫ σ) = e01.edge)
    (h12 : SSet.yonedaEquiv (leftCylinderEndpoint 1 I.{u} ≫ σ) = e12.edge)
    (hd01 : SSet.yonedaEquiv (leftCylinderEndpoint 0 I.{u} ≫ σ) = d01.edge)
    (hd12 : SSet.yonedaEquiv (SSet.ι₁ ≫ σ) = d12.edge) :
    homMk e01 ≫ homMk e12 = homMk d01 ≫ homMk d12 := by
  have hdiag0 : D.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ triangle10 ≫ σ)) = x00 := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ triangle10.{u} =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₀ :=
      SSet.yonedaEquiv.injective (Prod.ext
        (stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
        (stdSimplex.ext _ _ fun k => by fin_cases k; rfl))
    rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% h1, stdSimplex.yonedaEquiv_δ_comp, h01,
      e01.src_eq]
  have hdiag1 : D.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ triangle10 ≫ σ)) = x11 := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ triangle10.{u} =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁ :=
      SSet.yonedaEquiv.injective (Prod.ext
        (stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
        (stdSimplex.ext _ _ fun k => by fin_cases k; rfl))
    rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% h1, stdSimplex.yonedaEquiv_δ_comp, hd12,
      d12.tgt_eq]
  let diag : Edge x00 x11 := Edge.mk _ hdiag0 hdiag1
  have h1 : homMk e01 ≫ homMk e12 = homMk diag := by
    apply SSet.HomotopyCategory.homMk_comp_homMk
    exact Edge.CompStruct.mk (SSet.yonedaEquiv (triangle10 ≫ σ))
      (by
        change D.δ 2 (SSet.yonedaEquiv (triangle10 ≫ σ)) = e01.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ₂_triangle10_eq, h01])
      (by
        change D.δ 0 (SSet.yonedaEquiv (triangle10 ≫ σ)) = e12.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ₀_triangle10_eq, h12])
      (by
        change D.δ 1 (SSet.yonedaEquiv (triangle10 ≫ σ)) = diag.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
  have h2 : homMk d01 ≫ homMk d12 = homMk diag := by
    apply SSet.HomotopyCategory.homMk_comp_homMk
    exact Edge.CompStruct.mk (SSet.yonedaEquiv (triangle01 ≫ σ))
      (by
        change D.δ 2 (SSet.yonedaEquiv (triangle01 ≫ σ)) = d01.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ₂_triangle01_eq, hd01])
      (by
        change D.δ 0 (SSet.yonedaEquiv (triangle01 ≫ σ)) = d12.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ₀_triangle01_eq, hd12])
      (by
        change D.δ 1 (SSet.yonedaEquiv (triangle01 ≫ σ)) = diag.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ₁_triangle01, ← δ₁_triangle10,
          Category.assoc]; rfl)
  exact h1.trans h2.symm

private theorem isIso_edgeOfArrowAt_of_isEquivalenceEdge {D : SSet.{u}} [D.Quasicategory]
    {x y : D _⦋0⦌} (f : I.{u} ⟶ D)
    (hx : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x)
    (hy : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y)
    (hf : IsEquivalenceEdge f) : IsIso (homMk (edgeOfArrowAt f hx hy)) :=
  isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv f)) (edgeOfArrowAt f hx hy) rfl hf

private theorem yonedaEquiv_const_edge {D : SSet.{u}} (x : D _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const (X := I.{u}) x) = (Edge.id x).edge := by
  change SSet.yonedaEquiv (SSet.const (X := I.{u}) x) = D.σ 0 x
  rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
    SSet.yonedaEquiv_const]

private theorem uncurry_arrowEdge_sides {D : SSet.{u}} (e : I.{u} ⟶ (ihom I.{u}).obj D) :
    SSet.ι₀ ≫ uncurry e =
      (functionSpaceVertexEquiv I.{u} D).symm (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∧
    SSet.ι₁ ≫ uncurry e =
      (functionSpaceVertexEquiv I.{u} D).symm (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∧
    leftCylinderEndpoint 0 I.{u} ≫ uncurry e = e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D ∧
    leftCylinderEndpoint 1 I.{u} ≫ uncurry e = e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← swapFamily_evaluation e (stdSimplex.obj₀Equiv.symm 0), swapFamily, comp_evalAtVertex,
      uncurry_curry, ← Category.assoc, lift_braiding_hom]; rfl
  · rw [← swapFamily_evaluation e (stdSimplex.obj₀Equiv.symm 1), swapFamily, comp_evalAtVertex,
      uncurry_curry, ← Category.assoc, lift_braiding_hom]; rfl
  · rw [comp_evalAtVertex]; rfl
  · rw [comp_evalAtVertex]; rfl

private theorem homMk_arrowEdge_comm {D : SSet.{u}} [D.Quasicategory]
    (e : I.{u} ⟶ (ihom I.{u}).obj D) {x00 x10 x01 x11 : D _⦋0⦌}
    {e01 : Edge x00 x10} {e12 : Edge x10 x11} {d01 : Edge x00 x01} {d12 : Edge x01 x11}
    (h0 : SSet.yonedaEquiv ((functionSpaceVertexEquiv I.{u} D).symm
      (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = e01.edge)
    (h1 : SSet.yonedaEquiv (e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D) = e12.edge)
    (h2 : SSet.yonedaEquiv (e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D) = d01.edge)
    (h3 : SSet.yonedaEquiv ((functionSpaceVertexEquiv I.{u} D).symm
      (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) = d12.edge) :
    homMk e01 ≫ homMk e12 = homMk d01 ≫ homMk d12 := by
  obtain ⟨s0, s1, s2, s3⟩ := uncurry_arrowEdge_sides e
  exact homMk_square_comm_edges (uncurry e) (by rw [s0]; exact h0) (by rw [s3]; exact h1)
    (by rw [s2]; exact h2) (by rw [s1]; exact h3)

/-! ### Helper 1: Comparing the pointwise-maximum family to coherent suspensions -/

private theorem exists_maxToSuspension_homotopy {C : SSet.{u}} [C.Quasicategory]
    (hC : IsPointed C) (hCcolim : AdmitsFiniteColimits C)
    (τ : Q.{u} ⟶ C) (hτ : IsPushoutSquare τ) :
    ∃ (s : Q.{u} ⟶ (ihom Q.{u}).obj C) (Φ : Q.{u} ⊗ I.{u} ⟶ (ihom Q.{u}).obj C),
      s ≫ evalAtVertex (squareShapeVertex 0 0) C = τ ∧
      (∀ i j : Fin 2,
        let σ := (functionSpaceVertexEquiv Q.{u} C).symm (s.app (op ⦋0⦌) (squareShapeVertex i j))
        (IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
          IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) ∧ IsPushoutSquare σ) ∧
      SSet.ι₀ ≫ Φ = maxFamily τ ∧
      SSet.ι₁ ≫ Φ = s ∧
      Φ ≫ evalAtVertex (squareShapeVertex 0 0) C = fst Q.{u} I.{u} ≫ τ := by
  have hPush : AdmitsPushouts C :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C).1 hCcolim).2
  have hCof : ∀ f : I.{u} ⟶ C, HasCofiber f := hasCofiber_of_admitsPushouts hC hPush
  obtain ⟨σ_susp, hσ_susp⟩ := exists_isSuspensionSection hC hCof
  let s : Q.{u} ⟶ (ihom Q.{u}).obj C := τ ≫ σ_susp
  have hs00 : s ≫ evalAtVertex (squareShapeVertex 0 0) C = τ := by
    dsimp only [s]
    rw [Category.assoc, hσ_susp.comp_evalAtVertex_zero_zero, Category.comp_id]
  have hs_sq (i j : Fin 2) :
      let σ := (functionSpaceVertexEquiv Q.{u} C).symm (s.app (op ⦋0⦌) (squareShapeVertex i j))
      (IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) ∧ IsPushoutSquare σ := by
    have h := (isSuspensionSection_iff.1 hσ_susp).2 (τ.app (op ⦋0⦌) (squareShapeVertex i j))
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  let E := (ihom Q.{u}).obj C
  have : E.Quasicategory := quasicategory_ihom Q.{u} C
  have : ((ihom Q.{u}).obj E).Quasicategory := quasicategory_ihom Q.{u} E
  let t' : Q.{u} ⟶ E := swapFamily (maxFamily τ)
  let s' : Q.{u} ⟶ E := swapFamily s
  have ht'_eq : t' = maxFamily τ := swapFamily_maxFamily τ
  have ht'_push : IsPushoutSquare t' := ht'_eq ▸ isPushoutSquare_maxFamily τ hτ
  have hs'_fin (k l : Fin 2) (hkl : (k = 1 ∧ l = 0) ∨ (k = 0 ∧ l = 1)) :
      IsFinal E (s'.app (op ⦋0⦌) (squareShapeVertex k l)) := by
    refine isFinal_functor_of_pointwise fun v => ?_
    obtain ⟨i, j, rfl⟩ := square_vertex_cases v
    have hev : (evalAtVertex (squareShapeVertex i j) C).app (op ⦋0⦌)
        (s'.app (op ⦋0⦌) (squareShapeVertex k l)) =
        ((functionSpaceVertexEquiv Q.{u} C).symm (s.app (op ⦋0⦌) (squareShapeVertex i j))).app
          (op ⦋0⦌) (squareShapeVertex k l) := by
      change (s' ≫ evalAtVertex (squareShapeVertex i j) C).app (op ⦋0⦌) _ = _
      rw [swapFamily_evaluation]
    rw [hev]
    rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hs_sq i j).1.1.2
    · exact (hs_sq i j).1.2.2
  let vτ : E _⦋0⦌ := functionSpaceVertexEquiv Q.{u} C τ
  have ht'00 : (evalAtVertex (squareShapeVertex 0 0) E).app (op ⦋0⦌)
      (functionSpaceVertexEquiv Q.{u} E t') = vτ := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv, swapFamily_app, maxFamily_eval_zero_zero]
  have hs'00 : (evalAtVertex (squareShapeVertex 0 0) E).app (op ⦋0⦌)
      (functionSpaceVertexEquiv Q.{u} E s') = vτ := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv, swapFamily_app, hs00]
  obtain ⟨ψ, hmap, -⟩ := HasSquareMap.existsUnique ht'_push rfl
    (by rw [evalAtVertex_app_functionSpaceVertexEquiv]; exact hs'_fin 1 0 (Or.inl ⟨rfl, rfl⟩))
    (by rw [evalAtVertex_app_functionSpaceVertexEquiv]; exact hs'_fin 0 1 (Or.inr ⟨rfl, rfl⟩))
    ht'00 hs'00 rfl rfl (𝟙 (HomotopyCategory.mk vτ))
  obtain ⟨b, hb⟩ := exists_edge_of_homotopyCategory_hom ψ
  obtain ⟨eΦ, heΦ00, -⟩ := hmap.exists_edge (Edge.id vτ) (SSet.HomotopyCategory.homMk_id vτ) b hb
  let eΦ_hom : I.{u} ⟶ (ihom Q.{u}).obj E := SSet.yonedaEquiv.symm eΦ.edge
  let Φ : Q.{u} ⊗ I.{u} ⟶ (ihom Q.{u}).obj C := swapCylinder (uncurry eΦ_hom)
  have hΦ_ι₀ : SSet.ι₀ ≫ Φ = maxFamily τ := by
    rw [ι₀_swapCylinder]
    have h0 : SSet.ι₀ ≫ uncurry eΦ_hom = t' := by
      have hsrc : stdSimplex.δ (1 : Fin 2) ≫ eΦ_hom =
          SSet.const (functionSpaceVertexEquiv Q.{u} E t') := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, eΦ.src_eq, SSet.yonedaEquiv_const]
      have h_lift : (SSet.ι₀ : Q.{u} ⟶ Q.{u} ⊗ I.{u}) =
          lift (𝟙 Q.{u}) (stdSimplex.isTerminalObj₀.from Q.{u}) ≫ Q.{u} ◁ stdSimplex.δ (1 : Fin 2) :=
        hom_ext_elements fun _ _ => Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl)
      rw [h_lift, Category.assoc, ← uncurry_natural_left, hsrc]
      have h3 : (SSet.const (functionSpaceVertexEquiv Q.{u} E t') : Δ[0] ⟶ _) =
          curry (fst Q.{u} (Δ[0] : SSet.{u}) ≫ t') := by
        apply uncurry_injective
        rw [uncurry_curry]
        have h4 := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint t' Δ[0]
        have h5 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        simpa [LeanFormalizations.Quasicategories.functionSpaceDiagramPoint,
          SSet.yonedaEquiv_symm_zero, h5] using h4
      rw [h3, uncurry_curry, lift_fst_assoc, Category.id_comp]
    rw [h0, swapFamily_swapFamily]
  have hΦ_ι₁ : SSet.ι₁ ≫ Φ = s := by
    rw [ι₁_swapCylinder]
    have h1 : SSet.ι₁ ≫ uncurry eΦ_hom = s' := by
      have htgt : stdSimplex.δ (0 : Fin 2) ≫ eΦ_hom =
          SSet.const (functionSpaceVertexEquiv Q.{u} E s') := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, eΦ.tgt_eq, SSet.yonedaEquiv_const]
      have h_lift : (SSet.ι₁ : Q.{u} ⟶ Q.{u} ⊗ I.{u}) =
          lift (𝟙 Q.{u}) (stdSimplex.isTerminalObj₀.from Q.{u}) ≫ Q.{u} ◁ stdSimplex.δ (0 : Fin 2) :=
        hom_ext_elements fun _ _ => Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl)
      rw [h_lift, Category.assoc, ← uncurry_natural_left, htgt]
      have h3 : (SSet.const (functionSpaceVertexEquiv Q.{u} E s') : Δ[0] ⟶ _) =
          curry (fst Q.{u} (Δ[0] : SSet.{u}) ≫ s') := by
        apply uncurry_injective
        rw [uncurry_curry]
        have h4 := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint s' Δ[0]
        have h5 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        simpa [LeanFormalizations.Quasicategories.functionSpaceDiagramPoint,
          SSet.yonedaEquiv_symm_zero, h5] using h4
      rw [h3, uncurry_curry, lift_fst_assoc, Category.id_comp]
    rw [h1, swapFamily_swapFamily]
  have hΦ_00 : Φ ≫ evalAtVertex (squareShapeVertex 0 0) C = fst Q.{u} I.{u} ≫ τ := by
    have hev : eΦ_hom ≫ evalAtVertex (squareShapeVertex 0 0) E = SSet.const vτ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change (eΦ.map (evalAtVertex (squareShapeVertex 0 0) E)).edge = _
      rw [heΦ00]
      exact (yonedaEquiv_const_edge vτ).symm
    have hconst : uncurry (SSet.const vτ : I.{u} ⟶ E) = fst Q.{u} I.{u} ≫ τ := by
      have h3 : (SSet.const vτ : I.{u} ⟶ E) = curry (fst Q.{u} I.{u} ≫ τ) := by
        apply uncurry_injective
        rw [uncurry_curry]
        have h4 := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint τ I.{u}
        simpa [LeanFormalizations.Quasicategories.functionSpaceDiagramPoint,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const, vτ] using h4
      rw [h3, uncurry_curry]
    rw [swapCylinder_comp_evaluation]
    have hlin : lift (SSet.const (squareShapeVertex 0 0)) (𝟙 I.{u}) ≫ uncurry eΦ_hom =
        eΦ_hom ≫ evalAtVertex (squareShapeVertex 0 0) E := (comp_evalAtVertex _ _).symm
    rw [hlin, hev, hconst]
  exact ⟨s, Φ, hs00, hs_sq, hΦ_ι₀, hΦ_ι₁, hΦ_00⟩

/-! ### Helper 2: Interchange of limits shows `B0` is a pullback square -/

private theorem isPullbackSquare_of_maxFamily_base {D : SSet.{u}} [D.Quasicategory]
    (τF : Q.{u} ⟶ D) (r0 : Q.{u} ⟶ (ihom Q.{u}).obj D)
    (hr0_base : cospanBase ▷ Q.{u} ≫ uncurry r0 = cospanBase ▷ Q.{u} ≫ uncurry (maxFamily τF))
    (hr0_pb : ∀ i j : Fin 2,
      IsPullbackSquare ((functionSpaceVertexEquiv Q.{u} D).symm (r0.app (op ⦋0⦌) (squareShapeVertex i j)))) :
    IsPullbackSquare (r0 ≫ evalAtVertex (squareShapeVertex 0 0) D) := by
  let L : SSet.{u} := simplicialLeftCone (Λ[2, 2] : SSet.{u})
  let hCone : L ⟶ Q.{u} := horn22LeftConeIsoSquare.hom
  let P0 : L ⊗ L ⟶ D := (hCone ⊗ₘ hCone) ≫ (β_ Q.{u} Q.{u}).hom ≫ uncurry r0
  have h1 (x : L _⦋0⦌) :
      IsLimitDiagram (K := (Λ[2, 2] : SSet.{u})) (lift (SSet.const x) (𝟙 L) ≫ P0) := by
    obtain ⟨i, j, hij⟩ := square_vertex_cases (hCone.app (op ⦋0⦌) x)
    have heq : lift (SSet.const x) (𝟙 L) ≫ P0 =
        hCone ≫ (functionSpaceVertexEquiv Q.{u} D).symm (r0.app (op ⦋0⦌) (squareShapeVertex i j)) := by
      have hstep : lift (SSet.const x) (𝟙 L) ≫ (hCone ⊗ₘ hCone) ≫ (β_ Q.{u} Q.{u}).hom =
          hCone ≫ lift (𝟙 Q.{u}) (SSet.const (squareShapeVertex i j)) := by
        have hconst : (SSet.const (X := L) x) ≫ hCone = SSet.const (squareShapeVertex i j) :=
          (SSet.const_comp x hCone).trans (congrArg SSet.const hij)
        refine hom_ext_elements fun d z => Prod.ext rfl ?_
        exact ConcreteCategory.congr_hom (congr_app hconst d) z
      calc lift (SSet.const x) (𝟙 L) ≫ P0
          = (lift (SSet.const x) (𝟙 L) ≫ (hCone ⊗ₘ hCone) ≫ (β_ Q.{u} Q.{u}).hom) ≫
              uncurry r0 := by simp only [P0, Category.assoc]
        _ = hCone ≫ lift (𝟙 Q.{u}) (SSet.const (squareShapeVertex i j)) ≫ uncurry r0 := by
            rw [hstep, Category.assoc]
        _ = hCone ≫
              (functionSpaceVertexEquiv Q.{u} D).symm (r0.app (op ⦋0⦌) (squareShapeVertex i j)) := by
            congr 1
            rw [← swapFamily_evaluation r0 (squareShapeVertex i j), swapFamily, comp_evalAtVertex,
              uncurry_curry, ← Category.assoc, lift_braiding_hom]
    exact (congrArg IsLimitDiagram heq).mpr (hr0_pb i j)
  have h2 (y : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
      IsLimitDiagram (K := (Λ[2, 2] : SSet.{u}))
        (lift (𝟙 L) (SSet.const (leftConeBaseVertex y)) ≫ P0) := by
    have heq : lift (𝟙 L) (SSet.const (leftConeBaseVertex y)) ≫ P0 =
        hCone ≫ (maxFamily τF ≫ evalAtVertex (cospanBase.app (op ⦋0⦌) y) D) := by
      have hstep : lift (𝟙 L) (SSet.const (leftConeBaseVertex y)) ≫
          (hCone ⊗ₘ hCone) ≫ (β_ Q.{u} Q.{u}).hom =
          hCone ≫ lift (SSet.const y) (𝟙 Q.{u}) ≫ cospanBase ▷ Q.{u} := by
        have hconst : (SSet.const (X := L) (leftConeBaseVertex y)) ≫ hCone =
            (SSet.const (X := L) y) ≫ cospanBase :=
          (SSet.const_comp (leftConeBaseVertex y) hCone).trans
            (SSet.const_comp y cospanBase).symm
        refine hom_ext_elements fun d z => Prod.ext ?_ rfl
        exact ConcreteCategory.congr_hom (congr_app hconst d) z
      calc lift (𝟙 L) (SSet.const (leftConeBaseVertex y)) ≫ P0
          = (lift (𝟙 L) (SSet.const (leftConeBaseVertex y)) ≫
              (hCone ⊗ₘ hCone) ≫ (β_ Q.{u} Q.{u}).hom) ≫ uncurry r0 := by
            simp only [P0, Category.assoc]
        _ = hCone ≫ lift (SSet.const y) (𝟙 Q.{u}) ≫ cospanBase ▷ Q.{u} ≫ uncurry r0 := by
            rw [hstep]; simp only [Category.assoc]
        _ = hCone ≫ lift (SSet.const y) (𝟙 Q.{u}) ≫
              cospanBase ▷ Q.{u} ≫ uncurry (maxFamily τF) := by
            rw [hr0_base]
        _ = hCone ≫ (maxFamily τF ≫ evalAtVertex (cospanBase.app (op ⦋0⦌) y) D) := by
            congr 1
            rw [comp_evalAtVertex, ← Category.assoc]
            congr 1
            have hconst : (SSet.const (X := Q.{u}) y) ≫ cospanBase =
                SSet.const (cospanBase.app (op ⦋0⦌) y) := SSet.const_comp _ _
            refine hom_ext_elements fun d z => Prod.ext ?_ rfl
            exact ConcreteCategory.congr_hom (congr_app hconst d) z
    refine (congrArg IsLimitDiagram heq).mpr ?_
    rcases cospanBase_app_cases y with hy | hy | hy <;> rw [hy]
    · exact (isPushout_and_isPullback_of_one_zero τF).2
    · exact (isPushout_and_isPullback_of_zero_one τF).2
    · exact (isPushout_and_isPullback_of_one_one τF).2
  have hlim := isLimitDiagram_productLeftCones P0 h1 h2
  have hapex : hCone.app (op ⦋0⦌)
      (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u})) = squareShapeVertex 0 0 := by
    have hproj := squareCone_projection (𝟙 Q.{u})
    dsimp only at hproj
    have e := congrArg SSet.yonedaEquiv
      (simplicialOvercategoryProjection_homEquiv _
        (SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv _).symm
          ⟨horn22LeftConeIsoSquare.hom ≫ 𝟙 Q.{u}, rfl⟩)))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hproj,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply,
      Category.comp_id] at e
    change squareShapeVertex 0 0 =
      SSet.yonedaEquiv (simplicialJoinInl Δ[0] (Λ[2, 2] : SSet.{u}) ≫ horn22LeftConeIsoSquare.hom) at e
    rw [SSet.yonedaEquiv_comp] at e
    exact e.symm
  have hB0_eq : lift (𝟙 L) (SSet.const (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u}))) ≫ P0 =
      hCone ≫ r0 ≫ evalAtVertex (squareShapeVertex 0 0) D := by
    have hstep : lift (𝟙 L) (SSet.const (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u}))) ≫
        (hCone ⊗ₘ hCone) ≫ (β_ Q.{u} Q.{u}).hom =
        hCone ≫ lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Q.{u}) := by
      have hconst : (SSet.const (X := L) (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u}))) ≫
          hCone = SSet.const (squareShapeVertex 0 0) :=
        (SSet.const_comp (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u})) hCone).trans
          (congrArg SSet.const hapex)
      refine hom_ext_elements fun d z => Prod.ext ?_ rfl
      exact ConcreteCategory.congr_hom (congr_app hconst d) z
    calc lift (𝟙 L) (SSet.const (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u}))) ≫ P0
        = (lift (𝟙 L) (SSet.const (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u}))) ≫
            (hCone ⊗ₘ hCone) ≫ (β_ Q.{u} Q.{u}).hom) ≫ uncurry r0 := by
          simp only [P0, Category.assoc]
      _ = hCone ≫ lift (SSet.const (squareShapeVertex 0 0)) (𝟙 Q.{u}) ≫ uncurry r0 := by
          rw [hstep, Category.assoc]
      _ = hCone ≫ r0 ≫ evalAtVertex (squareShapeVertex 0 0) D := by
          rw [comp_evalAtVertex]
  exact (congrArg IsLimitDiagram hB0_eq).mp hlim

/-! ### Helper 3: Pure homotopy-category algebra for the factorization through `θ` -/

private theorem exists_factorization_of_homotopy_equations {D : SSet.{u}} [D.Quasicategory]
    {xFW xB0 xR xA0 xA1 xA'0 xA'1 xA''0 xA''1 xPB0 xPB1 : D _⦋0⦌}
    {η ηW κ arr00 : I.{u} ⟶ D}
    {hη0 : η.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = xFW}
    {hη1 : η.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = xA0}
    {hηW0 : ηW.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = xFW}
    {hηW1 : ηW.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = xR}
    {hκ0 : κ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = xR}
    {hκ1 : κ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = xA1}
    {harr0 : arr00.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = xA0}
    {harr1 : arr00.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = xA1}
    (e_α'00 : Edge xFW xR) (e_η0_00 : Edge xFW xB0) (e_Barr00 : Edge xB0 xR)
    (e_arrA'00 : Edge xA'0 xA'1) (e_arrA''00 : Edge xA''0 xA''1) (e_arrPB00 : Edge xPB0 xPB1)
    (e_η' : Edge xFW xA'0) (e_κ' : Edge xR xA'1)
    (e_η'' : Edge xFW xA''0) (e_κ'' : Edge xR xA''1)
    (e_u : Edge xB0 xPB0) (e_κB : Edge xR xPB1)
    (e_jM0 : Edge xA'0 xPB0) (e_jM1 : Edge xA'1 xPB1)
    (e_jN0 : Edge xA''0 xA0) (e_jN1 : Edge xA''1 xA1)
    (e_i0 : Edge xA'0 xA''0) (e_i1 : Edge xA'1 xA''1)
    [IsIso (homMk e_u)] [IsIso (homMk e_jM0)] [IsIso (homMk e_jM1)]
    [IsIso (homMk e_jN0)] [IsIso (homMk e_jN1)] [IsIso (homMk e_i0)] [IsIso (homMk e_i1)]
    (eq1 : homMk e_α'00 = homMk (edgeOfArrowAt ηW hηW0 hηW1))
    (eq2 : homMk e_η0_00 ≫ homMk e_Barr00 = homMk e_α'00)
    (eq3 : homMk e_arrA'00 ≫ homMk e_jM1 = homMk e_jM0 ≫ homMk e_arrPB00)
    (eq4 : homMk e_arrA''00 ≫ homMk e_jN1 = homMk e_jN0 ≫ homMk (edgeOfArrowAt arr00 harr0 harr1))
    (eq5 : homMk e_η' ≫ homMk e_jM0 = homMk e_η0_00 ≫ homMk e_u)
    (eq6 : homMk e_κ' ≫ homMk e_jM1 = homMk e_κB)
    (eq7 : homMk e_Barr00 ≫ homMk e_κB = homMk e_u ≫ homMk e_arrPB00)
    (eq8 : homMk e_η'' ≫ homMk e_jN0 = homMk (edgeOfArrowAt η hη0 hη1))
    (eq9 : homMk e_κ'' ≫ homMk e_jN1 = homMk (edgeOfArrowAt κ hκ0 hκ1))
    (eq10 : homMk e_arrA'00 ≫ homMk e_i1 = homMk e_i0 ≫ homMk e_arrA''00)
    (eq11 : homMk e_η' ≫ homMk e_i0 = homMk e_η'')
    (eq12 : homMk e_κ' ≫ homMk e_i1 = homMk e_κ'') :
    ∃ θ : I.{u} ⟶ D, CompositeProp η θ ηW ∧ CompositeProp θ κ arr00 := by
  let e_η := edgeOfArrowAt η hη0 hη1
  let e_ηW := edgeOfArrowAt ηW hηW0 hηW1
  let e_κ := edgeOfArrowAt κ hκ0 hκ1
  let e_arr00 := edgeOfArrowAt arr00 harr0 harr1
  let w0 : HomotopyCategory.mk xA0 ≅ HomotopyCategory.mk xPB0 :=
    (asIso (homMk e_jN0)).symm ≪≫ (asIso (homMk e_i0)).symm ≪≫ asIso (homMk e_jM0)
  let w1 : HomotopyCategory.mk xA1 ≅ HomotopyCategory.mk xPB1 :=
    (asIso (homMk e_jN1)).symm ≪≫ (asIso (homMk e_i1)).symm ≪≫ asIso (homMk e_jM1)
  have hw0_η : homMk e_η ≫ w0.hom = homMk e_η0_00 ≫ homMk e_u := by
    dsimp only [w0, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
    rw [← eq8, Category.assoc, IsIso.hom_inv_id_assoc, ← eq11, Category.assoc,
      IsIso.hom_inv_id_assoc, eq5]
  have hw1_κ : homMk e_κ ≫ w1.hom = homMk e_κB := by
    dsimp only [w1, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
    rw [← eq9, Category.assoc, IsIso.hom_inv_id_assoc, ← eq12, Category.assoc,
      IsIso.hom_inv_id_assoc, eq6]
  have hw_arr : homMk e_arr00 ≫ w1.hom = w0.hom ≫ homMk e_arrPB00 := by
    dsimp only [w0, w1, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
    have h4' : inv (homMk e_jN0) ≫ homMk e_arrA''00 = homMk e_arr00 ≫ inv (homMk e_jN1) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, ← eq4, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have h10' : inv (homMk e_i0) ≫ homMk e_arrA'00 = homMk e_arrA''00 ≫ inv (homMk e_i1) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, ← eq10, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    calc homMk e_arr00 ≫ inv (homMk e_jN1) ≫ inv (homMk e_i1) ≫ homMk e_jM1
        = (homMk e_arr00 ≫ inv (homMk e_jN1)) ≫ inv (homMk e_i1) ≫ homMk e_jM1 := by
            simp only [Category.assoc]
      _ = inv (homMk e_jN0) ≫ (homMk e_arrA''00 ≫ inv (homMk e_i1)) ≫ homMk e_jM1 := by
            rw [← h4']; simp only [Category.assoc]
      _ = inv (homMk e_jN0) ≫ inv (homMk e_i0) ≫ (homMk e_arrA'00 ≫ homMk e_jM1) := by
            rw [← h10']; simp only [Category.assoc]
      _ = (inv (homMk e_jN0) ≫ inv (homMk e_i0) ≫ homMk e_jM0) ≫ homMk e_arrPB00 := by
            rw [eq3]; simp only [Category.assoc]
  let Θ : HomotopyCategory.mk xA0 ⟶ HomotopyCategory.mk xR :=
    w0.hom ≫ inv (homMk e_u) ≫ homMk e_Barr00
  obtain ⟨eθ_raw, heθ_raw⟩ := exists_edge_of_homotopyCategory_hom Θ
  let θ : I.{u} ⟶ D := SSet.yonedaEquiv.symm eθ_raw.edge
  have hθ0 : θ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = xA0 := by
    have h := stdSimplex.yonedaEquiv_δ_comp θ (1 : Fin 2)
    rw [Equiv.apply_symm_apply, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const] at h
    exact h.trans eθ_raw.src_eq
  have hθ1 : θ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = xR := by
    have h := stdSimplex.yonedaEquiv_δ_comp θ (0 : Fin 2)
    rw [Equiv.apply_symm_apply, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const] at h
    exact h.trans eθ_raw.tgt_eq
  have heθ : homMk (edgeOfArrowAt θ hθ0 hθ1) = Θ :=
    (congrArg homMk (Edge.ext (Equiv.apply_symm_apply _ _) : edgeOfArrowAt θ hθ0 hθ1 = eθ_raw)).trans
      heθ_raw
  have htri1 : homMk e_η ≫ homMk (edgeOfArrowAt θ hθ0 hθ1) = homMk e_ηW := by
    rw [heθ]; dsimp only [Θ]
    rw [← Category.assoc, hw0_η, Category.assoc, IsIso.hom_inv_id_assoc, eq2, eq1]
  have htri2 : homMk (edgeOfArrowAt θ hθ0 hθ1) ≫ homMk e_κ = homMk e_arr00 := by
    apply (cancel_mono w1.hom).1
    rw [Category.assoc, hw1_κ, hw_arr, heθ]; dsimp only [Θ]
    rw [Category.assoc, Category.assoc, eq7, IsIso.inv_hom_id_assoc]
  exact ⟨θ, composite_of_homMk_eq htri1, composite_of_homMk_eq htri2⟩

private theorem comparisonProp_evalAtVertex {D : SSet.{u}} [D.Quasicategory]
    (hDlim : ∀ (K : SSet.{u}) [K.Finite] (g : K ⟶ D), ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = g ∧ IsLimitDiagram q)
    {σY ρY : Q.{u} ⟶ (ihom I.{u}).obj D} {aY : I.{u} ⟶ (ihom I.{u}).obj D} (i : Fin 2)
    (h : ComparisonProp σY ρY aY) :
    ComparisonProp (σY ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) D)
      (ρY ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) D)
      (aY ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) D) := by
  obtain ⟨l, hl, hρ, e, he⟩ := h
  let ev := evalAtVertex (stdSimplex.obj₀Equiv.symm i) D
  have hlim : IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ ρY) := by
    have h1 := (isInfinityLimit_iff_isLimitDiagram _ l).1 hl
    exact hρ.symm ▸ h1
  have hpt := (isLimitDiagram_functor_iff (horn22LeftConeIsoSquare.hom ≫ ρY) fun _ =>
    isLimitDiagram_of_finiteLimits hDlim _).1 hlim (stdSimplex.obj₀Equiv.symm i)
  let p := simplicialJoinInr Δ[0] (Λ[2, 2] : SSet.{u}) ≫ horn22LeftConeIsoSquare.hom ≫ σY
  obtain ⟨x, y, hx, hy, d, hd⟩ := evaluateCone p
    ((simplicialOvercategoryVertexEquiv p).symm ⟨horn22LeftConeIsoSquare.hom ≫ σY, rfl⟩) l e ev
  rw [Equiv.apply_symm_apply] at hx
  rw [← hρ] at hy
  have he' : SSet.yonedaEquiv.symm (e.map (simplicialOvercategoryProjection p)).edge ≫ ev =
      aY ≫ ev := by
    rw [← he, Equiv.symm_apply_apply]
  rw [he'] at hd
  have hp : p ≫ ev =
      simplicialJoinInr Δ[0] (Λ[2, 2] : SSet.{u}) ≫ horn22LeftConeIsoSquare.hom ≫ (σY ≫ ev) := by
    simp only [p, Category.assoc]
  let p' := simplicialJoinInr Δ[0] (Λ[2, 2] : SSet.{u}) ≫ horn22LeftConeIsoSquare.hom ≫ (σY ≫ ev)
  -- Transport `x`, `y`, `d` along `hp : p ≫ ev = p'`:
  have htrans : ∀ (q : (Λ[2, 2] : SSet.{u}) ⟶ D) (hq : p ≫ ev = q),
      ∃ (x' y' : (simplicialOvercategory q) _⦋0⦌),
        (simplicialOvercategoryVertexEquiv q x').val = (horn22LeftConeIsoSquare.hom ≫ σY) ≫ ev ∧
        (simplicialOvercategoryVertexEquiv q y').val = (horn22LeftConeIsoSquare.hom ≫ ρY) ≫ ev ∧
        ∃ d' : Edge x' y', SSet.yonedaEquiv (aY ≫ ev) =
          (d'.map (simplicialOvercategoryProjection q)).edge := by
    rintro _ rfl
    exact ⟨x, y, hx, hy, d, hd⟩
  obtain ⟨x', y', hx', hy', d', hd'⟩ := htrans p' hp
  have hx_eq : x' = (simplicialOvercategoryVertexEquiv p').symm
      ⟨horn22LeftConeIsoSquare.hom ≫ (σY ≫ ev), rfl⟩ := by
    apply (simplicialOvercategoryVertexEquiv p').injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (hx'.trans (Category.assoc _ _ _))
  subst x'
  refine ⟨y', ?_, ?_, d', hd'⟩
  · rw [isInfinityLimit_iff_isLimitDiagram, hy']
    exact hpt
  · rw [hy', Category.assoc]

private theorem homMk_eval_of_limitComparison_change {D : SSet.{u}} [D.Quasicategory]
    {p : (Λ[2, 2] : SSet.{u}) ⟶ (ihom I.{u}).obj D}
    {c l1 l2 : (simplicialOvercategory p) _⦋0⦌} (hl2 : IsInfinityLimit p l2)
    (e1 : Edge c l1) (ei : Edge l1 l2) (e2 : Edge c l2) (b : Fin 2)
    {x0 x1 x2 : D _⦋0⦌} {a1 : Edge x0 x1} {ai : Edge x1 x2} {a2 : Edge x0 x2}
    (ha1 : ((e1.map (simplicialOvercategoryProjection p)).map
      (evalAtVertex (stdSimplex.obj₀Equiv.symm b) D)).edge = a1.edge)
    (hai : ((ei.map (simplicialOvercategoryProjection p)).map
      (evalAtVertex (stdSimplex.obj₀Equiv.symm b) D)).edge = ai.edge)
    (ha2 : ((e2.map (simplicialOvercategoryProjection p)).map
      (evalAtVertex (stdSimplex.obj₀Equiv.symm b) D)).edge = a2.edge) :
    homMk a1 ≫ homMk ai = homMk a2 := by
  have hcomp := congrArg (mapHomotopyCategory (evalAtVertex (stdSimplex.obj₀Equiv.symm b) D)).map
    (limitComparison_change hl2 e1 ei e2)
  rw [(mapHomotopyCategory _).map_comp, SSet.mapHomotopyCategory_map_homMk,
    SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hcomp
  obtain rfl : ((evalAtVertex (stdSimplex.obj₀Equiv.symm b) D).app (op ⦋0⦌))
      ((simplicialOvercategoryProjection p).app (op ⦋0⦌) c) = x0 :=
    (((e1.map (simplicialOvercategoryProjection p)).map _).src_eq.symm.trans
      (congrArg _ ha1)).trans a1.src_eq
  obtain rfl : ((evalAtVertex (stdSimplex.obj₀Equiv.symm b) D).app (op ⦋0⦌))
      ((simplicialOvercategoryProjection p).app (op ⦋0⦌) l1) = x1 :=
    (((e1.map (simplicialOvercategoryProjection p)).map _).tgt_eq.symm.trans
      (congrArg _ ha1)).trans a1.tgt_eq
  obtain rfl : ((evalAtVertex (stdSimplex.obj₀Equiv.symm b) D).app (op ⦋0⦌))
      ((simplicialOvercategoryProjection p).app (op ⦋0⦌) l2) = x2 :=
    (((ei.map (simplicialOvercategoryProjection p)).map _).tgt_eq.symm.trans
      (congrArg _ hai)).trans ai.tgt_eq
  have h1 : (e1.map (simplicialOvercategoryProjection p)).map
      (evalAtVertex (stdSimplex.obj₀Equiv.symm b) D) = a1 := Edge.ext ha1
  have h2 : (ei.map (simplicialOvercategoryProjection p)).map
      (evalAtVertex (stdSimplex.obj₀Equiv.symm b) D) = ai := Edge.ext hai
  have h3 : (e2.map (simplicialOvercategoryProjection p)).map
      (evalAtVertex (stdSimplex.obj₀Equiv.symm b) D) = a2 := Edge.ext ha2
  rwa [h1, h2, h3] at hcomp

/-! ### Helper 4a: Constructing the span `Mfam, Nfam : I ⟶ Fun(Q, Fun(I, D))` -/

private theorem exists_arrowSpan_families {D : SSet.{u}} (τF R B0 : Q.{u} ⟶ D)
    (ηΦ : Q.{u} ⊗ I.{u} ⟶ (ihom I.{u}).obj D)
    (hηΦ_0 : ηΦ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D = fst Q.{u} I.{u} ≫ τF)
    (hB0_eq : SSet.ι₀ ≫ ηΦ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = B0)
    (hR_eq : SSet.ι₁ ≫ ηΦ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = R) :
    let Y := (ihom I.{u}).obj D
    let η0 : Q.{u} ⟶ Y := SSet.ι₀ ≫ ηΦ
    let α : Q.{u} ⟶ Y := SSet.ι₁ ≫ ηΦ
    let Barr : Q.{u} ⟶ Y := curry ((β_ I.{u} Q.{u}).hom ≫ ηΦ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D)
    ∃ (α' : Q.{u} ⟶ Y) (Mfam Nfam : I.{u} ⟶ (ihom Q.{u}).obj Y),
      (functionSpaceVertexEquiv Q.{u} Y).symm (Mfam.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = α' ∧
      (functionSpaceVertexEquiv Q.{u} Y).symm (Mfam.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = Barr ∧
      (functionSpaceVertexEquiv Q.{u} Y).symm (Nfam.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = α' ∧
      (functionSpaceVertexEquiv Q.{u} Y).symm (Nfam.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = α ∧
      α ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D = τF ∧
      α ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = R ∧
      η0 ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D = τF ∧
      η0 ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = B0 ∧
      α' ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D = τF ∧
      α' ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = R ∧
      Barr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D = B0 ∧
      Barr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = R ∧
      (∀ i j : Fin 2,
        Mfam ≫ evalAtVertex (squareShapeVertex i j) Y ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D =
          (functionSpaceVertexEquiv I.{u} D).symm (η0.app (op ⦋0⦌) (squareShapeVertex i j))) ∧
      (∀ i j : Fin 2,
        Mfam ≫ evalAtVertex (squareShapeVertex i j) Y ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D =
          SSet.const (R.app (op ⦋0⦌) (squareShapeVertex i j))) ∧
      (∀ i j : Fin 2,
        Nfam ≫ evalAtVertex (squareShapeVertex i j) Y ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D =
          SSet.const (τF.app (op ⦋0⦌) (squareShapeVertex i j))) ∧
      (∀ i j : Fin 2,
        Nfam ≫ evalAtVertex (squareShapeVertex i j) Y ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D =
          SSet.const (R.app (op ⦋0⦌) (squareShapeVertex i j))) := by
  intro Y η0 α Barr
  let mMap : I.{u} ⊗ (Q.{u} ⊗ I.{u}) ⟶ I.{u} ⊗ (Q.{u} ⊗ I.{u}) :=
    { app := fun _ => ↾fun z => (maxSimplex z.1 z.2.2, (z.2.1, z.1))
      naturality := fun _ _ _ => rfl }
  let nMap : I.{u} ⊗ (Q.{u} ⊗ I.{u}) ⟶ I.{u} ⊗ (Q.{u} ⊗ I.{u}) :=
    { app := fun _ => ↾fun z => (z.1, (z.2.1, maxSimplex z.1 z.2.2))
      naturality := fun _ _ _ => rfl }
  let M : Q.{u} ⊗ I.{u} ⟶ Y := curry (mMap ≫ uncurry ηΦ)
  let N : Q.{u} ⊗ I.{u} ⟶ Y := curry (nMap ≫ uncurry ηΦ)
  let α' : Q.{u} ⟶ Y := SSet.ι₀ ≫ M
  let Mfam : I.{u} ⟶ (ihom Q.{u}).obj Y := curry M
  let Nfam : I.{u} ⟶ (ihom Q.{u}).obj Y := curry N
  have hM_ι₁ : SSet.ι₁ ≫ M = Barr := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    have h1 : (I.{u} ◁ SSet.ι₁) ≫ mMap =
        (β_ I.{u} Q.{u}).hom ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Q.{u} ⊗ I.{u})) :=
      hom_ext_elements fun _ _ => Prod.ext (stdSimplex.ext _ _ fun _ => max_eq_right (Fin.le_last _))
        (Prod.ext rfl rfl)
    rw [← Category.assoc, h1, Category.assoc, ← comp_evalAtVertex]
  have hN_ι₀ : SSet.ι₀ ≫ N = α' := by
    apply uncurry_injective
    dsimp only [α', M, N]
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      ← Category.assoc, ← Category.assoc]
    congr 1
    exact hom_ext_elements fun _ _ => Prod.ext
      (stdSimplex.ext _ _ fun _ => (max_eq_left (Fin.zero_le _)).symm)
      (Prod.ext rfl (stdSimplex.ext _ _ fun _ => max_eq_left (Fin.zero_le _)))
  have hN_ι₁ : SSet.ι₁ ≫ N = α := by
    apply uncurry_injective
    dsimp only [α, N]
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, ← Category.assoc]
    congr 1
    exact hom_ext_elements fun _ _ => Prod.ext rfl
      (Prod.ext rfl (stdSimplex.ext _ _ fun _ => max_eq_right (Fin.le_last _)))
  have hM_eval0 : M ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D =
      (β_ Q.{u} I.{u}).hom ≫ uncurry η0 := by
    rw [comp_evalAtVertex, uncurry_curry, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    congr 1
    exact hom_ext_elements fun _ _ => Prod.ext
      (stdSimplex.ext _ _ fun _ => max_eq_right (Fin.zero_le _))
      (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
  have hM_eval1 : M ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = fst Q.{u} I.{u} ≫ R := by
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Q.{u} ⊗ I.{u})) ≫ mMap =
        fst Q.{u} I.{u} ≫ SSet.ι₁ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Q.{u} ⊗ I.{u})) :=
      hom_ext_elements fun _ _ => Prod.ext
        (stdSimplex.ext _ _ fun _ => max_eq_left (Fin.le_last _))
        (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
    rw [h1, Category.assoc, Category.assoc, ← comp_evalAtVertex, hR_eq]
  have hN_eval0 : N ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D = fst Q.{u} I.{u} ≫ τF := by
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Q.{u} ⊗ I.{u})) ≫ nMap =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Q.{u} ⊗ I.{u})) :=
      hom_ext_elements fun _ _ => Prod.ext rfl
        (Prod.ext rfl (stdSimplex.ext _ _ fun _ => max_eq_right (Fin.zero_le _)))
    rw [h1, ← comp_evalAtVertex, hηΦ_0]
  have hN_eval1 : N ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = fst Q.{u} I.{u} ≫ R := by
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Q.{u} ⊗ I.{u})) ≫ nMap =
        fst Q.{u} I.{u} ≫ SSet.ι₁ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Q.{u} ⊗ I.{u})) :=
      hom_ext_elements fun _ _ => Prod.ext rfl
        (Prod.ext rfl (stdSimplex.ext _ _ fun _ => max_eq_left (Fin.le_last _)))
    rw [h1, Category.assoc, Category.assoc, ← comp_evalAtVertex, hR_eq]
  have hι0_fst : (SSet.ι₀ : Q.{u} ⟶ Q.{u} ⊗ I.{u}) ≫ fst Q.{u} I.{u} = 𝟙 Q.{u} := lift_fst _ _
  have hι1_fst : (SSet.ι₁ : Q.{u} ⟶ Q.{u} ⊗ I.{u}) ≫ fst Q.{u} I.{u} = 𝟙 Q.{u} := lift_fst _ _
  have hMfam_ev (i j : Fin 2) :
      Mfam ≫ evalAtVertex (squareShapeVertex i j) Y =
        lift (SSet.const (squareShapeVertex i j)) (𝟙 I.{u}) ≫ M := by
    rw [comp_evalAtVertex]; dsimp only [Mfam]; rw [uncurry_curry]
  have hNfam_ev (i j : Fin 2) :
      Nfam ≫ evalAtVertex (squareShapeVertex i j) Y =
        lift (SSet.const (squareShapeVertex i j)) (𝟙 I.{u}) ≫ N := by
    rw [comp_evalAtVertex]; dsimp only [Nfam]; rw [uncurry_curry]
  refine ⟨α', Mfam, Nfam, ?_, ?_, ?_, ?_, ?_, hR_eq, ?_, hB0_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← swapFamily_evaluation Mfam, swapFamily, comp_evalAtVertex, uncurry_curry]
    dsimp only [Mfam, α']
    rw [uncurry_curry, ← Category.assoc, lift_braiding_hom]; rfl
  · rw [← swapFamily_evaluation Mfam, swapFamily, comp_evalAtVertex, uncurry_curry]
    dsimp only [Mfam]
    rw [uncurry_curry, ← Category.assoc, lift_braiding_hom]; exact hM_ι₁
  · rw [← swapFamily_evaluation Nfam, swapFamily, comp_evalAtVertex, uncurry_curry]
    dsimp only [Nfam]
    rw [uncurry_curry, ← Category.assoc, lift_braiding_hom]; exact hN_ι₀
  · rw [← swapFamily_evaluation Nfam, swapFamily, comp_evalAtVertex, uncurry_curry]
    dsimp only [Nfam]
    rw [uncurry_curry, ← Category.assoc, lift_braiding_hom]; exact hN_ι₁
  · dsimp only [α]; rw [Category.assoc, hηΦ_0, ← Category.assoc, hι1_fst, Category.id_comp]
  · dsimp only [η0]; rw [Category.assoc, hηΦ_0, ← Category.assoc, hι0_fst, Category.id_comp]
  · rw [← hN_ι₀, Category.assoc, hN_eval0, ← Category.assoc, hι0_fst, Category.id_comp]
  · rw [← hN_ι₀, Category.assoc, hN_eval1, ← Category.assoc, hι0_fst, Category.id_comp]
  · dsimp only [Barr]
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
    have : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Q.{u}) ≫ (β_ I.{u} Q.{u}).hom = SSet.ι₀ :=
      hom_ext_elements fun _ _ => Prod.ext rfl rfl
    rw [this, hB0_eq]
  · dsimp only [Barr]
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
    have : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Q.{u}) ≫ (β_ I.{u} Q.{u}).hom = SSet.ι₁ :=
      hom_ext_elements fun _ _ => Prod.ext rfl rfl
    rw [this, hR_eq]
  · intro i j
    rw [← Category.assoc, hMfam_ev, Category.assoc, hM_eval0, ← Category.assoc,
      ← swapFamily_evaluation η0 (squareShapeVertex i j), swapFamily, comp_evalAtVertex,
      uncurry_curry, ← Category.assoc]
  · intro i j
    rw [← Category.assoc, hMfam_ev, Category.assoc, hM_eval1, ← Category.assoc, lift_fst,
      SSet.const_comp]
  · intro i j
    rw [← Category.assoc, hNfam_ev, Category.assoc, hN_eval0, ← Category.assoc, lift_fst,
      SSet.const_comp]
  · intro i j
    rw [← Category.assoc, hNfam_ev, Category.assoc, hN_eval1, ← Category.assoc, lift_fst,
      SSet.const_comp]

/-! ### Helper 4b: Building `A`, `η`, `θ`, `κ` from the span `Mfam, Nfam` -/

private theorem exists_arrowPullback_and_factorization {D : SSet.{u}} [D.Quasicategory]
    (hDlim : ∀ (K : SSet.{u}) [K.Finite] (g : K ⟶ D), ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = g ∧ IsLimitDiagram q)
    (τF R B0 : Q.{u} ⟶ D) (hB0_pb : IsPullbackSquare B0)
    (ηΦ : Q.{u} ⊗ I.{u} ⟶ (ihom I.{u}).obj D)
    (hηΦ_0 : ηΦ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D = fst Q.{u} I.{u} ≫ τF)
    (hB0_eq : SSet.ι₀ ≫ ηΦ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = B0)
    (hR_eq : SSet.ι₁ ≫ ηΦ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = R)
    (hη0_equiv : ∀ i j : Fin 2, (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) →
      IsEquivalenceEdge ((functionSpaceVertexEquiv I.{u} D).symm
        ((SSet.ι₀ ≫ ηΦ).app (op ⦋0⦌) (squareShapeVertex i j)))) :
    let α : Q.{u} ⟶ (ihom I.{u}).obj D := SSet.ι₁ ≫ ηΦ
    ∃ (A : Q.{u} ⟶ (ihom I.{u}).obj D) (η θ κ : I.{u} ⟶ D),
      cospanBase ≫ A = cospanBase ≫ α ∧
      ComparisonProp τF (A ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D) η ∧
      CompositeProp η θ ((functionSpaceVertexEquiv I.{u} D).symm (α.app (op ⦋0⦌) (squareShapeVertex 0 0))) ∧
      ComparisonProp R (A ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D) κ ∧
      CompositeProp θ κ ((functionSpaceVertexEquiv I.{u} D).symm (A.app (op ⦋0⦌) (squareShapeVertex 0 0))) ∧
      IsPullbackSquare A := by
  intro α
  let Y := (ihom I.{u}).obj D
  have : Y.Quasicategory := quasicategory_ihom I.{u} D
  let η0 : Q.{u} ⟶ Y := SSet.ι₀ ≫ ηΦ
  let Barr : Q.{u} ⟶ Y := curry ((β_ I.{u} Q.{u}).hom ≫ ηΦ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D)
  obtain ⟨α', Mfam, Nfam, hMfam0, hMfam1, hNfam0, hNfam1, hα_0, hα_1, hη0_0, hη0_1,
    hα'_0, hα'_1, hBarr_0, hBarr_1, hMfam_ev0, hMfam_ev1, hNfam_ev0, hNfam_ev1⟩ :=
    exists_arrowSpan_families τF R B0 ηΦ hηΦ_0 hB0_eq hR_eq
  have hYlim (g : (Λ[2, 2] : SSet.{u}) ⟶ Y) :
      ∃ q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ Y,
        simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ q = g ∧ IsLimitDiagram q := by
    obtain ⟨q, hq, hlim, -⟩ := exists_pointwiseLimitDiagram g fun _ =>
      isLimitDiagram_of_finiteLimits hDlim _
    exact ⟨q, hq, hlim⟩
  obtain ⟨PM, ηM, hPM_base, hηM_0, hηM_1, -, hPM_pt⟩ :=
    exists_pullbackFamily_comparison_strict Mfam fun _ => hYlim _
  obtain ⟨PN, ηN, hPN_base, hηN_0, hηN_1, -, hPN_pt⟩ :=
    exists_pullbackFamily_comparison_strict Nfam fun _ => hYlim _
  let A : Q.{u} ⟶ Y := (functionSpaceVertexEquiv Q.{u} Y).symm (PN.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  let A' : Q.{u} ⟶ Y := (functionSpaceVertexEquiv Q.{u} Y).symm (PM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  let A'' : Q.{u} ⟶ Y := (functionSpaceVertexEquiv Q.{u} Y).symm (PN.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  let PB : Q.{u} ⟶ Y := (functionSpaceVertexEquiv Q.{u} Y).symm (PM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  have hA_pb : IsPullbackSquare A := (hPN_pt (stdSimplex.obj₀Equiv.symm 1)).1
  have hA_base : cospanBase ≫ A = cospanBase ≫ α := by
    have h := (hPN_pt (stdSimplex.obj₀Equiv.symm 1)).2
    rw [hNfam1] at h
    obtain ⟨l, -, hl, -⟩ := h
    have h1 := congrArg (simplicialJoinInr Δ[0] _ ≫ ·) hl
    rw [← Category.assoc] at h1
    exact h1.trans (simplicialOvercategoryVertexEquiv _ l).property
  let aN1 : I.{u} ⟶ Y := (functionSpaceVertexEquiv I.{u} Y).symm (ηN.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  let aN0 : I.{u} ⟶ Y := (functionSpaceVertexEquiv I.{u} Y).symm (ηN.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  let aM0 : I.{u} ⟶ Y := (functionSpaceVertexEquiv I.{u} Y).symm (ηM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  let aM1 : I.{u} ⟶ Y := (functionSpaceVertexEquiv I.{u} Y).symm (ηM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  let η : I.{u} ⟶ D := aN1 ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D
  let κ : I.{u} ⟶ D := aN1 ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D
  let ηW : I.{u} ⟶ D := (functionSpaceVertexEquiv I.{u} D).symm (α.app (op ⦋0⦌) (squareShapeVertex 0 0))
  have hComp_η : ComparisonProp τF (A ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D) η := by
    have h := comparisonProp_evalAtVertex hDlim 0 (hNfam1 ▸ (hPN_pt (stdSimplex.obj₀Equiv.symm 1)).2)
    rwa [hα_0] at h
  have hComp_κ : ComparisonProp R (A ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D) κ := by
    have h := comparisonProp_evalAtVertex hDlim 1 (hNfam1 ▸ (hPN_pt (stdSimplex.obj₀Equiv.symm 1)).2)
    rwa [hα_1] at h
  let jM : I.{u} ⟶ Y := PM ≫ evalAtVertex (squareShapeVertex 0 0) Y
  let jN : I.{u} ⟶ Y := PN ≫ evalAtVertex (squareShapeVertex 0 0) Y
  have hjM_equiv : IsEquivalenceEdge jM := by
    refine isEquivalenceEdge_pullback_family hDlim hPM_base (fun w => (hPM_pt w).1) fun i j hij => ?_
    rw [isEquivalenceEdge_iff_pointwise]
    intro v; obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    rw [← comp_evalAtVertex, Category.assoc]
    match b with
    | 0 => rw [hMfam_ev0 i j]; exact hη0_equiv i j hij
    | 1 => rw [hMfam_ev1 i j]; exact isEquivalenceEdge_const _
  have hjN_equiv : IsEquivalenceEdge jN := by
    refine isEquivalenceEdge_pullback_family hDlim hPN_base (fun w => (hPN_pt w).1) fun i j _ => ?_
    rw [isEquivalenceEdge_iff_pointwise]
    intro v; obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    rw [← comp_evalAtVertex, Category.assoc]
    match b with
    | 0 => rw [hNfam_ev0 i j]; exact isEquivalenceEdge_const _
    | 1 => rw [hNfam_ev1 i j]; exact isEquivalenceEdge_const _
  -- Compare `A'` and `A''` over `cospanBase ≫ α'`.
  let qα' := horn22LeftConeIsoSquare.hom ≫ α'
  let pα' := simplicialJoinInr Δ[0] _ ≫ qα'
  obtain ⟨lA', hlA', hA'_val, eA', heA'⟩ := hMfam0 ▸ (hPM_pt (stdSimplex.obj₀Equiv.symm 0)).2
  obtain ⟨lA'', hlA'', hA''_val, eA'', heA''⟩ := hNfam0 ▸ (hPN_pt (stdSimplex.obj₀Equiv.symm 0)).2
  have : (simplicialOvercategory pα').Quasicategory := quasicategory_simplicialOvercategory pα'
  obtain ⟨tA'⟩ := hlA'.isHFinal.isTerminal_homotopyCategory
  obtain ⟨tA''⟩ := hlA''.isHFinal.isTerminal_homotopyCategory
  let isoOver : HomotopyCategory.mk lA' ≅ HomotopyCategory.mk lA'' := tA'.uniqueUpToIso tA''
  obtain ⟨ei, hei⟩ := exists_edge_of_homotopyCategory_hom isoOver.hom
  let iY : I.{u} ⟶ Y := SSet.yonedaEquiv.symm (ei.map (simplicialOvercategoryProjection pα')).edge
  have hiY_equiv : IsEquivalenceEdge iY := by
    have hIso : IsIso (homMk (ei.map (simplicialOvercategoryProjection pα'))) := by
      have : homMk (ei.map (simplicialOvercategoryProjection pα')) =
          (mapHomotopyCategory (simplicialOvercategoryProjection pα')).map isoOver.hom := by
        rw [← hei]; rfl
      rw [this]
      exact (mapHomotopyCategory (simplicialOvercategoryProjection pα')).map_isIso isoOver.hom
    exact isIso_homMk_of_edge_eq (ei.map (simplicialOvercategoryProjection pα')) _
      (Equiv.apply_symm_apply _ _).symm hIso
  let u : I.{u} ⟶ D := aM1 ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D
  let κB : I.{u} ⟶ D := aM1 ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D
  have hu_equiv : IsEquivalenceEdge u := by
    have hComp_u : ComparisonProp B0 (PB ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D) u := by
      have h := comparisonProp_evalAtVertex hDlim 0 (hMfam1 ▸ (hPM_pt (stdSimplex.obj₀Equiv.symm 1)).2)
      rwa [hBarr_0] at h
    obtain ⟨lu, hlu, -, eu, heu⟩ := hComp_u
    have hcB0 : IsInfinityLimit _ ((simplicialOvercategoryVertexEquiv _).symm
        ⟨horn22LeftConeIsoSquare.hom ≫ B0, rfl⟩) := by
      rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
      exact hB0_pb
    have hiso := (isIso_limitComparison_iff hlu eu).2 hcB0
    exact isIso_homMk_of_edge_eq (eu.map (simplicialOvercategoryProjection _)) _ heu.symm hiso
  -- Canonical vertices and arrows in `D`:
  let xFW : D _⦋0⦌ := τF.app (op ⦋0⦌) (squareShapeVertex 0 0)
  let xB0 : D _⦋0⦌ := B0.app (op ⦋0⦌) (squareShapeVertex 0 0)
  let xR : D _⦋0⦌ := R.app (op ⦋0⦌) (squareShapeVertex 0 0)
  let xA0 : D _⦋0⦌ := (A ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (squareShapeVertex 0 0)
  let xA1 : D _⦋0⦌ := (A ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋0⦌) (squareShapeVertex 0 0)
  let xA'0 : D _⦋0⦌ := (A' ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (squareShapeVertex 0 0)
  let xA'1 : D _⦋0⦌ := (A' ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋0⦌) (squareShapeVertex 0 0)
  let xA''0 : D _⦋0⦌ := (A'' ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (squareShapeVertex 0 0)
  let xA''1 : D _⦋0⦌ := (A'' ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋0⦌) (squareShapeVertex 0 0)
  let xPB0 : D _⦋0⦌ := (PB ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (squareShapeVertex 0 0)
  let xPB1 : D _⦋0⦌ := (PB ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋0⦌) (squareShapeVertex 0 0)
  let arr00 : I.{u} ⟶ D := (functionSpaceVertexEquiv I.{u} D).symm (A.app (op ⦋0⦌) (squareShapeVertex 0 0))
  let arrA'00 : I.{u} ⟶ D := (functionSpaceVertexEquiv I.{u} D).symm (A'.app (op ⦋0⦌) (squareShapeVertex 0 0))
  let arrA''00 : I.{u} ⟶ D := (functionSpaceVertexEquiv I.{u} D).symm (A''.app (op ⦋0⦌) (squareShapeVertex 0 0))
  let arrPB00 : I.{u} ⟶ D := (functionSpaceVertexEquiv I.{u} D).symm (PB.app (op ⦋0⦌) (squareShapeVertex 0 0))
  let arrα'00 : I.{u} ⟶ D := (functionSpaceVertexEquiv I.{u} D).symm (α'.app (op ⦋0⦌) (squareShapeVertex 0 0))
  let arrB00 : I.{u} ⟶ D := (functionSpaceVertexEquiv I.{u} D).symm (Barr.app (op ⦋0⦌) (squareShapeVertex 0 0))
  let η0_00 : I.{u} ⟶ D := (functionSpaceVertexEquiv I.{u} D).symm (η0.app (op ⦋0⦌) (squareShapeVertex 0 0))
  let η' : I.{u} ⟶ D := aM0 ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D
  let κ' : I.{u} ⟶ D := aM0 ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D
  let η'' : I.{u} ⟶ D := aN0 ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D
  let κ'' : I.{u} ⟶ D := aN0 ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D
  let jM0 : I.{u} ⟶ D := jM ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D
  let jM1 : I.{u} ⟶ D := jM ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D
  let jN0 : I.{u} ⟶ D := jN ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D
  let jN1 : I.{u} ⟶ D := jN ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D
  let i0 : I.{u} ⟶ D := iY ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D
  let i1 : I.{u} ⟶ D := iY ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D
  have ev_arr {K' : SSet.{u}} (f : K' ⟶ Y) (v : K' _⦋0⦌) (b : Fin 2) :
      ((functionSpaceVertexEquiv I.{u} D).symm (f.app (op ⦋0⦌) v)).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm b) =
        (f ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm b) D).app (op ⦋0⦌) v := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv ((functionSpaceVertexEquiv I.{u} D).symm _),
      Equiv.apply_symm_apply]; rfl
  have ev_fam_eval {f : I.{u} ⟶ (ihom Q.{u}).obj Y} (w b : Fin 2) :
      ((f ≫ evalAtVertex (squareShapeVertex 0 0) Y) ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm b) D).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm w) =
        ((functionSpaceVertexEquiv Q.{u} Y).symm (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm w)) ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm b) D).app (op ⦋0⦌) (squareShapeVertex 0 0) := by
    have h1 : (evalAtVertex (squareShapeVertex 0 0) Y).app (op ⦋0⦌)
        (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm w)) =
        ((functionSpaceVertexEquiv Q.{u} Y).symm (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm w))).app
          (op ⦋0⦌) (squareShapeVertex 0 0) := by
      rw [← evalAtVertex_app_functionSpaceVertexEquiv ((functionSpaceVertexEquiv Q.{u} Y).symm _),
        Equiv.apply_symm_apply]
    change (evalAtVertex (stdSimplex.obj₀Equiv.symm b) D).app (op ⦋0⦌)
      ((evalAtVertex (squareShapeVertex 0 0) Y).app (op ⦋0⦌)
        (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm w))) = _
    rw [h1]; rfl
  have hηN_end (w k : Fin 2) :
      ((functionSpaceVertexEquiv I.{u} Y).symm (ηN.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm w))).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
        (ηN ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm k) Y).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm w) := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv ((functionSpaceVertexEquiv I.{u} Y).symm _),
      Equiv.apply_symm_apply]; rfl
  have hηM_end (w k : Fin 2) :
      ((functionSpaceVertexEquiv I.{u} Y).symm (ηM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm w))).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
        (ηM ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm k) Y).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm w) := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv ((functionSpaceVertexEquiv I.{u} Y).symm _),
      Equiv.apply_symm_apply]; rfl
  have hiY_0 : iY.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = A'.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
    have h0 := stdSimplex.yonedaEquiv_δ_comp iY (1 : Fin 2)
    rw [Equiv.apply_symm_apply, stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h0
    rw [h0, (ei.map (simplicialOvercategoryProjection pα')).src_eq]
    have hs := (squareOfCone_spec α' lA').2.2.1
    have hval : horn22LeftConeIsoSquare.inv ≫ (simplicialOvercategoryVertexEquiv pα' lA').val = A' := by
      rw [← hA'_val, Iso.inv_hom_id_assoc]
    exact (hval ▸ hs).symm
  have hiY_1 : iY.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = A''.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
    have h1 := stdSimplex.yonedaEquiv_δ_comp iY (0 : Fin 2)
    rw [Equiv.apply_symm_apply, stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h1
    rw [h1, (ei.map (simplicialOvercategoryProjection pα')).tgt_eq]
    have hs := (squareOfCone_spec α' lA'').2.2.1
    have hval : horn22LeftConeIsoSquare.inv ≫ (simplicialOvercategoryVertexEquiv pα' lA'').val = A'' := by
      rw [← hA''_val, Iso.inv_hom_id_assoc]
    exact (hval ▸ hs).symm
  -- Canonical edges:
  have hηW0 : ηW.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = xFW :=
    (ev_arr α (squareShapeVertex 0 0) 0).trans (by rw [hα_0])
  have hηW1 : ηW.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = xR :=
    (ev_arr α (squareShapeVertex 0 0) 1).trans (by rw [hα_1])
  have harr0 : arr00.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = xA0 :=
    ev_arr A (squareShapeVertex 0 0) 0
  have harr1 : arr00.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = xA1 :=
    ev_arr A (squareShapeVertex 0 0) 1
  have hη0_pt : η.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = xFW := by
    change (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (aN1.app _ _) = _
    rw [hηN_end 1 0, hηN_0, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      Category.assoc, hNfam_ev0, const_app_zero]
  have hη1_pt : η.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = xA0 := by
    change (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (aN1.app _ _) = _
    rw [hηN_end 1 1, hηN_1]; exact ev_fam_eval (f := PN) 1 0
  have hκ0_pt : κ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = xR := by
    change (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋0⦌) (aN1.app _ _) = _
    rw [hηN_end 1 0, hηN_0, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      Category.assoc, hNfam_ev1, const_app_zero]
  have hκ1_pt : κ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = xA1 := by
    change (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋0⦌) (aN1.app _ _) = _
    rw [hηN_end 1 1, hηN_1]; exact ev_fam_eval (f := PN) 1 1
  let e_ηW : Edge xFW xR := edgeOfArrowAt ηW hηW0 hηW1
  let e_arr00 : Edge xA0 xA1 := edgeOfArrowAt arr00 harr0 harr1
  let e_η : Edge xFW xA0 := edgeOfArrowAt η hη0_pt hη1_pt
  let e_κ : Edge xR xA1 := edgeOfArrowAt κ hκ0_pt hκ1_pt
  let e_α'00 : Edge xFW xR := edgeOfArrowAt arrα'00
    ((ev_arr α' (squareShapeVertex 0 0) 0).trans (by rw [hα'_0]))
    ((ev_arr α' (squareShapeVertex 0 0) 1).trans (by rw [hα'_1]))
  let e_η0_00 : Edge xFW xB0 := edgeOfArrowAt η0_00
    ((ev_arr η0 (squareShapeVertex 0 0) 0).trans (by rw [hη0_0]))
    ((ev_arr η0 (squareShapeVertex 0 0) 1).trans (by rw [hη0_1]))
  let e_Barr00 : Edge xB0 xR := edgeOfArrowAt arrB00
    ((ev_arr Barr (squareShapeVertex 0 0) 0).trans (by rw [hBarr_0]))
    ((ev_arr Barr (squareShapeVertex 0 0) 1).trans (by rw [hBarr_1]))
  let e_arrA'00 : Edge xA'0 xA'1 := edgeOfArrowAt arrA'00
    (ev_arr A' (squareShapeVertex 0 0) 0) (ev_arr A' (squareShapeVertex 0 0) 1)
  let e_arrA''00 : Edge xA''0 xA''1 := edgeOfArrowAt arrA''00
    (ev_arr A'' (squareShapeVertex 0 0) 0) (ev_arr A'' (squareShapeVertex 0 0) 1)
  let e_arrPB00 : Edge xPB0 xPB1 := edgeOfArrowAt arrPB00
    (ev_arr PB (squareShapeVertex 0 0) 0) (ev_arr PB (squareShapeVertex 0 0) 1)
  let e_η'' : Edge xFW xA''0 := edgeOfArrowAt η''
    (by
      change (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (aN0.app _ _) = _
      rw [hηN_end 0 0, hηN_0, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        Category.assoc, hNfam_ev0, const_app_zero])
    (by
      change (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (aN0.app _ _) = _
      rw [hηN_end 0 1, hηN_1]; exact ev_fam_eval (f := PN) 0 0)
  let e_κ'' : Edge xR xA''1 := edgeOfArrowAt κ''
    (by
      change (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋0⦌) (aN0.app _ _) = _
      rw [hηN_end 0 0, hηN_0, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        Category.assoc, hNfam_ev1, const_app_zero])
    (by
      change (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋0⦌) (aN0.app _ _) = _
      rw [hηN_end 0 1, hηN_1]; exact ev_fam_eval (f := PN) 0 1)
  let e_η' : Edge xFW xA'0 := edgeOfArrowAt η'
    (by
      change (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (aM0.app _ _) = _
      rw [hηM_end 0 0, hηM_0, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        Category.assoc, hMfam_ev0]
      exact (ev_arr η0 (squareShapeVertex 0 0) 0).trans (by rw [hη0_0]))
    (by
      change (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (aM0.app _ _) = _
      rw [hηM_end 0 1, hηM_1]; exact ev_fam_eval (f := PM) 0 0)
  let e_κ' : Edge xR xA'1 := edgeOfArrowAt κ'
    (by
      change (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋0⦌) (aM0.app _ _) = _
      rw [hηM_end 0 0, hηM_0, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        Category.assoc, hMfam_ev1, const_app_zero])
    (by
      change (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋0⦌) (aM0.app _ _) = _
      rw [hηM_end 0 1, hηM_1]; exact ev_fam_eval (f := PM) 0 1)
  let e_u : Edge xB0 xPB0 := edgeOfArrowAt u
    (by
      change (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (aM1.app _ _) = _
      rw [hηM_end 1 0, hηM_0, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        Category.assoc, hMfam_ev0]
      exact (ev_arr η0 (squareShapeVertex 0 0) 1).trans (by rw [hη0_1]))
    (by
      change (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (aM1.app _ _) = _
      rw [hηM_end 1 1, hηM_1]; exact ev_fam_eval (f := PM) 1 0)
  let e_κB : Edge xR xPB1 := edgeOfArrowAt κB
    (by
      change (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋0⦌) (aM1.app _ _) = _
      rw [hηM_end 1 0, hηM_0, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        Category.assoc, hMfam_ev1, const_app_zero])
    (by
      change (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋0⦌) (aM1.app _ _) = _
      rw [hηM_end 1 1, hηM_1]; exact ev_fam_eval (f := PM) 1 1)
  let e_jM0 : Edge xA'0 xPB0 := edgeOfArrowAt jM0
    (ev_fam_eval (f := PM) 0 0) (ev_fam_eval (f := PM) 1 0)
  let e_jM1 : Edge xA'1 xPB1 := edgeOfArrowAt jM1
    (ev_fam_eval (f := PM) 0 1) (ev_fam_eval (f := PM) 1 1)
  let e_jN0 : Edge xA''0 xA0 := edgeOfArrowAt jN0
    (ev_fam_eval (f := PN) 0 0) (ev_fam_eval (f := PN) 1 0)
  let e_jN1 : Edge xA''1 xA1 := edgeOfArrowAt jN1
    (ev_fam_eval (f := PN) 0 1) (ev_fam_eval (f := PN) 1 1)
  let e_i0 : Edge xA'0 xA''0 := edgeOfArrowAt i0
    (by change (evalAtVertex _ D).app _ (iY.app _ _) = _; rw [hiY_0]; rfl)
    (by change (evalAtVertex _ D).app _ (iY.app _ _) = _; rw [hiY_1]; rfl)
  let e_i1 : Edge xA'1 xA''1 := edgeOfArrowAt i1
    (by change (evalAtVertex _ D).app _ (iY.app _ _) = _; rw [hiY_0]; rfl)
    (by change (evalAtVertex _ D).app _ (iY.app _ _) = _; rw [hiY_1]; rfl)
  -- Helper for evaluating a family `f : I ⟶ Fun(Q, Y)` at `(0,0)` and `w`:
  have hfam_at {f : I.{u} ⟶ (ihom Q.{u}).obj Y} (w : Fin 2) :
      ((f ≫ evalAtVertex (squareShapeVertex 0 0) Y).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm w)) =
        ((functionSpaceVertexEquiv Q.{u} Y).symm (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm w))).app
          (op ⦋0⦌) (squareShapeVertex 0 0) := by
    change (evalAtVertex (squareShapeVertex 0 0) Y).app (op ⦋0⦌) (f.app _ _) = _
    rw [← evalAtVertex_app_functionSpaceVertexEquiv ((functionSpaceVertexEquiv Q.{u} Y).symm _),
      Equiv.apply_symm_apply]
  have hη_at {f : I.{u} ⟶ (ihom I.{u}).obj Y} (w b : Fin 2) :
      (functionSpaceVertexEquiv I.{u} D).symm
        ((f ≫ (ihom I.{u}).map (evalAtVertex (stdSimplex.obj₀Equiv.symm b) D)).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm w)) =
        (functionSpaceVertexEquiv I.{u} Y).symm (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm w)) ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm b) D := by
    apply (functionSpaceVertexEquiv I.{u} D).injective
    rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]; rfl
  -- Establish the 12 homotopy-category equations!
  have eq1 : homMk e_α'00 = homMk e_ηW := by
    have h := homMk_arrowEdge_comm (Nfam ≫ evalAtVertex (squareShapeVertex 0 0) Y)
      (e01 := e_α'00) (e12 := Edge.id xR) (d01 := Edge.id xFW) (d12 := e_ηW)
      (by rw [hfam_at 0, hNfam0]; rfl)
      (by rw [Category.assoc, hNfam_ev1 0 0, yonedaEquiv_const_edge])
      (by rw [Category.assoc, hNfam_ev0 0 0, yonedaEquiv_const_edge])
      (by rw [hfam_at 1, hNfam1]; rfl)
    rwa [SSet.HomotopyCategory.homMk_id, SSet.HomotopyCategory.homMk_id,
      Category.comp_id, Category.id_comp] at h
  have eq2 : homMk e_η0_00 ≫ homMk e_Barr00 = homMk e_α'00 := by
    have h := homMk_arrowEdge_comm (Mfam ≫ evalAtVertex (squareShapeVertex 0 0) Y)
      (e01 := e_α'00) (e12 := Edge.id xR) (d01 := e_η0_00) (d12 := e_Barr00)
      (by rw [hfam_at 0, hMfam0]; rfl)
      (by rw [Category.assoc, hMfam_ev1 0 0, yonedaEquiv_const_edge])
      (by rw [Category.assoc, hMfam_ev0 0 0]; rfl)
      (by rw [hfam_at 1, hMfam1]; rfl)
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at h
    exact h.symm
  have eq3 : homMk e_arrA'00 ≫ homMk e_jM1 = homMk e_jM0 ≫ homMk e_arrPB00 :=
    homMk_arrowEdge_comm jM (by rw [hfam_at 0]; rfl) rfl rfl (by rw [hfam_at 1]; rfl)
  have eq4 : homMk e_arrA''00 ≫ homMk e_jN1 = homMk e_jN0 ≫ homMk e_arr00 :=
    homMk_arrowEdge_comm jN (by rw [hfam_at 0]; rfl) rfl rfl (by rw [hfam_at 1]; rfl)
  have eq5 : homMk e_η' ≫ homMk e_jM0 = homMk e_η0_00 ≫ homMk e_u :=
    homMk_arrowEdge_comm (ηM ≫ (ihom I.{u}).map (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D))
      (by rw [hη_at 0 0]; rfl)
      (by rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hηM_1]; rfl)
      (by rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hηM_0, Category.assoc, hMfam_ev0]; rfl)
      (by rw [hη_at 1 0]; rfl)
  have eq6 : homMk e_κ' ≫ homMk e_jM1 = homMk e_κB := by
    have h := homMk_arrowEdge_comm (ηM ≫ (ihom I.{u}).map (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D))
      (e01 := e_κ') (e12 := e_jM1) (d01 := Edge.id xR) (d12 := e_κB)
      (by rw [hη_at 0 1]; rfl)
      (by rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hηM_1]; rfl)
      (by rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hηM_0, Category.assoc,
            hMfam_ev1, yonedaEquiv_const_edge])
      (by rw [hη_at 1 1]; rfl)
    rwa [SSet.HomotopyCategory.homMk_id, Category.id_comp] at h
  have eq7 : homMk e_Barr00 ≫ homMk e_κB = homMk e_u ≫ homMk e_arrPB00 :=
    homMk_arrowEdge_comm aM1
      (by rw [hηM_end 1 0, hηM_0, hfam_at 1, hMfam1]; rfl) rfl rfl
      (by rw [hηM_end 1 1, hηM_1, hfam_at 1]; rfl)
  have eq8 : homMk e_η'' ≫ homMk e_jN0 = homMk e_η := by
    have h := homMk_arrowEdge_comm (ηN ≫ (ihom I.{u}).map (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D))
      (e01 := e_η'') (e12 := e_jN0) (d01 := Edge.id xFW) (d12 := e_η)
      (by rw [hη_at 0 0]; rfl)
      (by rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hηN_1]; rfl)
      (by rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hηN_0, Category.assoc,
            hNfam_ev0, yonedaEquiv_const_edge])
      (by rw [hη_at 1 0]; rfl)
    rwa [SSet.HomotopyCategory.homMk_id, Category.id_comp] at h
  have eq9 : homMk e_κ'' ≫ homMk e_jN1 = homMk e_κ := by
    have h := homMk_arrowEdge_comm (ηN ≫ (ihom I.{u}).map (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D))
      (e01 := e_κ'') (e12 := e_jN1) (d01 := Edge.id xR) (d12 := e_κ)
      (by rw [hη_at 0 1]; rfl)
      (by rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hηN_1]; rfl)
      (by rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hηN_0, Category.assoc,
            hNfam_ev1, yonedaEquiv_const_edge])
      (by rw [hη_at 1 1]; rfl)
    rwa [SSet.HomotopyCategory.homMk_id, Category.id_comp] at h
  have eq10 : homMk e_arrA'00 ≫ homMk e_i1 = homMk e_i0 ≫ homMk e_arrA''00 :=
    homMk_arrowEdge_comm iY (by rw [hiY_0]; rfl) rfl rfl (by rw [hiY_1]; rfl)
  have eq11 : homMk e_η' ≫ homMk e_i0 = homMk e_η'' :=
    homMk_eval_of_limitComparison_change hlA'' eA' ei eA'' 0
      (by
        change ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋1⦌))
          (eA'.map (simplicialOvercategoryProjection pα')).edge = SSet.yonedaEquiv η'
        rw [← heA', ← SSet.yonedaEquiv_comp])
      (by
        change ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋1⦌))
          (ei.map (simplicialOvercategoryProjection pα')).edge = SSet.yonedaEquiv i0
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
      (by
        change ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋1⦌))
          (eA''.map (simplicialOvercategoryProjection pα')).edge = SSet.yonedaEquiv η''
        rw [← heA'', ← SSet.yonedaEquiv_comp])
  have eq12 : homMk e_κ' ≫ homMk e_i1 = homMk e_κ'' :=
    homMk_eval_of_limitComparison_change hlA'' eA' ei eA'' 1
      (by
        change ((evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋1⦌))
          (eA'.map (simplicialOvercategoryProjection pα')).edge = SSet.yonedaEquiv κ'
        rw [← heA', ← SSet.yonedaEquiv_comp])
      (by
        change ((evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋1⦌))
          (ei.map (simplicialOvercategoryProjection pα')).edge = SSet.yonedaEquiv i1
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
      (by
        change ((evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋1⦌))
          (eA''.map (simplicialOvercategoryProjection pα')).edge = SSet.yonedaEquiv κ''
        rw [← heA'', ← SSet.yonedaEquiv_comp])
  have : IsIso (homMk e_u) := isIso_edgeOfArrowAt_of_isEquivalenceEdge u _ _ hu_equiv
  have : IsIso (homMk e_jM0) := isIso_edgeOfArrowAt_of_isEquivalenceEdge jM0 _ _
    (by have h := (isEquivalenceEdge_iff_pointwise jM).1 hjM_equiv (stdSimplex.obj₀Equiv.symm 0); rwa [← comp_evalAtVertex] at h)
  have : IsIso (homMk e_jM1) := isIso_edgeOfArrowAt_of_isEquivalenceEdge jM1 _ _
    (by have h := (isEquivalenceEdge_iff_pointwise jM).1 hjM_equiv (stdSimplex.obj₀Equiv.symm 1); rwa [← comp_evalAtVertex] at h)
  have : IsIso (homMk e_jN0) := isIso_edgeOfArrowAt_of_isEquivalenceEdge jN0 _ _
    (by have h := (isEquivalenceEdge_iff_pointwise jN).1 hjN_equiv (stdSimplex.obj₀Equiv.symm 0); rwa [← comp_evalAtVertex] at h)
  have : IsIso (homMk e_jN1) := isIso_edgeOfArrowAt_of_isEquivalenceEdge jN1 _ _
    (by have h := (isEquivalenceEdge_iff_pointwise jN).1 hjN_equiv (stdSimplex.obj₀Equiv.symm 1); rwa [← comp_evalAtVertex] at h)
  have : IsIso (homMk e_i0) := isIso_edgeOfArrowAt_of_isEquivalenceEdge i0 _ _
    (by have h := (isEquivalenceEdge_iff_pointwise iY).1 hiY_equiv (stdSimplex.obj₀Equiv.symm 0); rwa [← comp_evalAtVertex] at h)
  have : IsIso (homMk e_i1) := isIso_edgeOfArrowAt_of_isEquivalenceEdge i1 _ _
    (by have h := (isEquivalenceEdge_iff_pointwise iY).1 hiY_equiv (stdSimplex.obj₀Equiv.symm 1); rwa [← comp_evalAtVertex] at h)
  obtain ⟨θ, hTri1, hTri2⟩ := exists_factorization_of_homotopy_equations
    (hη0 := hη0_pt) (hη1 := hη1_pt) (hηW0 := hηW0) (hηW1 := hηW1)
    (hκ0 := hκ0_pt) (hκ1 := hκ1_pt) (harr0 := harr0) (harr1 := harr1)
    e_α'00 e_η0_00 e_Barr00 e_arrA'00 e_arrA''00 e_arrPB00 e_η' e_κ' e_η'' e_κ''
    e_u e_κB e_jM0 e_jM1 e_jN0 e_jN1 e_i0 e_i1
    eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12
  exact ⟨A, η, θ, κ, hA_base, hComp_η, hTri1, hComp_κ, hTri2, hA_pb⟩

/-! ### Main theorem -/

/-- Higher Algebra, Lemma 1.4.2.15 (September 2017, pp. 144–145). -/
theorem loopedExcisionComparison :
    let I := (Δ[1] : SSet.{u})
    let Q := I ⊗ I
    let base := simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.{u}.hom
    let FiniteLimits (A : SSet.{u}) : Prop :=
      ∀ (K : SSet.{u}) [K.Finite] (g : K ⟶ A), ∃ q : simplicialLeftCone K ⟶ A,
        simplicialLeftConeDiagram.app K ≫ q = g ∧ IsLimitDiagram q
    let vertex {A : SSet.{u}} (σ : Q ⟶ A) (i j : Fin 2) :=
      σ.app (op ⦋0⦌) (squareShapeVertex i j)
    let ZeroCorners {A : SSet.{u}} (σ : Q ⟶ A) : Prop :=
      IsZero A (vertex σ 1 0) ∧ IsZero A (vertex σ 0 1)
    let square {A : SSet.{u}} (s : Q ⟶ (ihom Q).obj A) (i j : Fin 2) :=
      (functionSpaceVertexEquiv Q A).symm (vertex s i j)
    ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
      IsPointed C → AdmitsFiniteColimits C → IsPointed D → FiniteLimits D →
      ∀ F : C ⟶ D, IsReduced F → ∀ τ : Q ⟶ C, IsPushoutSquare τ →
        let Comparison (σ ρ : Q ⟶ D) (a : I ⟶ D) : Prop :=
          let q := horn22LeftConeIsoSquare.hom ≫ σ
          let p := simplicialJoinInr Δ[0] _ ≫ q
          let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
          ∃ l, IsInfinityLimit p l ∧
            horn22LeftConeIsoSquare.hom ≫ ρ = (simplicialOvercategoryVertexEquiv p l).val ∧
            ∃ e : Edge c l, SSet.yonedaEquiv a = (e.map (simplicialOvercategoryProjection p)).edge
        let Composite (f g h : I ⟶ D) : Prop :=
          ∃ δ : (Δ[2] : SSet.{u}) ⟶ D, stdSimplex.δ 2 ≫ δ = f ∧
            stdSimplex.δ 0 ≫ δ = g ∧ stdSimplex.δ 1 ≫ δ = h
        ∃ (s : Q ⟶ (ihom Q).obj C) (r : Q ⟶ (ihom Q).obj D)
          (A : Q ⟶ (ihom I).obj D) (η θ ηW κ : I ⟶ D),
          let R := r ≫ evalAtVertex (squareShapeVertex 0 0) D
          let arrow (i j : Fin 2) := (functionSpaceVertexEquiv I D).symm (vertex A i j)
          let At (i j : Fin 2) (a : I ⟶ D) := Comparison (square s i j ≫ F) (square r i j) a
          s ≫ evalAtVertex (squareShapeVertex 0 0) C = τ ∧
          (∀ i j, ZeroCorners (square s i j) ∧ IsPushoutSquare (square s i j)) ∧
          base ▷ Q ≫ uncurry r = base ▷ Q ≫ uncurry s ≫ F ∧
          (∀ i j, ZeroCorners (square r i j) ∧ IsPullbackSquare (square r i j)) ∧
          Comparison (τ ≫ F) (A ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D) η ∧
          At 0 0 ηW ∧ Composite η θ ηW ∧
          Comparison R (A ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D) κ ∧
          Composite θ κ (arrow 0 0) ∧
          At 1 0 (arrow 1 0) ∧ At 0 1 (arrow 0 1) ∧ At 1 1 (arrow 1 1) ∧
          IsPullbackSquare A := by
  intro I Q base FiniteLimits vertex ZeroCorners square C D _ _ hC hCcolim hD hDlim F hF τ hτ
    Comparison Composite
  obtain ⟨s, Φ, hs00, hs_sq, hΦ_ι₀, hΦ_ι₁, hΦ_00⟩ := exists_maxToSuspension_homotopy hC hCcolim τ hτ
  let ΦF : Q ⊗ I ⟶ (ihom Q).obj D := Φ ≫ (ihom Q).map F
  have hΦF_ι₀ : SSet.ι₀ ≫ ΦF = maxFamily τ ≫ (ihom Q).map F := by
    rw [← Category.assoc, hΦ_ι₀]
  have hΦF_ι₁ : SSet.ι₁ ≫ ΦF = s ≫ (ihom Q).map F := by
    rw [← Category.assoc, hΦ_ι₁]
  have hΦF_00 : ΦF ≫ evalAtVertex (squareShapeVertex 0 0) D = fst Q I ≫ (τ ≫ F) := by
    dsimp only [ΦF]
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hΦ_00, Category.assoc]
  obtain ⟨rΦ, ηΦ, hrΦ_base, hηΦ_0, hηΦ_1, -, hrΦ_pt⟩ :=
    exists_pullbackFamily_comparison_strict ΦF fun _ => isLimitDiagram_of_finiteLimits hDlim _
  rw [hΦF_00] at hηΦ_0
  let r : Q ⟶ (ihom Q).obj D := SSet.ι₁ ≫ rΦ
  let r0 : Q ⟶ (ihom Q).obj D := SSet.ι₀ ≫ rΦ
  let R : Q ⟶ D := r ≫ evalAtVertex (squareShapeVertex 0 0) D
  let B0 : Q ⟶ D := r0 ≫ evalAtVertex (squareShapeVertex 0 0) D
  let η0 : Q ⟶ (ihom I).obj D := SSet.ι₀ ≫ ηΦ
  let α : Q ⟶ (ihom I).obj D := SSet.ι₁ ≫ ηΦ
  have hr_base : base ▷ Q ≫ uncurry r = base ▷ Q ≫ uncurry s ≫ F := by
    have h1 : uncurry r = (Q ◁ SSet.ι₁) ≫ uncurry rΦ := uncurry_natural_left _ _
    have h2 : uncurry ΦF = uncurry Φ ≫ F := uncurry_natural_right _ _
    have h3 : (Q ◁ SSet.ι₁) ≫ uncurry Φ = uncurry s := by
      rw [← uncurry_natural_left, hΦ_ι₁]
    have hex : base ▷ Q ≫ Q ◁ SSet.ι₁ = (Λ[2, 2] : SSet.{u}) ◁ SSet.ι₁ ≫ base ▷ (Q ⊗ I) :=
      hom_ext_elements fun _ _ => Prod.ext rfl rfl
    rw [h1, ← Category.assoc, hex, Category.assoc]
    change (Λ[2, 2] : SSet.{u}) ◁ SSet.ι₁ ≫ cospanBase ▷ (Q ⊗ I) ≫ uncurry rΦ = _
    rw [hrΦ_base, h2, ← Category.assoc, ← Category.assoc]
    change ((Λ[2, 2] : SSet.{u}) ◁ SSet.ι₁ ≫ base ▷ (Q ⊗ I)) ≫ uncurry Φ ≫ F = _
    rw [← hex, Category.assoc, ← Category.assoc (Q ◁ _), h3]
  have hr0_base : base ▷ Q ≫ uncurry r0 = base ▷ Q ≫ uncurry (maxFamily (τ ≫ F)) := by
    have h1 : uncurry r0 = (Q ◁ SSet.ι₀) ≫ uncurry rΦ := uncurry_natural_left _ _
    have h2 : uncurry ΦF = uncurry Φ ≫ F := uncurry_natural_right _ _
    have h3 : (Q ◁ SSet.ι₀) ≫ uncurry Φ = uncurry (maxFamily τ) := by
      rw [← uncurry_natural_left, hΦ_ι₀]
    have hex : base ▷ Q ≫ Q ◁ SSet.ι₀ = (Λ[2, 2] : SSet.{u}) ◁ SSet.ι₀ ≫ base ▷ (Q ⊗ I) :=
      hom_ext_elements fun _ _ => Prod.ext rfl rfl
    have hmaxF : uncurry (maxFamily τ) ≫ F = uncurry (maxFamily (τ ≫ F)) := by
      dsimp only [maxFamily]; rw [uncurry_curry, uncurry_curry, Category.assoc]
    rw [h1, ← Category.assoc, hex, Category.assoc]
    change (Λ[2, 2] : SSet.{u}) ◁ SSet.ι₀ ≫ cospanBase ▷ (Q ⊗ I) ≫ uncurry rΦ = _
    rw [hrΦ_base, h2, ← Category.assoc, ← Category.assoc]
    change ((Λ[2, 2] : SSet.{u}) ◁ SSet.ι₀ ≫ base ▷ (Q ⊗ I)) ≫ uncurry Φ ≫ F = _
    rw [← hex, Category.assoc, ← Category.assoc (Q ◁ _), h3, hmaxF]
  have hr_sq_and_α (i j : Fin 2) :
      IsPullbackSquare (square r i j) ∧
        Comparison (square s i j ≫ F) (square r i j)
          ((functionSpaceVertexEquiv I D).symm (vertex α i j)) := by
    have h := hrΦ_pt (squareShapeVertex i j, stdSimplex.obj₀Equiv.symm 1)
    have h1 : ΦF.app (op ⦋0⦌) (squareShapeVertex i j, stdSimplex.obj₀Equiv.symm 1) =
        ((ihom Q).map F).app (op ⦋0⦌) (s.app (op ⦋0⦌) (squareShapeVertex i j)) := by
      change (SSet.ι₁ ≫ ΦF).app (op ⦋0⦌) (squareShapeVertex i j) = _
      rw [hΦF_ι₁]; rfl
    have h2 : (functionSpaceVertexEquiv Q D).symm
        (ΦF.app (op ⦋0⦌) (squareShapeVertex i j, stdSimplex.obj₀Equiv.symm 1)) =
        square s i j ≫ F := by
      rw [h1]
      apply (functionSpaceVertexEquiv Q D).injective
      rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post]
      dsimp only [square, vertex]
      rw [Equiv.apply_symm_apply]
    have h3 : (functionSpaceVertexEquiv Q D).symm
        (rΦ.app (op ⦋0⦌) (squareShapeVertex i j, stdSimplex.obj₀Equiv.symm 1)) = square r i j := rfl
    have h4 : (functionSpaceVertexEquiv I D).symm
        (ηΦ.app (op ⦋0⦌) (squareShapeVertex i j, stdSimplex.obj₀Equiv.symm 1)) =
        (functionSpaceVertexEquiv I D).symm (vertex α i j) := rfl
    dsimp only at h
    rw [h2, h3, h4] at h
    exact h
  have hr0_pt (i j : Fin 2) :
      IsPullbackSquare (square r0 i j) ∧
        Comparison (square (maxFamily τ) i j ≫ F) (square r0 i j)
          ((functionSpaceVertexEquiv I D).symm (vertex η0 i j)) := by
    have h := hrΦ_pt (squareShapeVertex i j, stdSimplex.obj₀Equiv.symm 0)
    have h1 : ΦF.app (op ⦋0⦌) (squareShapeVertex i j, stdSimplex.obj₀Equiv.symm 0) =
        ((ihom Q).map F).app (op ⦋0⦌) ((maxFamily τ).app (op ⦋0⦌) (squareShapeVertex i j)) := by
      change (SSet.ι₀ ≫ ΦF).app (op ⦋0⦌) (squareShapeVertex i j) = _
      rw [hΦF_ι₀]; rfl
    have h2 : (functionSpaceVertexEquiv Q D).symm
        (ΦF.app (op ⦋0⦌) (squareShapeVertex i j, stdSimplex.obj₀Equiv.symm 0)) =
        square (maxFamily τ) i j ≫ F := by
      rw [h1]
      apply (functionSpaceVertexEquiv Q D).injective
      rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post]
      dsimp only [square, vertex]
      rw [Equiv.apply_symm_apply]
    have h3 : (functionSpaceVertexEquiv Q D).symm
        (rΦ.app (op ⦋0⦌) (squareShapeVertex i j, stdSimplex.obj₀Equiv.symm 0)) = square r0 i j := rfl
    have h4 : (functionSpaceVertexEquiv I D).symm
        (ηΦ.app (op ⦋0⦌) (squareShapeVertex i j, stdSimplex.obj₀Equiv.symm 0)) =
        (functionSpaceVertexEquiv I D).symm (vertex η0 i j) := rfl
    dsimp only at h
    rw [h2, h3, h4] at h
    exact h
  have hr_zero (i j : Fin 2) : ZeroCorners (square r i j) := by
    have hbase : base ≫ square r i j = base ≫ (square s i j ≫ F) := by
      have hv := congrArg (lift (𝟙 (Λ[2, 2] : SSet.{u})) (SSet.const (squareShapeVertex i j)) ≫ ·)
        hr_base
      have hfac : lift (𝟙 (Λ[2, 2] : SSet.{u})) (SSet.const (squareShapeVertex i j)) ≫ base ▷ Q =
          base ≫ lift (𝟙 Q) (SSet.const (squareShapeVertex i j)) :=
        hom_ext_elements fun _ _ => Prod.ext rfl rfl
      have heval {A' : SSet.{u}} (u : Q ⟶ (ihom Q).obj A') :
          lift (𝟙 Q) (SSet.const (squareShapeVertex i j)) ≫ uncurry u = square u i j := by
        change lift (𝟙 Q) (SSet.const (squareShapeVertex i j)) ≫ uncurry u =
          (functionSpaceVertexEquiv Q A').symm (u.app (op ⦋0⦌) (squareShapeVertex i j))
        rw [← swapFamily_evaluation u (squareShapeVertex i j), swapFamily, comp_evalAtVertex,
          uncurry_curry, ← Category.assoc, lift_braiding_hom]
      have hl : lift (𝟙 (Λ[2, 2] : SSet.{u})) (SSet.const (squareShapeVertex i j)) ≫
          base ▷ Q ≫ uncurry r = base ≫ square r i j := by
        rw [← Category.assoc, hfac, Category.assoc, heval r]
      have hr' : lift (𝟙 (Λ[2, 2] : SSet.{u})) (SSet.const (squareShapeVertex i j)) ≫
          base ▷ Q ≫ uncurry s ≫ F = base ≫ square s i j ≫ F := by
        rw [← Category.assoc, hfac, Category.assoc, ← Category.assoc (lift _ _), heval s,
          Category.assoc]
      exact hl.symm.trans (hv.trans hr')
    obtain ⟨h10, h01, -⟩ := cospanBase_vertex_eq (square s i j ≫ F) (square r i j) hbase
    refine ⟨?_, ?_⟩
    · change IsZero D ((square r i j).app (op ⦋0⦌) (squareShapeVertex 1 0))
      rw [h10]
      exact isZero_of_isPointed_of_isFinal hD (hF _ (hs_sq i j).1.1.2)
    · change IsZero D ((square r i j).app (op ⦋0⦌) (squareShapeVertex 0 1))
      rw [h01]
      exact isZero_of_isPointed_of_isFinal hD (hF _ (hs_sq i j).1.2.2)
  have hB0_pb : IsPullbackSquare B0 :=
    isPullbackSquare_of_maxFamily_base (τ ≫ F) r0 hr0_base fun i j => (hr0_pt i j).1
  have hη0_equiv (i j : Fin 2) (hij : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1)) :
      IsEquivalenceEdge ((functionSpaceVertexEquiv I D).symm (vertex η0 i j)) := by
    obtain ⟨-, l, hl, -, e, he⟩ := hr0_pt i j
    have hpb : IsPullbackSquare (square (maxFamily τ) i j ≫ F) := by
      have ht_eval : square (maxFamily τ) i j =
          maxFamily τ ≫ evalAtVertex (squareShapeVertex i j) C := by
        change (functionSpaceVertexEquiv Q C).symm ((maxFamily τ).app (op ⦋0⦌) (squareShapeVertex i j)) = _
        rw [← swapFamily_evaluation (maxFamily τ) (squareShapeVertex i j), swapFamily_maxFamily]
      rw [ht_eval]
      have hmax_ev (a b : Fin 2) :
          (maxFamily τ ≫ evalAtVertex (squareShapeVertex a b) C) ≫ F =
            maxFamily (τ ≫ F) ≫ evalAtVertex (squareShapeVertex a b) D := by
        rw [maxFamily_evalAtVertex, maxFamily_evalAtVertex, Category.assoc, Category.assoc]
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hmax_ev]; exact (isPushout_and_isPullback_of_one_zero (τ ≫ F)).2
      · rw [hmax_ev]; exact (isPushout_and_isPullback_of_zero_one (τ ≫ F)).2
      · rw [hmax_ev]; exact (isPushout_and_isPullback_of_one_one (τ ≫ F)).2
    have hc : IsInfinityLimit _ ((simplicialOvercategoryVertexEquiv _).symm
        ⟨horn22LeftConeIsoSquare.hom ≫ (square (maxFamily τ) i j ≫ F), rfl⟩) := by
      rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
      exact hpb
    have hiso := (isIso_limitComparison_iff hl e).2 hc
    exact isIso_homMk_of_edge_eq (e.map (simplicialOvercategoryProjection _)) _ he.symm hiso
  obtain ⟨A, η, θ, κ, hA_base, hComp_η, hTri1, hComp_κ, hTri2, hA_pb⟩ :=
    exists_arrowPullback_and_factorization hDlim (τ ≫ F) R B0 hB0_pb ηΦ hηΦ_0
      (by rw [hηΦ_1, ← Category.assoc]) (by rw [hηΦ_1, ← Category.assoc]) hη0_equiv
  have hA_corners := cospanBase_vertex_eq α A hA_base
  refine ⟨s, r, A, η, θ, (functionSpaceVertexEquiv I D).symm (vertex α 0 0), κ,
    hs00, hs_sq, hr_base, fun i j => ⟨hr_zero i j, (hr_sq_and_α i j).1⟩, hComp_η,
    (hr_sq_and_α 0 0).2, hTri1, hComp_κ, hTri2, ?_, ?_, ?_, hA_pb⟩
  · change Comparison (square s 1 0 ≫ F) (square r 1 0)
      ((functionSpaceVertexEquiv I D).symm (A.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    rw [hA_corners.1]; exact (hr_sq_and_α 1 0).2
  · change Comparison (square s 0 1 ≫ F) (square r 0 1)
      ((functionSpaceVertexEquiv I D).symm (A.app (op ⦋0⦌) (squareShapeVertex 0 1)))
    rw [hA_corners.2.1]; exact (hr_sq_and_α 0 1).2
  · change Comparison (square s 1 1 ≫ F) (square r 1 1)
      ((functionSpaceVertexEquiv I D).symm (A.app (op ⦋0⦌) (squareShapeVertex 1 1)))
    rw [hA_corners.2.2]; exact (hr_sq_and_α 1 1).2

end

end HigherAlgebra.Excision
