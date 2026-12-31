module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge IsHomotopyPushout fullSubcategory
  kanQuillenModelCategory nerveEdge simplicialJoinStdIso simplicialRightCone
  simplicialRightConeDiagram simplicialUndercategory simplicialUndercategoryChange
  simplicialUndercategoryProjection simplicialUndercategoryRelativeComparison
  simplicialUndercategoryVertexEquiv trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 3.4.4.4 (pp. 436–437). Let `p : C^⊗ ⟶ O^⊗` be a fibration of
∞-operads, where `O^⊗` is coherent (Definition 3.3.1.9), and let `A ∈ Alg_{/O}(C)`. Let
`(M, q : M ⟶ O^⊗)` represent `Mod^O_A(C)^⊗` (Construction 3.3.3.1 and Definition 3.3.3.8,
characterized by `isModOperad`).
1. Let `f : M₀ ⟶ M₁` be an edge in `Mod^O_A(C)^⊗` with `M₀ ∈ Mod^O_A(C)^⊗_{⟨0⟩}` and
   `M₁ ∈ Mod^O_A(C) = Mod^O_A(C)^⊗_{⟨1⟩}`. Let `F : Δ^1 ×_{O^⊗} KO ⟶ C^⊗` be the functor
   classified by `f`. The canonical square `(t, s) ↦ q(f)(max(t, s))` in `O^⊗` defines a unique
   canonical edge `e_can : Δ^1 ⟶ Δ^1 ×_{O^⊗} KO` from `(0, q(f))` to `(1, id_{q(M₁)})`. Then:
   `f` is classified by an operadic `q`-colimit diagram `Δ^0 ⋆ Δ^0 ≅ Δ^1 ⟶ Mod^O_A(C)^⊗` if and
   only if `F` sends `e_can` to an equivalence `F(q(f)) ⟶ F(id_{q(M₁)})` in `C^⊗`.
2. Moreover, for every `X ∈ O = O^⊗_{⟨1⟩}`, there exists a morphism `f : M₀ ⟶ M₁` with
   `M₀ ∈ Mod^O_A(C)^⊗_{⟨0⟩}`, `q(M₁) = X`, satisfying the above conditions.

(Note on a printed typo in HA p. 437: the "Moreover" clause prints `X ∈ O^⊗`, but the condition
`M₁ ∈ Mod^O_A(C)` with `q(M₁) = X` requires `X ∈ O = O^⊗_{⟨1⟩}`, matching Theorem 3.4.4.3(i) and
Example 3.4.4.5.) -/
def moduleUnitCriterion : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ x : ULift.{u} (Fin M.arity), f.toFun (some x) ≠ none
  let semiInertFin {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∀ x y : Option (ULift.{u} (Fin M.arity)),
      f.toFun x = some i → f.toFun y = some i → x = y
  let nullFin {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ x : Option (ULift.{u} (Fin M.arity)), f.toFun x = none
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let addFin (M N : FinitePointed.{u}) : FinitePointed.{u} := FinitePointed.obj (M.arity + N.arity)
  let pr₁ (M N : FinitePointed.{u}) : addFin M N ⟶ M :=
    ⟨fun x ↦ match x with
      | none => none
      | some i => if h : i.down.val < M.arity then some ⟨⟨i.down.val, h⟩⟩ else none, rfl⟩
  let pr₂ (M N : FinitePointed.{u}) : addFin M N ⟶ N :=
    ⟨fun x ↦ match x with
      | none => none
      | some i =>
        if h : M.arity ≤ i.down.val then
          some ⟨⟨i.down.val - M.arity, Nat.sub_lt_left_of_lt_add h i.down.isLt⟩⟩
        else none, rfl⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v' : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v'.op s)) f}
        map g s hs v' := by simpa using hs (v' ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let semiInertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ semiInertFin f) ∧
    ∀ τ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ (2 : Fin 3) ≫ τ = e →
      inertEdge p (stdSimplex.δ (0 : Fin 3) ≫ τ) →
      (∃ (M' N' : FinitePointed.{u}) (γ : M' ⟶ N'),
        (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ p = nerveEdge γ ∧ inert γ) →
      inertEdge p (stdSimplex.δ (1 : Fin 3) ≫ τ)
  let nullEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ nullFin f
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let zeroObj : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 0)
  let oneObj : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := { s | ∀ α : ⦋1⦌ ⟶ n.unop, activeEdge p (SSet.yonedaEquiv.symm (X.map α.op s)) }
      map g s hs α := by simpa [Functor.map_comp] using hs (α ≫ g.unop) }
  let isWeakOperadicColimit {C O K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (pBarAct : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})) : Prop :=
    let qAct : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u}) :=
      Subcomplex.lift ((actSub (q ≫ r)).ι ≫ q) (by
        rintro n _ ⟨⟨s, hs⟩, rfl⟩ α
        obtain ⟨M, N, f, hf, hact⟩ := hs α
        refine ⟨M, N, f, ?_, hact⟩
        change SSet.yonedaEquiv.symm (O.map α.op (q.app n s)) ≫ r = nerveEdge f
        have hq : SSet.yonedaEquiv.symm (O.map α.op (q.app n s)) =
            SSet.yonedaEquiv.symm (C.map α.op s) ≫ q := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact (NatTrans.naturality_apply q α.op s).symm
        rw [hq, Category.assoc, hf])
    let C₁ : SSet.{u} := fiber (q ≫ r) oneObj
    let iC₁ : C₁ ⟶ (actSub (q ≫ r) : SSet.{u}) :=
      Subcomplex.lift (pullback.fst (q ≫ r) (SSet.const oneObj)) (by
        rintro n _ ⟨x, rfl⟩ α
        refine ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, ?_,
          fun _ ↦ Option.some_ne_none _⟩
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [NatTrans.naturality_apply (q ≫ r) α.op]
        have hcond : (q ≫ r).app n ((pullback.fst (q ≫ r) (SSet.const oneObj)).app n x) =
            (SSet.const oneObj).app n ((pullback.snd (q ≫ r) (SSet.const oneObj)).app n x) :=
          congrArg (fun φ ↦ φ.app n x)
            (pullback.condition (f := q ≫ r) (g := (SSet.const oneObj : (Δ[0] : SSet.{u}) ⟶ _)))
        rw [hcond]
        change FinitePointed.nerve.map α.op
          ((SSet.const oneObj).app n ((pullback.snd (q ≫ r) (SSet.const oneObj)).app n x)) =
          SSet.yonedaEquiv (nerveEdge (𝟙 (FinitePointed.obj 1)))
        rw [← NatTrans.naturality_apply (SSet.const oneObj) α.op]
        have hc : SSet.yonedaEquiv (nerveEdge (𝟙 (FinitePointed.obj 1))) =
            ComposableArrows.mk₁ (𝟙 (FinitePointed.obj 1)) := by
          unfold nerveEdge
          exact Equiv.apply_symm_apply _ _
        rw [hc]
        change ((SSet.const oneObj).app (op ⦋1⦌) _ : ComposableArrows FinitePointed.{u} 1) =
          ComposableArrows.mk₁ (𝟙 (FinitePointed.obj 1))
        refine ComposableArrows.ext (fun j ↦ ?_) (fun a ha ↦ ?_)
        · fin_cases j <;> rfl
        · obtain rfl : a = 0 := Nat.lt_one_iff.1 ha; simp; rfl)
    let i := simplicialRightConeDiagram.app K
    let comp := simplicialUndercategoryRelativeComparison i pBarAct qAct
    let projRel := pullback.fst _ _ ≫ simplicialUndercategoryProjection (i ≫ pBarAct)
    trivialKanFibrations (pullback.lift
      (pullback.fst (comp ≫ projRel) iC₁ ≫ comp)
      (pullback.snd (comp ≫ projRel) iC₁)
      (by simpa [Category.assoc] using pullback.condition) :
        pullback (comp ≫ projRel) iC₁ ⟶ pullback projRel iC₁)
  let isConcatDiagram {C L : SSet.{u}} (s : C ⟶ FinitePointed.nerve.{u})
      (pBar : L ⟶ C) (D : C _⦋0⦌) (g : L ⟶ C) : Prop :=
    ∃ H₁ H₂ : L ⊗ (Δ[1] : SSet.{u}) ⟶ C,
      ι₀ ≫ H₁ = g ∧ ι₁ ≫ H₁ = pBar ∧
      ι₀ ≫ H₂ = g ∧ ι₁ ≫ H₂ = SSet.const D ∧
      ∀ (x : L _⦋0⦌) (M N : FinitePointed.{u}),
        s.app (op ⦋0⦌) (pBar.app (op ⦋0⦌) x) = ComposableArrows.mk₀ M →
        s.app (op ⦋0⦌) D = ComposableArrows.mk₀ N →
        let e₁ := lift (SSet.const x : (Δ[1] : SSet.{u}) ⟶ L) (𝟙 Δ[1]) ≫ H₁
        let e₂ := lift (SSet.const x : (Δ[1] : SSet.{u}) ⟶ L) (𝟙 Δ[1]) ≫ H₂
        e₁ ≫ s = nerveEdge (pr₁ M N) ∧ IsCocartesianEdge s e₁ ∧
        e₂ ≫ s = nerveEdge (pr₂ M N) ∧ IsCocartesianEdge s e₂
  let isOperadicColimit {C O K : SSet.{u}} (q : C ⟶ O) (r : O ⟶ FinitePointed.nerve.{u})
      (pBar : simplicialRightCone K ⟶ C) : Prop :=
    (∃ pAct : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u}),
      pAct ≫ (actSub (q ≫ r)).ι = pBar) ∧
    ∀ (D : C _⦋0⦌) (g : simplicialRightCone K ⟶ C),
      isConcatDiagram (q ≫ r) pBar D g →
      ∃ gAct : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u}),
        gAct ≫ (actSub (q ≫ r)).ι = g ∧ isWeakOperadicColimit r q gAct
  let isUnital {O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∀ z x : O _⦋0⦌, r.app (op ⦋0⦌) z = zeroObj → r.app (op ⦋0⦌) x = oneObj →
      let mapNull : (rightMappingSpace z x).Subcomplex :=
        { obj n := {s | ∀ v' : ⦋0⦌ ⟶ n.unop,
            r.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv z x
              ((rightMappingSpace z x).map v'.op s)).edge =
              ComposableArrows.mk₁ (β (FinitePointed.obj 0))}
          map g s hs v' := by simpa using hs (v' ≫ g.unop) }
      HasSimplicialHomotopyInverse
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (mapNull : SSet.{u}) ⟶ Δ[0])
  let isSingleAdd {O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u})
      (g : (Δ[1] : SSet.{u}) ⟶ O) (a : ℕ) : Prop :=
    semiInertEdge r g ∧
    ∃ (M N : FinitePointed.{u}) (α : M ⟶ N),
      g ≫ r = nerveEdge α ∧ active α ∧ N.arity = M.arity + 1 ∧
      ∃ ha : a < N.arity, ∀ x : Option (ULift.{u} (Fin M.arity)), α.toFun x ≠ some ⟨⟨a, ha⟩⟩
  let extPred {O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) {n : ℕ}
      (σ : (Δ[n] : SSet.{u}) ⟶ O) (S : Fin (n + 1) → Prop)
      (w : (simplicialUndercategory
        (SSet.const (functionSpaceVertexEquiv (Δ[n] : SSet.{u}) O σ) :
          (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[n] : SSet.{u})).obj O)) _⦋0⦌) : Prop :=
    let e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[n] : SSet.{u})).obj O :=
      (simplicialJoinStdIso 0 0).inv ≫ (simplicialUndercategoryVertexEquiv _ w).val
    let H : (Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ O := MonoidalClosed.uncurry e
    let vertEdge (i : Fin (n + 1)) : (Δ[1] : SSet.{u}) ⟶ O :=
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ H
    let tgtSimplex : (Δ[n] : SSet.{u}) ⟶ O :=
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H
    let stepEdge (i : Fin n) : (Δ[1] : SSet.{u}) ⟶ O :=
      stdSimplex.map (SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then i.castSucc else i.succ, by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Fin.le_iff_val_le_val]⟩) ≫
        tgtSimplex
    (∀ i : Fin (n + 1), ¬ S i → IsEquivalenceEdge (vertEdge i)) ∧
    (∀ i : Fin (n + 1), S i → ∃ a : ℕ, isSingleAdd r (vertEdge i) a) ∧
    (∀ (i : Fin n), S i.succ → S i.castSucc →
      ∀ (a₀ a₁ : ℕ), isSingleAdd r (vertEdge i.castSucc) a₀ →
        isSingleAdd r (vertEdge i.succ) a₁ →
        ∃ (M N : FinitePointed.{u}) (φ : M ⟶ N) (h₀ : a₀ < M.arity) (h₁ : a₁ < N.arity),
          stepEdge i ≫ r = nerveEdge φ ∧ φ.toFun (some ⟨⟨a₀, h₀⟩⟩) = some ⟨⟨a₁, h₁⟩⟩) ∧
    (∀ i : Fin n, activeEdge r (stepEdge i))
  let Ext {O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) {n : ℕ}
      (σ : (Δ[n] : SSet.{u}) ⟶ O) (S : Fin (n + 1) → Prop) :
      (simplicialUndercategory
        (SSet.const (functionSpaceVertexEquiv (Δ[n] : SSet.{u}) O σ) :
          (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[n] : SSet.{u})).obj O)).Subcomplex :=
    fullSubcategory _ fun x ↦ extPred r σ S (HomotopyCategory.objEquiv x)
  let isCoherentOperad {O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) : Prop :=
    isUnital r ∧ (fiber r oneObj).KanComplex ∧
    ∀ (τ : (Δ[2] : SSet.{u}) ⟶ O),
      activeEdge r (stdSimplex.δ (2 : Fin 3) ≫ τ) →
      activeEdge r (stdSimplex.δ (0 : Fin 3) ≫ τ) →
      let σ : (Δ[3] : SSet.{u}) ⟶ O := stdSimplex.σ (1 : Fin 3) ≫ τ
      let d2 : (Δ[2] : SSet.{u}) ⟶ (Δ[3] : SSet.{u}) := stdSimplex.δ (2 : Fin 4)
      let d1 : (Δ[2] : SSet.{u}) ⟶ (Δ[3] : SSet.{u}) := stdSimplex.δ (1 : Fin 4)
      let d1' : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) := stdSimplex.δ (1 : Fin 3)
      let A := Ext r σ (fun i ↦ i.val ≤ 1)
      let B := Ext r (d2 ≫ σ) (fun i ↦ i.val ≤ 1)
      let C' := Ext r (d1 ≫ σ) (fun i ↦ i.val = 0)
      let D := Ext r (d1' ≫ d2 ≫ σ) (fun i ↦ i.val = 0)
      let res {m n : ℕ} (α : (Δ[m] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}))
          (s : (Δ[n] : SSet.{u}) ⟶ O) (s' : (Δ[m] : SSet.{u}) ⟶ O) (hs : α ≫ s = s') :
          simplicialUndercategory (SSet.const (functionSpaceVertexEquiv _ O s) :
            (Δ[0] : SSet.{u}) ⟶ (ihom _).obj O) ⟶
          simplicialUndercategory (SSet.const (functionSpaceVertexEquiv _ O s') :
            (Δ[0] : SSet.{u}) ⟶ (ihom _).obj O) :=
        simplicialUndercategoryChange _ (𝟙 _) ((MonoidalClosed.pre α).app O) (by
          rw [Category.id_comp, SSet.const_comp, functionSpaceVertexEquiv_pre, hs])
      ∃ (top : (A : SSet.{u}) ⟶ (B : SSet.{u}))
        (left : (A : SSet.{u}) ⟶ (C' : SSet.{u}))
        (right : (B : SSet.{u}) ⟶ (D : SSet.{u}))
        (bot : (C' : SSet.{u}) ⟶ (D : SSet.{u}))
        (hcomm : top ≫ right = left ≫ bot),
        top ≫ B.ι = A.ι ≫ res d2 σ (d2 ≫ σ) rfl ∧
        left ≫ C'.ι = A.ι ≫ res d1 σ (d1 ≫ σ) rfl ∧
        right ≫ D.ι = B.ι ≫ res d1' (d2 ≫ σ) (d1' ≫ d2 ≫ σ) rfl ∧
        bot ≫ D.ι = C'.ι ≫ res d1' (d1 ≫ σ) (d1' ≫ d2 ≫ σ) (by
          have hδ : d1' ≫ d1 = d1' ≫ d2 := by
            change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
                stdSimplex.map (SimplexCategory.δ (1 : Fin 4)) =
              stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
                stdSimplex.map (SimplexCategory.δ (2 : Fin 4))
            rw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg stdSimplex.map
              (SimplexCategory.δ_comp_δ_self (n := 1) (i := (1 : Fin 3)))
          rw [← Category.assoc, hδ, Category.assoc]) ∧
        let := kanQuillenModelCategory.{u}
        IsHomotopyPushout (CommSq.mk hcomm)
  let maxMap : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    { app n := TypeCat.ofHom fun p ↦
        SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk ⟨fun i ↦
            max ((SSet.stdSimplex.objEquiv p.1).toOrderHom i)
                ((SSet.stdSimplex.objEquiv p.2).toOrderHom i),
            fun a b hab ↦ max_le_max
              ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab)
              ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab)⟩)
      naturality {n m} g := by
        ext ⟨p₁, p₂⟩
        apply SSet.stdSimplex.objEquiv.injective
        ext i
        rfl }
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O),
    isInfinityOperad O r → isCoherentOperad r →
    isInfinityOperad C (p ≫ r) → isOperadFibration (p ≫ r) r p →
    ∀ (A : O ⟶ C), A ≫ p = 𝟙 O → isOperadMap r (p ≫ r) A →
      let ev₀ : (ihom (Δ[1] : SSet.{u})).obj O ⟶ O :=
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app O
      let ev₁ : (ihom (Δ[1] : SSet.{u})).obj O ⟶ O :=
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app O
      let KO : ((ihom (Δ[1] : SSet.{u})).obj O).Subcomplex :=
        fullSubcategory _ fun x ↦
          semiInertEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv x))
      let e₀ : (KO : SSet.{u}) ⟶ O := KO.ι ≫ ev₀
      let e₁ : (KO : SSet.{u}) ⟶ O := KO.ι ≫ ev₁
      let K0O : (KO : SSet.{u}).Subcomplex :=
        fullSubcategory (KO : SSet.{u}) fun x ↦
          nullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm
            (KO.ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)))
      let pbMap {L L' : SSet.{u}} (g : L ⟶ L') (σ : L' ⟶ O) :
          pullback (g ≫ σ) e₀ ⟶ pullback σ e₀ :=
        pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _)
          (by simp [pullback.condition])
      let pbEqMap {L : SSet.{u}} {σ₁ σ₂ : L ⟶ O} (h : σ₁ = σ₂) :
          pullback σ₁ e₀ ⟶ pullback σ₂ e₀ :=
        pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by rw [← h, pullback.condition])
      let toNull {L : SSet.{u}} (σ : L ⟶ O) :
          pullback σ (K0O.ι ≫ e₀) ⟶ pullback σ e₀ :=
        pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ K0O.ι)
          (by simpa [Category.assoc] using pullback.condition)
      let isModuleDiagram {L : SSet.{u}} (σ : L ⟶ O) (F : pullback σ e₀ ⟶ C) : Prop :=
        F ≫ p = pullback.snd σ e₀ ≫ e₁ ∧
        toNull σ ≫ F = pullback.snd σ (K0O.ι ≫ e₀) ≫ K0O.ι ≫ e₁ ≫ A ∧
        ∀ (k : L _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶
            pullback ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ L) ≫ σ) e₀),
          inertEdge r (e ≫ pullback.snd _ e₀ ≫ e₀) →
          inertEdge r (e ≫ pullback.snd _ e₀ ≫ e₁) →
          inertEdge (p ≫ r) (e ≫ pbMap (SSet.const k : (Δ[0] : SSet.{u}) ⟶ L) σ ≫ F)
      let isModOperad (M : SSet.{u}) (q : M ⟶ O)
          (classify : ∀ {L : SSet.{u}} (f : L ⟶ M), pullback (f ≫ q) e₀ ⟶ C) : Prop :=
        (∀ {L : SSet.{u}} (f : L ⟶ M), isModuleDiagram (f ≫ q) (classify f)) ∧
        (∀ {L L' : SSet.{u}} (g : L ⟶ L') (f : L' ⟶ M),
          pbEqMap (Category.assoc g f q).symm ≫ pbMap g (f ≫ q) ≫ classify f =
            classify (g ≫ f)) ∧
        (∀ (L : SSet.{u}) (σ : L ⟶ O) (F : pullback σ e₀ ⟶ C),
          isModuleDiagram σ F →
            ∃! f : L ⟶ M, ∃ h : f ≫ q = σ, pbEqMap h.symm ≫ classify f = F)
      ∀ (M : SSet.{u}) (q : M ⟶ O)
        (classify : ∀ {L : SSet.{u}} (f : L ⟶ M), pullback (f ≫ q) e₀ ⟶ C),
        isModOperad M q classify →
        (∀ f : (Δ[1] : SSet.{u}) ⟶ M,
          (f ≫ q ≫ r).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = zeroObj →
          (f ≫ q ≫ r).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = oneObj →
          let isCanonEdge (e : (Δ[1] : SSet.{u}) ⟶ pullback (f ≫ q) e₀) : Prop :=
            e ≫ pullback.fst _ _ = 𝟙 (Δ[1] : SSet.{u}) ∧
            e ≫ pullback.snd _ _ ≫ KO.ι = MonoidalClosed.curry (maxMap ≫ f ≫ q)
          (∃ e, isCanonEdge e) ∧
          ∀ e, isCanonEdge e →
            (isOperadicColimit q r ((simplicialJoinStdIso 0 0).hom ≫ f) ↔
              IsEquivalenceEdge (e ≫ classify f))) ∧
        (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = oneObj →
          ∃ f : (Δ[1] : SSet.{u}) ⟶ M,
            (f ≫ q ≫ r).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = zeroObj ∧
            (f ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = X ∧
            isOperadicColimit q r ((simplicialJoinStdIso 0 0).hom ≫ f))

end HASpec
