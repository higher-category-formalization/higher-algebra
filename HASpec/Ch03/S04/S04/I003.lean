module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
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
  kanQuillenModelCategory nerveEdge simplicialJoinStdIso
  simplicialOvercategory simplicialOvercategoryHomEquiv simplicialOvercategoryProjection
  simplicialOvercategoryVertexEquiv simplicialRightCone simplicialRightConeDiagram
  simplicialRightConeFunctor simplicialRightConeVertex simplicialUndercategory
  simplicialUndercategoryChange simplicialUndercategoryProjection
  simplicialUndercategoryRelativeComparison simplicialUndercategoryVertexEquiv trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Theorem 3.4.4.3 (pp. 435–436). Let `q : C^⊗ ⟶ O^⊗` be a fibration of
∞-operads, where `O^⊗` is coherent (Definition 3.3.1.9). Let `K` be an ∞-category and let
`A ∈ Alg_{/O}(C)` be an `O`-algebra object of `C`. Let `(M, ψ : M ⟶ O^⊗)` represent
`Mod^O_A(C)^⊗` (Construction 3.3.3.1 and Definition 3.3.3.8, characterized by `isModOperad`).
Suppose we are given a commutative square `p : K ⟶ M` and `p₀ : K^▷ ⟶ O^⊗` with
`K ↪ K^▷ —p₀→ O^⊗` equal to `p ≫ ψ`. Let `DBar = K^▷ ×_{O^⊗} KO` and `D = K ×_{O^⊗} KO ⊆ DBar`,
so that `p` classifies `F : D ⟶ C^⊗`. Assume:
- (i) `p₀ : K^▷ ⟶ O^⊗` factors through `O^⊗_act` and carries the cone point `v` of `K^▷` to an
  object `X ∈ O = O^⊗_{⟨1⟩}`.
- (ii) For `D_obj = (v, id_X) ∈ DBar`, let `D^{act}_{/D}` (`DActOver`) denote the full subcategory
  of `D ×_{DBar} DBar_{/D_obj}` spanned by morphisms `D' ⟶ D_obj` in `DBar` whose right vertical
  arrow `f : Y' ⟶ X` (image under `DBar → KO —e₁→ O^⊗`) is active in `O^⊗`. Then the diagram
  `D^{act}_{/D} → D —F→ C^⊗` can be extended to an operadic `q`-colimit diagram
  `(D^{act}_{/D})^▷ ⟶ C^⊗` lying over `(D^{act}_{/D})^▷ → DBar_{/D_obj}^▷ → DBar → KO —e₁→ O^⊗`.

(Note on a printed typo in HA p. 436: condition (ii) prints the base map at the end as
`DBar → K^▷ → O^⊗`, which is the `e₀`-projection; since `F : D ⟶ C^⊗` and `\overline{F} : DBar ⟶ C^⊗`
lie over `e₁ : KO ⟶ O^⊗` by Construction 3.3.3.1 and `f : Y' ⟶ X` is the `e₁`-projection, the
compatible base map is `DBar → KO —e₁→ O^⊗`.)

Then:
1. For any extension `pBar : K^▷ ⟶ M` of `p` lifting `p₀` (classifying `FBar : DBar ⟶ C^⊗`),
   `pBar` is an operadic `ψ`-colimit diagram if and only if for every object `D_obj = (v, id_X)`
   as in (ii), the composite `(D^{act}_{/D})^▷ → DBar_{/D_obj}^▷ → DBar —FBar→ C^⊗` is an
   operadic `q`-colimit diagram.
2. There exists an extension `pBar : K^▷ ⟶ M` of `p` lifting `p₀` satisfying this condition.

Operadic colimit diagrams (`isOperadicColimit`) follow Definition 3.1.1.2 (p. 318) and Remark
2.2.4.6 (`isConcatDiagram` for `• ⊕ C`). -/
def moduleOperadicColimit : Prop :=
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
      map g s hs α := by
        simpa [Functor.map_comp] using hs (α ≫ g.unop) }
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
  ∀ (O C K : SSet.{u}) [O.Quasicategory] [C.Quasicategory] [K.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
    isInfinityOperad O r → isCoherentOperad r →
    isInfinityOperad C (q ≫ r) → isOperadFibration (q ≫ r) r q →
    ∀ (A : O ⟶ C), A ≫ q = 𝟙 O → isOperadMap r (q ≫ r) A →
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
        F ≫ q = pullback.snd σ e₀ ≫ e₁ ∧
        toNull σ ≫ F = pullback.snd σ (K0O.ι ≫ e₀) ≫ K0O.ι ≫ e₁ ≫ A ∧
        ∀ (k : L _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶
            pullback ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ L) ≫ σ) e₀),
          inertEdge r (e ≫ pullback.snd _ e₀ ≫ e₀) →
          inertEdge r (e ≫ pullback.snd _ e₀ ≫ e₁) →
          inertEdge (q ≫ r) (e ≫ pbMap (SSet.const k : (Δ[0] : SSet.{u}) ⟶ L) σ ≫ F)
      let isModOperad (M : SSet.{u}) (ψ : M ⟶ O)
          (classify : ∀ {L : SSet.{u}} (f : L ⟶ M), pullback (f ≫ ψ) e₀ ⟶ C) : Prop :=
        (∀ {L : SSet.{u}} (f : L ⟶ M), isModuleDiagram (f ≫ ψ) (classify f)) ∧
        (∀ {L L' : SSet.{u}} (g : L ⟶ L') (f : L' ⟶ M),
          pbEqMap (Category.assoc g f ψ).symm ≫ pbMap g (f ≫ ψ) ≫ classify f =
            classify (g ≫ f)) ∧
        (∀ (L : SSet.{u}) (σ : L ⟶ O) (F : pullback σ e₀ ⟶ C),
          isModuleDiagram σ F →
            ∃! f : L ⟶ M, ∃ h : f ≫ ψ = σ, pbEqMap h.symm ≫ classify f = F)
      ∀ (M : SSet.{u}) (ψ : M ⟶ O)
        (classify : ∀ {L : SSet.{u}} (f : L ⟶ M), pullback (f ≫ ψ) e₀ ⟶ C),
        isModOperad M ψ classify →
        ∀ (p : K ⟶ M) (p₀ : simplicialRightCone K ⟶ O)
          (hcomm : simplicialRightConeDiagram.app K ≫ p₀ = p ≫ ψ),
          let DBar : SSet.{u} := pullback p₀ e₀
          let D : SSet.{u} := pullback (p ≫ ψ) e₀
          let iD : D ⟶ DBar :=
            pullback.lift (pullback.fst _ _ ≫ simplicialRightConeDiagram.app K)
              (pullback.snd _ _) (by rw [Category.assoc, hcomm, pullback.condition])
          let F : D ⟶ C := classify p
          let v : (simplicialRightCone K) _⦋0⦌ := simplicialRightConeVertex K
          let X : O _⦋0⦌ := p₀.app (op ⦋0⦌) v
          let isIdObj (D_obj : DBar _⦋0⦌) : Prop :=
            (pullback.fst p₀ e₀).app (op ⦋0⦌) D_obj = v ∧
            KO.ι.app (op ⦋0⦌) ((pullback.snd p₀ e₀).app (op ⦋0⦌) D_obj) =
              functionSpaceVertexEquiv Δ[1] O (SSet.const X)
          let DBarOver (D_obj : DBar _⦋0⦌) : SSet.{u} :=
            simplicialOvercategory (SSet.const D_obj : (Δ[0] : SSet.{u}) ⟶ DBar)
          let evalOver (D_obj : DBar _⦋0⦌) : simplicialRightCone (DBarOver D_obj) ⟶ DBar :=
            (simplicialOvercategoryHomEquiv (SSet.const D_obj) (DBarOver D_obj) (𝟙 _)).val
          let DOver (D_obj : DBar _⦋0⦌) : SSet.{u} :=
            pullback iD (simplicialOvercategoryProjection
              (SSet.const D_obj : (Δ[0] : SSet.{u}) ⟶ DBar))
          let DActOver (D_obj : DBar _⦋0⦌) : (DOver D_obj).Subcomplex :=
            fullSubcategory (DOver D_obj) fun w ↦
              let wOver : (DBarOver D_obj) _⦋0⦌ :=
                (pullback.snd iD _).app (op ⦋0⦌) (HomotopyCategory.objEquiv w)
              let edgeW : (Δ[1] : SSet.{u}) ⟶ DBar :=
                (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv _ wOver).val
              activeEdge r (edgeW ≫ pullback.snd p₀ e₀ ≫ e₁)
          let toD (D_obj : DBar _⦋0⦌) : (DActOver D_obj : SSet.{u}) ⟶ D :=
            (DActOver D_obj).ι ≫ pullback.fst _ _
          let coneToDBar (D_obj : DBar _⦋0⦌) :
              simplicialRightCone (DActOver D_obj : SSet.{u}) ⟶ DBar :=
            simplicialRightConeFunctor.map ((DActOver D_obj).ι ≫ pullback.snd _ _) ≫
              evalOver D_obj
          (∃ p₀Act : simplicialRightCone K ⟶ (actSub r : SSet.{u}),
            p₀Act ≫ (actSub r).ι = p₀) →
          r.app (op ⦋0⦌) X = oneObj →
          (∀ D_obj : DBar _⦋0⦌, isIdObj D_obj →
            ∃ G : simplicialRightCone (DActOver D_obj : SSet.{u}) ⟶ C,
              simplicialRightConeDiagram.app _ ≫ G = toD D_obj ≫ F ∧
              G ≫ q = coneToDBar D_obj ≫ pullback.snd p₀ e₀ ≫ e₁ ∧
              isOperadicColimit q r G) →
          (∀ (pBar : simplicialRightCone K ⟶ M)
            (_ : simplicialRightConeDiagram.app K ≫ pBar = p)
            (h2 : pBar ≫ ψ = p₀),
            let FBar : DBar ⟶ C := pbEqMap h2.symm ≫ classify pBar
            isOperadicColimit ψ r pBar ↔
              ∀ D_obj : DBar _⦋0⦌, isIdObj D_obj →
                isOperadicColimit q r (coneToDBar D_obj ≫ FBar)) ∧
          (∃ (pBar : simplicialRightCone K ⟶ M)
            (_ : simplicialRightConeDiagram.app K ≫ pBar = p)
            (h2 : pBar ≫ ψ = p₀),
            let FBar : DBar ⟶ C := pbEqMap h2.symm ≫ classify pBar
            ∀ D_obj : DBar _⦋0⦌, isIdObj D_obj →
              isOperadicColimit q r (coneToDBar D_obj ≫ FBar))

end HASpec
