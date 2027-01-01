module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CardinalSmallness
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  nerveEdge simplicialRightCone simplicialRightConeDiagram simplicialRightConeVertex
  simplicialUndercategoryProjection simplicialUndercategoryRelativeComparison trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsKappaSmall
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u v

namespace HASpec

/-- HA Corollary 3.1.1.21 (pp. 328–329), with the active-base correction approved in
[Hub #3710](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3710#issuecomment-8271034187).

For a fibration of ∞-operads and a regular cardinal κ, being coCartesian and compatible
with κ-small colimits is equivalent to admitting operadic colimit lifts of every active
cone over a κ-small diagram with unary apex. The square and both lift equations are
written after inclusion of the active subcomplexes. The printed lower right corner
on p. 329 omits the activity restriction required by Proposition 3.1.1.20.

The local predicates for operadic colimits and compatibility agree with those in
3.4.4.3 and 3.4.4.6 respectively. -/
def OperadicKappaColimitCompatibility : Prop :=
  let inert {M N : FinitePointed.{v}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{v} (Fin N.arity), ∃! x : Option (ULift.{v} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{v}} (f : M ⟶ N) : Prop :=
    ∀ x : ULift.{v} (Fin M.arity), f.toFun (some x) ≠ none
  let ρ (N : FinitePointed.{v}) (i : ULift.{v} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{v}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let addFin (M N : FinitePointed.{v}) : FinitePointed.{v} := FinitePointed.obj (M.arity + N.arity)
  let pr₁ (M N : FinitePointed.{v}) : addFin M N ⟶ M :=
    ⟨fun x ↦ match x with
      | none => none
      | some i => if h : i.down.val < M.arity then some ⟨⟨i.down.val, h⟩⟩ else none, rfl⟩
  let pr₂ (M N : FinitePointed.{v}) : addFin M N ⟶ N :=
    ⟨fun x ↦ match x with
      | none => none
      | some i =>
        if h : M.arity ≤ i.down.val then
          some ⟨⟨i.down.val - M.arity, Nat.sub_lt_left_of_lt_add h i.down.isLt⟩⟩
        else none, rfl⟩
  let isInfinityOperad (X : SSet.{v}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{v}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{v}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{v}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{v}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v' : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v'.op s)) f}
        map g s hs v' := by simpa using hs (v' ≫ g.unop) }
    let comparison {M N : FinitePointed.{v}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{v} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{v}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{v}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{v}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{v}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{v} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{v}) (z : ULift.{v} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let inertEdge {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v})
      (e : (Δ[1] : SSet.{v}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{v}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let activeEdge {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v})
      (e : (Δ[1] : SSet.{v}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{v}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let isOperadMap {X Y : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v})
      (q : Y ⟶ FinitePointed.nerve.{v}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{v}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v})
      (q : Y ⟶ FinitePointed.nerve.{v}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let isOperadCocartesianFibration {X O : SSet.{v}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{v}) (q : X ⟶ O) : Prop :=
    IsCocartesianFibration q ∧ isInfinityOperad X (q ≫ r)
  let fiber {X S : SSet.{v}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{v} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{v}) ⟶ S)
  let inc {X S : SSet.{v}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let oneObj : FinitePointed.nerve.{v} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let actSub {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v}) : X.Subcomplex :=
    { obj n := { s | ∀ α : ⦋1⦌ ⟶ n.unop, activeEdge p (SSet.yonedaEquiv.symm (X.map α.op s)) }
      map g s hs α := by
        simpa [Functor.map_comp] using hs (α ≫ g.unop) }
  let isWeakOperadicColimit {C O K : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v}) (q : C ⟶ O)
      (pBarAct : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v})) : Prop :=
    let qAct : (actSub (q ≫ r) : SSet.{v}) ⟶ (actSub r : SSet.{v}) :=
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
    let C₁ : SSet.{v} := fiber (q ≫ r) oneObj
    let iC₁ : C₁ ⟶ (actSub (q ≫ r) : SSet.{v}) :=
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
            (pullback.condition (f := q ≫ r) (g := (SSet.const oneObj : (Δ[0] : SSet.{v}) ⟶ _)))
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
        change ((SSet.const oneObj).app (op ⦋1⦌) _ : ComposableArrows FinitePointed.{v} 1) =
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
  let isConcatDiagram {C L : SSet.{v}} (s : C ⟶ FinitePointed.nerve.{v})
      (pBar : L ⟶ C) (D : C _⦋0⦌) (g : L ⟶ C) : Prop :=
    ∃ H₁ H₂ : L ⊗ (Δ[1] : SSet.{v}) ⟶ C,
      ι₀ ≫ H₁ = g ∧ ι₁ ≫ H₁ = pBar ∧
      ι₀ ≫ H₂ = g ∧ ι₁ ≫ H₂ = SSet.const D ∧
      ∀ (x : L _⦋0⦌) (M N : FinitePointed.{v}),
        s.app (op ⦋0⦌) (pBar.app (op ⦋0⦌) x) = ComposableArrows.mk₀ M →
        s.app (op ⦋0⦌) D = ComposableArrows.mk₀ N →
        let e₁ := lift (SSet.const x : (Δ[1] : SSet.{v}) ⟶ L) (𝟙 Δ[1]) ≫ H₁
        let e₂ := lift (SSet.const x : (Δ[1] : SSet.{v}) ⟶ L) (𝟙 Δ[1]) ≫ H₂
        e₁ ≫ s = nerveEdge (pr₁ M N) ∧ IsCocartesianEdge s e₁ ∧
        e₂ ≫ s = nerveEdge (pr₂ M N) ∧ IsCocartesianEdge s e₂
  let isOperadicColimit {C O K : SSet.{v}} (q : C ⟶ O) (r : O ⟶ FinitePointed.nerve.{v})
      (pBar : simplicialRightCone K ⟶ C) : Prop :=
    (∃ pAct : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v}),
      pAct ≫ (actSub (q ≫ r)).ι = pBar) ∧
    ∀ (D : C _⦋0⦌) (g : simplicialRightCone K ⟶ C),
      isConcatDiagram (q ≫ r) pBar D g →
      ∃ gAct : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{v}),
        gAct ≫ (actSub (q ≫ r)).ι = g ∧ isWeakOperadicColimit r q gAct
  let isSum {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v}) {N : FinitePointed.{v}}
      (z : ULift.{v} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, p.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge p (SSet.yonedaEquiv.symm (e i).edge)
  let induced {X O : SSet.{v}} (q : X ⟶ O) {T T' : O _⦋0⦌} (g : Edge T T')
      (F : fiber q T ⟶ fiber q T') : Prop :=
    ∃ H : fiber q T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc q T ∧ ι₁ ≫ H = F ≫ inc q T' ∧
      H ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber q T) _⦋0⦌, IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ H)
  let isTensor {X O : SSet.{v}} (q : X ⟶ O) {N : FinitePointed.{v}}
      {T' : ULift.{v} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
      (G : (∏ᶜ fun i ↦ fiber q (T' i)) ⟶ fiber q U) : Prop :=
    ∃ (F : ∀ i, fiber q T ⟶ fiber q (T' i)) (L : fiber q T ⟶ fiber q U),
      (∀ i, induced q (g i) (F i)) ∧ induced q f L ∧ AreHomotopic (Pi.lift F ≫ G) L
  let slice {I : Type v} [DecidableEq I] {F : I → SSet.{v}} (i₀ : I) (x : ∀ i, (F i) _⦋0⦌) :
      F i₀ ⟶ ∏ᶜ F :=
    Pi.lift fun i ↦ if h : i = i₀ then eqToHom (by subst h; rfl) else SSet.const (x i)
  let preservesSeparately (K : SSet.{v}) {N : FinitePointed.{v}}
      {A : ULift.{v} (Fin N.arity) → SSet.{v}} {B : SSet.{v}} (G : (∏ᶜ A) ⟶ B) : Prop :=
    ∀ (i₀ : ULift.{v} (Fin N.arity)) (x : ∀ i, (A i) _⦋0⦌)
      (c : simplicialRightCone K ⟶ A i₀),
      IsColimitDiagram c → IsColimitDiagram (c ≫ slice i₀ x ≫ G)
  let compatibleWithColimits {C O : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v}) (q : C ⟶ O)
      (K : SSet.{v}) : Prop :=
    (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = oneObj →
      ∀ d : K ⟶ fiber q X, ∃ c : simplicialRightCone K ⟶ fiber q X,
        simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c) ∧
    (∀ (N : FinitePointed.{v}) (Xi : ULift.{v} (Fin N.arity) → O _⦋0⦌) (X Y : O _⦋0⦌)
      (g : ∀ i, Edge X (Xi i)) (f : Edge X Y), isSum r Xi X g →
      r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) →
      ∃ G, isTensor q g f G ∧ preservesSeparately K G)
  ∀ (κ : Cardinal.{u}), κ.IsRegular →
    ∀ (O C : SSet.{v}) [O.Quasicategory] [C.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{v}) (q : C ⟶ O),
      isInfinityOperad O r → isInfinityOperad C (q ≫ r) → isOperadFibration (q ≫ r) r q →
      ((isOperadCocartesianFibration r q ∧
        ∀ K : SSet.{v}, IsKappaSmall K κ → compatibleWithColimits r q K) ↔
      ∀ (K : SSet.{v}), IsKappaSmall K κ →
        ∀ (p : K ⟶ (actSub (q ≫ r) : SSet.{v}))
          (p₀ : simplicialRightCone K ⟶ (actSub r : SSet.{v})),
          simplicialRightConeDiagram.app K ≫ p₀ ≫ (actSub r).ι = p ≫ (actSub (q ≫ r)).ι ≫ q →
          r.app (op ⦋0⦌) ((p₀ ≫ (actSub r).ι).app (op ⦋0⦌) (simplicialRightConeVertex K)) =
            oneObj →
          ∃ pBar : simplicialRightCone K ⟶ C,
            simplicialRightConeDiagram.app K ≫ pBar = p ≫ (actSub (q ≫ r)).ι ∧
            pBar ≫ q = p₀ ≫ (actSub r).ι ∧ isOperadicColimit q r pBar)

end HASpec
