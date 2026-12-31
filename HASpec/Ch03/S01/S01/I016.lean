module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.FibrationClasses
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsColimitDiagram nerveEdge
  simplicialRightCone simplicialRightConeDiagram
  simplicialUndercategoryChange simplicialUndercategoryChange_projection
  simplicialUndercategoryProjection trivialKanFibrations)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HASpec

/-- Higher Algebra, Proposition 3.1.1.16 (p. 327). Let `q : C⊗ ⟶ O⊗` be a coCartesian fibration
of ∞-operads, let `X ∈ O⊗` be an object, and let `pbar : K▷ ⟶ C⊗_X` be a diagram in the fiber
over `X`. There exist compatible binary concatenation functors `G` on `O⊗_act` and `F` on
`C⊗_act` (`F ≫ q_act = (q_act × q_act) ≫ G`), and for every such pair `(G, F)`, the following
conditions are equivalent:
(1) `pbar` (viewed as a diagram in `C⊗_act`) is an operadic `q`-colimit diagram;
(2) for every object `Ybar ∈ C⊗` with image `Y = q(Ybar) ∈ O⊗`, every object `Z ∈ O = O⊗_{⟨1⟩}`,
every active morphism `m : X ⊕ Y ⟶ Z` in `O⊗`, and every coCartesian pushforward functor
`m_! : C⊗_{X ⊕ Y} ⟶ C_Z` induced by `m` (as in Remark 2.1.2.16), the composite
`K▷ ⟶ C⊗_X ⟶ C⊗_{X ⊕ Y} ⟶ C_Z` is a colimit diagram in `C_Z`. -/
def operadicColimitFiberCriterion : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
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
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (q : X ⟶ O) : Prop :=
    IsCocartesianFibration q ∧ isInfinityOperad X (q ≫ r)
  let actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {s | ∀ α : ⦋1⦌ ⟶ n.unop, activeEdge p (SSet.yonedaEquiv.symm (X.map α.op s))}
      map g s hs α := by
        rw [← ConcreteCategory.comp_apply, ← X.map_comp]
        exact hs (α ≫ g.unop) }
  let vertexInAct {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (x : X _⦋0⦌) :
      (actSub p : SSet.{u}) _⦋0⦌ :=
    ⟨x, fun α ↦ by
      let M : FinitePointed.{u} := (p.app (op ⦋0⦌) x).obj 0
      refine ⟨M, M, 𝟙 M, ?_, by ext z; rfl⟩
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
      have hmap : p.app (op ⦋1⦌) (X.map α.op x) = FinitePointed.nerve.map α.op (p.app (op ⦋0⦌) x) :=
        ConcreteCategory.congr_hom (p.naturality α.op) x
      rw [hmap]
      have hα : α = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by ext k; exact congrArg Fin.val (Fin.eq_zero _)
      rw [hα]
      apply ComposableArrows.ext
      case h => intro i; fin_cases i <;> rfl
      case w =>
        intro i hi
        have hi0 : i = 0 := by dsimp at hi; omega
        subst hi0
        simp only [nerveEdge]
        exact (p.app (op ⦋0⦌) x).map_id 0⟩
  let fiberOne {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
    pullback p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
  let fiberOneToAct {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
      fiberOne p ⟶ (actSub p : SSet.{u}) :=
    let fst₁ : fiberOne p ⟶ X := pullback.fst _ _
    SSet.Subcomplex.lift fst₁ (by
      intro n s hs α
      obtain ⟨t, rfl⟩ := hs
      refine ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, ?_, by ext x; rfl⟩
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
      have hcond : p.app n (fst₁.app n t) =
          (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
            (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app n
              ((pullback.snd p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
                (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})).app n t) :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := p)
            (g := (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
              (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}))) n) t
      have hmap : p.app (op ⦋1⦌) (X.map α.op (fst₁.app n t)) =
          FinitePointed.nerve.map α.op (p.app n (fst₁.app n t)) :=
        ConcreteCategory.congr_hom (p.naturality α.op) (fst₁.app n t)
      rw [hmap, hcond]
      change FinitePointed.nerve.map α.op
          (FinitePointed.nerve.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (FinitePointed.obj 1))) = _
      have hcomp : FinitePointed.nerve.map α.op
          (FinitePointed.nerve.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (FinitePointed.obj 1))) =
          FinitePointed.nerve.map (α ≫ SimplexCategory.const n.unop ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (FinitePointed.obj 1)) := by
        rw [op_comp, FinitePointed.nerve.map_comp]; rfl
      rw [hcomp]
      have hα : α ≫ SimplexCategory.const n.unop ⦋0⦌ 0 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
        ext k; exact congrArg Fin.val (Fin.eq_zero _)
      rw [hα]
      apply ComposableArrows.ext
      case h => intro i; fin_cases i <;> rfl
      case w =>
        intro i hi
        have hi0 : i = 0 := by dsimp at hi; omega
        subst hi0
        simp only [nerveEdge]
        exact (ComposableArrows.mk₀ (FinitePointed.obj 1)).map_id 0)
  let underOneAct {X K : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (f : K ⟶ (actSub p : SSet.{u})) : SSet.{u} :=
    pullback (fiberOneToAct p) (simplicialUndercategoryProjection f)
  let binConcatObj (M N : FinitePointed.{u}) : FinitePointed.{u} :=
    FinitePointed.obj (M.arity + N.arity)
  let binConcatMap {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N') :
      binConcatObj M N ⟶ binConcatObj M' N' :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl a =>
          match f.toFun (some ⟨a⟩) with
          | none => none
          | some ⟨a'⟩ => some ⟨finSumFinEquiv (Sum.inl a')⟩
        | Sum.inr b =>
          match g.toFun (some ⟨b⟩) with
          | none => none
          | some ⟨b'⟩ => some ⟨finSumFinEquiv (Sum.inr b')⟩, rfl⟩
  let binProj1 (M N : FinitePointed.{u}) : binConcatObj M N ⟶ M :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl a => some ⟨a⟩
        | Sum.inr _ => none, rfl⟩
  let binProj2 (M N : FinitePointed.{u}) : binConcatObj M N ⟶ N :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl _ => none
        | Sum.inr b => some ⟨b⟩, rfl⟩
  let binConcatHomotopy (which : Fin 2) :
      ((FinitePointed.{u} × FinitePointed.{u}) × ULift.{u} (Fin 2)) ⥤ FinitePointed.{u} :=
    { obj p :=
        match p.2.down, which with
        | 0, _ => binConcatObj p.1.1 p.1.2
        | 1, 0 => p.1.1
        | 1, 1 => p.1.2
      map {p q} f :=
        match p, q, f, which with
        | ⟨⟨_, _⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨0⟩⟩, f, _ => binConcatMap f.1.1 f.1.2
        | ⟨⟨M, N⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 0 => binProj1 M N ≫ f.1.1
        | ⟨⟨M, N⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 1 => binProj2 M N ≫ f.1.2
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 0 => f.1.1
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 1 => f.1.2
        | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨0⟩⟩, f, _ =>
            absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
      map_id p := by
        rcases p with ⟨⟨M, N⟩, ⟨i⟩⟩
        fin_cases i <;> fin_cases which <;> dsimp only
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some k =>
            rcases k with ⟨k⟩
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm k with
            | inl a =>
              change some (ULift.up (finSumFinEquiv (Sum.inl a))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
            | inr b =>
              change some (ULift.up (finSumFinEquiv (Sum.inr b))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some k =>
            rcases k with ⟨k⟩
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm k with
            | inl a =>
              change some (ULift.up (finSumFinEquiv (Sum.inl a))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
            | inr b =>
              change some (ULift.up (finSumFinEquiv (Sum.inr b))) = some (ULift.up k)
              rw [← h, Equiv.apply_symm_apply]
        · rfl
        · rfl
      map_comp {p q r} f g := by
        rcases p with ⟨⟨M₁, N₁⟩, ⟨i⟩⟩
        rcases q with ⟨⟨M₂, N₂⟩, ⟨j⟩⟩
        rcases r with ⟨⟨M₃, N₃⟩, ⟨k⟩⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases which <;> dsimp only at f g ⊢
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from g.2.down.down) (by decide)
        all_goals try rfl
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some t =>
            rcases t with ⟨t⟩
            change (binConcatMap (f.1.1 ≫ g.1.1) (f.1.2 ≫ g.1.2)).toFun (some ⟨t⟩) =
              (binConcatMap g.1.1 g.1.2).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩))
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              have hfg : (f.1.1 ≫ g.1.1).toFun (some ⟨a⟩) = g.1.1.toFun (f.1.1.toFun (some ⟨a⟩)) := rfl
              rw [hfg]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => dsimp only; rw [g.1.1.map_point]
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              have hfg : (f.1.2 ≫ g.1.2).toFun (some ⟨b⟩) = g.1.2.toFun (f.1.2.toFun (some ⟨b⟩)) := rfl
              rw [hfg]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => dsimp only; rw [g.1.2.map_point]
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none => rfl
          | some t =>
            rcases t with ⟨t⟩
            change (binConcatMap (f.1.1 ≫ g.1.1) (f.1.2 ≫ g.1.2)).toFun (some ⟨t⟩) =
              (binConcatMap g.1.1 g.1.2).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩))
            dsimp only [binConcatMap]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              have hfg : (f.1.1 ≫ g.1.1).toFun (some ⟨a⟩) = g.1.1.toFun (f.1.1.toFun (some ⟨a⟩)) := rfl
              rw [hfg]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => dsimp only; rw [g.1.1.map_point]
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              have hfg : (f.1.2 ≫ g.1.2).toFun (some ⟨b⟩) = g.1.2.toFun (f.1.2.toFun (some ⟨b⟩)) := rfl
              rw [hfg]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => dsimp only; rw [g.1.2.map_point]
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((binProj1 M₁ N₁ ≫ (f ≫ g).1.1).map_point).trans
              ((binConcatMap f.1.1 f.1.2 ≫ binProj1 M₂ N₂ ≫ g.1.1).map_point).symm
          | some t =>
            rcases t with ⟨t⟩
            change g.1.1.toFun (f.1.1.toFun ((binProj1 M₁ N₁).toFun (some ⟨t⟩))) =
              g.1.1.toFun ((binProj1 M₂ N₂).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩)))
            dsimp only [binConcatMap, binProj1]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => rfl
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              rw [f.1.1.map_point]
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => rfl
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((binProj2 M₁ N₁ ≫ (f ≫ g).1.2).map_point).trans
              ((binConcatMap f.1.1 f.1.2 ≫ binProj2 M₂ N₂ ≫ g.1.2).map_point).symm
          | some t =>
            rcases t with ⟨t⟩
            change g.1.2.toFun (f.1.2.toFun ((binProj2 M₁ N₁).toFun (some ⟨t⟩))) =
              g.1.2.toFun ((binProj2 M₂ N₂).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩)))
            dsimp only [binConcatMap, binProj2]
            cases h : finSumFinEquiv.symm t with
            | inl a =>
              dsimp only
              rw [f.1.2.map_point]
              cases hf : f.1.1.toFun (some ⟨a⟩) with
              | none => rfl
              | some a' =>
                rcases a' with ⟨a'⟩
                dsimp only
                rw [Equiv.symm_apply_apply]
            | inr b =>
              dsimp only
              cases hf : f.1.2.toFun (some ⟨b⟩) with
              | none => rfl
              | some b' =>
                rcases b' with ⟨b'⟩
                dsimp only
                rw [Equiv.symm_apply_apply] }
  let binProjNerve (which : Fin 2) :
      (FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
    { app n := TypeCat.ofHom fun x ↦
        let a : ComposableArrows FinitePointed.{u} n.unop.len := x.1.1
        let b : ComposableArrows FinitePointed.{u} n.unop.len := x.1.2
        let c : Fin (n.unop.len + 1) ⥤ ULift.{u} (Fin 2) :=
          Monotone.functor (f := fun i ↦ ULift.up ((stdSimplex.asOrderHom x.2) i))
            (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom x.2).monotone h))
        ((a.prod' b).prod' c) ⋙ binConcatHomotopy which
      naturality {n m} g := by
        ext x; rfl }
  let binConcatNerve :
      FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u} :=
    ι₀ ≫ binProjNerve 0
  let IsBinConcat {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (F : (actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u}) ⟶ (actSub p : SSet.{u})) : Prop :=
    let pAct : (actSub p : SSet.{u}) ⟶ FinitePointed.nerve.{u} := (actSub p).ι ≫ p
    F ≫ pAct = (pAct ⊗ₘ pAct) ≫ binConcatNerve ∧
    (∃ H₁ : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H₁ = F ≫ (actSub p).ι ∧
      ι₁ ≫ H₁ = fst _ _ ≫ (actSub p).ι ∧
      H₁ ≫ p = ((pAct ⊗ₘ pAct) ⊗ₘ 𝟙 _) ≫ binProjNerve 0 ∧
      ∀ x : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H₁)) ∧
    (∃ H₂ : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H₂ = F ≫ (actSub p).ι ∧
      ι₁ ≫ H₂ = snd _ _ ≫ (actSub p).ι ∧
      H₂ ≫ p = ((pAct ⊗ₘ pAct) ⊗ₘ 𝟙 _) ≫ binProjNerve 1 ∧
      ∀ x : ((actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u})) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H₂))
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
    isInfinityOperad O r → isOperadCocartesianFibration r q →
    let qAct : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u}) :=
      SSet.Subcomplex.lift ((actSub (q ≫ r)).ι ≫ q) (by
        intro n s hs α
        obtain ⟨⟨t, ht⟩, rfl⟩ := hs
        obtain ⟨M, N, f, hf, hact⟩ := ht α
        refine ⟨M, N, f, ?_, hact⟩
        rw [← hf]
        apply SSet.yonedaEquiv.injective
        simp [SSet.yonedaEquiv_comp])
    let IsWeakOperadicColimit {K : SSet.{u}}
        (pbar : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})) : Prop :=
      let qOne : fiberOne (q ≫ r) ⟶ fiberOne r :=
        pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])
      have hqOne : qOne ≫ fiberOneToAct r = fiberOneToAct (q ≫ r) ≫ qAct := by
        apply (cancel_mono (actSub r).ι).1
        simp [qOne, qAct, fiberOneToAct]
      let i := simplicialRightConeDiagram.app K
      let p := i ≫ pbar
      let resC : underOneAct (q ≫ r) pbar ⟶ underOneAct (q ≫ r) p :=
        pullback.lift (pullback.fst _ _)
          (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p]))
          (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
            pullback.condition])
      let postC : underOneAct (q ≫ r) p ⟶ underOneAct r (p ≫ qAct) :=
        pullback.lift (pullback.fst _ _ ≫ qOne)
          (pullback.snd _ _ ≫ simplicialUndercategoryChange p (𝟙 _) qAct (by simp))
          (by rw [Category.assoc, Category.assoc, hqOne, simplicialUndercategoryChange_projection,
            ← Category.assoc, pullback.condition, Category.assoc])
      let postCbar : underOneAct (q ≫ r) pbar ⟶ underOneAct r (pbar ≫ qAct) :=
        pullback.lift (pullback.fst _ _ ≫ qOne)
          (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp))
          (by rw [Category.assoc, Category.assoc, hqOne, simplicialUndercategoryChange_projection,
            ← Category.assoc, pullback.condition, Category.assoc])
      let resO : underOneAct r (pbar ≫ qAct) ⟶ underOneAct r (p ≫ qAct) :=
        pullback.lift (pullback.fst _ _)
          (pullback.snd _ _ ≫ simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p]))
          (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
            pullback.condition])
      let ψ : underOneAct (q ≫ r) pbar ⟶ pullback postC resO :=
        pullback.lift resC postCbar (by
          apply pullback.hom_ext
          · simp [resC, postC, postCbar, resO]
          · calc (resC ≫ postC) ≫ pullback.snd _ _
                = resC ≫ (postC ≫ pullback.snd _ _) := Category.assoc _ _ _
              _ = resC ≫ (pullback.snd _ _ ≫ simplicialUndercategoryChange p (𝟙 _) qAct (by simp)) := by
                    rw [pullback.lift_snd]
              _ = (resC ≫ pullback.snd _ _) ≫ simplicialUndercategoryChange p (𝟙 _) qAct (by simp) :=
                    (Category.assoc _ _ _).symm
              _ = (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p])) ≫
                    simplicialUndercategoryChange p (𝟙 _) qAct (by simp) := by
                    rw [pullback.lift_snd]
              _ = pullback.snd _ _ ≫ (simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p]) ≫
                    simplicialUndercategoryChange p (𝟙 _) qAct (by simp)) := Category.assoc _ _ _
              _ = pullback.snd _ _ ≫ (simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp) ≫
                    simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p])) := by
                    congr 1
                    apply (HigherToposTheory.simplicialUndercategoryHomEquiv (p ≫ qAct) _).injective
                    apply Subtype.ext
                    let U := HigherToposTheory.simplicialUndercategory pbar
                    have hc1 : (HigherToposTheory.simplicialUndercategoryHomEquiv p U
                        (simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p]))).val =
                        HigherToposTheory.simplicialJoinBifunctor.map (i ×ₘ 𝟙 U) ≫
                          (HigherToposTheory.simplicialUndercategoryHomEquiv pbar U (𝟙 U)).val ≫
                          𝟙 _ := by
                      simpa only [Category.id_comp] using
                        HigherToposTheory.simplicialUndercategoryHomEquiv_change
                          pbar i (𝟙 _) (by simp [p]) (𝟙 U)
                    have hc2 : (HigherToposTheory.simplicialUndercategoryHomEquiv (pbar ≫ qAct) U
                        (simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp))).val =
                        HigherToposTheory.simplicialJoinBifunctor.map (𝟙 _ ×ₘ 𝟙 U) ≫
                          (HigherToposTheory.simplicialUndercategoryHomEquiv pbar U (𝟙 U)).val ≫
                          qAct := by
                      simpa only [Category.id_comp] using
                        HigherToposTheory.simplicialUndercategoryHomEquiv_change
                          pbar (𝟙 _) qAct (by simp) (𝟙 U)
                    simp only [HigherToposTheory.simplicialUndercategoryHomEquiv_change]
                    rw [hc1, hc2]
                    simp only [U, ← Category.assoc, ← Functor.map_comp, prod_comp,
                      Category.id_comp, Category.comp_id]
              _ = (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp)) ≫
                    simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p]) :=
                    (Category.assoc _ _ _).symm
              _ = (postCbar ≫ pullback.snd _ _) ≫
                    simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p]) := by
                    rw [pullback.lift_snd]
              _ = postCbar ≫ (pullback.snd _ _ ≫
                    simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p])) := Category.assoc _ _ _
              _ = postCbar ≫ (resO ≫ pullback.snd _ _) := by rw [pullback.lift_snd]
              _ = (postCbar ≫ resO) ≫ pullback.snd _ _ := (Category.assoc _ _ _).symm)
      trivialKanFibrations ψ
    let IsOperadicColimit {K : SSet.{u}}
        (pbar : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})) : Prop :=
      ∃ F, IsBinConcat (q ≫ r) F ∧
        ∀ c : (actSub (q ≫ r) : SSet.{u}) _⦋0⦌,
          IsWeakOperadicColimit (pbar ≫ lift (𝟙 _) (SSet.const c) ≫ F)
    let fiber (X : O _⦋0⦌) : SSet.{u} := pullback q (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)
    let fiberToAct (X : O _⦋0⦌) : fiber X ⟶ (actSub (q ≫ r) : SSet.{u}) :=
      let fstX : fiber X ⟶ C := pullback.fst _ _
      SSet.Subcomplex.lift fstX (by
        intro n s hs α
        obtain ⟨t, rfl⟩ := hs
        let M : FinitePointed.{u} := (r.app (op ⦋0⦌) X).obj 0
        refine ⟨M, M, 𝟙 M, ?_, by ext z; rfl⟩
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
        have hcond : q.app n (fstX.app n t) =
            (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O).app n
              ((pullback.snd q (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)).app n t) :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := q)
              (g := (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O))) n) t
        have hmap : (q ≫ r).app (op ⦋1⦌) (C.map α.op (fstX.app n t)) =
            FinitePointed.nerve.map α.op (r.app n (q.app n (fstX.app n t))) := by
          exact ConcreteCategory.congr_hom ((q ≫ r).naturality α.op) (fstX.app n t)
        rw [hmap, hcond]
        have hr : r.app n ((SSet.const X : (Δ[0] : SSet.{u}) ⟶ O).app n
            ((pullback.snd q (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)).app n t)) =
            (SSet.const (r.app (op ⦋0⦌) X) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app n
              ((pullback.snd q (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)).app n t) :=
          ConcreteCategory.congr_hom (r.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) X
        rw [hr]
        change FinitePointed.nerve.map α.op
            (FinitePointed.nerve.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
              (r.app (op ⦋0⦌) X)) = _
        have hcomp : FinitePointed.nerve.map α.op
            (FinitePointed.nerve.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
              (r.app (op ⦋0⦌) X)) =
            FinitePointed.nerve.map (α ≫ SimplexCategory.const n.unop ⦋0⦌ 0).op
              (r.app (op ⦋0⦌) X) := by
          rw [op_comp, FinitePointed.nerve.map_comp]; rfl
        rw [hcomp]
        have hα : α ≫ SimplexCategory.const n.unop ⦋0⦌ 0 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
          ext k; exact congrArg Fin.val (Fin.eq_zero _)
        rw [hα]
        apply ComposableArrows.ext
        case h => intro i; fin_cases i <;> rfl
        case w =>
          intro i hi
          have hi0 : i = 0 := by dsimp at hi; omega
          subst hi0
          simp only [nerveEdge]
          exact (r.app (op ⦋0⦌) X).map_id 0)
    let induced {T T' : O _⦋0⦌} (m : Edge T T') (mBang : fiber T ⟶ fiber T') : Prop :=
      ∃ H : fiber T ⊗ Δ[1] ⟶ C,
        ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = mBang ≫ pullback.fst _ _ ∧
        H ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm m.edge ∧
        ∀ c : (fiber T) _⦋0⦌, IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ H)
    (∃ (G : (actSub r : SSet.{u}) ⊗ (actSub r : SSet.{u}) ⟶ (actSub r : SSet.{u}))
       (F : (actSub (q ≫ r) : SSet.{u}) ⊗ (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub (q ≫ r) : SSet.{u})),
      IsBinConcat r G ∧ IsBinConcat (q ≫ r) F ∧ F ≫ qAct = (qAct ⊗ₘ qAct) ≫ G) ∧
    ∀ (G : (actSub r : SSet.{u}) ⊗ (actSub r : SSet.{u}) ⟶ (actSub r : SSet.{u}))
      (F : (actSub (q ≫ r) : SSet.{u}) ⊗ (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub (q ≫ r) : SSet.{u})),
      IsBinConcat r G → IsBinConcat (q ≫ r) F →
      (hFG : F ≫ qAct = (qAct ⊗ₘ qAct) ≫ G) →
      ∀ (X : O _⦋0⦌) (K : SSet.{u}) (pbar : simplicialRightCone K ⟶ fiber X),
        IsOperadicColimit (pbar ≫ fiberToAct X) ↔
          ∀ (Ybar : C _⦋0⦌) (Z : O _⦋0⦌),
            r.app (op ⦋0⦌) Z = ComposableArrows.mk₀ (FinitePointed.obj 1) →
            let W : O _⦋0⦌ :=
              (G.app (op ⦋0⦌) (vertexInAct r X, vertexInAct r (q.app (op ⦋0⦌) Ybar))).val
            let oplusY : fiber X ⟶ fiber W :=
              pullback.lift
                (fiberToAct X ≫ lift (𝟙 _) (SSet.const (vertexInAct (q ≫ r) Ybar)) ≫
                  F ≫ (actSub (q ≫ r)).ι)
                (pullback.snd q (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)) (by
                  have h2 : lift (𝟙 _) (SSet.const (vertexInAct (q ≫ r) Ybar)) ≫ (qAct ⊗ₘ qAct) =
                      qAct ≫ lift (𝟙 _) (SSet.const (vertexInAct r (q.app (op ⦋0⦌) Ybar))) := by
                    apply CartesianMonoidalCategory.hom_ext
                    · simp
                    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
                      ext m s
                      apply Subtype.ext
                      exact ConcreteCategory.congr_hom
                        (q.naturality (SimplexCategory.const m.unop ⦋0⦌ 0).op) Ybar
                  have h1 : (fiberToAct X ≫ lift (𝟙 _) (SSet.const (vertexInAct (q ≫ r) Ybar)) ≫
                      F ≫ (actSub (q ≫ r)).ι) ≫ q =
                      (fiberToAct X ≫ qAct) ≫
                        lift (𝟙 _) (SSet.const (vertexInAct r (q.app (op ⦋0⦌) Ybar))) ≫
                        G ≫ (actSub r).ι := by
                    calc _ = fiberToAct X ≫ lift (𝟙 _) (SSet.const (vertexInAct (q ≫ r) Ybar)) ≫
                            (F ≫ qAct) ≫ (actSub r).ι := by
                              simp only [Category.assoc, qAct, SSet.Subcomplex.lift_ι]
                      _ = fiberToAct X ≫ (lift (𝟙 _) (SSet.const (vertexInAct (q ≫ r) Ybar)) ≫
                            (qAct ⊗ₘ qAct)) ≫ G ≫ (actSub r).ι := by
                              rw [hFG]; simp only [Category.assoc]
                      _ = _ := by
                        rw [h2]; simp only [Category.assoc]
                  rw [h1]
                  ext m s
                  have hfx : (fiberToAct X ≫ qAct).app m s =
                      (SSet.const (vertexInAct r X) : (Δ[0] : SSet.{u}) ⟶ (actSub r : SSet.{u})).app m
                        ((pullback.snd q (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)).app m s) := by
                    apply Subtype.ext
                    change q.app m ((pullback.fst q (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)).app m s) = _
                    exact ConcreteCategory.congr_hom
                      (NatTrans.congr_app (pullback.condition (f := q)
                        (g := (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O))) m) s
                  change ((G ≫ (actSub r).ι).app m
                    ((fiberToAct X ≫ qAct).app m s,
                      (SSet.const (vertexInAct r (q.app (op ⦋0⦌) Ybar))).app m
                        ((fiberToAct X ≫ qAct).app m s))) = _
                  rw [hfx]
                  have hconst : ((SSet.const (vertexInAct r X)).app m
                      ((pullback.snd q (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)).app m s),
                    (SSet.const (vertexInAct r (q.app (op ⦋0⦌) Ybar))).app m
                      ((SSet.const (vertexInAct r X)).app m
                        ((pullback.snd q (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)).app m s))) =
                    (((actSub r : SSet.{u}) ⊗ (actSub r : SSet.{u})).map
                      (SimplexCategory.const m.unop ⦋0⦌ 0).op
                      (vertexInAct r X, vertexInAct r (q.app (op ⦋0⦌) Ybar))) := rfl
                  rw [hconst]
                  exact ConcreteCategory.congr_hom
                    ((G ≫ (actSub r).ι).naturality (SimplexCategory.const m.unop ⦋0⦌ 0).op) _)
            ∀ (m : Edge W Z), activeEdge r (SSet.yonedaEquiv.symm m.edge) →
              ∀ (mBang : fiber W ⟶ fiber Z), induced m mBang →
                IsColimitDiagram (pbar ≫ oplusY ≫ mBang)

end HASpec
