module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.FibrationClasses
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.RelativeColimits
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (IsCocartesianEdge IsRelativeColimitDiagram IsWeaklyContractible nerveEdge
  simplicialRightCone simplicialRightConeDiagram simplicialRightConeFunctor
  simplicialRightConeVertex simplicialUndercategoryChange
  simplicialUndercategoryChange_projection simplicialUndercategoryProjection trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HASpec

/-- Higher Algebra, Proposition 3.1.1.10 (p. 322). Let `q : C⊗ ⟶ O⊗` be a fibration of ∞-operads,
and let `{pbar_i : K_i▷ ⟶ C⊗_act}_{i ∈ Fin n}` be a finite collection of operadic `q`-colimit
diagrams (Definition 3.1.1.2) such that each `pbar_i` carries the cone point of `K_i▷` into
`C = C⊗_{⟨1⟩}` and each `K_i` is weakly contractible (`IsWeaklyContractible`). Let `K = ∏_i K_i`.
Then for every `n`-ary concatenation functor `⊕_n : ∏_i C⊗_act ⟶ C⊗_act` (which exists), the
composite `K▷ ⟶ ∏_i K_i▷ ⟶ ∏_i C⊗_act ⟶ C⊗_act ↪ C⊗` is a `q`-colimit diagram
(`IsRelativeColimitDiagram q`). -/
def operadicColimitContractibleRelative : Prop :=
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
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {s | ∀ α : ⦋1⦌ ⟶ n.unop, activeEdge p (SSet.yonedaEquiv.symm (X.map α.op s))}
      map g s hs α := by
        rw [← ConcreteCategory.comp_apply, ← X.map_comp]
        exact hs (α ≫ g.unop) }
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
  let finConcatObj {n : ℕ} (M : Fin n → FinitePointed.{u}) : FinitePointed.{u} :=
    FinitePointed.obj (∑ j : Fin n, (M j).arity)
  let finConcatMap {n : ℕ} {M N : Fin n → FinitePointed.{u}} (f : ∀ j : Fin n, M j ⟶ N j) :
      finConcatObj M ⟶ finConcatObj N :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        let p := finSigmaFinEquiv.symm k
        match (f p.1).toFun (some ⟨p.2⟩) with
        | none => none
        | some ⟨b⟩ => some ⟨finSigmaFinEquiv ⟨p.1, b⟩⟩, rfl⟩
  let finProj {n : ℕ} (i : Fin n) (M : Fin n → FinitePointed.{u}) :
      finConcatObj M ⟶ M i :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        let p := finSigmaFinEquiv.symm k
        if h : p.1 = i then some ⟨h ▸ p.2⟩ else none, rfl⟩
  let finConcatFunctor (n : ℕ) : (Fin n → FinitePointed.{u}) ⥤ FinitePointed.{u} :=
    { obj := finConcatObj
      map := finConcatMap
      map_id M := by
        apply Pointed.Hom.ext; funext x; cases x with
        | none => rfl
        | some k =>
          rcases k with ⟨k⟩
          change (some ⟨finSigmaFinEquiv (finSigmaFinEquiv.symm k)⟩ :
            Option (ULift.{u} (Fin (finConcatObj M).arity))) = some ⟨k⟩
          rw [Equiv.apply_symm_apply]
      map_comp {M₁ M₂ M₃} f g := by
        apply Pointed.Hom.ext; funext x; cases x with
        | none => rfl
        | some k =>
          rcases k with ⟨k⟩
          change (finConcatMap (fun j ↦ f j ≫ g j)).toFun (some ⟨k⟩) =
            (finConcatMap g).toFun ((finConcatMap f).toFun (some ⟨k⟩))
          dsimp only [finConcatMap]
          have hfg : (f (finSigmaFinEquiv.symm k).1 ≫ g (finSigmaFinEquiv.symm k).1).toFun
              (some ⟨(finSigmaFinEquiv.symm k).2⟩) =
              (g (finSigmaFinEquiv.symm k).1).toFun
                ((f (finSigmaFinEquiv.symm k).1).toFun (some ⟨(finSigmaFinEquiv.symm k).2⟩)) := rfl
          rw [hfg]
          cases hf : (f (finSigmaFinEquiv.symm k).1).toFun
              (some ⟨(finSigmaFinEquiv.symm k).2⟩) with
          | none => dsimp only; rw [(g _).map_point]
          | some b =>
            rcases b with ⟨b⟩
            dsimp only
            rw [Equiv.symm_apply_apply]
            dsimp only
            cases (g (finSigmaFinEquiv.symm k).1).toFun (some ⟨b⟩) with
            | none => rfl
            | some c => rcases c with ⟨c⟩; rfl }
  let finConcatHomotopy (n : ℕ) (i : Fin n) :
      ((Fin n → FinitePointed.{u}) × ULift.{u} (Fin 2)) ⥤ FinitePointed.{u} :=
    { obj p :=
        match p.2.down with
        | 0 => finConcatObj p.1
        | 1 => p.1 i
      map {p q} f :=
        match p, q, f with
        | ⟨_, ⟨0⟩⟩, ⟨_, ⟨0⟩⟩, f => finConcatMap f.1
        | ⟨M, ⟨0⟩⟩, ⟨_, ⟨1⟩⟩, f => finProj i M ≫ f.1 i
        | ⟨_, ⟨1⟩⟩, ⟨_, ⟨1⟩⟩, f => f.1 i
        | ⟨_, ⟨1⟩⟩, ⟨_, ⟨0⟩⟩, f =>
            absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
      map_id p := by
        rcases p with ⟨M, ⟨a⟩⟩
        fin_cases a <;> dsimp only
        · exact (finConcatFunctor n).map_id M
        · rfl
      map_comp {p q r} f g := by
        rcases p with ⟨M₁, ⟨a⟩⟩
        rcases q with ⟨M₂, ⟨b⟩⟩
        rcases r with ⟨M₃, ⟨c⟩⟩
        fin_cases a <;> fin_cases b <;> fin_cases c <;> dsimp only at f g ⊢
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from g.2.down.down) (by decide)
        all_goals try rfl
        · exact (finConcatFunctor n).map_comp f.1 g.1
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((finProj i M₁ ≫ (f ≫ g).1 i).map_point).trans
              ((finConcatMap f.1 ≫ finProj i M₂ ≫ g.1 i).map_point).symm
          | some k =>
            rcases k with ⟨k⟩
            change (g.1 i).toFun ((f.1 i).toFun ((finProj i M₁).toFun (some ⟨k⟩))) =
              (g.1 i).toFun ((finProj i M₂).toFun ((finConcatMap f.1).toFun (some ⟨k⟩)))
            dsimp only [finConcatMap, finProj]
            by_cases h : (finSigmaFinEquiv.symm k).1 = i
            · rw [dite_eq_left h]
              cases hf : (f.1 (finSigmaFinEquiv.symm k).1).toFun
                  (some ⟨(finSigmaFinEquiv.symm k).2⟩) with
              | none =>
                have hf' : (f.1 i).toFun (some ⟨h ▸ (finSigmaFinEquiv.symm k).2⟩) = none := by
                  subst h; exact hf
                rw [hf']
              | some b =>
                rcases b with ⟨b⟩
                have hf' : (f.1 i).toFun (some ⟨h ▸ (finSigmaFinEquiv.symm k).2⟩) = some ⟨h ▸ b⟩ := by
                  subst h; exact hf
                dsimp only
                rw [hf', Equiv.symm_apply_apply, dite_eq_left h]
            · rw [dite_eq_right h, (f.1 i).map_point]
              cases hf : (f.1 (finSigmaFinEquiv.symm k).1).toFun
                  (some ⟨(finSigmaFinEquiv.symm k).2⟩) with
              | none => rfl
              | some b =>
                rcases b with ⟨b⟩
                dsimp only
                rw [Equiv.symm_apply_apply, dite_eq_right h] }
  let mkFinArrows {n : ℕ} {m : SimplexCategoryᵒᵖ}
      (y : Fin n → ComposableArrows FinitePointed.{u} m.unop.len) :
      Fin (m.unop.len + 1) ⥤ (Fin n → FinitePointed.{u}) :=
    { obj k j := (y j).obj k
      map {k l} h j := (y j).map h
      map_id k := by funext j; exact (y j).map_id k
      map_comp h₁ h₂ := by funext j; exact (y j).map_comp h₁ h₂ }
  let finConcatNerve (n : ℕ) :
      (∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}) ⟶ FinitePointed.nerve.{u} :=
    { app m := TypeCat.ofHom fun x ↦
        mkFinArrows (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m x) ⋙
          finConcatFunctor n
      naturality {m m'} g := by
        ext x
        have hnat : (fun j : Fin n ↦
            (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m'
              ((∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}).map g x)) =
            (fun j : Fin n ↦ FinitePointed.nerve.map g
              ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m x)) :=
          funext fun j ↦ ConcreteCategory.congr_hom
            ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).naturality g) x
        change mkFinArrows (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m'
            ((∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}).map g x)) ⋙ finConcatFunctor n = _
        rw [hnat]
        rfl }
  let finProjNerve (n : ℕ) (i : Fin n) :
      (∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
    { app m := TypeCat.ofHom fun x ↦
        let F := mkFinArrows (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m x.1)
        let c : Fin (m.unop.len + 1) ⥤ ULift.{u} (Fin 2) :=
          Monotone.functor (f := fun k ↦ ULift.up ((stdSimplex.asOrderHom x.2) k))
            (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom x.2).monotone h))
        (F.prod' c) ⋙ finConcatHomotopy n i
      naturality {m m'} g := by
        ext x
        have hnat : (fun j : Fin n ↦
            (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m'
              ((∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}).map g x.1)) =
            (fun j : Fin n ↦ FinitePointed.nerve.map g
              ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m x.1)) :=
          funext fun j ↦ ConcreteCategory.congr_hom
            ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).naturality g) x.1
        change ((mkFinArrows (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m'
            ((∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}).map g x.1))).prod' _) ⋙
            finConcatHomotopy n i = _
        rw [hnat]
        rfl }
  let IsConcat (n : ℕ) {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (F : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})) : Prop :=
    let pAct : (actSub p : SSet.{u}) ⟶ FinitePointed.nerve.{u} := (actSub p).ι ≫ p
    F ≫ pAct = Limits.Pi.map (fun _ : Fin n ↦ pAct) ≫ finConcatNerve n ∧
    ∀ i : Fin n,
      ∃ H : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⊗ Δ[1] ⟶ X,
        ι₀ ≫ H = F ≫ (actSub p).ι ∧
        ι₁ ≫ H = Pi.π _ i ≫ (actSub p).ι ∧
        H ≫ p = (Limits.Pi.map (fun _ : Fin n ↦ pAct) ⊗ₘ 𝟙 _) ≫ finProjNerve n i ∧
        ∀ x : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) _⦋0⦌,
          IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H)
  let IsWeakOperadicColimit {O C K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (pbar : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})) : Prop :=
    let qAct : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u}) :=
      SSet.Subcomplex.lift ((actSub (q ≫ r)).ι ≫ q) (by
        intro n s hs α
        obtain ⟨⟨t, ht⟩, rfl⟩ := hs
        obtain ⟨M, N, f, hf, hact⟩ := ht α
        refine ⟨M, N, f, ?_, hact⟩
        rw [← hf]
        apply SSet.yonedaEquiv.injective
        simp [SSet.yonedaEquiv_comp])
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
  let IsOperadicColimit {O C K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (pbar : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})) : Prop :=
    ∃ F : (∏ᶜ fun _ : Fin 2 ↦ (actSub (q ≫ r) : SSet.{u})) ⟶ (actSub (q ≫ r) : SSet.{u}),
      IsConcat 2 (q ≫ r) F ∧
      ∀ c : (actSub (q ≫ r) : SSet.{u}) _⦋0⦌,
        IsWeakOperadicColimit r q
          (pbar ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const c) ≫ F)
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
    isInfinityOperad O r → isInfinityOperad C (q ≫ r) → isOperadFibration (q ≫ r) r q →
    ∀ (n : ℕ) (K : Fin n → SSet.{u})
      (pbar : ∀ i : Fin n, simplicialRightCone (K i) ⟶ (actSub (q ≫ r) : SSet.{u})),
      (∀ i : Fin n, IsOperadicColimit r q (pbar i)) →
      (∀ i : Fin n, ((pbar i ≫ (actSub (q ≫ r)).ι) ≫ (q ≫ r)).app (op ⦋0⦌)
        (simplicialRightConeVertex (K i)) = ComposableArrows.mk₀ (FinitePointed.obj 1)) →
      (∀ i : Fin n, IsWeaklyContractible (K i)) →
      (∃ F, IsConcat n (q ≫ r) F) ∧
      ∀ F, IsConcat n (q ≫ r) F →
        IsRelativeColimitDiagram q
          (Pi.lift (fun i : Fin n ↦ simplicialRightConeFunctor.map (Pi.π K i) ≫ pbar i) ≫
            F ≫ (actSub (q ≫ r)).ι)

end HASpec
