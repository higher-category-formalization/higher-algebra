module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.JoinWithTerminal
public import LeanFormalizations.Quasicategories.NerveJoin
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory
  overMappingSpace overMappingSpaceVertexEquiv relativeSimplicialUndercategory
  simplicialOvercategory simplicialOvercategoryHomEquiv simplicialUndercategory
  simplicialUndercategoryHomEquiv simplicialUndercategoryRelativeComparison trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  nerveJoinIso rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv
  simplicialJoin simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
  simplicialJoinStdIso)
open scoped CategoryTheory.Join CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HASpec

/-- Higher Algebra, Proposition 4.4.2.5 (Sept 2017 edition, p. 575).

Given a commutative diagram of generalized ∞-operads with `F₀ : Tens⊗_[2] → C⊗`, `f : Tens⊗_≻ → O⊗`,
and a fibration of ∞-operads `q : C⊗ → O⊗`, where `F₀` corresponds to composable bimodules
`M ∈ _A BMod_B(C)` and `N ∈ _B BMod_C(C)`:

1. There exists a map of generalized ∞-operads `F : Tens⊗_≻ → C⊗` extending `F₀` over `f` that
   exhibits `X = F | Tens⊗_[1]` as a relative tensor product of `M` and `N` (i.e. an operadic
   `q`-left Kan extension of `F₀`) if and only if:
   - (i) the edges `f(a₀) → f(a_-)` and `f(a₂) → f(a_+)` in `O` lift to operadic `q`-colimit
     diagrams `Δ¹ → C⊗` starting at `A = F₀(a₀)` and `C = F₀(a₂)` respectively;
   - (ii) `f ∘ U_+ : N(Δ_+)^op → O⊗` lifts to an operadic `q`-colimit diagram extending
     `F₀ ∘ U : N(Δ)^op → C⊗`.
2. Moreover, for any map `F : Tens⊗_≻ → C⊗` of generalized ∞-operads making the square commute,
   `F` exhibits `X = F | Tens⊗_[1] ∈ _{A'} BMod_{C'}(C)` as a relative tensor product of `M` and
   `N` if and only if:
   - (i') the induced morphisms `A → A'` and `C → C'` (the images under `F` of `a₀ → a_-` and
     `a₂ → a_+`) are operadic `q`-colimit diagrams `Δ¹ → C⊗`;
   - (ii') `F ∘ U_+ : N(Δ_+)^op → C⊗` is an operadic `q`-colimit diagram.

Implementation notes:
- `u : Δ^op → Step` and `u_+ : Δ_+^op → Step` are Notation 4.4.2.4, composed with `Φ : Step → Tens⊗`
  (Definition 4.4.1.12) using `Cut : Δ^op → Assoc⊗` (Construction 4.1.2.9).
- `N(Δ_+)^op` is realized as the right cone `N(Δ^op) ⋆ Δ⁰` via `JoinWithTerminal.collapse`,
  `nerveJoinIso`, and `stdSimplex.isoNerve 0`.
- `Δ¹` is identified with `Δ⁰ ⋆ Δ⁰` via `simplicialJoinStdIso 0 0`.
- `exhibitsRelativeTensor`, `isOperadicColimit`, and `Tens⊗` follow the exact conventions of
  Definition 4.4.2.3 (including the `λ(c'_-(j)) = λ(c'_+(j))` condition on empty fibers). -/
def relativeTensorCriterion : Prop :=
  let nerveEdge {A : Type u} [SmallCategory A] {x y : A} (f : x ⟶ y) :
      (Δ[1] : SSet.{u}) ⟶ nerve A :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin M.arity), ∃ j : ULift.{u} (Fin N.arity), f.toFun (some i) = some j
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let finProj₁ (M N : FinitePointed.{u}) : FinitePointed.obj (M.arity + N.arity) ⟶ M :=
    ⟨fun x ↦ x.bind fun k ↦ if h : k.down.val < M.arity then some ⟨⟨k.down.val, h⟩⟩ else none, rfl⟩
  let finProj₂ (M N : FinitePointed.{u}) : FinitePointed.obj (M.arity + N.arity) ⟶ N :=
    ⟨fun x ↦ x.bind fun k ↦
      if h : M.arity ≤ k.down.val then some ⟨⟨k.down.val - M.arity, by
        have hk := k.down.isLt; dsimp at hk; omega⟩⟩ else none, rfl⟩
  let addActive {M M' : FinitePointed.{u}} (α : M ⟶ M') (N : FinitePointed.{u}) :
      FinitePointed.obj (M.arity + N.arity) ⟶ FinitePointed.obj (M'.arity + N.arity) :=
    ⟨fun x ↦ x.bind fun k ↦
      if h : k.down.val < M.arity then
        (α.toFun (some ⟨⟨k.down.val, h⟩⟩)).map fun j ↦ ⟨⟨j.down.val, by
          have hj := j.down.isLt; dsimp; omega⟩⟩
      else some ⟨⟨M'.arity + (k.down.val - M.arity), by
        have hk := k.down.isLt; dsimp at hk; dsimp; omega⟩⟩, rfl⟩
  let isFiberwiseOrder {M N : FinitePointed.{u}} (α : M ⟶ N)
      (le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop) : Prop :=
    (∀ a b, le a b → ∃ j, α.toFun (some a) = some j ∧ α.toFun (some b) = some j) ∧
    (∀ a j, α.toFun (some a) = some j → le a a) ∧
    (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b → le b a → a = b) ∧
    ∀ a b j, α.toFun (some a) = some j → α.toFun (some b) = some j → le a b ∨ le b a
  let TensObj : Type u :=
    Σ (S : FinitePointed.{u}) (k : ℕ),
      { c : (ULift.{u} (Fin S.arity) → Fin (k + 1)) ×
            (ULift.{u} (Fin S.arity) → Fin (k + 1)) //
        ∀ i, c.1 i ≤ c.2 i ∧ (c.2 i).val ≤ (c.1 i).val + 1 }
  let tensHomProp {x y : TensObj}
      (α : x.1 ⟶ y.1)
      (le : ULift.{u} (Fin x.1.arity) → ULift.{u} (Fin x.1.arity) → Prop)
      (lam : (⦋y.2.1⦌ : SimplexCategory) ⟶ ⦋x.2.1⦌) : Prop :=
    isFiberwiseOrder α le ∧
    ∀ j : ULift.{u} (Fin y.1.arity),
      ((∀ i, α.toFun (some i) ≠ some j) →
        lam.toOrderHom (y.2.2.1.1 j) = lam.toOrderHom (y.2.2.1.2 j)) ∧
      (∀ i₀, α.toFun (some i₀) = some j →
        (∀ i, α.toFun (some i) = some j → le i₀ i) →
        lam.toOrderHom (y.2.2.1.1 j) = x.2.2.1.1 i₀) ∧
      (∀ i₁, α.toFun (some i₁) = some j →
        (∀ i, α.toFun (some i) = some j → le i i₁) →
        lam.toOrderHom (y.2.2.1.2 j) = x.2.2.1.2 i₁) ∧
      ∀ i i', α.toFun (some i) = some j → α.toFun (some i') = some j →
        le i i' → i ≠ i' →
        (∀ a, α.toFun (some a) = some j → le i a → le a i' → a = i ∨ a = i') →
        x.2.2.1.2 i = x.2.2.1.1 i'
  let TensHom (x y : TensObj) : Type u :=
    { p : ((x.1 ⟶ y.1) ×
           (ULift.{u} (Fin x.1.arity) → ULift.{u} (Fin x.1.arity) → Prop)) ×
          ((⦋y.2.1⦌ : SimplexCategory) ⟶ ⦋x.2.1⦌) //
      tensHomProp p.1.1 p.1.2 p.2 }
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
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let activeSubcomplex {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {s | ∀ θ : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        p.app (op ⦋1⦌) (X.map θ.op s) = ComposableArrows.mk₁ f ∧ active f}
      map g s hs θ := by
        have h := hs (θ ≫ g.unop)
        rwa [op_comp, Functor.map_comp, types_comp_apply, Quiver.Hom.op_unop] at h }
  let activeMap {X Y : SSet.{u}} {pX : X ⟶ FinitePointed.nerve.{u}}
      {pY : Y ⟶ FinitePointed.nerve.{u}} (f : X ⟶ Y) (hf : f ≫ pY = pX) :
      (activeSubcomplex pX : SSet.{u}) ⟶ (activeSubcomplex pY : SSet.{u}) :=
    { app n := TypeCat.ofHom fun s ↦ ⟨f.app n s.1, fun θ ↦ by
        obtain ⟨M, N, α, hα, hact⟩ := s.2 θ
        refine ⟨M, N, α, ?_, hact⟩
        have hn := congrArg (fun t ↦ pY.app (op ⦋1⦌) t)
          (congrFun (congrArg (fun m ↦ m.hom) (f.naturality θ.op)) s.1)
        have hcomp := congrFun (congrArg (fun m ↦ m.hom) (NatTrans.congr_app hf (op ⦋1⦌)))
          (X.map θ.op s.1)
        simpa only [types_comp_apply, NatTrans.comp_app] using (hn.symm.trans hcomp).trans hα⟩
      naturality n m g := by
        ext s
        exact Subtype.ext
          (congrFun (congrArg (fun m ↦ m.hom) (f.naturality g)) s.1) }
  let fiberOneSubcomplex {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
      (activeSubcomplex p : SSet.{u}).Subcomplex :=
    { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
        p.app (op ⦋0⦌) ((activeSubcomplex p).ι.app (op ⦋0⦌)
          ((activeSubcomplex p : SSet.{u}).map v.op s)) =
          ComposableArrows.mk₀ (FinitePointed.obj 1)}
      map g s hs v := by
        have h := hs (v ≫ g.unop)
        rwa [op_comp, Functor.map_comp, types_comp_apply, Quiver.Hom.op_unop] at h }
  let underEv {K X : SSet.{u}} (d : K ⟶ X) : simplicialUndercategory d ⟶ X :=
    simplicialJoinInr K (simplicialUndercategory d) ≫
      (simplicialUndercategoryHomEquiv d (simplicialUndercategory d) (𝟙 _)).val
  let isWeakOperadicColimit {C O K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})) : Prop :=
    let qAct := activeMap q rfl
    let ψ := simplicialUndercategoryRelativeComparison (simplicialJoinInl K (Δ[0] : SSet.{u})) p qAct
    let evRel : relativeSimplicialUndercategory (simplicialJoinInl K (Δ[0] : SSet.{u})) p qAct ⟶
        (activeSubcomplex r : SSet.{u}) :=
      pullback.snd _ _ ≫ underEv (p ≫ qAct)
    let incl : pullback evRel (fiberOneSubcomplex r).ι ⟶
        relativeSimplicialUndercategory (simplicialJoinInl K (Δ[0] : SSet.{u})) p qAct :=
      pullback.fst evRel (fiberOneSubcomplex r).ι
    trivialKanFibrations (pullback.snd ψ incl)
  let isAddRightFunctor {X : SSet.{u}} (pX : X ⟶ FinitePointed.nerve.{u}) (Y : X _⦋0⦌)
      (G : (activeSubcomplex pX : SSet.{u}) ⟶ (activeSubcomplex pX : SSet.{u})) : Prop :=
    ∃ (N : FinitePointed.{u}), pX.app (op ⦋0⦌) Y = ComposableArrows.mk₀ N ∧
    ∃ (π₁ : SSet.Homotopy (G ≫ (activeSubcomplex pX).ι) (activeSubcomplex pX).ι)
      (π₂ : SSet.Homotopy (G ≫ (activeSubcomplex pX).ι) (SSet.const Y)),
      (∀ (x : (activeSubcomplex pX : SSet.{u}) _⦋0⦌) (M : FinitePointed.{u}),
        pX.app (op ⦋0⦌) x.1 = ComposableArrows.mk₀ M →
        pX.app (op ⦋0⦌) (G.app (op ⦋0⦌) x).1 =
          ComposableArrows.mk₀ (FinitePointed.obj (M.arity + N.arity)) ∧
        let e₁ := lift (SSet.const x) (𝟙 Δ[1]) ≫ π₁.h
        let e₂ := lift (SSet.const x) (𝟙 Δ[1]) ≫ π₂.h
        e₁ ≫ pX = nerveEdge (finProj₁ M N) ∧ IsCocartesianEdge pX e₁ ∧
        e₂ ≫ pX = nerveEdge (finProj₂ M N) ∧ IsCocartesianEdge pX e₂) ∧
      ∀ (e : (activeSubcomplex pX : SSet.{u}) _⦋1⦌) (M M' : FinitePointed.{u}) (α : M ⟶ M'),
        pX.app (op ⦋1⦌) e.1 = ComposableArrows.mk₁ α →
        pX.app (op ⦋1⦌) (G.app (op ⦋1⦌) e).1 = ComposableArrows.mk₁ (addActive α N)
  let isOperadicColimit {C O K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
      (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})) : Prop :=
    ∀ Y : C _⦋0⦌, ∃ G : (activeSubcomplex (q ≫ r) : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}),
      isAddRightFunctor (q ≫ r) Y G ∧ isWeakOperadicColimit r q (p ≫ G)
  let mkTensObj (S : FinitePointed.{u}) (k : ℕ)
      (c₀ c₁ : ULift.{u} (Fin S.arity) → Fin (k + 1))
      (h : ∀ i, c₀ i ≤ c₁ i ∧ (c₁ i).val ≤ (c₀ i).val + 1) : TensObj :=
    ⟨S, k, ⟨(c₀, c₁), h⟩⟩
  let mkTensOneObj (c₀ c₁ : Fin 2) (h : c₀ ≤ c₁) : TensObj :=
    mkTensObj (FinitePointed.obj 1) 1 (fun _ ↦ c₀) (fun _ ↦ c₁) (fun _ ↦ ⟨h, by omega⟩)
  let mkTensTwoObj (c₀ c₁ : Fin 3) (h : c₀ ≤ c₁ ∧ c₁.val ≤ c₀.val + 1) : TensObj :=
    mkTensObj (FinitePointed.obj 1) 2 (fun _ ↦ c₀) (fun _ ↦ c₁) (fun _ ↦ h)
  -- Cut : Δ^op → Assoc⊗ (Construction 4.1.2.9)
  let cutMap {m n : ℕ} (α : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
      FinitePointed.obj.{u} n ⟶ FinitePointed.obj.{u} m :=
    ⟨fun x ↦ x.bind fun i ↦
      if h : ∃ j : Fin m, (α.toOrderHom j.castSucc).val ≤ i.down.val ∧
          i.down.val < (α.toOrderHom j.succ).val then
        some ⟨Classical.choose h⟩
      else none, rfl⟩
  let cutLe {m n : ℕ} (α : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
      (a b : ULift.{u} (Fin n)) : Prop :=
    a.down.val ≤ b.down.val ∧ ∃ j : Fin m,
      (α.toOrderHom j.castSucc).val ≤ a.down.val ∧ a.down.val < (α.toOrderHom j.succ).val ∧
      (α.toOrderHom j.castSucc).val ≤ b.down.val ∧ b.down.val < (α.toOrderHom j.succ).val
  -- Φ ∘ u and Φ ∘ u_+ (Notation 4.4.2.4, Definition 4.4.1.12)
  let uObj (n : ℕ) : TensObj :=
    mkTensObj (FinitePointed.obj (n + 2)) 2
      (fun i ↦ if i.down.val = 0 then 0 else 1)
      (fun i ↦ if i.down.val ≤ n then 1 else 2)
      (fun i ↦ by
        have hi := i.down.isLt; dsimp at hi
        by_cases h0 : i.down.val = 0
        · simp [h0]
        · by_cases hn : i.down.val ≤ n <;> simp [h0, hn])
  let extEndpoints {m n : ℕ} (α : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
      (⦋m + 2⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ :=
    let fn (i : Fin (m + 3)) : Fin (n + 3) :=
      if h0 : i.val = 0 then 0
      else if h1 : i.val < m + 2 then
        let k : Fin (m + 1) := ⟨i.val - 1, by omega⟩
        ⟨(α.toOrderHom k).val + 1, by
          have hk : (α.toOrderHom k).val < n + 1 := (α.toOrderHom k).isLt
          omega⟩
      else ⟨n + 2, Nat.lt_succ_self (n + 2)⟩
    SimplexCategory.Hom.mk ⟨fn, fun i j hij ↦ by
      dsimp only [fn]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · by_cases hj0 : j.val = 0
        · omega
        · by_cases hi1 : i.val < m + 2
          · by_cases hj1 : j.val < m + 2
            · simp only [hi0, hj0, hi1, hj1, ↓reduceDIte]
              have hle : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ≤ ⟨j.val - 1, by omega⟩ :=
                Fin.mk_le_mk.mpr (by omega)
              exact Fin.mk_le_mk.mpr (Nat.add_le_add_right (α.toOrderHom.monotone hle) 1)
            · simp only [hi0, hj0, hi1, hj1, ↓reduceDIte]
              have hk : (α.toOrderHom (⟨i.val - 1, by omega⟩ : Fin (m + 1))).val < n + 1 :=
                (α.toOrderHom (⟨i.val - 1, by omega⟩ : Fin (m + 1))).isLt
              exact Fin.mk_le_mk.mpr (by omega)
          · have hj1 : ¬ j.val < m + 2 := by omega
            simp [hi0, hj0, hi1, hj1]⟩
  let barEndpoints (n : ℕ) : (⦋1⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ :=
    SimplexCategory.Hom.mk ⟨fun (i : Fin 2) ↦ if i = 0 then (0 : Fin (n + 3)) else ⟨n + 2, Nat.lt_succ_self _⟩,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  let d1Map : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
    SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then 0 else 2,
      fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  ∀ (Tens : Type u) [SmallCategory Tens]
    (eObj : Tens ≃ TensObj)
    (eHom : ∀ x y : Tens, (x ⟶ y) ≃ TensHom (eObj x) (eObj y))
    (hid : ∀ x : Tens, (eHom x x (𝟙 x)).1 = ((𝟙 (eObj x).1, fun a b ↦ a = b), 𝟙 ⦋(eObj x).2.1⦌))
    (hcomp : ∀ {x y z : Tens} (f : x ⟶ y) (g : y ⟶ z),
      (eHom x z (f ≫ g)).1 =
        (((eHom x y f).1.1.1 ≫ (eHom y z g).1.1.1,
          fun a b ↦ ∃ p q, (eHom x y f).1.1.1.toFun (some a) = some p ∧
            (eHom x y f).1.1.1.toFun (some b) = some q ∧
            (eHom y z g).1.1.2 p q ∧ (p = q → (eHom x y f).1.1.2 a b)),
         (eHom y z g).1.2 ≫ (eHom x y f).1.2)),
    let tensProjFin : Tens ⥤ FinitePointed.{u} :=
      { obj x := (eObj x).1
        map f := (eHom _ _ f).1.1.1
        map_id x := congrArg (fun t ↦ t.1.1) (hid x)
        map_comp f g := congrArg (fun t ↦ t.1.1) (hcomp f g) }
    let tensProjDelta : Tens ⥤ SimplexCategoryᵒᵖ :=
      { obj x := op ⦋(eObj x).2.1⦌
        map f := (eHom _ _ f).1.2.op
        map_id x := congrArg (fun t ↦ t.2.op) (hid x)
        map_comp f g := congrArg (fun t ↦ t.2.op) (hcomp f g) }
    let tens : SSet.{u} := nerve Tens
    let tensToFin : tens ⟶ FinitePointed.nerve.{u} := nerveMap tensProjFin
    let deltaOpU : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)
    let tensToDelta : tens ⟶ deltaOpU := nerveMap (tensProjDelta ⋙ AsSmall.up)
    let d1Edge : (Δ[1] : SSet.{u}) ⟶ deltaOpU := nerveEdge (AsSmall.up.map d1Map.op)
    let tensSucc : SSet.{u} := pullback tensToDelta d1Edge
    let tensSuccToTens : tensSucc ⟶ tens := pullback.fst tensToDelta d1Edge
    let tensSuccToDelta1 : tensSucc ⟶ (Δ[1] : SSet.{u}) := pullback.snd tensToDelta d1Edge
    let tensSuccToFin : tensSucc ⟶ FinitePointed.nerve.{u} := tensSuccToTens ≫ tensToFin
    let delta1Vertex (v : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
      stdSimplex.objMk (OrderHom.const _ v)
    let tensFiber (v : Fin 2) : SSet.{u} :=
      pullback tensSuccToDelta1 (SSet.const (delta1Vertex v) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    let tensFiberIncl (v : Fin 2) : tensFiber v ⟶ tensSucc := pullback.fst _ _
    let isTensSuccInert (e : (Δ[1] : SSet.{u}) ⟶ tensSucc) : Prop :=
      (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ tensSuccToFin = nerveEdge f ∧ inert f) ∧
      (∃ v : Fin 2, e ≫ tensSuccToDelta1 = SSet.const (delta1Vertex v))
    let isGenOperadMapToOperad {X : SSet.{u}} (pX : X ⟶ FinitePointed.nerve.{u})
        (F : tensSucc ⟶ X) : Prop :=
      F ≫ pX = tensSuccToFin ∧ ∀ e, isTensSuccInert e → inertEdge pX (e ≫ F)
    let tensOneVertex (c₀ c₁ : Fin 2) (h : c₀ ≤ c₁) : tensSucc _⦋0⦌ :=
      let v : tens _⦋0⦌ := ComposableArrows.mk₀ (eObj.symm (mkTensOneObj c₀ c₁ h))
      (pullback.lift (SSet.const v) (SSet.const (delta1Vertex 1)) (by
        apply SSet.yonedaEquiv.injective
        have hL : SSet.yonedaEquiv (SSet.const v ≫ tensToDelta) =
            ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋1⦌)) := by
          have hk : (eObj (eObj.symm (mkTensOneObj c₀ c₁ h))).2.1 = 1 :=
            congrArg (fun t ↦ t.2.1) (eObj.apply_symm_apply (mkTensOneObj c₀ c₁ h))
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          exact ComposableArrows.ext
            (by intro i; fin_cases i; exact congrArg (fun m ↦ AsSmall.up.obj (op ⦋m⦌)) hk)
            (by intro i hi; exact (Nat.not_lt_zero i hi).elim)
        have hR : SSet.yonedaEquiv (SSet.const (delta1Vertex 1) ≫ d1Edge) =
            ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋1⦌)) := by
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          exact ComposableArrows.ext (by intro i; fin_cases i; rfl)
            (by intro i hi; exact (Nat.not_lt_zero i hi).elim)
        exact hL.trans hR.symm)).app (op ⦋0⦌) (stdSimplex.objMk (OrderHom.const _ (0 : Fin 1)))
    let exhibitsRelativeTensor {C O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
        (F : tensSucc ⟶ C) (hF : F ≫ q ≫ r = tensSuccToFin) : Prop :=
      let FAct := activeMap F hF
      let incl2Act := activeMap (tensFiberIncl 0) rfl
      ∀ (B : tensSucc _⦋0⦌),
        (B = tensOneVertex 0 0 (by decide) ∨ B = tensOneVertex 0 1 (by decide) ∨
          B = tensOneVertex 1 1 (by decide)) →
        ∀ (hB : tensSuccToFin.app (op ⦋0⦌) B = ComposableArrows.mk₀ (FinitePointed.obj 1)),
        let BAct : (activeSubcomplex tensSuccToFin : SSet.{u}) _⦋0⦌ :=
          ⟨B, fun θ ↦ ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, by
            let z : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ :=
              SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
            have hθ : θ = z := by ext i; exact congrArg Fin.val (Fin.eq_zero _)
            subst hθ
            have hnat := congrFun (congrArg (fun m ↦ m.hom) (tensSuccToFin.naturality z.op)) B
            change tensSuccToFin.app (op ⦋1⦌) (tensSucc.map z.op B) =
              FinitePointed.nerve.map z.op (tensSuccToFin.app (op ⦋0⦌) B) at hnat
            rw [hnat, hB]
            exact ComposableArrows.ext (by intro i; fin_cases i <;> rfl)
              (by intro i hi; cases i with | zero => rfl | succ k => dsimp at hi; omega),
            fun i ↦ ⟨i, rfl⟩⟩⟩
        let overB := simplicialOvercategory (SSet.const BAct : (Δ[0] : SSet.{u}) ⟶ _)
        let univCone :
            simplicialJoin overB (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex tensSuccToFin : SSet.{u}) :=
          (simplicialOvercategoryHomEquiv (SSet.const BAct) overB (𝟙 overB)).val
        let projB : overB ⟶ (activeSubcomplex tensSuccToFin : SSet.{u}) :=
          simplicialJoinInl overB (Δ[0] : SSet.{u}) ≫ univCone
        let K := pullback projB incl2Act
        let cone : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}) :=
          simplicialJoinBifunctor.map (pullback.fst projB incl2Act ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            univCone ≫ FAct
        isOperadicColimit r q cone
    let homEq {a b : TensObj} {x y : Tens} (hx : eObj x = a) (hy : eObj y = b) (f : x ⟶ y)
        (α : a.1 ⟶ b.1) (le : ULift.{u} (Fin a.1.arity) → ULift.{u} (Fin a.1.arity) → Prop)
        (lam : (⦋b.2.1⦌ : SimplexCategory) ⟶ ⦋a.2.1⦌) : Prop :=
      let p := (eHom x y f).1
      p.1.1 = eqToHom (congrArg Sigma.fst hx) ≫ α ≫ eqToHom (congrArg Sigma.fst hy).symm ∧
      (∀ i j, p.1.2 i j ↔ le ⟨Fin.cast (congrArg (fun t : TensObj ↦ t.1.arity) hx) i.down⟩
                              ⟨Fin.cast (congrArg (fun t : TensObj ↦ t.1.arity) hx) j.down⟩) ∧
      p.2 = eqToHom (congrArg (fun t : TensObj ↦ ⦋t.2.1⦌) hy) ≫ lam ≫
        eqToHom (congrArg (fun t : TensObj ↦ ⦋t.2.1⦌) hx).symm
    -- Canonical active edges a₀ → a_- and a₂ → a_+ in (Tens⊗_≻)_act
    let isEndpointEdge (i : Fin 3) (j : Fin 2) (hi : d1Map.toOrderHom j = i)
        (e : (Δ[1] : SSet.{u}) ⟶ (activeSubcomplex tensSuccToFin : SSet.{u})) : Prop :=
      let sA : TensObj := mkTensTwoObj i i ⟨le_rfl, by omega⟩
      let tA : TensObj := mkTensOneObj j j le_rfl
      let sObj := eObj.symm sA
      let tObj := eObj.symm tA
      ∃ f : sObj ⟶ tObj,
        homEq (eObj.apply_symm_apply sA) (eObj.apply_symm_apply tA) f
          (𝟙 (FinitePointed.obj 1)) (fun a b ↦ a = b) d1Map ∧
        e ≫ (activeSubcomplex tensSuccToFin).ι ≫ tensSuccToTens = nerveEdge f ∧
        e ≫ (activeSubcomplex tensSuccToFin).ι ≫ tensSuccToDelta1 = 𝟙 Δ[1]
    -- Canonical bar functors U : N(Δ^op) → Tens⊗_{[2],act} and U_+ : N(Δ^op) ⋆ Δ⁰ → (Tens⊗_≻)_act
    let isBarU (U : deltaOpU ⟶ (activeSubcomplex (tensFiberIncl 0 ≫ tensSuccToFin) : SSet.{u})) :
        Prop :=
      ∃ (uFun : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ Tens)
        (hx : ∀ x, eObj (uFun.obj x) = uObj (AsSmall.down.obj x).unop.len),
        (∀ {x y} (α : x ⟶ y),
          homEq (hx x) (hx y) (uFun.map α)
            (cutMap (extEndpoints (AsSmall.down.map α).unop))
            (cutLe (extEndpoints (AsSmall.down.map α).unop)) (𝟙 ⦋2⦌)) ∧
        U ≫ (activeSubcomplex _).ι ≫ tensFiberIncl 0 ≫ tensSuccToTens = nerveMap uFun
    let isBarUPlus
        (U : deltaOpU ⟶ (activeSubcomplex (tensFiberIncl 0 ≫ tensSuccToFin) : SSet.{u}))
        (UPlus : simplicialJoin deltaOpU (Δ[0] : SSet.{u}) ⟶
          (activeSubcomplex tensSuccToFin : SSet.{u})) : Prop :=
      simplicialJoinInl deltaOpU (Δ[0] : SSet.{u}) ≫ UPlus = U ≫ activeMap (tensFiberIncl 0) rfl ∧
      simplicialJoinInr deltaOpU (Δ[0] : SSet.{u}) ≫ UPlus ≫ (activeSubcomplex _).ι =
        SSet.const (tensOneVertex 0 1 (by decide)) ∧
      ∃ (uPlusFun : WithTerminal (AsSmall.{u} SimplexCategoryᵒᵖ) ⥤ Tens)
        (hx : ∀ x, eObj (uPlusFun.obj (WithTerminal.of x)) = uObj (AsSmall.down.obj x).unop.len)
        (hs : eObj (uPlusFun.obj WithTerminal.star) = mkTensOneObj 0 1 (by decide)),
        (∀ {x y} (α : x ⟶ y),
          homEq (hx x) (hx y) (uPlusFun.map (WithTerminal.incl.map α))
            (cutMap (extEndpoints (AsSmall.down.map α).unop))
            (cutLe (extEndpoints (AsSmall.down.map α).unop)) (𝟙 ⦋2⦌)) ∧
        (∀ x, homEq (hx x) hs (uPlusFun.map (WithTerminal.homFrom x))
          (cutMap (barEndpoints (AsSmall.down.obj x).unop.len))
          (cutLe (barEndpoints (AsSmall.down.obj x).unop.len)) d1Map) ∧
        UPlus ≫ (activeSubcomplex tensSuccToFin).ι ≫ tensSuccToTens =
          simplicialJoinBifunctor.map (𝟙 deltaOpU ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).hom) ≫
            (nerveJoinIso (AsSmall.{u} SimplexCategoryᵒᵖ) (ULift.{u} (Fin 1))).inv ≫
            nerveMap (LeanFormalizations.Quasicategories.JoinWithTerminal.collapse _ _ ⋙ uPlusFun)
    ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
      isInfinityOperad O r → isInfinityOperad C (q ≫ r) → isOperadFibration (q ≫ r) r q →
      ∀ (f : tensSucc ⟶ O) (F₀ : tensFiber 0 ⟶ C)
        (hF₀q : F₀ ≫ q = tensFiberIncl 0 ≫ f)
        (hfop : isGenOperadMapToOperad r f)
        (hF₀op : isOperadMap (tensFiberIncl 0 ≫ tensSuccToFin) (q ≫ r) F₀)
        (eL eR : (Δ[1] : SSet.{u}) ⟶ (activeSubcomplex tensSuccToFin : SSet.{u}))
        (U : deltaOpU ⟶ (activeSubcomplex (tensFiberIncl 0 ≫ tensSuccToFin) : SSet.{u}))
        (UPlus : simplicialJoin deltaOpU (Δ[0] : SSet.{u}) ⟶
          (activeSubcomplex tensSuccToFin : SSet.{u})),
        isEndpointEdge 0 0 rfl eL → isEndpointEdge 2 1 rfl eR →
        isBarU U → isBarUPlus U UPlus →
        ∀ (a0 a2 : tensFiber 0 _⦋0⦌),
        eObj (((tensFiberIncl 0 ≫ tensSuccToTens).app (op ⦋0⦌) a0).obj 0) =
          mkTensTwoObj 0 0 ⟨le_rfl, by omega⟩ →
        eObj (((tensFiberIncl 0 ≫ tensSuccToTens).app (op ⦋0⦌) a2).obj 0) =
          mkTensTwoObj 2 2 ⟨le_rfl, by omega⟩ →
        let fAct := activeMap f hfop.1
        let F₀Act := activeMap F₀ hF₀op.1
        let edgeToCone := (simplicialJoinStdIso.{u} 0 0).hom
        let condI : Prop :=
          (∃ gL : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶
              (activeSubcomplex (q ≫ r) : SSet.{u}),
            gL ≫ activeMap q rfl = edgeToCone ≫ eL ≫ fAct ∧
            simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ gL ≫ (activeSubcomplex _).ι =
              SSet.const (F₀.app (op ⦋0⦌) a0) ∧
            isOperadicColimit r q gL) ∧
          (∃ gR : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶
              (activeSubcomplex (q ≫ r) : SSet.{u}),
            gR ≫ activeMap q rfl = edgeToCone ≫ eR ≫ fAct ∧
            simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ gR ≫ (activeSubcomplex _).ι =
              SSet.const (F₀.app (op ⦋0⦌) a2) ∧
            isOperadicColimit r q gR)
        let condII : Prop :=
          ∃ gU : simplicialJoin deltaOpU (Δ[0] : SSet.{u}) ⟶
              (activeSubcomplex (q ≫ r) : SSet.{u}),
            gU ≫ activeMap q rfl = UPlus ≫ fAct ∧
            simplicialJoinInl deltaOpU (Δ[0] : SSet.{u}) ≫ gU = U ≫ F₀Act ∧
            isOperadicColimit r q gU
        ((∃ (F : tensSucc ⟶ C) (_ : F ≫ q = f) (_ : tensFiberIncl 0 ≫ F = F₀)
            (hFop : isGenOperadMapToOperad (q ≫ r) F),
            exhibitsRelativeTensor r q F hFop.1) ↔
          (condI ∧ condII)) ∧
        ∀ (F : tensSucc ⟶ C) (_ : F ≫ q = f) (_ : tensFiberIncl 0 ≫ F = F₀)
          (hFop : isGenOperadMapToOperad (q ≫ r) F),
          let FAct := activeMap F hFop.1
          exhibitsRelativeTensor r q F hFop.1 ↔
            isOperadicColimit r q (edgeToCone ≫ eL ≫ FAct) ∧
            isOperadicColimit r q (edgeToCone ≫ eR ≫ FAct) ∧
            isOperadicColimit r q (UPlus ≫ FAct)

end HASpec
