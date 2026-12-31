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
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsColimitDiagram fullSubcategory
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

namespace Ch04S04S02I008Helpers

def nerveEdge {A : Type u} [SmallCategory A] {x y : A} (f : x ⟶ y) :
    (Δ[1] : SSet.{u}) ⟶ nerve A :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)

def inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i

def active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin M.arity), ∃ j : ULift.{u} (Fin N.arity), f.toFun (some i) = some j

def ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
  ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩

def βN (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩

def finProj₁ (M N : FinitePointed.{u}) : FinitePointed.obj (M.arity + N.arity) ⟶ M :=
  ⟨fun x ↦ x.bind fun k ↦ if h : k.down.val < M.arity then some ⟨⟨k.down.val, h⟩⟩ else none, rfl⟩

def finProj₂ (M N : FinitePointed.{u}) : FinitePointed.obj (M.arity + N.arity) ⟶ N :=
  ⟨fun x ↦ x.bind fun k ↦
    if h : M.arity ≤ k.down.val then some ⟨⟨k.down.val - M.arity, by
      have hk := k.down.isLt; dsimp at hk; omega⟩⟩ else none, rfl⟩

def addActive {M M' : FinitePointed.{u}} (α : M ⟶ M') (N : FinitePointed.{u}) :
    FinitePointed.obj (M.arity + N.arity) ⟶ FinitePointed.obj (M'.arity + N.arity) :=
  ⟨fun x ↦ x.bind fun k ↦
    if h : k.down.val < M.arity then
      (α.toFun (some ⟨⟨k.down.val, h⟩⟩)).map fun j ↦ ⟨⟨j.down.val, by
        have hj := j.down.isLt; dsimp; omega⟩⟩
    else some ⟨⟨M'.arity + (k.down.val - M.arity), by
      have hk := k.down.isLt; dsimp at hk; dsimp; omega⟩⟩, rfl⟩

def isFiberwiseOrder {M N : FinitePointed.{u}} (α : M ⟶ N)
    (le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop) : Prop :=
  (∀ a b, le a b → ∃ j, α.toFun (some a) = some j ∧ α.toFun (some b) = some j) ∧
  (∀ a j, α.toFun (some a) = some j → le a a) ∧
  (∀ a b c, le a b → le b c → le a c) ∧
  (∀ a b, le a b → le b a → a = b) ∧
  ∀ a b j, α.toFun (some a) = some j → α.toFun (some b) = some j → le a b ∨ le b a

def TensObj : Type u :=
  Σ (S : FinitePointed.{u}) (k : ℕ),
    { c : (ULift.{u} (Fin S.arity) → Fin (k + 1)) ×
          (ULift.{u} (Fin S.arity) → Fin (k + 1)) //
      ∀ i, c.1 i ≤ c.2 i ∧ (c.2 i).val ≤ (c.1 i).val + 1 }

def tensHomProp {x y : TensObj.{u}}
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

def TensHom (x y : TensObj.{u}) : Type u :=
  { p : ((x.1 ⟶ y.1) ×
         (ULift.{u} (Fin x.1.arity) → ULift.{u} (Fin x.1.arity) → Prop)) ×
        ((⦋y.2.1⦌ : SimplexCategory) ⟶ ⦋x.2.1⦌) //
    tensHomProp p.1.1 p.1.2 p.2 }

def isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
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

def inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
    IsCocartesianEdge p e

def isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
  F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)

noncomputable def fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
  pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)

noncomputable def inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _

def isSum {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
    (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
  q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
    ∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
      IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)

def induced {X O : SSet.{u}} (p : X ⟶ O) {T T' : O _⦋0⦌} (g : Edge T T')
    (F : fiber p T ⟶ fiber p T') : Prop :=
  ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
    ι₀ ≫ H = inc p T ∧ ι₁ ≫ H = F ≫ inc p T' ∧
    H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
    ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)

def isTensor {X O : SSet.{u}} (p : X ⟶ O) {N : FinitePointed.{u}}
    {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
    (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
  ∃ (F : ∀ i, fiber p T ⟶ fiber p (T' i)) (L : fiber p T ⟶ fiber p U),
    (∀ i, induced p (g i) (F i)) ∧ induced p f L ∧
    ∃ α : SSet.Homotopy (Pi.lift F ≫ G) L,
      ∀ c, IsIso (HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy c))

def admitsColimitsOfShape (K D : SSet.{u}) : Prop :=
  ∀ d : K ⟶ D, ∃ p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D,
    simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ p = d ∧ IsColimitDiagram p

def preservesColimitsOfShape (K : SSet.{u}) {D E : SSet.{u}} (F : D ⟶ E) : Prop :=
  ∀ p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D, IsColimitDiagram p → IsColimitDiagram (p ≫ F)

def compatibleWithColimits {C O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (K : SSet.{u}) : Prop :=
  (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
    admitsColimitsOfShape K (fiber q X)) ∧
  ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
    (g : ∀ i, Edge T (T' i)) (f : Edge T U),
    isSum r T' T g → r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (βN N) →
    ∀ G, isTensor q g f G →
    ∀ (i₀ : ULift.{u} (Fin N.arity)) (x : ∀ i, (fiber q (T' i)) _⦋0⦌),
      let slice : fiber q (T' i₀) ⟶ ∏ᶜ fun i ↦ fiber q (T' i) :=
        Pi.lift fun i ↦ if h : i = i₀ then eqToHom (by rw [h]) else SSet.const (x i)
      preservesColimitsOfShape K (slice ≫ G)

def activeSubcomplex {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
  { obj n := {s | ∀ θ : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      p.app (op ⦋1⦌) (X.map θ.op s) = ComposableArrows.mk₁ f ∧ active f}
    map g s hs θ := by
      have h := hs (θ ≫ g.unop)
      rwa [op_comp, Functor.map_comp, types_comp_apply, Quiver.Hom.op_unop] at h }

def activeMap {X Y : SSet.{u}} {pX : X ⟶ FinitePointed.nerve.{u}}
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

def fiberOneSubcomplex {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    (activeSubcomplex p : SSet.{u}).Subcomplex :=
  { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
      p.app (op ⦋0⦌) ((activeSubcomplex p).ι.app (op ⦋0⦌)
        ((activeSubcomplex p : SSet.{u}).map v.op s)) =
        ComposableArrows.mk₀ (FinitePointed.obj 1)}
    map g s hs v := by
      have h := hs (v ≫ g.unop)
      rwa [op_comp, Functor.map_comp, types_comp_apply, Quiver.Hom.op_unop] at h }

noncomputable def underEv {K X : SSet.{u}} (d : K ⟶ X) : simplicialUndercategory d ⟶ X :=
  simplicialJoinInr K (simplicialUndercategory d) ≫
    (simplicialUndercategoryHomEquiv d (simplicialUndercategory d) (𝟙 _)).val

def isWeakOperadicColimit {C O K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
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

def isAddRightFunctor {X : SSet.{u}} (pX : X ⟶ FinitePointed.nerve.{u}) (Y : X _⦋0⦌)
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

def isOperadicColimit {C O K : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})) : Prop :=
  ∀ Y : C _⦋0⦌, ∃ G : (activeSubcomplex (q ≫ r) : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}),
    isAddRightFunctor (q ≫ r) Y G ∧ isWeakOperadicColimit r q (p ≫ G)

def mkTensObj (S : FinitePointed.{u}) (k : ℕ)
    (c₀ c₁ : ULift.{u} (Fin S.arity) → Fin (k + 1))
    (h : ∀ i, c₀ i ≤ c₁ i ∧ (c₁ i).val ≤ (c₀ i).val + 1) : TensObj.{u} :=
  ⟨S, k, ⟨(c₀, c₁), h⟩⟩

def mkTensOneObj (c₀ c₁ : Fin 2) (h : c₀ ≤ c₁) : TensObj.{u} :=
  mkTensObj (FinitePointed.obj 1) 1 (fun _ ↦ c₀) (fun _ ↦ c₁) (fun _ ↦ ⟨h, by omega⟩)

def mkTensTwoObj (c₀ c₁ : Fin 3) (h : c₀ ≤ c₁ ∧ c₁.val ≤ c₀.val + 1) : TensObj.{u} :=
  mkTensObj (FinitePointed.obj 1) 2 (fun _ ↦ c₀) (fun _ ↦ c₁) (fun _ ↦ h)

noncomputable def cutMap {m n : ℕ} (α : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    FinitePointed.obj.{u} n ⟶ FinitePointed.obj.{u} m :=
  ⟨fun x ↦ x.bind fun i ↦
    if h : ∃ j : Fin m, (α.toOrderHom j.castSucc).val ≤ i.down.val ∧
        i.down.val < (α.toOrderHom j.succ).val then
      some ⟨Classical.choose h⟩
    else none, rfl⟩

def cutLe {m n : ℕ} (α : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (a b : ULift.{u} (Fin n)) : Prop :=
  a.down.val ≤ b.down.val ∧ ∃ j : Fin m,
    (α.toOrderHom j.castSucc).val ≤ a.down.val ∧ a.down.val < (α.toOrderHom j.succ).val ∧
    (α.toOrderHom j.castSucc).val ≤ b.down.val ∧ b.down.val < (α.toOrderHom j.succ).val

def uObj (n : ℕ) : TensObj.{u} :=
  mkTensObj (FinitePointed.obj (n + 2)) 2
    (fun i ↦ if i.down.val = 0 then 0 else 1)
    (fun i ↦ if i.down.val ≤ n then 1 else 2)
    (fun i ↦ by
      have hi := i.down.isLt; dsimp at hi
      by_cases h0 : i.down.val = 0
      · simp [h0]
      · by_cases hn : i.down.val ≤ n <;> simp [h0, hn])

def extEndpoints {m n : ℕ} (α : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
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

def barEndpoints (n : ℕ) : (⦋1⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ :=
  SimplexCategory.Hom.mk ⟨fun (i : Fin 2) ↦ if i = 0 then (0 : Fin (n + 3)) else ⟨n + 2, Nat.lt_succ_self _⟩,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

def d1Map : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then 0 else 2,
    fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

def nerveProdIso (A B : Type u) [Category.{u} A] [Category.{u} B] :
    nerve (A × B) ≅ nerve A ⊗ nerve B :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun F ↦ (F ⋙ CategoryTheory.Prod.fst A B, F ⋙ CategoryTheory.Prod.snd A B)
      invFun := fun ⟨F₁, F₂⟩ ↦ Functor.prod' F₁ F₂
      left_inv := fun F ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)
      right_inv := fun ⟨F₁, F₂⟩ ↦ Prod.ext
        (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl))
        (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)) })
    (fun _ ↦ by ext F; exact Prod.ext rfl rfl)

def starObj : ULift.{u} (Fin 1) := ⟨0⟩

def coneF : AsSmall.{u} SimplexCategoryᵒᵖ × ULift.{u} (Fin 2) ⥤
    AsSmall.{u} SimplexCategoryᵒᵖ ⋆ ULift.{u} (Fin 1) where
  obj
    | ⟨x, ⟨⟨0, _⟩⟩⟩ => Join.left x
    | ⟨_, ⟨⟨1, _⟩⟩⟩ => Join.right starObj
  map {p q} f :=
    match p, q, f with
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, f => (Join.inclLeft _ _).map f.1
    | ⟨x, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _ => Join.edge x starObj
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, f =>
      absurd (show (1 : ℕ) ≤ 0 from f.2.le) (by omega)
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _ => 𝟙 (Join.right starObj)
  map_id
    | ⟨_, ⟨⟨0, _⟩⟩⟩ => rfl
    | ⟨_, ⟨⟨1, _⟩⟩⟩ => rfl
  map_comp {p q s} f g :=
    match p, q, s, f, g with
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, _, _ => rfl
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _, _ =>
      Subsingleton.elim (α := PUnit) _ _
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _, _ =>
      Subsingleton.elim (α := PUnit) _ _
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _, _ => by
      dsimp; exact (Category.id_comp _).symm
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, _, g =>
      absurd (show (1 : ℕ) ≤ 0 from g.2.le) (by omega)
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, f, _ =>
      absurd (show (1 : ℕ) ≤ 0 from f.2.le) (by omega)
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, f, _ =>
      absurd (show (1 : ℕ) ≤ 0 from f.2.le) (by omega)
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, _, g =>
      absurd (show (1 : ℕ) ≤ 0 from g.2.le) (by omega)

def coneHomotopyF : (AsSmall.{u} SimplexCategoryᵒᵖ ⋆ ULift.{u} (Fin 1)) × ULift.{u} (Fin 2) ⥤
    AsSmall.{u} SimplexCategoryᵒᵖ ⋆ ULift.{u} (Fin 1) where
  obj
    | ⟨x, ⟨⟨0, _⟩⟩⟩ => x
    | ⟨_, ⟨⟨1, _⟩⟩⟩ => Join.right starObj
  map {p q} f :=
    match p, q, f with
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, f => f.1
    | ⟨Join.left x, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _ => Join.edge x starObj
    | ⟨Join.right y, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _ =>
      eqToHom (congrArg Join.right (ULift.ext (Fin.eq_zero y.down)))
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, f =>
      absurd (show (1 : ℕ) ≤ 0 from f.2.le) (by omega)
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _ => 𝟙 (Join.right starObj)
  map_id
    | ⟨_, ⟨⟨0, _⟩⟩⟩ => rfl
    | ⟨_, ⟨⟨1, _⟩⟩⟩ => rfl
  map_comp {p q s} f g :=
    match p, q, s, f, g with
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, _, _ => rfl
    | ⟨Join.left _, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _, _ =>
      Subsingleton.elim (α := PUnit) _ _
    | ⟨Join.right _, ⟨⟨0, _⟩⟩⟩, ⟨Join.left _, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, f, _ =>
      (Join.false_of_right_to_left f.1).elim
    | ⟨Join.right y, ⟨⟨0, _⟩⟩⟩, ⟨Join.right z, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _, _ => by
      have hy : y = starObj := ULift.ext (Fin.eq_zero y.down)
      have hz : z = starObj := ULift.ext (Fin.eq_zero z.down)
      subst hy; subst hz
      dsimp; exact (Category.id_comp _).symm
    | ⟨Join.left _, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _, _ =>
      Subsingleton.elim (α := PUnit) _ _
    | ⟨Join.right y, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _, _ => by
      have hy : y = starObj := ULift.ext (Fin.eq_zero y.down)
      subst hy
      dsimp; exact (Category.comp_id _).symm
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _, _ => by
      dsimp; exact (Category.id_comp _).symm
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, _, g =>
      absurd (show (1 : ℕ) ≤ 0 from g.2.le) (by omega)
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, f, _ =>
      absurd (show (1 : ℕ) ≤ 0 from f.2.le) (by omega)
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, f, _ =>
      absurd (show (1 : ℕ) ≤ 0 from f.2.le) (by omega)
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, _, g =>
      absurd (show (1 : ℕ) ≤ 0 from g.2.le) (by omega)

noncomputable def coneProj :
    nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⊗ (Δ[1] : SSet.{u}) ⟶
      simplicialJoin (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) (Δ[0] : SSet.{u}) :=
  (𝟙 _ ⊗ₘ (SSet.stdSimplex.isoNerve.{u} 1).hom) ≫
    (nerveProdIso _ _).inv ≫
    nerveMap coneF.{u} ≫
    (nerveJoinIso _ _).hom ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).inv)

noncomputable def coneHomotopy :
    simplicialJoin (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
      simplicialJoin (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) (Δ[0] : SSet.{u}) :=
  ((simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).hom) ≫
      (nerveJoinIso _ _).inv) ⊗ₘ (SSet.stdSimplex.isoNerve.{u} 1).hom) ≫
    (nerveProdIso _ _).inv ≫
    nerveMap coneHomotopyF.{u} ≫
    (nerveJoinIso _ _).hom ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).inv)

end Ch04S04S02I008Helpers

open Ch04S04S02I008Helpers

/-- Higher Algebra, Theorem 4.4.2.8 (Sept 2017 edition, pp. 576–577).

Let `q : C⊗ → O⊗` be a coCartesian fibration of ∞-operads compatible with `N(Δ)^op`-indexed
colimits (Definition 3.1.1.18). Given a map of generalized ∞-operads `f : Tens⊗_≻ → O⊗` and a
map of ∞-operads `F₀ : Tens⊗_[2] → C⊗` over `f | Tens⊗_[2]`, corresponding to composable
bimodules `M ∈ _A BMod_B(C)` and `N ∈ _B BMod_C(C)`:

1. There exists a map of generalized ∞-operads `F : Tens⊗_≻ → C⊗` extending `F₀` over `f` that
   exhibits `X = F | Tens⊗_[1]` as a relative tensor product of `M` and `N`.
2. Moreover, an arbitrary extension `F : Tens⊗_≻ → C⊗` (map of generalized ∞-operads over `f`
   extending `F₀`) exhibits `X = F | Tens⊗_[1] ∈ _{A'} BMod_{C'}(C)` as a relative tensor
   product of `M` and `N` if and only if:
   - (i) `F` induces `q`-coCartesian morphisms `A → A'` and `C → C'` (the images of `a₀ → a_-`
     and `a₂ → a_+`);
   - (ii) `F` induces an equivalence `|Bar_B(M, N)_•| → F(m)` in `C_m`, expressed by asserting
     that factoring `F ∘ U_+ : N(Δ_+)^op → C⊗` through a `q`-coCartesian bar lift
     `H : F₀ ∘ U → Bar_B(M, N)_•` yields a colimit diagram `N(Δ_+)^op → C_m` with cone point
     `F(m)`.

Source erratum note: On pp. 576–577, Theorem 4.4.2.8 prints `X ∈ _{A'} BMod_{B'}(C)` and
`(i) A → A', B → B'`, which are typos for `X ∈ _{A'} BMod_{C'}(C)` and `A → A', C → C'`
(compare Proposition 4.4.2.5, p. 575, and `F₀` corresponding to `M ∈ _A BMod_B(C),
N ∈ _B BMod_C(C)`). This specification states the corrected `C → C'` and `_{A'} BMod_{C'}(C)`.

Implementation notes:
- Compatibility with `K`-indexed colimits (Definition 3.1.1.18) requires every fiber `C_X`
  (`X ∈ O`) to admit `K`-indexed colimits, and every coCartesian multiplication functor
  `⊗_g : ∏_i C_{X_i} → C_Y` (characterized via `isTensor` as in HA 2.2.1.1) to preserve
  `K`-indexed colimits separately in each variable.
- `isBarFactorization H (UPlus ≫ F) barCone` records a map `(N(Δ^op) ⋆ Δ⁰) ⊗ Δ¹ → C⊗` over `f`
  from `UPlus ≫ F` at `0` to `barCone` (valued in `C_m`) at `1`, restricting to `H` on
  `N(Δ^op) ⊗ Δ¹` and constant at `F(m)` on `Δ⁰ ⊗ Δ¹`. -/
def relativeTensorBarTheorem : Prop :=
  ∀ (Tens : Type u) [SmallCategory Tens]
    (eObj : Tens ≃ TensObj.{u})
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
    let homEq {a b : TensObj.{u}} {x y : Tens} (hx : eObj x = a) (hy : eObj y = b) (f : x ⟶ y)
        (α : a.1 ⟶ b.1) (le : ULift.{u} (Fin a.1.arity) → ULift.{u} (Fin a.1.arity) → Prop)
        (lam : (⦋b.2.1⦌ : SimplexCategory) ⟶ ⦋a.2.1⦌) : Prop :=
      let p := (eHom x y f).1
      p.1.1 = eqToHom (congrArg Sigma.fst hx) ≫ α ≫ eqToHom (congrArg Sigma.fst hy).symm ∧
      (∀ i j, p.1.2 i j ↔ le ⟨Fin.cast (congrArg (fun t : TensObj.{u} ↦ t.1.arity) hx) i.down⟩
                              ⟨Fin.cast (congrArg (fun t : TensObj.{u} ↦ t.1.arity) hx) j.down⟩) ∧
      p.2 = eqToHom (congrArg (fun t : TensObj.{u} ↦ ⦋t.2.1⦌) hy) ≫ lam ≫
        eqToHom (congrArg (fun t : TensObj.{u} ↦ ⦋t.2.1⦌) hx).symm
    let isEndpointEdge (i : Fin 3) (j : Fin 2) (hi : d1Map.toOrderHom j = i)
        (e : (Δ[1] : SSet.{u}) ⟶ tensSucc) : Prop :=
      let sA : TensObj.{u} := mkTensTwoObj i i ⟨le_rfl, by omega⟩
      let tA : TensObj.{u} := mkTensOneObj j j le_rfl
      let sObj := eObj.symm sA
      let tObj := eObj.symm tA
      ∃ f : sObj ⟶ tObj,
        homEq (eObj.apply_symm_apply sA) (eObj.apply_symm_apply tA) f
          (𝟙 (FinitePointed.obj 1)) (fun a b ↦ a = b) d1Map ∧
        e ≫ tensSuccToTens = nerveEdge f ∧
        e ≫ tensSuccToDelta1 = 𝟙 Δ[1]
    let isBarU (U : deltaOpU ⟶ tensFiber 0) : Prop :=
      ∃ (uFun : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ Tens)
        (hx : ∀ x, eObj (uFun.obj x) = uObj (AsSmall.down.obj x).unop.len),
        (∀ {x y} (α : x ⟶ y),
          homEq (hx x) (hx y) (uFun.map α)
            (cutMap (extEndpoints (AsSmall.down.map α).unop))
            (cutLe (extEndpoints (AsSmall.down.map α).unop)) (𝟙 ⦋2⦌)) ∧
        U ≫ tensFiberIncl 0 ≫ tensSuccToTens = nerveMap uFun
    let isBarUPlus (U : deltaOpU ⟶ tensFiber 0)
        (UPlus : simplicialJoin deltaOpU (Δ[0] : SSet.{u}) ⟶ tensSucc) : Prop :=
      simplicialJoinInl deltaOpU (Δ[0] : SSet.{u}) ≫ UPlus = U ≫ tensFiberIncl 0 ∧
      simplicialJoinInr deltaOpU (Δ[0] : SSet.{u}) ≫ UPlus =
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
        UPlus ≫ tensSuccToTens =
          simplicialJoinBifunctor.map (𝟙 deltaOpU ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).hom) ≫
            (nerveJoinIso (AsSmall.{u} SimplexCategoryᵒᵖ) (ULift.{u} (Fin 1))).inv ≫
            nerveMap (LeanFormalizations.Quasicategories.JoinWithTerminal.collapse _ _ ⋙ uPlusFun)
    ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
      isInfinityOperad O r → IsCocartesianFibration q → isInfinityOperad C (q ≫ r) →
      compatibleWithColimits r q deltaOpU →
      ∀ (f : tensSucc ⟶ O) (F₀ : tensFiber 0 ⟶ C),
        F₀ ≫ q = tensFiberIncl 0 ≫ f →
        isGenOperadMapToOperad r f →
        isOperadMap (tensFiberIncl 0 ≫ tensSuccToFin) (q ≫ r) F₀ →
        ∀ (eL eR : (Δ[1] : SSet.{u}) ⟶ tensSucc)
          (U : deltaOpU ⟶ tensFiber 0)
          (UPlus : simplicialJoin deltaOpU (Δ[0] : SSet.{u}) ⟶ tensSucc),
          isEndpointEdge 0 0 rfl eL → isEndpointEdge 2 1 rfl eR →
          isBarU U → isBarUPlus U UPlus →
          let β : deltaOpU ⊗ (Δ[1] : SSet.{u}) ⟶ tensSucc := coneProj ≫ UPlus
          let mVertex : O _⦋0⦌ := f.app (op ⦋0⦌) (tensOneVertex 0 1 (by decide))
          let Cm : SSet.{u} := fiber q mVertex
          let isBarLift (H : deltaOpU ⊗ (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
            ι₀ ≫ H = U ≫ F₀ ∧ H ≫ q = β ≫ f ∧
            ∀ x : deltaOpU _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)
          let isBarFactorization (F : tensSucc ⟶ C)
              (H : deltaOpU ⊗ (Δ[1] : SSet.{u}) ⟶ C)
              (barCone : simplicialJoin deltaOpU (Δ[0] : SSet.{u}) ⟶ Cm) : Prop :=
            ∃ Φ : simplicialJoin deltaOpU (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C,
              ι₀ ≫ Φ = UPlus ≫ F ∧
              ι₁ ≫ Φ = barCone ≫ inc q mVertex ∧
              (simplicialJoinInl deltaOpU (Δ[0] : SSet.{u}) ▷ (Δ[1] : SSet.{u})) ≫ Φ = H ∧
              (simplicialJoinInr deltaOpU (Δ[0] : SSet.{u}) ▷ (Δ[1] : SSet.{u})) ≫ Φ =
                fst _ _ ≫ SSet.const (F.app (op ⦋0⦌) (tensOneVertex 0 1 (by decide))) ∧
              Φ ≫ q = coneHomotopy ≫ UPlus ≫ f
          (∃ (F : tensSucc ⟶ C) (_ : F ≫ q = f) (_ : tensFiberIncl 0 ≫ F = F₀)
              (hFop : isGenOperadMapToOperad (q ≫ r) F),
              exhibitsRelativeTensor r q F hFop.1) ∧
          ∀ (F : tensSucc ⟶ C) (_ : F ≫ q = f) (_ : tensFiberIncl 0 ≫ F = F₀)
            (hFop : isGenOperadMapToOperad (q ≫ r) F),
            exhibitsRelativeTensor r q F hFop.1 ↔
              IsCocartesianEdge q (eL ≫ F) ∧
              IsCocartesianEdge q (eR ≫ F) ∧
              ∃ (H : deltaOpU ⊗ (Δ[1] : SSet.{u}) ⟶ C)
                (barCone : simplicialJoin deltaOpU (Δ[0] : SSet.{u}) ⟶ Cm),
                isBarLift H ∧ isBarFactorization F H barCone ∧ IsColimitDiagram barCone

end HASpec
