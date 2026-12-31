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
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoin
  simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HASpec

namespace Ch04S04S02I014Helpers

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

def mkTensOneObj (c₀ c₁ : Fin 2) (h : c₀ ≤ c₁) : TensObj.{u} :=
  ⟨FinitePointed.obj 1, 1, ⟨(fun _ ↦ c₀, fun _ ↦ c₁), fun _ ↦ ⟨h, by omega⟩⟩⟩

def d1Map : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then 0 else 2,
    fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

def funSpaceVert {A B : SSet.{u}} (g : A ⟶ B) : ((ihom A).obj B) _⦋0⦌ :=
  SSet.yonedaEquiv (MonoidalClosed.curry (fst A (Δ[0] : SSet.{u}) ≫ g))

def delta1Vert (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.objMk (OrderHom.const _ i)

noncomputable def evalAt (B : SSet.{u}) (i : Fin 2) :
    (ihom (Δ[1] : SSet.{u})).obj B ⟶ B :=
  lift (SSet.const (delta1Vert i)) (𝟙 _) ≫
    MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj B))

noncomputable def isoPathSub (B : SSet.{u}) : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex :=
  HigherToposTheory.fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj B) fun w ↦
    let e : B _⦋1⦌ := SSet.yonedaEquiv
      (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (HomotopyCategory.objEquiv w)) ≫
        MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj B)))
    IsIso (HomotopyCategory.homMk (Edge.mk e rfl rfl))

noncomputable def pathTo (B : SSet.{u}) (b : B _⦋0⦌) : SSet.{u} :=
  pullback ((isoPathSub B).ι ≫ evalAt B 1) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)

noncomputable def pathToEv0 (B : SSet.{u}) (b : B _⦋0⦌) : pathTo B b ⟶ B :=
  pullback.fst _ _ ≫ (isoPathSub B).ι ≫ evalAt B 0

noncomputable def homotopyFiber {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌) : SSet.{u} :=
  pullback p (pathToEv0 B b)

noncomputable def homotopyFiberForget {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌) :
    homotopyFiber p b ⟶ E :=
  pullback.fst p (pathToEv0 B b)

noncomputable def homotopyFiberPath {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌) :
    homotopyFiber p b ⟶ (ihom (Δ[1] : SSet.{u})).obj B :=
  pullback.snd p (pathToEv0 B b) ≫
    pullback.fst ((isoPathSub B).ι ≫ evalAt B 1) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫
    (isoPathSub B).ι

/-- The comparison points from the global functor to the forgotten lift.
A single triangle on the product of the two endpoint categories composes
its projection (01) with the lift's output identifications (12). -/
def comparesOverEndpoints {Q X Z : SSet.{u}} (global lifted : Q ⟶ X)
    (proj : X ⟶ Z) (paths : Q ⟶ (ihom (Δ[1] : SSet.{u})).obj Z)
    (bottom : (Δ[1] : SSet.{u}) ⊗ Q ⟶ Z) : Prop :=
  ∃ d : (Δ[1] : SSet.{u}) ⟶ (ihom Q).obj X,
    d.app (op ⦋0⦌) (delta1Vert 0) = funSpaceVert global ∧
    d.app (op ⦋0⦌) (delta1Vert 1) = funSpaceVert lifted ∧
    IsIso (HomotopyCategory.homMk (Edge.mk (SSet.yonedaEquiv d) rfl rfl)) ∧
    ∃ h : (Δ[2] : SSet.{u}) ⊗ Q ⟶ Z,
      (stdSimplex.δ (2 : Fin 3) ▷ Q) ≫ h =
        (β_ (Δ[1] : SSet.{u}) Q).hom ≫ MonoidalClosed.uncurry d ≫ proj ∧
      (stdSimplex.δ (0 : Fin 3) ▷ Q) ≫ h = MonoidalClosed.uncurry paths ∧
      (stdSimplex.δ (1 : Fin 3) ▷ Q) ≫ h = bottom

/-- A square parametrized by the whole input Q. The first interval is
the given correspondence, the second the comparison. Its projection to
O stays fixed throughout the comparison. -/
def endpointSquare {Q X Y S C O : SSet.{u}} (q : C ⟶ O) (f : S ⟶ O)
    (γ : X ⊗ (Δ[1] : SSet.{u}) ⟶ S) (e : X ⟶ Y)
    (extension : S ⊗ Q ⟶ C) (transport : X ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (top : X ⊗ ((Δ[1] : SSet.{u}) ⊗ Q) ⟶ C)
    (bottom : Y ⊗ ((Δ[1] : SSet.{u}) ⊗ Q) ⟶ C) : Prop :=
  let I := (Δ[1] : SSet.{u})
  ∃ H : (X ⊗ I) ⊗ (I ⊗ Q) ⟶ C,
    H ≫ q = fst _ _ ≫ γ ≫ f ∧
    ((ι₀ : X ⟶ X ⊗ I) ▷ (I ⊗ Q)) ≫ H = top ∧
    ((ι₁ : X ⟶ X ⊗ I) ▷ (I ⊗ Q)) ≫ H = (e ▷ (I ⊗ Q)) ≫ bottom ∧
    ((X ⊗ I) ◁ lift (SSet.const (delta1Vert 0)) (𝟙 Q)) ≫ H = (γ ▷ Q) ≫ extension ∧
    ((X ⊗ I) ◁ lift (SSet.const (delta1Vert 1)) (𝟙 Q)) ≫ H = fst _ _ ≫ transport

def subIncl {X : SSet.{u}} {P Q : X.Subcomplex} (hPQ : ∀ n, P.obj n ≤ Q.obj n) :
    (P : SSet.{u}) ⟶ (Q : SSet.{u}) :=
  { app n := TypeCat.ofHom fun s ↦ ⟨s.1, hPQ n s.2⟩
    naturality _ _ _ := by ext; rfl }

end Ch04S04S02I014Helpers

open Ch04S04S02I014Helpers

/-- Higher Algebra, Proposition 4.4.2.14 (Sept 2017 edition, p. 579).

Let `K` be a simplicial set and let `q : C⊗ → O⊗` be a coCartesian fibration of ∞-operads
compatible with both `N(Δ)^op`-indexed colimits and `K`-indexed colimits (Definition 3.1.1.18).
Suppose we are given a map of generalized ∞-operads `f : Tens⊗_≻ → O⊗` and algebra objects
`A ∈ Alg_{Assoc₀/O}(C)`, `B ∈ Alg_{Assoc₁/O}(C)`, and `C₀ ∈ Alg_{Assoc₂/O}(C)`. Let
`A → A'` and `C₀ → C'` be `q`-coCartesian natural transformations over the canonical
correspondences `Assoc⊗ × Δ¹ → Tens⊗_≻` from `Assoc₀` to `Assoc_-` and from `Assoc₂` to
`Assoc_+`, so `A' ∈ Alg_{Assoc_- / O}(C)` and `C' ∈ Alg_{Assoc_+ / O}(C)`.

Then the relative tensor product defines a functor
`T : _A BMod_B(C_{m_{0,1}}) × _B BMod_{C₀}(C_{m_{1,2}}) → _{A'} BMod_{C'}(C_m)`
fitting up to homotopy into the restriction of the global relative tensor product functor
`Alg_{Tens_[2]/O}(C) → Alg_{Tens_[1]/O}(C)` (Definition 4.4.2.10), and `T` preserves `K`-indexed
colimits separately in each variable.

The comparison runs from the global tensor to the image of `T`. Its projection
followed by the output paths must agree with transport of the outer input paths,
via squares over the two specified base cylinders on the entire input product.

Source erratum note: On p. 579, Proposition 4.4.2.14 prints `_{A'} BMod_{B'}(C_m)`, which is a
typo for `_{A'} BMod_{C'}(C_m)` (compare the preceding sentence choosing `A → A'` and `C → C'`,
and Corollary 4.4.2.15). This specification states the corrected codomain `_{A'} BMod_{C'}(C_m)`. -/
def relativeTensorPreservesColimits : Prop :=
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
    let tensSub (v : Fin 2) (P : TensObj.{u} → Prop) : (tensFiber v).Subcomplex :=
      HigherToposTheory.fullSubcategory (tensFiber v) fun x ↦
        P (eObj ((tensFiberIncl v ≫ tensSuccToTens).app (op ⦋0⦌) (HomotopyCategory.objEquiv x) |>.obj 0))
    let assocSub (v : Fin 2) (c : ℕ) : (tensFiber v).Subcomplex :=
      tensSub v fun t ↦ ∀ i, (t.2.2.1.1 i).val = c ∧ (t.2.2.1.2 i).val = c
    let intervalSub (a b : ℕ) : (tensFiber 0).Subcomplex :=
      tensSub 0 fun t ↦ ∀ i, a ≤ (t.2.2.1.1 i).val ∧ (t.2.2.1.2 i).val ≤ b
    let isEndpointCorr (i : Fin 3) (j : Fin 2) (hi : d1Map.toOrderHom j = i)
        (γ : (assocSub 0 i.val : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ tensSucc) : Prop :=
      ι₀ ≫ γ = (assocSub 0 i.val).ι ≫ tensFiberIncl 0 ∧
      γ ≫ tensSuccToDelta1 = snd _ _ ∧
      γ ≫ tensSuccToFin = fst _ _ ≫ (assocSub 0 i.val).ι ≫ tensFiberIncl 0 ≫ tensSuccToFin ∧
      (∀ (x : (assocSub 0 i.val : SSet.{u}) _⦋0⦌) (x₀ : Tens),
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) ≫ (assocSub 0 i.val).ι ≫ tensFiberIncl 0 ≫ tensSuccToTens =
          (SSet.const (ComposableArrows.mk₀ x₀) : (Δ[0] : SSet.{u}) ⟶ _) →
        ∃ (x₁ : Tens) (f : x₀ ⟶ x₁)
          (h01 : (eObj x₀).1 = (eObj x₁).1)
          (hk0 : (eObj x₀).2.1 = 2) (hk1 : (eObj x₁).2.1 = 1),
          eObj x₁ = ⟨(eObj x₀).1, 1, ⟨(fun _ ↦ j, fun _ ↦ j), fun _ ↦ ⟨le_rfl, by omega⟩⟩⟩ ∧
          lift (SSet.const x) (𝟙 Δ[1]) ≫ γ ≫ tensSuccToTens = nerveEdge f ∧
          (eHom x₀ x₁ f).1.1.1 = eqToHom h01 ∧
          (∀ a b, (eHom x₀ x₁ f).1.1.2 a b ↔ a = b) ∧
          (eHom x₀ x₁ f).1.2 = eqToHom (congrArg SimplexCategory.mk hk1) ≫ d1Map ≫
            eqToHom (congrArg SimplexCategory.mk hk0).symm) ∧
      (∀ (e : (Δ[1] : SSet.{u}) ⟶ (assocSub 0 i.val : SSet.{u}))
        (x₀ y₀ : Tens) (f₀ : x₀ ⟶ y₀),
        e ≫ (assocSub 0 i.val).ι ≫ tensFiberIncl 0 ≫ tensSuccToTens = nerveEdge f₀ →
        ∃ (x₁ y₁ : Tens) (f₁ : x₁ ⟶ y₁)
          (h0 : (eObj x₁).1 = (eObj x₀).1) (h1 : (eObj y₁).1 = (eObj y₀).1),
          e ≫ ι₁ ≫ γ ≫ tensSuccToTens = nerveEdge f₁ ∧
          (eHom x₁ y₁ f₁).1.1.1 = eqToHom h0 ≫ (eHom x₀ y₀ f₀).1.1.1 ≫ eqToHom h1.symm ∧
          (∀ a b, (eHom x₁ y₁ f₁).1.1.2 a b ↔
            (eHom x₀ y₀ f₀).1.1.2 ⟨Fin.cast (congrArg FinitePointed.arity h0) a.down⟩
                                   ⟨Fin.cast (congrArg FinitePointed.arity h0) b.down⟩))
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
    ∀ (K O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
      isInfinityOperad O r → IsCocartesianFibration q → isInfinityOperad C (q ≫ r) →
      compatibleWithColimits r q deltaOpU → compatibleWithColimits r q K →
      ∀ (f : tensSucc ⟶ O), isGenOperadMapToOperad r f →
        let AlgOnSub {S : SSet.{u}} (ι : S ⟶ tensSucc) :
            (overMappingSpace (Over.mk (ι ≫ f)) (Over.mk q)).Subcomplex :=
          HigherToposTheory.fullSubcategory (overMappingSpace (Over.mk (ι ≫ f)) (Over.mk q)) fun w ↦
            isOperadMap (ι ≫ tensSuccToFin) (q ≫ r)
              (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv w)).left
        let AlgOn {S : SSet.{u}} (ι : S ⟶ tensSucc) : SSet.{u} := (AlgOnSub ι : SSet.{u})
        let AlgFiber (v : Fin 2) := AlgOn (tensFiberIncl v)
        let AlgAssoc (v : Fin 2) (c : ℕ) := AlgOn ((assocSub v c).ι ≫ tensFiberIncl v)
        let AlgPair (a b : ℕ) := AlgOn ((intervalSub a b).ι ≫ tensFiberIncl 0)
        let AlgLSub : (overMappingSpace (Over.mk f) (Over.mk q)).Subcomplex :=
          HigherToposTheory.fullSubcategory (overMappingSpace (Over.mk f) (Over.mk q)) fun w ↦
            let F := (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv w)).left
            ∃ hFop : isGenOperadMapToOperad (q ≫ r) F, exhibitsRelativeTensor r q F hFop.1
        let AlgL : SSet.{u} := (AlgLSub : SSet.{u})
        let resOver {S T : SSet.{u}} {ι : S ⟶ tensSucc} {j : T ⟶ tensSucc}
            (k : S ⟶ T) (hk : k ≫ j = ι) :
            overMappingSpace (Over.mk (j ≫ f)) (Over.mk q) ⟶
              overMappingSpace (Over.mk (ι ≫ f)) (Over.mk q) :=
          (HigherToposTheory.overMappingSpaceHomEquiv (Over.mk (ι ≫ f)) (Over.mk q) _).symm
            ⟨(k ▷ _) ≫ (HigherToposTheory.overMappingSpaceHomEquiv
                (Over.mk (j ≫ f)) (Over.mk q) _ (𝟙 _)).val,
              by
                have h := (HigherToposTheory.overMappingSpaceHomEquiv
                  (Over.mk (j ≫ f)) (Over.mk q) _ (𝟙 _)).property
                rw [Category.assoc, h, ← Category.assoc,
                  CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
                dsimp only [Over.mk_left, Over.mk_hom]
                rw [← Category.assoc k j f, hk]⟩
        let assocInPair (a b c : ℕ) (h1 : a ≤ c) (h2 : c ≤ b) :
            (assocSub 0 c : SSet.{u}) ⟶ (intervalSub a b : SSet.{u}) :=
          subIncl fun n s hs x i ↦
            ⟨by have := (hs x i).1; omega, by have := (hs x i).2; omega⟩
        let subInclComp (a b c : ℕ) (h1 : a ≤ c) (h2 : c ≤ b) :
            assocInPair a b c h1 h2 ≫ (intervalSub a b).ι ≫ tensFiberIncl 0 =
              (assocSub 0 c).ι ≫ tensFiberIncl 0 := by
          rw [← Category.assoc]; rfl
        ∀ (γL : (assocSub 0 0 : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ tensSucc)
          (γR : (assocSub 0 2 : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ tensSucc)
          (eL₀ : (assocSub 0 0 : SSet.{u}) ≅ (assocSub 1 0 : SSet.{u}))
          (eR₀ : (assocSub 0 2 : SSet.{u}) ≅ (assocSub 1 1 : SSet.{u})),
          isEndpointCorr 0 0 rfl γL → isEndpointCorr 2 1 rfl γR →
          eL₀.hom ≫ (assocSub 1 0).ι ≫ tensFiberIncl 1 = ι₁ ≫ γL →
          eR₀.hom ≫ (assocSub 1 1).ι ≫ tensFiberIncl 1 = ι₁ ≫ γR →
          ∀ (A : (AlgAssoc 0 0) _⦋0⦌) (B : (AlgAssoc 0 1) _⦋0⦌) (C₀ : (AlgAssoc 0 2) _⦋0⦌)
            (αA : (assocSub 0 0 : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C)
            (αC : (assocSub 0 2 : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C)
            (A' : (AlgAssoc 1 0) _⦋0⦌) (C' : (AlgAssoc 1 1) _⦋0⦌),
            ι₀ ≫ αA = (overMappingSpaceVertexEquiv _ _ A.1).left →
            ι₁ ≫ αA = eL₀.hom ≫ (overMappingSpaceVertexEquiv _ _ A'.1).left →
            αA ≫ q = γL ≫ f →
            (∀ x, IsCocartesianEdge q (lift (SSet.const x) (𝟙 Δ[1]) ≫ αA)) →
            ι₀ ≫ αC = (overMappingSpaceVertexEquiv _ _ C₀.1).left →
            ι₁ ≫ αC = eR₀.hom ≫ (overMappingSpaceVertexEquiv _ _ C'.1).left →
            αC ≫ q = γR ≫ f →
            (∀ x, IsCocartesianEdge q (lift (SSet.const x) (𝟙 Δ[1]) ≫ αC)) →
            ∀ (proj01 : AlgPair 0 1 ⟶ AlgAssoc 0 0 ⊗ AlgAssoc 0 1)
              (proj12 : AlgPair 1 2 ⟶ AlgAssoc 0 1 ⊗ AlgAssoc 0 2)
              (proj1 : AlgFiber 1 ⟶ AlgAssoc 1 0 ⊗ AlgAssoc 1 1)
              (rest01 : AlgFiber 0 ⟶ AlgPair 0 1)
              (rest12 : AlgFiber 0 ⟶ AlgPair 1 2)
              (res₀ : AlgL ⟶ AlgFiber 0)
              (res₁ : AlgL ⟶ AlgFiber 1)
              (s : AlgFiber 0 ⟶ AlgL),
              (proj01 ≫ fst _ _) ≫ (AlgOnSub ((assocSub 0 0).ι ≫ tensFiberIncl 0)).ι =
                (AlgOnSub ((intervalSub 0 1).ι ≫ tensFiberIncl 0)).ι ≫
                  resOver (assocInPair 0 1 0 le_rfl (by omega)) (subInclComp 0 1 0 le_rfl (by omega)) →
              (proj01 ≫ snd _ _) ≫ (AlgOnSub ((assocSub 0 1).ι ≫ tensFiberIncl 0)).ι =
                (AlgOnSub ((intervalSub 0 1).ι ≫ tensFiberIncl 0)).ι ≫
                  resOver (assocInPair 0 1 1 (by omega) le_rfl) (subInclComp 0 1 1 (by omega) le_rfl) →
              (proj12 ≫ fst _ _) ≫ (AlgOnSub ((assocSub 0 1).ι ≫ tensFiberIncl 0)).ι =
                (AlgOnSub ((intervalSub 1 2).ι ≫ tensFiberIncl 0)).ι ≫
                  resOver (assocInPair 1 2 1 le_rfl (by omega)) (subInclComp 1 2 1 le_rfl (by omega)) →
              (proj12 ≫ snd _ _) ≫ (AlgOnSub ((assocSub 0 2).ι ≫ tensFiberIncl 0)).ι =
                (AlgOnSub ((intervalSub 1 2).ι ≫ tensFiberIncl 0)).ι ≫
                  resOver (assocInPair 1 2 2 (by omega) le_rfl) (subInclComp 1 2 2 (by omega) le_rfl) →
              (proj1 ≫ fst _ _) ≫ (AlgOnSub ((assocSub 1 0).ι ≫ tensFiberIncl 1)).ι =
                (AlgOnSub (tensFiberIncl 1)).ι ≫ resOver (assocSub 1 0).ι rfl →
              (proj1 ≫ snd _ _) ≫ (AlgOnSub ((assocSub 1 1).ι ≫ tensFiberIncl 1)).ι =
                (AlgOnSub (tensFiberIncl 1)).ι ≫ resOver (assocSub 1 1).ι rfl →
              rest01 ≫ (AlgOnSub ((intervalSub 0 1).ι ≫ tensFiberIncl 0)).ι =
                (AlgOnSub (tensFiberIncl 0)).ι ≫ resOver (intervalSub 0 1).ι rfl →
              rest12 ≫ (AlgOnSub ((intervalSub 1 2).ι ≫ tensFiberIncl 0)).ι =
                (AlgOnSub (tensFiberIncl 0)).ι ≫ resOver (intervalSub 1 2).ι rfl →
              res₀ ≫ (AlgOnSub (tensFiberIncl 0)).ι =
                AlgLSub.ι ≫
                  (HigherToposTheory.overMappingSpaceHomEquiv
                    (Over.mk (tensFiberIncl 0 ≫ f)) (Over.mk q) _).symm
                    ⟨(tensFiberIncl 0 ▷ _) ≫ (HigherToposTheory.overMappingSpaceHomEquiv
                        (Over.mk f) (Over.mk q) _ (𝟙 _)).val,
                      by
                        have h := (HigherToposTheory.overMappingSpaceHomEquiv
                          (Over.mk f) (Over.mk q) _ (𝟙 _)).property
                        rw [Category.assoc, h, ← Category.assoc,
                          CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
                        rfl⟩ →
              res₁ ≫ (AlgOnSub (tensFiberIncl 1)).ι =
                AlgLSub.ι ≫
                  (HigherToposTheory.overMappingSpaceHomEquiv
                    (Over.mk (tensFiberIncl 1 ≫ f)) (Over.mk q) _).symm
                    ⟨(tensFiberIncl 1 ▷ _) ≫ (HigherToposTheory.overMappingSpaceHomEquiv
                        (Over.mk f) (Over.mk q) _ (𝟙 _)).val,
                      by
                        have h := (HigherToposTheory.overMappingSpaceHomEquiv
                          (Over.mk f) (Over.mk q) _ (𝟙 _)).property
                        rw [Category.assoc, h, ← Category.assoc,
                          CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
                        rfl⟩ →
              s ≫ res₀ = 𝟙 _ →
              let T_glob : AlgFiber 0 ⟶ AlgFiber 1 := s ≫ res₁
              let p01 : AlgAssoc 0 0 ⊗ (AlgAssoc 0 1 ⊗ AlgAssoc 0 2) ⟶
                  AlgAssoc 0 0 ⊗ AlgAssoc 0 1 :=
                lift (fst _ _) (snd _ _ ≫ fst _ _)
              let p12 : AlgAssoc 0 0 ⊗ (AlgAssoc 0 1 ⊗ AlgAssoc 0 2) ⟶
                  AlgAssoc 0 1 ⊗ AlgAssoc 0 2 :=
                snd _ _
              let proj0 : AlgFiber 0 ⟶ AlgAssoc 0 0 ⊗ (AlgAssoc 0 1 ⊗ AlgAssoc 0 2) :=
                lift (rest01 ≫ proj01 ≫ fst _ _) (rest12 ≫ proj12)
              let BModAB : SSet.{u} := homotopyFiber proj01 (A, B)
              let BModBC : SSet.{u} := homotopyFiber proj12 (B, C₀)
              let BModA'C' : SSet.{u} := homotopyFiber proj1 (A', C')
              let FibABC : SSet.{u} := homotopyFiber proj0 (A, (B, C₀))
              let isSplitFib (splitFib : FibABC ⟶ BModAB ⊗ BModBC) : Prop :=
                splitFib ≫ fst _ _ ≫ homotopyFiberForget proj01 (A, B) =
                  homotopyFiberForget proj0 (A, (B, C₀)) ≫ rest01 ∧
                splitFib ≫ snd _ _ ≫ homotopyFiberForget proj12 (B, C₀) =
                  homotopyFiberForget proj0 (A, (B, C₀)) ≫ rest12 ∧
                splitFib ≫ fst _ _ ≫ homotopyFiberPath proj01 (A, B) =
                  homotopyFiberPath proj0 (A, (B, C₀)) ≫ (ihom (Δ[1] : SSet.{u})).map p01 ∧
                splitFib ≫ snd _ _ ≫ homotopyFiberPath proj12 (B, C₀) =
                  homotopyFiberPath proj0 (A, (B, C₀)) ≫ (ihom (Δ[1] : SSet.{u})).map p12
              ∃ (splitFib : FibABC ⟶ BModAB ⊗ BModBC),
                isSplitFib splitFib ∧
                (∃ joinFib : BModAB ⊗ BModBC ⟶ FibABC,
                  Nonempty (HomotopyCategory.mk (funSpaceVert (joinFib ≫ splitFib)) ≅
                    HomotopyCategory.mk (funSpaceVert (𝟙 (BModAB ⊗ BModBC)))) ∧
                  Nonempty (HomotopyCategory.mk (funSpaceVert (splitFib ≫ joinFib)) ≅
                    HomotopyCategory.mk (funSpaceVert (𝟙 FibABC)))) ∧
                ∀ (joinFib : BModAB ⊗ BModBC ⟶ FibABC),
                  Nonempty (HomotopyCategory.mk (funSpaceVert (joinFib ≫ splitFib)) ≅
                    HomotopyCategory.mk (funSpaceVert (𝟙 (BModAB ⊗ BModBC)))) →
                  Nonempty (HomotopyCategory.mk (funSpaceVert (splitFib ≫ joinFib)) ≅
                    HomotopyCategory.mk (funSpaceVert (𝟙 FibABC))) →
                  let pairToAlg0 : BModAB ⊗ BModBC ⟶ AlgFiber 0 :=
                    joinFib ≫ homotopyFiberForget proj0 (A, (B, C₀))
                  let Q := BModAB ⊗ BModBC
                  let I := (Δ[1] : SSet.{u})
                  let extension : tensSucc ⊗ Q ⟶ C :=
                    (HigherToposTheory.overMappingSpaceHomEquiv (Over.mk f) (Over.mk q) Q
                      (pairToAlg0 ≫ s ≫ AlgLSub.ι)).val
                  let input := MonoidalClosed.uncurry
                    (joinFib ≫ homotopyFiberPath proj0 (A, (B, C₀)))
                  let evalAssoc (v : Fin 2) (c : ℕ) (p : I ⊗ Q ⟶ AlgAssoc v c) :
                      (assocSub v c : SSet.{u}) ⊗ (I ⊗ Q) ⟶ C :=
                    (HigherToposTheory.overMappingSpaceHomEquiv
                      (Over.mk (((assocSub v c).ι ≫ tensFiberIncl v) ≫ f)) (Over.mk q) (I ⊗ Q)
                      (p ≫ (AlgOnSub ((assocSub v c).ι ≫ tensFiberIncl v)).ι)).val
                  ∃ T : Q ⟶ BModA'C',
                    (∃ bottom : I ⊗ Q ⟶ AlgAssoc 1 0 ⊗ AlgAssoc 1 1,
                      comparesOverEndpoints (pairToAlg0 ≫ T_glob)
                        (T ≫ homotopyFiberForget proj1 (A', C')) proj1
                        (T ≫ homotopyFiberPath proj1 (A', C')) bottom ∧
                      endpointSquare q f γL eL₀.hom extension αA
                        (evalAssoc 0 0 (input ≫ fst _ _))
                        (evalAssoc 1 0 (bottom ≫ fst _ _)) ∧
                      endpointSquare q f γR eR₀.hom extension αC
                        (evalAssoc 0 2 (input ≫ snd _ _ ≫ snd _ _))
                        (evalAssoc 1 1 (bottom ≫ snd _ _))) ∧
                    ∀ (M : BModAB _⦋0⦌) (N : BModBC _⦋0⦌),
                      let sliceR : BModBC ⟶ BModAB ⊗ BModBC := lift (SSet.const M) (𝟙 BModBC)
                      let sliceL : BModAB ⟶ BModAB ⊗ BModBC := lift (𝟙 BModAB) (SSet.const N)
                      preservesColimitsOfShape K (sliceR ≫ T) ∧
                      preservesColimitsOfShape K (sliceL ≫ T)

end HASpec
