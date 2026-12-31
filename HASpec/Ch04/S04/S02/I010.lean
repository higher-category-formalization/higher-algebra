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

/-- Higher Algebra, Definition 4.4.2.10 (Sept 2017 edition, p. 577): The relative tensor
product functor.

Let `q : C⊗ → O⊗` be a coCartesian fibration of ∞-operads compatible with `N(Δ)^op`-indexed
colimits, and let `f : Tens⊗_≻ → O⊗` be a map of generalized ∞-operads. Let
`Alg^L_{Tens_≻/O}(C) ⊆ Alg_{Tens_≻/O}(C)` denote the full subcategory spanned by the operadic
`q`-left Kan extensions of their restrictions to `Tens⊗_[2]`.

This specification asserts that the restriction functor
`res₀ : Alg^L_{Tens_≻/O}(C) → Alg_{Tens_[2]/O}(C)` is a trivial Kan fibration, and therefore
admits a section `s` whose composition with restriction to `Tens⊗_[1]` yields a functor
`T : Alg_{Tens_[2]/O}(C) → Alg_{Tens_[1]/O}(C)` carrying every composable pair `(M, N)` to a
relative tensor product `M ⊗_B N` exhibited by `s(M, N)`. Moreover, `T` is unique up to
equivalence in `Fun(Alg_{Tens_[2]/O}(C), Alg_{Tens_[1]/O}(C))`. -/
def relativeTensorFunctor : Prop :=
  let nerveEdge {A : Type u} [SmallCategory A] {x y : A} (f : x ⟶ y) :
      (Δ[1] : SSet.{u}) ⟶ nerve A :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin M.arity), ∃ j : ULift.{u} (Fin N.arity), f.toFun (some i) = some j
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let βN (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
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
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let isSum {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)
  let induced {X O : SSet.{u}} (p : X ⟶ O) {T T' : O _⦋0⦌} (g : Edge T T')
      (F : fiber p T ⟶ fiber p T') : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p T ∧ ι₁ ≫ H = F ≫ inc p T' ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isTensor {X O : SSet.{u}} (p : X ⟶ O) {N : FinitePointed.{u}}
      {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∃ (F : ∀ i, fiber p T ⟶ fiber p (T' i)) (L : fiber p T ⟶ fiber p U),
      (∀ i, induced p (g i) (F i)) ∧ induced p f L ∧
      ∃ α : SSet.Homotopy (Pi.lift F ≫ G) L,
        ∀ c, IsIso (HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy c))
  let admitsColimitsOfShape (K D : SSet.{u}) : Prop :=
    ∀ d : K ⟶ D, ∃ p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D,
      simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ p = d ∧ IsColimitDiagram p
  let preservesColimitsOfShape (K : SSet.{u}) {D E : SSet.{u}} (F : D ⟶ E) : Prop :=
    ∀ p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D, IsColimitDiagram p → IsColimitDiagram (p ≫ F)
  let compatibleWithColimits {C O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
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
  let mkTensOneObj (c₀ c₁ : Fin 2) (h : c₀ ≤ c₁) : TensObj :=
    ⟨FinitePointed.obj 1, 1, ⟨(fun _ ↦ c₀, fun _ ↦ c₁), fun _ ↦ ⟨h, by omega⟩⟩⟩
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
    ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
      isInfinityOperad O r → IsCocartesianFibration q → isInfinityOperad C (q ≫ r) →
      compatibleWithColimits r q deltaOpU →
      ∀ (f : tensSucc ⟶ O), isGenOperadMapToOperad r f →
        let AlgFiber (v : Fin 2) : SSet.{u} :=
          (fullSubcategory (overMappingSpace (Over.mk (tensFiberIncl v ≫ f)) (Over.mk q)) fun w ↦
            isOperadMap (tensFiberIncl v ≫ tensSuccToFin) (q ≫ r)
              (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv w)).left : SSet.{u})
        let AlgL : SSet.{u} :=
          (fullSubcategory (overMappingSpace (Over.mk f) (Over.mk q)) fun w ↦
            let F := (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv w)).left
            ∃ hFop : isGenOperadMapToOperad (q ≫ r) F, exhibitsRelativeTensor r q F hFop.1 : SSet.{u})
        let resOver (v : Fin 2) :
            overMappingSpace (Over.mk f) (Over.mk q) ⟶
              overMappingSpace (Over.mk (tensFiberIncl v ≫ f)) (Over.mk q) :=
          (HigherToposTheory.overMappingSpaceHomEquiv
            (Over.mk (tensFiberIncl v ≫ f)) (Over.mk q) _).symm
            ⟨(tensFiberIncl v ▷ _) ≫
                (HigherToposTheory.overMappingSpaceHomEquiv
                  (Over.mk f) (Over.mk q) _ (𝟙 _)).val,
              by
                have h := (HigherToposTheory.overMappingSpaceHomEquiv
                  (Over.mk f) (Over.mk q) _ (𝟙 _)).property
                rw [Category.assoc, h, ← Category.assoc]
                rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
                rfl⟩
        let funSpaceVert {A B : SSet.{u}} (g : A ⟶ B) : ((ihom A).obj B) _⦋0⦌ :=
          SSet.yonedaEquiv (MonoidalClosed.curry (fst A (Δ[0] : SSet.{u}) ≫ g))
        ∃ (res₀ : AlgL ⟶ AlgFiber 0) (res₁ : AlgL ⟶ AlgFiber 1),
          res₀ ≫ (HigherToposTheory.fullSubcategory _ _).ι =
            (HigherToposTheory.fullSubcategory _ _).ι ≫ resOver 0 ∧
          res₁ ≫ (HigherToposTheory.fullSubcategory _ _).ι =
            (HigherToposTheory.fullSubcategory _ _).ι ≫ resOver 1 ∧
          trivialKanFibrations res₀ ∧
          ∀ (s s' : AlgFiber 0 ⟶ AlgL), s ≫ res₀ = 𝟙 _ → s' ≫ res₀ = 𝟙 _ →
            let T : AlgFiber 0 ⟶ AlgFiber 1 := s ≫ res₁
            let T' : AlgFiber 0 ⟶ AlgFiber 1 := s' ≫ res₁
            Nonempty (HomotopyCategory.mk (funSpaceVert T) ≅
              HomotopyCategory.mk (funSpaceVert T'))

end HASpec
