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

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory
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

/-- Higher Algebra, Definition 4.4.2.3 (Sept 2017 edition, p. 574).

Let `q : C⊗ → O⊗` be a fibration of ∞-operads and let `F : Tens⊗_≻ → C⊗` be a map of
generalized ∞-operads, where `Tens⊗_≻ = Tens⊗ ×_{N(Δ)^op} Δ¹` is the correspondence of
∞-operads from `Tens⊗_[2]` to `Tens⊗_[1] ≃ BM⊗` along `d¹ : [1] ≅ {0, 2} ↪ [2]`
(Notation 4.4.2.1). Its restriction `F | Tens⊗_[2]` determines a composable pair of bimodules
`(M, N)` and `F | Tens⊗_[1]` determines a bimodule `X`.

Source erratum note: Definition 4.4.2.3 prints "operadic `q`-colimit diagram" where the intended
condition is "operadic `q`-left Kan extension" (of `F | Tens⊗_[2]` along `Tens⊗_≻ → Δ¹`, in the
sense of Definition 3.1.2.2), as confirmed immediately by Proposition 4.4.2.5 (p. 575). This
specification encodes the operadic `q`-left Kan extension condition (`exhibitsRelativeTensor`)
and asserts its basic well-definedness properties:
1. Both restrictions `F | Tens⊗_[2]` and `F | Tens⊗_[1]` are maps of ∞-operads into `C⊗`.
2. `exhibitsRelativeTensor` is invariant under equivalence (isomorphism in the homotopy category)
   in `Fun_{O⊗}(Tens⊗_≻, C⊗)`.
3. Uniqueness up to equivalence: any two maps `F, F' : Tens⊗_≻ → C⊗` of generalized ∞-operads
   over the same `f : Tens⊗_≻ → O⊗` with the same restriction `F | Tens⊗_[2] = F' | Tens⊗_[2]`
   that both satisfy `exhibitsRelativeTensor` are equivalent in `Fun_{O⊗}(Tens⊗_≻, C⊗)`.

Implementation notes:
- `Assoc⊗` is Definition 4.1.1.3; `Tens⊗` is Definition 4.4.1.1, characterized up to unique
  isomorphism by quantifying over any small category `Tens` with bijections to `TensObj` and
  `TensHom` matching the prescribed identity and lexicographic composition law. For an empty
  fiber `α⁻¹{j} = ∅` in `Tens⊗`, we require `λ(c'_-(j)) = λ(c'_+(j))`, which ensures closure
  under composition while matching `BM⊗` (`λ = id`) and degenerate maps such as `s₀ : [1] → [0]`.
- `O⊗_act` is the wide subcomplex of simplices all of whose edges lie over active maps in `Fin∗`
  (Notation 3.1.1.1). `isWeakOperadicColimit` pulls back the relative undercategory comparison
  to vertices over `⟨1⟩` (`C_{p/} → C_{p₀/} ×_{O_{qp₀/}} O_{qp/}`, Definition 3.1.1.2).
- `isOperadicColimit` tests `isWeakOperadicColimit` after composing with `• ⊕ Y` for every
  `Y ∈ C⊗` (Remark 2.2.4.6), characterized via inert natural projections to `id` and `const Y`
  covering `α ⊕ id` on active edges. -/
def relativeTensorProduct : Prop :=
  -- Finite pointed set helpers (Fin∗)
  let nerveEdge {A : Type u} [SmallCategory A] {x y : A} (f : x ⟶ y) :
      (Δ[1] : SSet.{u}) ⟶ nerve A :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin M.arity), ∃ j : ULift.{u} (Fin N.arity), f.toFun (some i) = some j
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let ι₁ (M N : FinitePointed.{u}) : FinitePointed.obj (M.arity + N.arity) ⟶ M :=
    ⟨fun x ↦ x.bind fun k ↦ if h : k.down.val < M.arity then some ⟨⟨k.down.val, h⟩⟩ else none, rfl⟩
  let ι₂ (M N : FinitePointed.{u}) : FinitePointed.obj (M.arity + N.arity) ⟶ N :=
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
  -- Fiberwise linear orders for Assoc⊗ (Definition 4.1.1.3)
  let isFiberwiseOrder {M N : FinitePointed.{u}} (α : M ⟶ N)
      (le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop) : Prop :=
    (∀ a b, le a b → ∃ j, α.toFun (some a) = some j ∧ α.toFun (some b) = some j) ∧
    (∀ a j, α.toFun (some a) = some j → le a a) ∧
    (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b → le b a → a = b) ∧
    ∀ a b j, α.toFun (some a) = some j → α.toFun (some b) = some j → le a b ∨ le b a
  -- Tens⊗ data (Definition 4.4.1.1)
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
  -- ∞-operad predicates (Definitions 2.1.1.10, 2.1.2.3, 2.1.2.7, 2.1.2.10)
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
  -- Active subcomplex X_act and fiber over ⟨1⟩ (Notation 3.1.1.1, Definition 3.1.1.2)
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
  -- Weak operadic q-colimit diagram (Definition 3.1.1.2)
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
  -- Right addition • ⊕ Y on C⊗_act (Remark 2.2.4.6)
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
        e₁ ≫ pX = nerveEdge (ι₁ M N) ∧ IsCocartesianEdge pX e₁ ∧
        e₂ ≫ pX = nerveEdge (ι₂ M N) ∧ IsCocartesianEdge pX e₂) ∧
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
  -- Quantify over the canonical category Tens⊗ determined by TensObj/TensHom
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
    -- Tens⊗_≻ = Tens⊗ ×_{N(Δ)^op} Δ¹ (Notation 4.4.2.1)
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
      (pullback.lift
        (SSet.const v)
        (SSet.const (delta1Vertex 1))
        (by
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
            have hθ : θ = z := by
              ext i
              exact congrArg Fin.val (Fin.eq_zero _)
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
      isInfinityOperad O r → isInfinityOperad C (q ≫ r) → isOperadFibration (q ≫ r) r q →
      ∀ (f : tensSucc ⟶ O) (F : tensSucc ⟶ C) (hFq : F ≫ q = f)
        (hFop : isGenOperadMapToOperad (q ≫ r) F),
        let hF : F ≫ q ≫ r = tensSuccToFin := hFop.1
        -- (1) Restrictions to Tens⊗_[2] and Tens⊗_[1] are maps of ∞-operads
        isOperadMap (tensFiberIncl 0 ≫ tensSuccToFin) (q ≫ r) (tensFiberIncl 0 ≫ F) ∧
        isOperadMap (tensFiberIncl 1 ≫ tensSuccToFin) (q ≫ r) (tensFiberIncl 1 ≫ F) ∧
        -- (2) Invariance under equivalence in Fun_{O⊗}(Tens⊗_≻, C⊗)
        (∀ (F' : tensSucc ⟶ C) (hF'q : F' ≫ q = f) (hF'op : isGenOperadMapToOperad (q ≫ r) F'),
          let vF : (overMappingSpace (Over.mk f) (Over.mk q)) _⦋0⦌ :=
            (overMappingSpaceVertexEquiv (Over.mk f) (Over.mk q)).symm (Over.homMk F hFq)
          let vF' : (overMappingSpace (Over.mk f) (Over.mk q)) _⦋0⦌ :=
            (overMappingSpaceVertexEquiv (Over.mk f) (Over.mk q)).symm (Over.homMk F' hF'q)
          Nonempty (HomotopyCategory.mk vF ≅ HomotopyCategory.mk vF') →
          (exhibitsRelativeTensor r q F hF ↔ exhibitsRelativeTensor r q F' hF'op.1)) ∧
        -- (3) Uniqueness up to equivalence over O⊗ for fixed F | Tens⊗_[2]
        (∀ (F' : tensSucc ⟶ C) (hF'q : F' ≫ q = f) (hF'op : isGenOperadMapToOperad (q ≫ r) F'),
          tensFiberIncl 0 ≫ F = tensFiberIncl 0 ≫ F' →
          exhibitsRelativeTensor r q F hF →
          exhibitsRelativeTensor r q F' hF'op.1 →
          let vF : (overMappingSpace (Over.mk f) (Over.mk q)) _⦋0⦌ :=
            (overMappingSpaceVertexEquiv (Over.mk f) (Over.mk q)).symm (Over.homMk F hFq)
          let vF' : (overMappingSpace (Over.mk f) (Over.mk q)) _⦋0⦌ :=
            (overMappingSpaceVertexEquiv (Over.mk f) (Over.mk q)).symm (Over.homMk F' hF'q)
          Nonempty (HomotopyCategory.mk vF ≅ HomotopyCategory.mk vF'))

end HASpec
