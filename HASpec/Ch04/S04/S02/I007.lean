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
public import LeanFormalizations.Quasicategories.WeakContractibility

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory
  overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsWeaklyContractible
  nerveJoinIso rightMappingSpace rightMappingSpacePostcompose
  rightMappingSpaceVertexEquiv simplicialJoin simplicialJoinBifunctor simplicialJoinInl
  simplicialJoinInr)
open scoped CategoryTheory.Join CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HASpec

/-- Higher Algebra, Construction 4.4.2.7 (Sept 2017 edition, p. 576): The two-sided bar
construction `Bar_B(M, N)_•`.

Let `q : C⊗ → O⊗` be a coCartesian fibration of ∞-operads, let `f : Tens⊗_≻ → O⊗` be a map of
generalized ∞-operads, and let `F₀ : Tens⊗_[2] → C⊗` be a map of ∞-operads over
`f | Tens⊗_[2]`, corresponding to composable bimodules `M ∈ _A BMod_B(C)` and `N ∈ _B BMod_C(C)`.
The extension `U_+ : N(Δ_+)^op → Tens⊗_≻` determines a natural transformation `β : U → U'` in
`Fun(N(Δ)^op, Tens⊗_≻)`, where `U' : N(Δ)^op → Tens⊗_[1] ⊆ Tens⊗_≻` is constant at `m`.

Then:
1. The natural transformation `f ∘ β : f ∘ U → f ∘ U'` admits a lift to a `q`-coCartesian
   natural transformation `H : F₀ ∘ U → X_•` in `Fun(N(Δ)^op, C⊗)`, whose target
   `X_• = Bar_B(M, N)_•` factors through the fiber `C_m = C⊗ ×_{O⊗} {f(m)}`.
2. The space of such `q`-coCartesian lifts `H` (the full subcomplex of the fiber of
   `ev₀ : Fun_{O⊗}(N(Δ)^op × Δ¹, C⊗) → Fun_{O⊗}(N(Δ)^op, C⊗)` over `F₀ ∘ U` spanned by
   `q`-coCartesian natural transformations lifting `f ∘ β`) is weakly contractible, so
   `Bar_B(M, N)_•` is well-defined up to a contractible space of choices.

Implementation notes:
- `β : N(Δ^op) ⊗ Δ¹ → Tens⊗_≻` is the map induced by `U_+` via the canonical projection
  `N(Δ^op) ⊗ Δ¹ → N(Δ^op) ⋆ Δ⁰` taking `(x, 0) ↦ x` and `(x, 1) ↦ ∞` (on nerves,
  `AsSmall SimplexCategoryᵒᵖ × Fin 2 ⥤ WithTerminal (AsSmall SimplexCategoryᵒᵖ)`).
- `Tens⊗`, `Cut`, `u`, and `u_+` follow the exact conventions of Definitions 4.4.2.3 and
  Proposition 4.4.2.5. -/
def twoSidedBarConstruction : Prop :=
  let nerveEdge {A : Type u} [SmallCategory A] {x y : A} (f : x ⟶ y) :
      (Δ[1] : SSet.{u}) ⟶ nerve A :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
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
  let mkTensObj (S : FinitePointed.{u}) (k : ℕ)
      (c₀ c₁ : ULift.{u} (Fin S.arity) → Fin (k + 1))
      (h : ∀ i, c₀ i ≤ c₁ i ∧ (c₁ i).val ≤ (c₀ i).val + 1) : TensObj :=
    ⟨S, k, ⟨(c₀, c₁), h⟩⟩
  let mkTensOneObj (c₀ c₁ : Fin 2) (h : c₀ ≤ c₁) : TensObj :=
    mkTensObj (FinitePointed.obj 1) 1 (fun _ ↦ c₀) (fun _ ↦ c₁) (fun _ ↦ ⟨h, by omega⟩)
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
    let nerveProdIso (A B : Type u) [Category.{u} A] [Category.{u} B] :
        nerve (A × B) ≅ nerve A ⊗ nerve B :=
      NatIso.ofComponents (fun d ↦ Equiv.toIso
        { toFun := fun F ↦ (F ⋙ CategoryTheory.Prod.fst A B, F ⋙ CategoryTheory.Prod.snd A B)
          invFun := fun ⟨F₁, F₂⟩ ↦ Functor.prod' F₁ F₂
          left_inv := fun F ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)
          right_inv := fun ⟨F₁, F₂⟩ ↦ Prod.ext
            (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl))
            (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)) })
        (fun _ ↦ by ext F; exact Prod.ext rfl rfl)
    -- Cone projection N(Δ^op) × Δ¹ → N(Δ^op) ⋆ Δ⁰
    let star : ULift.{u} (Fin 1) := ⟨0⟩
    let coneF : AsSmall.{u} SimplexCategoryᵒᵖ × ULift.{u} (Fin 2) ⥤
        AsSmall.{u} SimplexCategoryᵒᵖ ⋆ ULift.{u} (Fin 1) :=
      { obj
          | ⟨x, ⟨⟨0, _⟩⟩⟩ => Join.left x
          | ⟨_, ⟨⟨1, _⟩⟩⟩ => Join.right star
        map {p q} f :=
          match p, q, f with
          | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, f => (Join.inclLeft _ _).map f.1
          | ⟨x, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _ => Join.edge x star
          | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, f =>
            absurd (show (1 : ℕ) ≤ 0 from f.2.le) (by omega)
          | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _ => 𝟙 (Join.right star)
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
            absurd (show (1 : ℕ) ≤ 0 from g.2.le) (by omega) }
    let coneProj : deltaOpU ⊗ (Δ[1] : SSet.{u}) ⟶ simplicialJoin deltaOpU (Δ[0] : SSet.{u}) :=
      (𝟙 deltaOpU ⊗ₘ (SSet.stdSimplex.isoNerve.{u} 1).hom) ≫
        (nerveProdIso _ _).inv ≫
        nerveMap coneF ≫
        (nerveJoinIso _ _).hom ≫
        simplicialJoinBifunctor.map (𝟙 deltaOpU ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).inv)
    let homEq {a b : TensObj} {x y : Tens} (hx : eObj x = a) (hy : eObj y = b) (f : x ⟶ y)
        (α : a.1 ⟶ b.1) (le : ULift.{u} (Fin a.1.arity) → ULift.{u} (Fin a.1.arity) → Prop)
        (lam : (⦋b.2.1⦌ : SimplexCategory) ⟶ ⦋a.2.1⦌) : Prop :=
      let p := (eHom x y f).1
      p.1.1 = eqToHom (congrArg Sigma.fst hx) ≫ α ≫ eqToHom (congrArg Sigma.fst hy).symm ∧
      (∀ i j, p.1.2 i j ↔ le ⟨Fin.cast (congrArg (fun t : TensObj ↦ t.1.arity) hx) i.down⟩
                              ⟨Fin.cast (congrArg (fun t : TensObj ↦ t.1.arity) hx) j.down⟩) ∧
      p.2 = eqToHom (congrArg (fun t : TensObj ↦ ⦋t.2.1⦌) hy) ≫ lam ≫
        eqToHom (congrArg (fun t : TensObj ↦ ⦋t.2.1⦌) hx).symm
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
      ∀ (f : tensSucc ⟶ O) (F₀ : tensFiber 0 ⟶ C)
        (hF₀q : F₀ ≫ q = tensFiberIncl 0 ≫ f),
        isGenOperadMapToOperad r f →
        isOperadMap (tensFiberIncl 0 ≫ tensSuccToFin) (q ≫ r) F₀ →
        ∀ (U : deltaOpU ⟶ tensFiber 0)
          (UPlus : simplicialJoin deltaOpU (Δ[0] : SSet.{u}) ⟶ tensSucc),
          isBarU U → ∀ (hUPlus : isBarUPlus U UPlus),
          let β : deltaOpU ⊗ (Δ[1] : SSet.{u}) ⟶ tensSucc := coneProj ≫ UPlus
          let mVertex : O _⦋0⦌ := f.app (op ⦋0⦌) (tensOneVertex 0 1 (by decide))
          let Cm : SSet.{u} := pullback q (SSet.const mVertex : (Δ[0] : SSet.{u}) ⟶ O)
          let isBarLift (H : deltaOpU ⊗ (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
            ι₀ ≫ H = U ≫ F₀ ∧ H ≫ q = β ≫ f ∧
            ∀ x : deltaOpU _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)
          let overH := overMappingSpace (Over.mk (β ≫ f)) (Over.mk q)
          let overU := overMappingSpace (Over.mk (U ≫ F₀ ≫ q)) (Over.mk q)
          let ι₀Cone : ι₀ ≫ β = U ≫ tensFiberIncl 0 := by
            have hcone : ι₀ ≫ coneProj = simplicialJoinInl deltaOpU (Δ[0] : SSet.{u}) := by
              have hstep1 : ι₀ ≫ (𝟙 deltaOpU ⊗ₘ (SSet.stdSimplex.isoNerve.{u} 1).hom) ≫
                  (nerveProdIso _ _).inv ≫ nerveMap coneF =
                  nerveMap (Join.inclLeft (AsSmall.{u} SimplexCategoryᵒᵖ) (ULift.{u} (Fin 1))) := by
                ext d x
                refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
                simp [coneF, Join.inclLeft, nerveProdIso]
                erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
                rfl
              have hstep2 :
                  nerveMap (Join.inclLeft (AsSmall.{u} SimplexCategoryᵒᵖ) (ULift.{u} (Fin 1))) ≫
                    (nerveJoinIso _ _).hom =
                  simplicialJoinInl deltaOpU (nerve (ULift.{u} (Fin 1))) := by
                rw [← LeanFormalizations.Quasicategories.nerveJoinIso_inl, Category.assoc,
                  Iso.inv_hom_id, Category.comp_id]
              have hstep3 :
                  simplicialJoinInl deltaOpU (nerve (ULift.{u} (Fin 1))) ≫
                    simplicialJoinBifunctor.map (𝟙 deltaOpU ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).inv) =
                  simplicialJoinInl deltaOpU (Δ[0] : SSet.{u}) := by
                rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
              dsimp only [coneProj]
              simp only [← Category.assoc]
              rw [show (((ι₀ ≫ (𝟙 deltaOpU ⊗ₘ (SSet.stdSimplex.isoNerve.{u} 1).hom)) ≫
                  (nerveProdIso _ _).inv) ≫ nerveMap coneF) =
                nerveMap (Join.inclLeft (AsSmall.{u} SimplexCategoryᵒᵖ) (ULift.{u} (Fin 1)))
                from by simpa only [Category.assoc] using hstep1]
              rw [hstep2, hstep3]
            dsimp only [β]
            rw [← Category.assoc, hcone]
            exact hUPlus.1
          let ev₀ : overH ⟶ overU :=
            (HigherToposTheory.overMappingSpaceHomEquiv
              (Over.mk (U ≫ F₀ ≫ q)) (Over.mk q) overH).symm
              ⟨(ι₀ ▷ overH) ≫
                  (HigherToposTheory.overMappingSpaceHomEquiv
                    (Over.mk (β ≫ f)) (Over.mk q) overH (𝟙 overH)).val,
                by
                  have h := (HigherToposTheory.overMappingSpaceHomEquiv
                    (Over.mk (β ≫ f)) (Over.mk q) overH (𝟙 overH)).property
                  rw [Category.assoc, h, ← Category.assoc]
                  change ((ι₀ ▷ overH) ≫ fst _ _) ≫ (β ≫ f) = _
                  rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
                    ← Category.assoc ι₀ β f, ι₀Cone, Category.assoc, ← hF₀q, Category.assoc]
                  rfl⟩
          let uF₀Vert : overU _⦋0⦌ :=
            (overMappingSpaceVertexEquiv (Over.mk (U ≫ F₀ ≫ q)) (Over.mk q)).symm
              (Over.homMk (U ≫ F₀) rfl)
          let fiberH : SSet.{u} := pullback ev₀ (SSet.const uF₀Vert : (Δ[0] : SSet.{u}) ⟶ overU)
          let liftSpace : fiberH.Subcomplex :=
            fullSubcategory fiberH fun v ↦
              isBarLift (overMappingSpaceVertexEquiv _ _
                ((pullback.fst ev₀ (SSet.const uF₀Vert)).app (op ⦋0⦌) (HomotopyCategory.objEquiv v))).left
          (∃ (H : deltaOpU ⊗ (Δ[1] : SSet.{u}) ⟶ C) (bar : deltaOpU ⟶ Cm),
            isBarLift H ∧ bar ≫ pullback.fst _ _ = ι₁ ≫ H) ∧
          IsWeaklyContractible (liftSpace : SSet.{u})

end HASpec
