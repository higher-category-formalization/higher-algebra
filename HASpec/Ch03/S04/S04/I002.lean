module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter6.SlicePresentability
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  IsEquivalenceEdge IsHomotopyPushout IsPresentableQuasicategory fullSubcategory
  kanQuillenModelCategory nerveEdge simplicialJoinStdIso simplicialRightCone
  simplicialRightConeDiagram simplicialUndercategory simplicialUndercategoryChange
  simplicialUndercategoryVertexEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u v

namespace HASpec

/-- Higher Algebra, Theorem 3.4.4.2 (p. 435). Let `O^⊗` be a small coherent ∞-operad, let
`q : C^⊗ ⟶ O^⊗` be a presentable `O`-monoidal ∞-category (Definition 3.4.4.1), and let
`A ∈ Alg_{/O}(C)` be an `O`-algebra object of `C`. Then the induced projection
`ψ : Mod^O_A(C)^⊗ ⟶ O^⊗` exhibits `Mod^O_A(C)^⊗` as a presentable `O`-monoidal ∞-category.

Here `u` is the smallness universe (`FunctorToTypes.Small.{u} O` and
`IsPresentableQuasicategory.{u, v}`) and `v` is the ambient universe of the simplicial sets.
Coherence (`isCoherentOperad`) is Definition 3.3.1.9:
1. `O^⊗` is unital (Definition 2.3.1.1: `Mul_O(∅, X)` is contractible for all `X ∈ O_{⟨1⟩}`).
2. The underlying ∞-category `O = O^⊗_{⟨1⟩}` is a Kan complex.
3. For every 2-simplex `τ : Δ[2] ⟶ O^⊗` whose edges are active and its degenerate 3-simplex
   `σ = s₁(τ) : Δ[3] ⟶ O^⊗`, the restriction square
   `Ext(σ, {0,1}) → Ext(σ|_{0,1,3}, {0,1})` over `Ext(σ|_{0,2,3}, {0}) → Ext(σ|_{0,3}, {0})`
   is a homotopy pushout square in the Kan–Quillen model structure (`kanQuillenModelCategory`).

The ∞-operad of `A`-modules `(M, ψ : M ⟶ O^⊗)` is characterized (uniquely up to unique
isomorphism over `O^⊗`) by its universal property `isModOperad` from Construction 3.3.3.1,
Notation 3.3.3.2, Remark 3.3.3.6, and Definition 3.3.3.8: `KO ⊆ Fun(Δ[1], O^⊗)` is the full
subcategory of semi-inert morphisms (Definition 3.3.1.1), `K0O ⊆ KO` is the full subcategory of
null morphisms, and for every simplicial set `K`, maps `f : K ⟶ M` over `σ : K ⟶ O^⊗` correspond
naturally and bijectively to maps `F : K ×_{O^⊗} KO ⟶ C^⊗` lying over `e₁ : KO ⟶ O^⊗`, agreeing
with `e₁ ≫ A` on `K ×_{O^⊗} K0O`, and sending inert edges of `{k} ×_{O^⊗} KO` to inert edges of
`C^⊗` for every vertex `k` of `K`. The theorem asserts both that such a representing `(M, ψ)`
exists and that every such `(M, ψ)` is a quasicategory exhibiting a presentable `O`-monoidal
∞-category. -/
def presentableModuleCategory : Prop :=
  let inert {M N : FinitePointed.{v}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{v} (Fin N.arity), ∃! x : Option (ULift.{v} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{v}} (f : M ⟶ N) : Prop :=
    ∀ x : ULift.{v} (Fin M.arity), f.toFun (some x) ≠ none
  let semiInertFin {M N : FinitePointed.{v}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{v} (Fin N.arity), ∀ x y : Option (ULift.{v} (Fin M.arity)),
      f.toFun x = some i → f.toFun y = some i → x = y
  let nullFin {M N : FinitePointed.{v}} (f : M ⟶ N) : Prop :=
    ∀ x : Option (ULift.{v} (Fin M.arity)), f.toFun x = none
  let ρ (N : FinitePointed.{v}) (i : ULift.{v} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{v}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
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
  let semiInertEdge {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v})
      (e : (Δ[1] : SSet.{v}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{v}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ semiInertFin f) ∧
    ∀ τ : (Δ[2] : SSet.{v}) ⟶ X,
      stdSimplex.δ (2 : Fin 3) ≫ τ = e →
      inertEdge p (stdSimplex.δ (0 : Fin 3) ≫ τ) →
      (∃ (M' N' : FinitePointed.{v}) (γ : M' ⟶ N'),
        (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ p = nerveEdge γ ∧ inert γ) →
      inertEdge p (stdSimplex.δ (1 : Fin 3) ≫ τ)
  let nullEdge {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v})
      (e : (Δ[1] : SSet.{v}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{v}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ nullFin f
  let isOperadMap {X Y : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v})
      (q : Y ⟶ FinitePointed.nerve.{v}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{v}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadCocartesianFibration {X O : SSet.{v}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{v}) (q : X ⟶ O) : Prop :=
    IsCocartesianFibration q ∧ isInfinityOperad X (q ≫ r)
  let fiber {X S : SSet.{v}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{v} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{v}) ⟶ S)
  let inc {X S : SSet.{v}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let zeroObj : FinitePointed.nerve.{v} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 0)
  let oneObj : FinitePointed.nerve.{v} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let isUnital {O : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v}) : Prop :=
    ∀ z x : O _⦋0⦌, r.app (op ⦋0⦌) z = zeroObj → r.app (op ⦋0⦌) x = oneObj →
      let mapNull : (rightMappingSpace z x).Subcomplex :=
        { obj n := {s | ∀ v' : ⦋0⦌ ⟶ n.unop,
            r.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv z x
              ((rightMappingSpace z x).map v'.op s)).edge =
              ComposableArrows.mk₁ (β (FinitePointed.obj 0))}
          map g s hs v' := by simpa using hs (v' ≫ g.unop) }
      HasSimplicialHomotopyInverse
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (mapNull : SSet.{v}) ⟶ Δ[0])
  let isSingleAdd {O : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v})
      (g : (Δ[1] : SSet.{v}) ⟶ O) (a : ℕ) : Prop :=
    semiInertEdge r g ∧
    ∃ (M N : FinitePointed.{v}) (α : M ⟶ N),
      g ≫ r = nerveEdge α ∧ active α ∧ N.arity = M.arity + 1 ∧
      ∃ ha : a < N.arity, ∀ x : Option (ULift.{v} (Fin M.arity)), α.toFun x ≠ some ⟨⟨a, ha⟩⟩
  let extPred {O : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v}) {n : ℕ}
      (σ : (Δ[n] : SSet.{v}) ⟶ O) (S : Fin (n + 1) → Prop)
      (u : (simplicialUndercategory
        (SSet.const (functionSpaceVertexEquiv (Δ[n] : SSet.{v}) O σ) :
          (Δ[0] : SSet.{v}) ⟶ (ihom (Δ[n] : SSet.{v})).obj O)) _⦋0⦌) : Prop :=
    let e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[n] : SSet.{v})).obj O :=
      (simplicialJoinStdIso 0 0).inv ≫ (simplicialUndercategoryVertexEquiv _ u).val
    let H : (Δ[n] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶ O := MonoidalClosed.uncurry e
    let vertEdge (i : Fin (n + 1)) : (Δ[1] : SSet.{v}) ⟶ O :=
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ H
    let tgtSimplex : (Δ[n] : SSet.{v}) ⟶ O :=
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H
    let stepEdge (i : Fin n) : (Δ[1] : SSet.{v}) ⟶ O :=
      stdSimplex.map (SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then i.castSucc else i.succ, by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Fin.le_iff_val_le_val]⟩) ≫
        tgtSimplex
    (∀ i : Fin (n + 1), ¬ S i → IsEquivalenceEdge (vertEdge i)) ∧
    (∀ i : Fin (n + 1), S i → ∃ a : ℕ, isSingleAdd r (vertEdge i) a) ∧
    (∀ (i : Fin n), S i.succ → S i.castSucc →
      ∀ (a₀ a₁ : ℕ), isSingleAdd r (vertEdge i.castSucc) a₀ →
        isSingleAdd r (vertEdge i.succ) a₁ →
        ∃ (M N : FinitePointed.{v}) (φ : M ⟶ N) (h₀ : a₀ < M.arity) (h₁ : a₁ < N.arity),
          stepEdge i ≫ r = nerveEdge φ ∧ φ.toFun (some ⟨⟨a₀, h₀⟩⟩) = some ⟨⟨a₁, h₁⟩⟩) ∧
    (∀ i : Fin n, activeEdge r (stepEdge i))
  let Ext {O : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v}) {n : ℕ}
      (σ : (Δ[n] : SSet.{v}) ⟶ O) (S : Fin (n + 1) → Prop) :
      (simplicialUndercategory
        (SSet.const (functionSpaceVertexEquiv (Δ[n] : SSet.{v}) O σ) :
          (Δ[0] : SSet.{v}) ⟶ (ihom (Δ[n] : SSet.{v})).obj O)).Subcomplex :=
    fullSubcategory _ fun x ↦ extPred r σ S (HomotopyCategory.objEquiv x)
  let isCoherentOperad {O : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v}) : Prop :=
    isUnital r ∧ (fiber r oneObj).KanComplex ∧
    ∀ (τ : (Δ[2] : SSet.{v}) ⟶ O),
      activeEdge r (stdSimplex.δ (2 : Fin 3) ≫ τ) →
      activeEdge r (stdSimplex.δ (0 : Fin 3) ≫ τ) →
      let σ : (Δ[3] : SSet.{v}) ⟶ O := stdSimplex.σ (1 : Fin 3) ≫ τ
      let d2 : (Δ[2] : SSet.{v}) ⟶ (Δ[3] : SSet.{v}) := stdSimplex.δ (2 : Fin 4)
      let d1 : (Δ[2] : SSet.{v}) ⟶ (Δ[3] : SSet.{v}) := stdSimplex.δ (1 : Fin 4)
      let d1' : (Δ[1] : SSet.{v}) ⟶ (Δ[2] : SSet.{v}) := stdSimplex.δ (1 : Fin 3)
      let A := Ext r σ (fun i ↦ i.val ≤ 1)
      let B := Ext r (d2 ≫ σ) (fun i ↦ i.val ≤ 1)
      let C' := Ext r (d1 ≫ σ) (fun i ↦ i.val = 0)
      let D := Ext r (d1' ≫ d2 ≫ σ) (fun i ↦ i.val = 0)
      let res {m n : ℕ} (α : (Δ[m] : SSet.{v}) ⟶ (Δ[n] : SSet.{v}))
          (s : (Δ[n] : SSet.{v}) ⟶ O) (s' : (Δ[m] : SSet.{v}) ⟶ O) (hs : α ≫ s = s') :
          simplicialUndercategory (SSet.const (functionSpaceVertexEquiv _ O s) :
            (Δ[0] : SSet.{v}) ⟶ (ihom _).obj O) ⟶
          simplicialUndercategory (SSet.const (functionSpaceVertexEquiv _ O s') :
            (Δ[0] : SSet.{v}) ⟶ (ihom _).obj O) :=
        simplicialUndercategoryChange _ (𝟙 _) ((MonoidalClosed.pre α).app O) (by
          rw [Category.id_comp, SSet.const_comp, functionSpaceVertexEquiv_pre, hs])
      ∃ (top : (A : SSet.{v}) ⟶ (B : SSet.{v}))
        (left : (A : SSet.{v}) ⟶ (C' : SSet.{v}))
        (right : (B : SSet.{v}) ⟶ (D : SSet.{v}))
        (bot : (C' : SSet.{v}) ⟶ (D : SSet.{v}))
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
        let := kanQuillenModelCategory.{v}
        IsHomotopyPushout (CommSq.mk hcomm)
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
  let isPresentableOMonoidal {C O : SSet.{v}} [C.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{v}) (q : C ⟶ O) : Prop :=
    isOperadCocartesianFibration r q ∧
    (∀ (K : SSet.{v}) [FunctorToTypes.Small.{u} K], compatibleWithColimits r q K) ∧
    (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = oneObj → IsPresentableQuasicategory.{u, v} (fiber q X))
  ∀ (O C : SSet.{v}) [O.Quasicategory] [C.Quasicategory] [FunctorToTypes.Small.{u} O]
    (r : O ⟶ FinitePointed.nerve.{v}) (q : C ⟶ O),
    isInfinityOperad O r → isCoherentOperad r → isPresentableOMonoidal r q →
    ∀ (A : O ⟶ C), A ≫ q = 𝟙 O → isOperadMap r (q ≫ r) A →
      let ev₀ : (ihom (Δ[1] : SSet.{v})).obj O ⟶ O :=
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app O
      let ev₁ : (ihom (Δ[1] : SSet.{v})).obj O ⟶ O :=
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app O
      let KO : ((ihom (Δ[1] : SSet.{v})).obj O).Subcomplex :=
        fullSubcategory _ fun x ↦
          semiInertEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv x))
      let e₀ : (KO : SSet.{v}) ⟶ O := KO.ι ≫ ev₀
      let e₁ : (KO : SSet.{v}) ⟶ O := KO.ι ≫ ev₁
      let K0O : (KO : SSet.{v}).Subcomplex :=
        fullSubcategory (KO : SSet.{v}) fun x ↦
          nullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm
            (KO.ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)))
      let pbMap {L K : SSet.{v}} (g : L ⟶ K) (σ : K ⟶ O) :
          pullback (g ≫ σ) e₀ ⟶ pullback σ e₀ :=
        pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _)
          (by simp [pullback.condition])
      let pbEqMap {K : SSet.{v}} {σ₁ σ₂ : K ⟶ O} (h : σ₁ = σ₂) :
          pullback σ₁ e₀ ⟶ pullback σ₂ e₀ :=
        pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by rw [← h, pullback.condition])
      let toNull {K : SSet.{v}} (σ : K ⟶ O) :
          pullback σ (K0O.ι ≫ e₀) ⟶ pullback σ e₀ :=
        pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ K0O.ι)
          (by simpa [Category.assoc] using pullback.condition)
      let isModuleDiagram {K : SSet.{v}} (σ : K ⟶ O) (F : pullback σ e₀ ⟶ C) : Prop :=
        F ≫ q = pullback.snd σ e₀ ≫ e₁ ∧
        toNull σ ≫ F = pullback.snd σ (K0O.ι ≫ e₀) ≫ K0O.ι ≫ e₁ ≫ A ∧
        ∀ (k : K _⦋0⦌) (e : (Δ[1] : SSet.{v}) ⟶ pullback ((SSet.const k : (Δ[0] : SSet.{v}) ⟶ K) ≫ σ) e₀),
          inertEdge r (e ≫ pullback.snd _ e₀ ≫ e₀) →
          inertEdge r (e ≫ pullback.snd _ e₀ ≫ e₁) →
          inertEdge (q ≫ r) (e ≫ pbMap (SSet.const k : (Δ[0] : SSet.{v}) ⟶ K) σ ≫ F)
      let isModOperad (M : SSet.{v}) (ψ : M ⟶ O)
          (classify : ∀ {K : SSet.{v}} (f : K ⟶ M), pullback (f ≫ ψ) e₀ ⟶ C) : Prop :=
        (∀ {K : SSet.{v}} (f : K ⟶ M), isModuleDiagram (f ≫ ψ) (classify f)) ∧
        (∀ {L K : SSet.{v}} (g : L ⟶ K) (f : K ⟶ M),
          pbEqMap (Category.assoc g f ψ).symm ≫ pbMap g (f ≫ ψ) ≫ classify f =
            classify (g ≫ f)) ∧
        (∀ (K : SSet.{v}) (σ : K ⟶ O) (F : pullback σ e₀ ⟶ C),
          isModuleDiagram σ F →
            ∃! f : K ⟶ M, ∃ h : f ≫ ψ = σ, pbEqMap h.symm ≫ classify f = F)
      (∃ (M : SSet.{v}) (ψ : M ⟶ O)
        (classify : ∀ {K : SSet.{v}} (f : K ⟶ M), pullback (f ≫ ψ) e₀ ⟶ C),
        isModOperad M ψ classify) ∧
      ∀ (M : SSet.{v}) (ψ : M ⟶ O)
        (classify : ∀ {K : SSet.{v}} (f : K ⟶ M), pullback (f ≫ ψ) e₀ ⟶ C),
        isModOperad M ψ classify →
          ∃ _ : M.Quasicategory, isPresentableOMonoidal r ψ

end HASpec
