module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge nerveProdComparison)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Construction 3.2.4.1 (p. 369). Let `f : O ⊗ O' ⟶ O''` be a bifunctor of
∞-operads (Definition 2.2.5.3, covering the smash product `∧ : N(Fin∗) × N(Fin∗) ⟶ N(Fin∗)` of
Notation 2.2.5.1 and carrying pairs of inert morphisms to inert morphisms), and let `u : C ⟶ O''`
be a fibration of ∞-operads (Definition 2.1.2.10).

There exists a simplicial set `A` equipped with a map `π : A ⟶ O` (uniquely determined up to
unique isomorphism over `O`) satisfying the universal property: for every simplicial set `K` and
map `k : K ⟶ O`, there is a natural bijection between lifts `h : K ⟶ A` with `h ≫ π = k` and maps
`F : K ⊗ O' ⟶ C` with `F ≫ u = (k ▷ O') ≫ f` such that for every vertex `v : K _⦋0⦌` and every
inert edge `α : Δ[1] ⟶ O'`, the edge `lift (SSet.const v) α ≫ F` is inert in `C`. -/
def algebraOperadConstruction : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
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
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let smashFunctor : FinitePointed.{u} × FinitePointed.{u} ⥤ FinitePointed.{u} :=
    { obj := fun P ↦ FinitePointed.obj (P.1.arity * P.2.arity)
      map := fun {P Q} fg ↦
        ⟨fun x ↦ x.bind fun k ↦
          let p := finProdFinEquiv.symm k.down
          (fg.1.toFun (some ⟨p.1⟩)).bind fun a ↦
            (fg.2.toFun (some ⟨p.2⟩)).map fun b ↦ ⟨finProdFinEquiv (a.down, b.down)⟩, rfl⟩
      map_id := fun P ↦ Pointed.Hom.ext (funext fun x ↦ by
        cases x with
        | none => rfl
        | some k =>
          change some ⟨finProdFinEquiv (finProdFinEquiv.symm k.down)⟩ = some k
          rw [Equiv.apply_symm_apply])
      map_comp := fun {P Q R} fg₁ fg₂ ↦ Pointed.Hom.ext (funext fun x ↦ by
        cases x with
        | none => rfl
        | some k =>
          change ((fg₂.1.toFun (fg₁.1.toFun (some (ULift.up (finProdFinEquiv.symm k.down).1)))).bind fun a ↦
              (fg₂.2.toFun (fg₁.2.toFun (some (ULift.up (finProdFinEquiv.symm k.down).2)))).map fun b ↦
                ULift.up (finProdFinEquiv (a.down, b.down))) =
            (((fg₁.1.toFun (some (ULift.up (finProdFinEquiv.symm k.down).1))).bind fun a ↦
              (fg₁.2.toFun (some (ULift.up (finProdFinEquiv.symm k.down).2))).map fun b ↦
                ULift.up (finProdFinEquiv (a.down, b.down))).bind fun m ↦
              (fg₂.1.toFun (some (ULift.up (finProdFinEquiv.symm m.down).1))).bind fun a ↦
                (fg₂.2.toFun (some (ULift.up (finProdFinEquiv.symm m.down).2))).map fun b ↦
                  ULift.up (finProdFinEquiv (a.down, b.down)))
          cases h1 : fg₁.1.toFun (some (ULift.up (finProdFinEquiv.symm k.down).1)) with
          | none => simp [fg₂.1.map_point]
          | some a =>
            cases h2 : fg₁.2.toFun (some (ULift.up (finProdFinEquiv.symm k.down).2)) with
            | none => simp [fg₂.2.map_point]
            | some b => simp only [Option.bind_some, Option.map_some, Equiv.symm_apply_apply]) }
  let smashNerve : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u} :=
    nerveProdComparison FinitePointed.{u} FinitePointed.{u} ≫ nerveMap smashFunctor
  let isOperadBifunctor {O O' O'' : SSet.{u}}
      (p : O ⟶ FinitePointed.nerve.{u}) (q : O' ⟶ FinitePointed.nerve.{u})
      (r : O'' ⟶ FinitePointed.nerve.{u}) (f : O ⊗ O' ⟶ O'') : Prop :=
    f ≫ r = (p ⊗ₘ q) ≫ smashNerve ∧
      ∀ (α : (Δ[1] : SSet.{u}) ⟶ O) (β : (Δ[1] : SSet.{u}) ⟶ O'),
        inertEdge p α → inertEdge q β → inertEdge r (lift α β ≫ f)
  ∀ (O O' O'' C : SSet.{u}) [O.Quasicategory] [O'.Quasicategory] [O''.Quasicategory]
    [C.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}) (q : O' ⟶ FinitePointed.nerve.{u})
    (r : O'' ⟶ FinitePointed.nerve.{u}) (s : C ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad O p → isInfinityOperad O' q → isInfinityOperad O'' r → isInfinityOperad C s →
    ∀ (f : O ⊗ O' ⟶ O'') (u : C ⟶ O''),
      isOperadBifunctor p q r f → isOperadFibration s r u →
      let isAdmissible {K : SSet.{u}} (k : K ⟶ O) (F : K ⊗ O' ⟶ C) : Prop :=
        F ≫ u = (k ▷ O') ≫ f ∧
          ∀ (v : K _⦋0⦌) (α : (Δ[1] : SSet.{u}) ⟶ O'),
            inertEdge q α → inertEdge s (lift (SSet.const v) α ≫ F)
      let isAlgTensor (A : SSet.{u}) (π : A ⟶ O) : Prop :=
        ∃ e : ∀ (K : SSet.{u}) (k : K ⟶ O),
            {h : K ⟶ A // h ≫ π = k} ≃ {F : K ⊗ O' ⟶ C // isAdmissible k F},
          ∀ {K₁ K₂ : SSet.{u}} (g : K₁ ⟶ K₂) (k : K₂ ⟶ O) (h : {h : K₂ ⟶ A // h ≫ π = k}),
            (e K₁ (g ≫ k) ⟨g ≫ h.1, by rw [Category.assoc, h.2]⟩).1 =
              (g ▷ O') ≫ (e K₂ k h).1
      (∃ (A : SSet.{u}) (π : A ⟶ O), isAlgTensor A π) ∧
        ∀ (A₁ A₂ : SSet.{u}) (π₁ : A₁ ⟶ O) (π₂ : A₂ ⟶ O),
          isAlgTensor A₁ π₁ → isAlgTensor A₂ π₂ →
          ∃ φ : A₁ ≅ A₂, φ.hom ≫ π₂ = π₁

end HASpec
