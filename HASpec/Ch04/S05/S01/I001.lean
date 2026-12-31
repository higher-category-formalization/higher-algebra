module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.TriangleSectionFamilies
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCocartesianEdge horn22LeftConeIsoSquare nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv simplicialLeftCone)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

namespace Ch04S05S01

/-! ### Concrete pullbacks and dependent products of simplicial sets -/

/-- Strict pullback of `f : A ⟶ S` and `g : B ⟶ S` in `SSet.{u}`, given levelwise by matching
pairs of simplices. -/
abbrev strictPullback {A B S : SSet.{u}} (f : A ⟶ S) (g : B ⟶ S) : SSet.{u} where
  obj n := { x : A.obj n × B.obj n // f.app n x.1 = g.app n x.2 }
  map {m n} φ := TypeCat.ofHom fun x ↦
    ⟨(A.map φ x.1.1, B.map φ x.1.2), by
      have h1 := NatTrans.naturality_apply f φ x.1.1
      have h2 := NatTrans.naturality_apply g φ x.1.2
      exact h1.trans ((congrArg (S.map φ) x.2).trans h2.symm)⟩
  map_id _ := by
    ext x
    · simp
    · simp
  map_comp _ _ := by
    ext x
    · simp
    · simp

/-- First projection from `strictPullback f g`. -/
def strictPullbackFst {A B S : SSet.{u}} (f : A ⟶ S) (g : B ⟶ S) :
    strictPullback f g ⟶ A where
  app _ := TypeCat.ofHom fun x ↦ x.1.1
  naturality _ _ _ := rfl

/-- Second projection from `strictPullback f g`. -/
def strictPullbackSnd {A B S : SSet.{u}} (f : A ⟶ S) (g : B ⟶ S) :
    strictPullback f g ⟶ B where
  app _ := TypeCat.ofHom fun x ↦ x.1.2
  naturality _ _ _ := rfl

/-- Universal lift into `strictPullback f g`. -/
def strictPullbackLift {X A B S : SSet.{u}} {f : A ⟶ S} {g : B ⟶ S}
    (u : X ⟶ A) (v : X ⟶ B) (h : u ≫ f = v ≫ g) :
    X ⟶ strictPullback f g where
  app n := TypeCat.ofHom fun x ↦ ⟨(u.app n x, v.app n x), by
    simpa using NatTrans.congr_app h n |> fun h' ↦ congrArg (fun k ↦ k x) h'⟩
  naturality _ _ φ := by
    ext x
    · exact NatTrans.naturality_apply u φ x
    · exact NatTrans.naturality_apply v φ x

/-- Base-change map `strictPullback (u ≫ f) g ⟶ strictPullback f g`. -/
def strictPullbackMapLeft {A' A B S : SSet.{u}} (u : A' ⟶ A) (f : A ⟶ S) (g : B ⟶ S) :
    strictPullback (u ≫ f) g ⟶ strictPullback f g :=
  strictPullbackLift (strictPullbackFst (u ≫ f) g ≫ u) (strictPullbackSnd (u ≫ f) g) (by
    ext n x
    exact x.2)

/-- Right-hand map `strictPullback f (v ≫ g) ⟶ strictPullback f g`. -/
def strictPullbackMapRight {A B' B S : SSet.{u}} (f : A ⟶ S) (v : B' ⟶ B) (g : B ⟶ S) :
    strictPullback f (v ≫ g) ⟶ strictPullback f g :=
  strictPullbackLift (strictPullbackFst f (v ≫ g)) (strictPullbackSnd f (v ≫ g) ≫ v) (by
    ext n x
    exact x.2)

/-- An `n`-simplex of the dependent product `(e₀)_*(e₁^* C)` over `S`, representing a map
`Δ[n] ×_S K ⟶ C` lying over `e₁ : K ⟶ T`. -/
structure PushforwardSimplex {K S T C : SSet.{u}} (e₀ : K ⟶ S) (e₁ : K ⟶ T) (p : C ⟶ T)
    (n : SimplexCategoryᵒᵖ) : Type u where
  base : stdSimplex.obj n.unop ⟶ S
  fiber : strictPullback base e₀ ⟶ C
  comm : fiber ≫ p = strictPullbackSnd base e₀ ≫ e₁

/-- Extensionality for `PushforwardSimplex`. -/
theorem PushforwardSimplex.ext {K S T C : SSet.{u}} {e₀ : K ⟶ S} {e₁ : K ⟶ T} {p : C ⟶ T}
    {n : SimplexCategoryᵒᵖ} {s₁ s₂ : PushforwardSimplex e₀ e₁ p n}
    (hb : s₁.base = s₂.base)
    (hf : ∀ k (x : (strictPullback s₁.base e₀).obj k),
      s₁.fiber.app k x = s₂.fiber.app k ⟨x.1, by rw [← hb]; exact x.2⟩) : s₁ = s₂ := by
  cases s₁ with
  | mk b₁ f₁ c₁ =>
    cases s₂ with
    | mk b₂ f₂ c₂ =>
      dsimp only at hb hf
      subst hb
      congr 1
      ext k x
      exact hf k x

private theorem yonedaEquiv_stdSimplex_map_comp {S : SSet.{u}} {m n : SimplexCategoryᵒᵖ}
    (φ : m ⟶ n) (f : stdSimplex.obj m.unop ⟶ S) :
    SSet.yonedaEquiv (stdSimplex.map φ.unop ≫ f) = S.map φ (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  have h := NatTrans.naturality_apply f φ (stdSimplex.objEquiv.symm (𝟙 m.unop))
  have h1 : ((stdSimplex.obj m.unop).map φ) (stdSimplex.objEquiv.symm (𝟙 m.unop)) =
      stdSimplex.objEquiv.symm φ.unop := by
    change stdSimplex.objEquiv.symm (φ.unop ≫ 𝟙 m.unop) = stdSimplex.objEquiv.symm φ.unop
    rw [Category.comp_id]
  rw [h1] at h
  exact h

/-- The dependent product simplicial set `Π_{e₀}(e₁^* C) ⟶ S`, satisfying the universal property
`Fun_S(X, Π_{e₀}(e₁^* C)) ≃ Fun_T(X ×_S K, C)` of HA Construction 3.3.3.1, Notation 3.3.3.5,
Definition 4.4.1.19, and Construction 4.4.1.24. -/
abbrev strictPushforward {K S T C : SSet.{u}} (e₀ : K ⟶ S) (e₁ : K ⟶ T) (p : C ⟶ T) : SSet.{u} where
  obj n := PushforwardSimplex e₀ e₁ p n
  map {m n} φ := TypeCat.ofHom fun s ↦
    { base := stdSimplex.map φ.unop ≫ s.base
      fiber := strictPullbackMapLeft (stdSimplex.map φ.unop) s.base e₀ ≫ s.fiber
      comm := by
        rw [Category.assoc, s.comm]
        ext k x
        rfl }
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro s
    refine PushforwardSimplex.ext (by
      change stdSimplex.map (𝟙 n.unop) ≫ s.base = s.base
      rw [CategoryTheory.Functor.map_id, Category.id_comp]) ?_
    intro k x
    change s.fiber.app k ⟨((stdSimplex.map (𝟙 n.unop)).app k x.1.1, x.1.2), _⟩ = s.fiber.app k _
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · dsimp only; rw [CategoryTheory.Functor.map_id]; rfl
    · rfl
  map_comp {l m n} φ ψ := by
    apply ConcreteCategory.hom_ext
    intro s
    refine PushforwardSimplex.ext (by
      change stdSimplex.map (ψ.unop ≫ φ.unop) ≫ s.base =
        stdSimplex.map ψ.unop ≫ stdSimplex.map φ.unop ≫ s.base
      rw [stdSimplex.map_comp, Category.assoc]) ?_
    intro k x
    exact congrArg (s.fiber.app k) (Subtype.ext rfl)

/-- Canonical projection `strictPushforward e₀ e₁ p ⟶ S`. -/
def strictPushforwardProj {K S T C : SSet.{u}} (e₀ : K ⟶ S) (e₁ : K ⟶ T) (p : C ⟶ T) :
    strictPushforward e₀ e₁ p ⟶ S where
  app _ := TypeCat.ofHom fun (s : PushforwardSimplex e₀ e₁ p _) ↦ SSet.yonedaEquiv s.base
  naturality _ _ φ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact yonedaEquiv_stdSimplex_map_comp φ s.base

/-- Precomposition along a map `g : K' ⟶ K` commuting with `e₀` and `e₁`. -/
def strictPushforwardPrecomp {K' K S T C : SSet.{u}}
    {e₀' : K' ⟶ S} {e₁' : K' ⟶ T} {e₀ : K ⟶ S} {e₁ : K ⟶ T}
    (g : K' ⟶ K) (h₀ : g ≫ e₀ = e₀') (h₁ : g ≫ e₁ = e₁') (p : C ⟶ T) :
    strictPushforward e₀ e₁ p ⟶ strictPushforward e₀' e₁' p where
  app _ := TypeCat.ofHom fun (s : PushforwardSimplex e₀ e₁ p _) ↦
    PushforwardSimplex.mk s.base
      (strictPullbackLift (strictPullbackFst s.base e₀')
        (strictPullbackSnd s.base e₀' ≫ g) (by
          ext k x
          calc
            s.base.app k x.1.1 = e₀'.app k x.1.2 := x.2
            _ = (g ≫ e₀).app k x.1.2 := by rw [h₀]
            _ = e₀.app k (g.app k x.1.2) := rfl) ≫ s.fiber)
      (by
        rw [Category.assoc, s.comm]
        ext k x
        change e₁.app k (g.app k x.1.2) = e₁'.app k x.1.2
        rw [← h₁]
        rfl)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact PushforwardSimplex.ext rfl fun _ _ ↦ rfl

/-! ### Finite pointed sets, ∞-operads, and generalized ∞-operads -/

/-- An inert morphism in `Fin∗` (HA Definition 2.1.1.8). -/
def isInertFinStar {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i

/-- A semi-inert morphism in `Fin∗` (HA Definition 3.3.1.1): every ordinary element of the target
has at most one preimage. -/
def isSemiInertFinStar {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin N.arity), ∀ x y : Option (ULift.{u} (Fin M.arity)),
    f.toFun x = some i → f.toFun y = some i → x = y

/-- A null morphism in `Fin∗` (HA Definition 3.3.1.1): every element maps to the basepoint. -/
def isNullFinStar {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ x : Option (ULift.{u} (Fin M.arity)), f.toFun x = none

/-- The inert collapse map `ρⁱ : ⟨n⟩ ⟶ ⟨1⟩` sending `i` to `0` and all other elements to `∗`. -/
def finStarRho (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
    N ⟶ FinitePointed.obj 1 :=
  ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩

/-- The ∞-operad condition of HA Definition 2.1.1.10 (matching `HASpec/Ch02/S01/S01/I010.lean`). -/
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
    ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ finStarRho N i) : SSet.{u}),
      (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ finStarRho N i)).ι =
        (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
      HasSimplicialHomotopyInverse φ
  let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), isInertFinStar f →
    ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
  let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
    over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
      (∀ i, edgeOver (e i) (finStarRho N i) ∧ cocartesian (e i)) → comparison f x y z e
  let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
    (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
      over y N ∧ ∀ i, edgeOver (e i) (finStarRho N i) ∧ cocartesian (e i)
  one ∧ two ∧ three

/-- Inert edges of `p : X ⟶ N(Fin∗)` (HA Definition 2.1.2.3 / Definition 2.3.2.2). -/
def isInertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ isInertFinStar f) ∧
    IsCocartesianEdge p e

/-- A map of (generalized) ∞-operads over `N(Fin∗)` (HA Definitions 2.1.2.7 and 2.3.2.2). -/
def isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
  F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, isInertEdge p e → isInertEdge q (e ≫ F)

/-- Vertex assignment for a commutative square in `Fin∗`. -/
def finStarSquareObj (M N M' N' : FinitePointed.{u}) (a : Fin 2 × Fin 2) : FinitePointed.{u} :=
  match a with
  | (0, 0) => M
  | (1, 0) => N
  | (0, 1) => M'
  | (1, 1) => N'

/-- Morphism assignment for a commutative square in `Fin∗`. -/
def finStarSquareHom {M N M' N' : FinitePointed.{u}}
    (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (f' : M' ⟶ N')
    (a b : Fin 2 × Fin 2) (hab : a ≤ b) :
    finStarSquareObj M N M' N' a ⟶ finStarSquareObj M N M' N' b :=
  match a, b, hab with
  | (0, 0), (0, 0), _ => 𝟙 M
  | (0, 0), (1, 0), _ => f
  | (0, 0), (0, 1), _ => g
  | (0, 0), (1, 1), _ => f ≫ h
  | (1, 0), (1, 0), _ => 𝟙 N
  | (1, 0), (1, 1), _ => h
  | (0, 1), (0, 1), _ => 𝟙 M'
  | (0, 1), (1, 1), _ => f'
  | (1, 1), (1, 1), _ => 𝟙 N'
  | (1, 0), (0, 0), hab => absurd hab.1 (by decide)
  | (1, 0), (0, 1), hab => absurd hab.1 (by decide)
  | (0, 1), (0, 0), hab => absurd hab.2 (by decide)
  | (0, 1), (1, 0), hab => absurd hab.2 (by decide)
  | (1, 1), (0, 0), hab => absurd hab.1 (by decide)
  | (1, 1), (1, 0), hab => absurd hab.2 (by decide)
  | (1, 1), (0, 1), hab => absurd hab.1 (by decide)

/-- A commutative square in `Fin∗` as a map `Δ[1] ⊗ Δ[1] ⟶ N(Fin∗)`, sending `(0, 0) ↦ M`,
`(1, 0) ↦ N`, `(0, 1) ↦ M'`, `(1, 1) ↦ N'`. -/
def finStarSquare {M N M' N' : FinitePointed.{u}}
    (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (f' : M' ⟶ N') (hw : f ≫ h = g ≫ f') :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
  have hid : ∀ a, finStarSquareHom f g h f' a a le_rfl = 𝟙 (finStarSquareObj M N M' N' a) := by
    rintro ⟨a₁, a₂⟩; fin_cases a₁ <;> fin_cases a₂ <;> rfl
  have hcomp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c),
      finStarSquareHom f g h f' a b hab ≫ finStarSquareHom f g h f' b c hbc =
        finStarSquareHom f g h f' a c (hab.trans hbc) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ hab hbc
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      fin_cases c₁ <;> fin_cases c₂ <;>
      first
      | exact absurd hab.1 (by decide)
      | exact absurd hab.2 (by decide)
      | exact absurd hbc.1 (by decide)
      | exact absurd hbc.2 (by decide)
      | exact Category.id_comp _
      | exact Category.comp_id _
      | exact hw.symm
      | rfl
  { app _ := TypeCat.ofHom fun pair ↦
      { obj i := finStarSquareObj M N M' N' (pair.1.down.toOrderHom i, pair.2.down.toOrderHom i)
        map {i j} hij := finStarSquareHom f g h f' _ _
          ⟨pair.1.down.toOrderHom.monotone hij.le, pair.2.down.toOrderHom.monotone hij.le⟩
        map_id _ := hid _
        map_comp _ _ := (hcomp _ _ _ _ _).symm }
    naturality _ _ _ := by
      ext _
      rfl }

/-- A commutative square of inert morphisms in `Fin∗` satisfies the pushout-of-ordinary-elements
condition of HA Definition 2.3.2.1(2), i.e., `⟨m'⟩° ⊔_{⟨n'⟩°} ⟨n⟩° ≃ ⟨m⟩°`. -/
def isInertDecompSquare {M N M' N' : FinitePointed.{u}}
    (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (f' : M' ⟶ N') : Prop :=
  f ≫ h = g ≫ f' ∧ isInertFinStar f ∧ isInertFinStar g ∧ isInertFinStar h ∧ isInertFinStar f' ∧
    ∀ x : ULift.{u} (Fin M.arity),
      (g.toFun (some x) ≠ none ∨ f.toFun (some x) ≠ none) ∧
      (g.toFun (some x) ≠ none → f.toFun (some x) ≠ none → (f ≫ h).toFun (some x) ≠ none)

/-- The generalized ∞-operad condition of HA Definition 2.3.2.1.
Condition (1) requires `p`-coCartesian lifts of inert morphisms.
Condition (2) asks that for every inert decomposition square `σ : Δ[1] ⊗ Δ[1] ⟶ N(Fin∗)`, the
restriction map from `p`-coCartesian lifts of `σ` to `p`-coCartesian lifts of its `Λ[2, 2]` cospan
is a categorical equivalence (equivalently, the induced square of fibers is a homotopy pullback of
∞-categories).
Condition (3) asks that every `p`-coCartesian lift of `σ` (viewed as a left cone on `Λ[2, 2]` via
`horn22LeftConeIsoSquare`) is a `p`-limit diagram. -/
def isGeneralizedInfinityOperad (X : SSet.{u}) [X.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
  let one : Prop :=
    ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), isInertFinStar f →
      ∀ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
        ∃ (y : X _⦋0⦌) (e : Edge x y),
          p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f ∧
          IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
  let twoAndThree : Prop :=
    ∀ {M N M' N' : FinitePointed.{u}} (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (f' : M' ⟶ N')
      (hsq : isInertDecompSquare f g h f'),
      let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
        finStarSquare f g h f' hsq.1
      let K : SSet.{u} := (horn 2 (2 : Fin 3) : SSet.{u})
      let iK : K ⟶ simplicialLeftCone K :=
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) K
      let σCone : simplicialLeftCone K ⟶ FinitePointed.nerve.{u} :=
        horn22LeftConeIsoSquare.hom ≫ σ
      let σCospan : K ⟶ FinitePointed.nerve.{u} := iK ≫ σCone
      let allCocart {S : SSet.{u}} (F : S ⟶ X) : Prop :=
        ∀ e : (Δ[1] : SSet.{u}) ⟶ S, IsCocartesianEdge p (e ≫ F)
      let FunCone : SSet.{u} := overMappingSpace (Over.mk σCone) (Over.mk p)
      let FunCospan : SSet.{u} := overMappingSpace (Over.mk σCospan) (Over.mk p)
      let CoCartCone : FunCone.Subcomplex :=
        HigherToposTheory.fullSubcategory FunCone fun F ↦
          allCocart (overMappingSpaceVertexEquiv (Over.mk σCone) (Over.mk p)
            (HomotopyCategory.objEquiv F)).left
      let CoCartCospan : FunCospan.Subcomplex :=
        HigherToposTheory.fullSubcategory FunCospan fun F ↦
          allCocart (overMappingSpaceVertexEquiv (Over.mk σCospan) (Over.mk p)
            (HomotopyCategory.objEquiv F)).left
      (∃ res : (CoCartCone : SSet.{u}) ⟶ (CoCartCospan : SSet.{u}),
        res ≫ CoCartCospan.ι ≫ pullback.fst _ _ =
          CoCartCone.ι ≫ pullback.fst _ _ ≫ (MonoidalClosed.pre iK).app X ∧
        IsCategoricalEquivalence res) ∧
      (∀ c : simplicialLeftCone K ⟶ X, c ≫ p = σCone → allCocart c →
        IsRelativeLimitDiagram p c)
  one ∧ twoAndThree

/-! ### Commutative algebras `CAlg(C)` and the category `K_Comm` of semi-inert arrows -/

/-- The morphism `X ⟶ Y` over `S` corresponding to a vertex of `Map_S(X, Y)`. -/
noncomputable def overVertexMap {S X Y : SSet.{u}} (q : X ⟶ S) (p : Y ⟶ S)
    (z : (overMappingSpace (Over.mk q) (Over.mk p)) _⦋0⦌) : X ⟶ Y :=
  lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) ≫
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p q Δ[0]
      (SSet.yonedaEquiv.symm z)).val

/-- `overVertexMap q p z` commutes with the structure maps to `S`. -/
theorem overVertexMap_comp {S X Y : SSet.{u}} (q : X ⟶ S) (p : Y ⟶ S)
    (z : (overMappingSpace (Over.mk q) (Over.mk p)) _⦋0⦌) :
    overVertexMap q p z ≫ p = q := by
  rw [overVertexMap, Category.assoc,
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p q Δ[0]
      (SSet.yonedaEquiv.symm z)).property,
    ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]

/-- Recovering the `X ⊗ Δ[0] ⟶ Y` family from `overVertexMap`. -/
theorem fst_comp_overVertexMap {S X Y : SSet.{u}} (q : X ⟶ S) (p : Y ⟶ S)
    (z : (overMappingSpace (Over.mk q) (Over.mk p)) _⦋0⦌) :
    fst X (Δ[0] : SSet.{u}) ≫ overVertexMap q p z =
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p q Δ[0]
        (SSet.yonedaEquiv.symm z)).val := by
  rw [overVertexMap, ← Category.assoc]
  have h : fst X (Δ[0] : SSet.{u}) ≫ lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) =
      𝟙 (X ⊗ (Δ[0] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h, Category.id_comp]

/-- The ∞-category `CAlg(C) = Alg_{/N(Fin∗)}(C)` of commutative algebra objects (HA 2.1.3.1). -/
noncomputable def commAlgebras {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)).Subcomplex :=
  HigherToposTheory.fullSubcategory
    (overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)) fun F ↦
    isOperadMap (𝟙 FinitePointed.nerve.{u}) p
      (overVertexMap (𝟙 FinitePointed.nerve.{u}) p (HomotopyCategory.objEquiv F))

/-- The category of semi-inert morphisms in `Fin∗`, whose nerve is `K_Comm` (HA Notation 3.3.2.1). -/
structure SemiInertFinStar : Type u where
  arrow : Arrow FinitePointed.{u}
  semiInert : isSemiInertFinStar arrow.hom

instance : SmallCategory SemiInertFinStar.{u} where
  Hom f g := f.arrow ⟶ g.arrow
  id f := 𝟙 f.arrow
  comp α β := α ≫ β

/-- The full subcategory of null morphisms in `Fin∗`, whose nerve is `K^0_Comm` (HA 3.3.3.2). -/
structure NullFinStar : Type u where
  arrow : Arrow FinitePointed.{u}
  null : isNullFinStar arrow.hom

instance : SmallCategory NullFinStar.{u} where
  Hom f g := f.arrow ⟶ g.arrow
  id f := 𝟙 f.arrow
  comp α β := α ≫ β

/-- Inclusion `NullFinStar ⥤ SemiInertFinStar`. -/
def nullToSemiInertFinStar : NullFinStar.{u} ⥤ SemiInertFinStar.{u} where
  obj f := ⟨f.arrow, fun _ x _ hx _ ↦ absurd (f.null x) (by rw [hx]; simp)⟩
  map α := α

/-- Source evaluation `SemiInertFinStar ⥤ FinitePointed`. -/
def semiInertFinStarE0 : SemiInertFinStar.{u} ⥤ FinitePointed.{u} where
  obj f := f.arrow.left
  map α := α.left

/-- Target evaluation `SemiInertFinStar ⥤ FinitePointed`. -/
def semiInertFinStarE1 : SemiInertFinStar.{u} ⥤ FinitePointed.{u} where
  obj f := f.arrow.right
  map α := α.right

/-- The simplicial set `K_Comm = N(SemiInertFinStar)`. -/
abbrev kComm : SSet.{u} := CategoryTheory.nerve SemiInertFinStar.{u}

/-- The simplicial set `K^0_Comm = N(NullFinStar)`. -/
abbrev k0Comm : SSet.{u} := CategoryTheory.nerve NullFinStar.{u}

/-- Inclusion `K^0_Comm ⟶ K_Comm`. -/
abbrev k0CommIncl : k0Comm.{u} ⟶ kComm.{u} := nerveMap nullToSemiInertFinStar.{u}

/-- Source evaluation `e₀ : K_Comm ⟶ N(Fin∗)`. -/
abbrev kCommE0 : kComm.{u} ⟶ FinitePointed.nerve.{u} := nerveMap semiInertFinStarE0.{u}

/-- Target evaluation `e₁ : K_Comm ⟶ N(Fin∗)`. -/
abbrev kCommE1 : kComm.{u} ⟶ FinitePointed.nerve.{u} := nerveMap semiInertFinStarE1.{u}

/-- Source evaluation `e⁰₀ : K^0_Comm ⟶ N(Fin∗)`. -/
abbrev k0CommE0 : k0Comm.{u} ⟶ FinitePointed.nerve.{u} := k0CommIncl ≫ kCommE0

/-- Target evaluation `e⁰₁ : K^0_Comm ⟶ N(Fin∗)`. -/
abbrev k0CommE1 : k0Comm.{u} ⟶ FinitePointed.nerve.{u} := k0CommIncl ≫ kCommE1

/-- An edge of `K_Comm` is inert when its images under `e₀` and `e₁` are inert in `Fin∗`
(HA Notation 3.3.2.1). -/
def isInertKCommEdge (e : (Δ[1] : SSet.{u}) ⟶ kComm.{u}) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ kCommE0 = nerveEdge f ∧ isInertFinStar f) ∧
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ kCommE1 = nerveEdge f ∧ isInertFinStar f)

/-! ### `Mod(C)^⊗`, `Mod(C)`, `Mod_A(C)^⊗`, and `Mod_A(C)` (HA 3.3.3.1–3.3.3.8 & 4.5.1.1) -/

noncomputable section

/-- The full simplicial subset `Mod̃^{Comm}(C)^⊗ ⊆ Π_{e₀}(e₁^* C)` spanned by vertices whose
fiber functor `{v} ×_{N(Fin∗)} K_Comm ⟶ C` carries inert edges of `K_Comm` to inert edges of `C`
(HA Construction 3.3.3.1). -/
def modTildeOperad {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (strictPushforward kCommE0.{u} kCommE1.{u} p).Subcomplex :=
  HigherToposTheory.fullSubcategory (strictPushforward kCommE0.{u} kCommE1.{u} p) fun v ↦
    ∀ e : (Δ[1] : SSet.{u}) ⟶ strictPullback (HomotopyCategory.objEquiv v).base kCommE0.{u},
      isInertKCommEdge (e ≫ strictPullbackSnd (HomotopyCategory.objEquiv v).base kCommE0.{u}) →
        isInertEdge p (e ≫ (HomotopyCategory.objEquiv v).fiber)

/-- The full simplicial subset `pAlg_{/Comm}(C) ⊆ Π_{e⁰₀}((e⁰₁)^* C)` spanned by vertices whose
fiber functor `{v} ×_{N(Fin∗)} K^0_Comm ⟶ C` carries inert edges to inert edges (HA 3.3.3.5). -/
def pAlgOperad {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (strictPushforward k0CommE0.{u} k0CommE1.{u} p).Subcomplex :=
  HigherToposTheory.fullSubcategory (strictPushforward k0CommE0.{u} k0CommE1.{u} p) fun v ↦
    ∀ e : (Δ[1] : SSet.{u}) ⟶ strictPullback (HomotopyCategory.objEquiv v).base k0CommE0.{u},
      isInertKCommEdge
        (e ≫ strictPullbackSnd (HomotopyCategory.objEquiv v).base k0CommE0.{u} ≫ k0CommIncl.{u}) →
        isInertEdge p (e ≫ (HomotopyCategory.objEquiv v).fiber)

/-- Restriction `Mod̃^{Comm}(C)^⊗ ⟶ pAlg_{/Comm}(C)` along `K^0_Comm ↪ K_Comm`. -/
def modTildeToPAlg {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (modTildeOperad p : SSet.{u}) ⟶ (pAlgOperad p : SSet.{u}) :=
  Subcomplex.lift ((modTildeOperad p).ι ≫ strictPushforwardPrecomp k0CommIncl.{u} rfl rfl p)
    (by
      intro n s hs
      rcases hs with ⟨x, rfl⟩
      rw [pAlgOperad, HigherToposTheory.mem_fullSubcategory_obj]
      intro v e he
      have hv0 := (HigherToposTheory.mem_fullSubcategory_obj _ _).1 x.2 v
      let s0 := HomotopyCategory.objEquiv (HomotopyCategory.mk
        ((strictPushforward kCommE0.{u} kCommE1.{u} p).map v.op x.1))
      let liftK : strictPullback s0.base k0CommE0.{u} ⟶ strictPullback s0.base kCommE0.{u} :=
        strictPullbackLift (strictPullbackFst s0.base k0CommE0.{u})
          (strictPullbackSnd s0.base k0CommE0.{u} ≫ k0CommIncl.{u}) (by
            ext k y
            exact y.2)
      let e' : (Δ[1] : SSet.{u}) ⟶ strictPullback s0.base k0CommE0.{u} := e
      have he_eq : (e' ≫ liftK) ≫ strictPullbackSnd s0.base kCommE0.{u} =
          e' ≫ strictPullbackSnd s0.base k0CommE0.{u} ≫ k0CommIncl.{u} := by
        ext k y; rfl
      exact hv0 (e' ≫ liftK) (by rwa [he_eq]))

/-- The canonical comparison map `φ : N(Fin∗) × CAlg(C) ⟶ pAlg_{/Comm}(C)` of HA Remark 3.3.3.6,
induced by `θ = (e⁰₀, e⁰₁) : K^0_Comm ⟶ N(Fin∗) × N(Fin∗)`. -/
def finStarProdCAlgToPAlg {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    FinitePointed.nerve.{u} ⊗ (commAlgebras p : SSet.{u}) ⟶ (pAlgOperad p : SSet.{u}) :=
  let raw : FinitePointed.nerve.{u} ⊗ (commAlgebras p : SSet.{u}) ⟶
      strictPushforward k0CommE0.{u} k0CommE1.{u} p :=
    { app n := TypeCat.ofHom fun pair ↦
        let p1 : FinitePointed.nerve.{u}.obj n := (fst FinitePointed.nerve.{u} _).app n pair
        let p2 : (commAlgebras p : SSet.{u}).obj n := (snd FinitePointed.nerve.{u} _).app n pair
        let σ : stdSimplex.obj n.unop ⟶ FinitePointed.nerve.{u} := SSet.yonedaEquiv.symm p1
        let evalA := LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p
          (𝟙 FinitePointed.nerve.{u}) (stdSimplex.obj n.unop)
          (SSet.yonedaEquiv.symm ((commAlgebras p).ι.app n p2))
        PushforwardSimplex.mk σ
          (lift (strictPullbackSnd σ k0CommE0.{u} ≫ k0CommE1.{u})
            (strictPullbackFst σ k0CommE0.{u}) ≫ evalA.val)
          (by
            rw [Category.assoc, evalA.property, Category.comp_id,
              CartesianMonoidalCategory.lift_fst])
      naturality m n φ := by
        apply ConcreteCategory.hom_ext
        intro pair
        let p1 : FinitePointed.nerve.{u}.obj m := (fst FinitePointed.nerve.{u} _).app m pair
        let p2 : (commAlgebras p : SSet.{u}).obj m := (snd FinitePointed.nerve.{u} _).app m pair
        have hb : stdSimplex.map φ.unop ≫ SSet.yonedaEquiv.symm p1 =
            SSet.yonedaEquiv.symm (FinitePointed.nerve.map φ p1) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
        have ha : stdSimplex.map φ.unop ≫ SSet.yonedaEquiv.symm ((commAlgebras p).ι.app m p2) =
            SSet.yonedaEquiv.symm ((commAlgebras p).ι.app n ((commAlgebras p : SSet.{u}).map φ p2)) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
          exact (NatTrans.naturality_apply (commAlgebras p).ι φ p2).symm
        refine PushforwardSimplex.ext hb.symm ?_
        intro k x
        have hcomp :
            lift (strictPullbackSnd (SSet.yonedaEquiv.symm (FinitePointed.nerve.map φ p1))
                k0CommE0.{u} ≫ k0CommE1.{u})
              (strictPullbackFst (SSet.yonedaEquiv.symm (FinitePointed.nerve.map φ p1))
                k0CommE0.{u}) ≫
              (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p
                (𝟙 FinitePointed.nerve.{u}) (stdSimplex.obj n.unop)
                (SSet.yonedaEquiv.symm
                  ((commAlgebras p).ι.app n ((commAlgebras p : SSet.{u}).map φ p2)))).val =
            lift (strictPullbackSnd (SSet.yonedaEquiv.symm (FinitePointed.nerve.map φ p1))
                k0CommE0.{u} ≫ k0CommE1.{u})
              (strictPullbackFst (SSet.yonedaEquiv.symm (FinitePointed.nerve.map φ p1))
                k0CommE0.{u} ≫ stdSimplex.map φ.unop) ≫
              (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p
                (𝟙 FinitePointed.nerve.{u}) (stdSimplex.obj m.unop)
                (SSet.yonedaEquiv.symm ((commAlgebras p).ι.app m p2))).val := by
          rw [← ha, LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter,
            ← Category.assoc]
          rfl
        exact congrArg (fun f ↦ f.app k x) hcomp }
  Subcomplex.lift raw (by
    intro n s hs
    rcases hs with ⟨pair, rfl⟩
    let p1 : FinitePointed.nerve.{u}.obj n := (fst FinitePointed.nerve.{u} _).app n pair
    let p2 : (commAlgebras p : SSet.{u}).obj n := (snd FinitePointed.nerve.{u} _).app n pair
    rw [pAlgOperad, HigherToposTheory.mem_fullSubcategory_obj]
    intro v e he
    have hmap : isOperadMap (𝟙 FinitePointed.nerve.{u}) p
        (overVertexMap (𝟙 FinitePointed.nerve.{u}) p
          ((commAlgebras p).ι.app (op ⦋0⦌) ((commAlgebras p : SSet.{u}).map v.op p2))) :=
      (HigherToposTheory.mem_fullSubcategory_obj _ _).1 p2.2 v
    have he1 : isInertEdge (𝟙 FinitePointed.nerve.{u})
        (e ≫ strictPullbackSnd _ k0CommE0.{u} ≫ k0CommE1.{u}) := by
      refine ⟨?_, (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn
        (𝟙 FinitePointed.nerve.{u}) _).2 fun _ _ c sq _ ↦
          CommSq.HasLift.mk' ⟨c, sq.w.symm.trans (Category.comp_id _), Category.comp_id c⟩⟩
      simpa [k0CommE1, Category.assoc] using he.2
    have hres := hmap.2 _ he1
    have ha : stdSimplex.map v ≫ SSet.yonedaEquiv.symm ((commAlgebras p).ι.app n p2) =
        SSet.yonedaEquiv.symm
          ((commAlgebras p).ι.app (op ⦋0⦌) ((commAlgebras p : SSet.{u}).map v.op p2)) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (stdSimplex.map v.op.unop ≫ _) = _
      rw [yonedaEquiv_stdSimplex_map_comp v.op, Equiv.apply_symm_apply]
      exact (NatTrans.naturality_apply (commAlgebras p).ι v.op p2).symm
    have hF : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p
        (𝟙 FinitePointed.nerve.{u}) Δ[0]
        (SSet.yonedaEquiv.symm
          ((commAlgebras p).ι.app (op ⦋0⦌) ((commAlgebras p : SSet.{u}).map v.op p2)))).val =
        fst FinitePointed.nerve.{u} (Δ[0] : SSet.{u}) ≫
          overVertexMap (𝟙 FinitePointed.nerve.{u}) p
            ((commAlgebras p).ι.app (op ⦋0⦌) ((commAlgebras p : SSet.{u}).map v.op p2)) :=
      (fst_comp_overVertexMap (𝟙 FinitePointed.nerve.{u}) p _).symm
    have hEq :
        e ≫ (HomotopyCategory.objEquiv (HomotopyCategory.mk
          ((strictPushforward k0CommE0.{u} k0CommE1.{u} p).map v.op (raw.app n pair)))).fiber =
        (e ≫ strictPullbackSnd _ k0CommE0.{u} ≫ k0CommE1.{u}) ≫
          overVertexMap (𝟙 FinitePointed.nerve.{u}) p
            ((commAlgebras p).ι.app (op ⦋0⦌) ((commAlgebras p : SSet.{u}).map v.op p2)) := by
      let e' : (Δ[1] : SSet.{u}) ⟶
          strictPullback (stdSimplex.map v ≫ SSet.yonedaEquiv.symm p1) k0CommE0.{u} := e
      change e' ≫ (strictPullbackMapLeft (stdSimplex.map v) (SSet.yonedaEquiv.symm p1) k0CommE0.{u} ≫
        lift (strictPullbackSnd _ k0CommE0.{u} ≫ k0CommE1.{u})
          (strictPullbackFst _ k0CommE0.{u}) ≫
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p
          (𝟙 FinitePointed.nerve.{u}) (stdSimplex.obj n.unop)
          (SSet.yonedaEquiv.symm ((commAlgebras p).ι.app n p2))).val) =
        (e' ≫ strictPullbackSnd _ k0CommE0.{u} ≫ k0CommE1.{u}) ≫
          overVertexMap (𝟙 FinitePointed.nerve.{u}) p
            ((commAlgebras p).ι.app (op ⦋0⦌) ((commAlgebras p : SSet.{u}).map v.op p2))
      rw [← CartesianMonoidalCategory.lift_fst
        (e' ≫ strictPullbackSnd _ k0CommE0.{u} ≫ k0CommE1.{u})
        (e' ≫ strictPullbackFst _ k0CommE0.{u}), Category.assoc, ← hF, ← ha,
        LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter,
        ← Category.assoc (lift _ _), ← Category.assoc (strictPullbackMapLeft _ _ _),
        ← Category.assoc e']
      refine congrArg (· ≫ (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p
        (𝟙 FinitePointed.nerve.{u}) (stdSimplex.obj n.unop)
        (SSet.yonedaEquiv.symm ((commAlgebras p).ι.app n p2))).val) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerLeft_fst]
        ext k x
        rfl
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd]
        ext k x
        rfl
    rwa [hEq])

/-- The generalized ∞-operad `Mod(C)^⊗ = Mod^{Comm}(C)^⊗` of modules over commutative algebras
(HA Definition 3.3.3.8 and Definition 4.5.1.1). -/
def commModulesOperad {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
  strictPullback (modTildeToPAlg p) (finStarProdCAlgToPAlg p)

/-- Structure map `Mod(C)^⊗ ⟶ N(Fin∗)`. -/
def commModulesOperadToFinStar {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    commModulesOperad p ⟶ FinitePointed.nerve.{u} :=
  strictPullbackSnd (modTildeToPAlg p) (finStarProdCAlgToPAlg p) ≫
    fst FinitePointed.nerve.{u} (commAlgebras p : SSet.{u})

/-- Forgetful map `Mod(C)^⊗ ⟶ CAlg(C)`. -/
def commModulesOperadToCAlg {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    commModulesOperad p ⟶ (commAlgebras p : SSet.{u}) :=
  strictPullbackSnd (modTildeToPAlg p) (finStarProdCAlgToPAlg p) ≫
    snd FinitePointed.nerve.{u} (commAlgebras p : SSet.{u})

/-- The underlying ∞-category `Mod(C) = Mod(C)^⊗ ×_{N(Fin∗)} {⟨1⟩}` (HA 4.5.1.1 / 4.5.1.3). -/
def commModules {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
  strictPullback (commModulesOperadToFinStar p)
    (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})

/-- Forgetful map `Mod(C) ⟶ CAlg(C)`. -/
def commModulesToCAlg {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    commModules p ⟶ (commAlgebras p : SSet.{u}) :=
  strictPullbackFst _ _ ≫ commModulesOperadToCAlg p

/-- The ∞-operad `Mod_A(C)^⊗ = Mod(C)^⊗ ×_{CAlg(C)} {A}` of modules over `A ∈ CAlg(C)`
(HA Definition 4.5.1.1). -/
def commModulesOverOperad {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  strictPullback (commModulesOperadToCAlg p)
    (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (commAlgebras p : SSet.{u}))

/-- Structure map `Mod_A(C)^⊗ ⟶ N(Fin∗)`. -/
def commModulesOverOperadToFinStar {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌) :
    commModulesOverOperad p A ⟶ FinitePointed.nerve.{u} :=
  strictPullbackFst _ _ ≫ commModulesOperadToFinStar p

/-- The underlying ∞-category `Mod_A(C) = Mod_A(C)^⊗ ×_{N(Fin∗)} {⟨1⟩}` (HA Definition 4.5.1.1). -/
def commModulesOver {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  strictPullback (commModulesOverOperadToFinStar p A)
    (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})

end

end Ch04S05S01

/-- Higher Algebra, Definition 4.5.1.1 (Sept 2017, p. 593). Let `p : C⊗ ⟶ N(Fin∗)` be a
generalized ∞-operad. We define `Mod(C)⊗` to be the generalized ∞-operad `Mod^{Comm}(C)⊗` of
Definition 3.3.3.8, formed as the fiber product
`Mod̃^{Comm}(C)⊗ ×_{pAlg_{/Comm}(C)} (N(Fin∗) × CAlg(C))`, where `K_Comm` is the nerve of the
category of semi-inert morphisms in `Fin∗` and `K^0_Comm` is its full subcategory of null morphisms.
For each commutative algebra `A ∈ CAlg(C)`, we define `Mod_A(C)⊗ = Mod(C)⊗ ×_{CAlg(C)} {A}` and
let `Mod_A(C)` be its underlying ∞-category (the fiber over `⟨1⟩`).

The specification verifies the structural properties asserted in Definition 4.5.1.1 and
§3.3.3:
1. `Mod(C)⊗` is a quasicategory, `Mod(C)⊗ ⟶ N(Fin∗)` is a generalized ∞-operad, and the
   forgetful projection `Mod(C)⊗ ⟶ CAlg(C)` is a categorical fibration.
2. The fiber `Mod(C)⊗ ×_{N(Fin∗)} {⟨0⟩}` maps isomorphically onto `CAlg(C)` via the forgetful
   projection (Remark 3.3.3.15).
3. For every `A ∈ CAlg(C)`, `Mod_A(C)⊗` is a quasicategory, `Mod_A(C)⊗ ⟶ N(Fin∗)` is an
   ∞-operad (Theorem 3.3.3.9), and its underlying simplicial set `Mod_A(C)` is a quasicategory. -/
def commutativeAlgebraModules : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}),
    Ch04S05S01.isGeneralizedInfinityOperad C p →
      ∃ (_ : (Ch04S05S01.commModulesOperad p).Quasicategory),
        Ch04S05S01.isGeneralizedInfinityOperad (Ch04S05S01.commModulesOperad p)
          (Ch04S05S01.commModulesOperadToFinStar p) ∧
        IsCategoricalFibration (Ch04S05S01.commModulesOperadToCAlg p) ∧
        IsIso (Ch04S05S01.strictPullbackFst (Ch04S05S01.commModulesOperadToFinStar p)
          (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 0)) :
            (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) ≫
          Ch04S05S01.commModulesOperadToCAlg p) ∧
        ∀ A : (Ch04S05S01.commAlgebras p : SSet.{u}) _⦋0⦌,
          ∃ (_ : (Ch04S05S01.commModulesOverOperad p A).Quasicategory),
            Ch04S05S01.isInfinityOperad (Ch04S05S01.commModulesOverOperad p A)
              (Ch04S05S01.commModulesOverOperadToFinStar p A) ∧
            (Ch04S05S01.commModulesOver p A).Quasicategory

end HASpec
