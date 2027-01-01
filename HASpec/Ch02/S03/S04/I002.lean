module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (snd)
open HigherToposTheory (IsCocartesianEdge IsWeaklyContractible
  fullSubcategory horn22LeftConeIsoSquare nerveEdge overMappingSpace overMappingSpaceHomEquiv
  overMappingSpaceVertexEquiv simplicialOvercategory simplicialOvercategoryProjection)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge squareRightEdge
  squareTopEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinInr)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.3.4.2 (September 2017, p. 274). An ∞-operad family (that is, a
generalized ∞-operad `q : O ⟶ N(Fin∗)` as in Definition 2.3.2.1) is *reduced* if `O_{⟨0⟩}` is a
Kan complex and, for each object `X ∈ O_{⟨0⟩}`, the ∞-operad `O_{/X} ⟶ N(Fin∗)` is reduced (in the
sense of Definition 2.3.4.1).

Here `isGeneralizedInfinityOperad` encodes Definition 2.3.2.1:
* (1) coCartesian lifts of inert morphisms;
* (2) for every inert pushout square `σ : Δ¹ ⊗ Δ¹ ⟶ N(Fin∗)`, the restriction functor from
  `q`-coCartesian lifts of `σ` to `q`-coCartesian lifts of its cospan `Λ²₂ ↪ Δ¹ ⊗ Δ¹` is a
  categorical equivalence (expressing that the induced square of fibers is a pullback square of
  ∞-categories);
* (3) every `q`-coCartesian lift of such a square `σ` is a `q`-limit diagram.

Since no library predicate exists for comparison, the proposition checks the definition by four
assertions:
* Well-definedness: for any generalized ∞-operad `O ⟶ N(Fin∗)` with `O_{⟨0⟩}` a Kan complex and
  every `X` over `⟨0⟩`, the overcategory `O_{/X}` is a quasicategory and `O_{/X} ⟶ N(Fin∗)` is an
  ∞-operad.
* Compatibility with Definition 2.3.4.1 (Remark 2.3.4.3): an ∞-operad is reduced as an ∞-operad if
  and only if it is reduced as a generalized ∞-operad.
* Invariance of `isReducedGeneralized` under equivalences of generalized ∞-operads.
* For every Kan complex `C`, the product `C ⊗ N(Fin∗) ⟶ N(Fin∗)` is a reduced generalized
  ∞-operad. -/
def reducedOperadFamily : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let zero : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 0)
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let mapOver {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
      (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
      (rightMappingSpace x y).Subcomplex :=
    { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
        p.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)).edge =
          ComposableArrows.mk₁ f}
      map g s hs v := by simpa using hs (v ≫ g.unop) }
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver p x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver p x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver p x (z i) (f ≫ ρ N i)).ι =
          (mapOver p x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let c1 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let c2 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let c3 : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    c1 ∧ c2 ∧ c3
  let isInertPushoutSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ (M N M' N' : FinitePointed.{u}) (a : M ⟶ N) (b : M ⟶ M') (c : N ⟶ N') (d : M' ⟶ N'),
      a ≫ c = b ≫ d ∧ inert a ∧ inert b ∧ inert c ∧ inert d ∧
      squareTopEdge σ = nerveEdge a ∧ squareLeftEdge σ = nerveEdge b ∧
      squareRightEdge σ = nerveEdge c ∧ squareBottomEdge σ = nerveEdge d ∧
      (∀ x : ULift.{u} (Fin M.arity), a.toFun (some x) ≠ none ∨ b.toFun (some x) ≠ none) ∧
      ∀ x : ULift.{u} (Fin M.arity), a.toFun (some x) ≠ none → b.toFun (some x) ≠ none →
        (a ≫ c).toFun (some x) ≠ none
  let K : SSet.{u} := (horn 2 (2 : Fin 3) : SSet.{u})
  let incK : K ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ horn22LeftConeIsoSquare.hom
  let isGeneralizedInfinityOperad (X : SSet.{u}) [X.Quasicategory]
      (q : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let g1 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x : X _⦋0⦌, q.app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
        ∃ (y : X _⦋0⦌) (e : Edge x y), q.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f ∧
          IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)
    let g2 : Prop := ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u},
      isInertPushoutSquare σ →
        let sqSpace := overMappingSpace (Over.mk σ) (Over.mk q)
        let kSpace := overMappingSpace (Over.mk (incK ≫ σ)) (Over.mk q)
        let sqCocart : sqSpace.Subcomplex := fullSubcategory sqSpace fun F ↦
          ∀ e : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1],
            IsCocartesianEdge q
              (e ≫ (overMappingSpaceVertexEquiv (Over.mk σ) (Over.mk q)
                (HomotopyCategory.objEquiv F)).left)
        let kCocart : kSpace.Subcomplex := fullSubcategory kSpace fun F ↦
          ∀ e : (Δ[1] : SSet.{u}) ⟶ K,
            IsCocartesianEdge q
              (e ≫ (overMappingSpaceVertexEquiv (Over.mk (incK ≫ σ)) (Over.mk q)
                (HomotopyCategory.objEquiv F)).left)
        let resAll : sqSpace ⟶ kSpace :=
          (overMappingSpaceHomEquiv (Over.mk (incK ≫ σ)) (Over.mk q) sqSpace).symm
            ⟨incK ▷ sqSpace ≫ (overMappingSpaceHomEquiv (Over.mk σ) (Over.mk q) sqSpace (𝟙 _)).val,
              by
                rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property,
                  ← Category.assoc]
                simp [CartesianMonoidalCategory.whiskerRight_fst]⟩
        ∃ res : (sqCocart : SSet.{u}) ⟶ (kCocart : SSet.{u}),
          res ≫ kCocart.ι = sqCocart.ι ≫ resAll ∧ categoricalEquivalences res
    let g3 : Prop := ∀ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})
      (σbar : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X),
      isInertPushoutSquare σ → σbar ≫ q = σ →
        (∀ e : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1], IsCocartesianEdge q (e ≫ σbar)) →
          IsRelativeLimitDiagram q (horn22LeftConeIsoSquare.hom ≫ σbar)
    g1 ∧ g2 ∧ g3
  let inertEdge {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ q = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge q e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isUnital (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∀ (s x : X _⦋0⦌), p.app (op ⦋0⦌) s = zero → p.app (op ⦋0⦌) x = one →
      IsWeaklyContractible (mapOver p s x (β (FinitePointed.obj 0)) : SSet.{u})
  let isReducedOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    isUnital X p ∧ (fiber p one).KanComplex ∧ IsWeaklyContractible (fiber p one)
  let isReducedGeneralized (X : SSet.{u}) [X.Quasicategory]
      (q : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    (fiber q zero).KanComplex ∧
    ∀ X₀ : X _⦋0⦌, q.app (op ⦋0⦌) X₀ = zero →
      let OX : SSet.{u} := simplicialOvercategory (SSet.const X₀ : (Δ[0] : SSet.{u}) ⟶ X)
      let qX : OX ⟶ FinitePointed.nerve.{u} := simplicialOvercategoryProjection _ ≫ q
      ∃ _ : OX.Quasicategory, isReducedOperad OX qX
  (∀ (X : SSet.{u}) [X.Quasicategory] (q : X ⟶ FinitePointed.nerve.{u}),
    isGeneralizedInfinityOperad X q → (fiber q zero).KanComplex →
      ∀ X₀ : X _⦋0⦌, q.app (op ⦋0⦌) X₀ = zero →
        let OX : SSet.{u} := simplicialOvercategory (SSet.const X₀ : (Δ[0] : SSet.{u}) ⟶ X)
        ∃ _ : OX.Quasicategory, isInfinityOperad OX (simplicialOvercategoryProjection _ ≫ q)) ∧
  (∀ (X : SSet.{u}) [X.Quasicategory] (q : X ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad X q →
      isGeneralizedInfinityOperad X q ∧ (isReducedOperad X q ↔ isReducedGeneralized X q)) ∧
  (∀ (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y),
    isGeneralizedInfinityOperad X p → isGeneralizedInfinityOperad Y q →
      isOperadMap p q F → categoricalEquivalences F →
        (isReducedGeneralized X p ↔ isReducedGeneralized Y q)) ∧
  ∀ (C : SSet.{u}) [C.KanComplex],
    ∃ _ : (C ⊗ FinitePointed.nerve.{u}).Quasicategory,
      isGeneralizedInfinityOperad (C ⊗ FinitePointed.nerve.{u}) (snd C FinitePointed.nerve.{u}) ∧
      isReducedGeneralized (C ⊗ FinitePointed.nerve.{u}) (snd C FinitePointed.nerve.{u})

end HASpec
