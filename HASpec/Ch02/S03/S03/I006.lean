module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCocartesianEdge IsWeaklyContractible fullSubcategory
  nerveEdge simplicialOvercategory simplicialOvercategoryProjection simplicialUndercategory
  simplicialUndercategoryProjection simplicialUndercategoryVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.3.3.6 (p. 260). Let `p : O ⟶ N(Fin∗)` be an ∞-operad.
A categorical fibration `f : C ⟶ O` is an *approximation* to `O` if:
(1) for every `c : C _⦋0⦌` over `N` and every `i : Fin N.arity`, there exists a locally
    `(f ≫ p)`-coCartesian edge `α : Δ[1] ⟶ C` starting at `c` covering `ρ N i` such that `α ≫ f`
    is inert in `O`;
(2) for every `c : C _⦋0⦌` and active edge `α : Δ[1] ⟶ O` with target `f(c)`, there exists an
    `f`-Cartesian edge `α' : Δ[1] ⟶ C` with target `c` lifting `α`.

A categorical fibration `f : C ⟶ O` is a *weak approximation* to `O` if it satisfies (1) and:
(2') for every `c : C _⦋0⦌` and vertex `αVert` of `O_{/f(c)}` (an arbitrary morphism
     `α : X ⟶ f(c)` in `O`), the full subcategory `E ⊆ C_{/c} ×_{O_{/f(c)}} (O_{/f(c)})_{αVert/}`
     spanned by pairs `(β : c' ⟶ c, γ : X ⟶ f(c'))` with `γ` inert in `O` is weakly contractible.

An arbitrary functor `f : C ⟶ O` between quasicategories is a (weak) approximation if it factors
as `f = f' ≫ f''` where `f'` is a categorical equivalence and `f''` is a categorical fibration
which is a (weak) approximation to `O`.

The definition prints no theorem claim. The checks below verify non-vacuity and immediate
inclusion: for every ∞-operad `(O, p)`, `𝟙 O` is an approximation and a weak approximation (both
as a categorical fibration and in the general sense), and every categorical-fibration (weak)
approximation is a (weak) approximation in the general sense. -/
def operadApproximation : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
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
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let isLocallyCocartesianEdge {X S : SSet.{u}} (q : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    IsCocartesianEdge (pullback.snd q (e ≫ q))
      (pullback.lift e (𝟙 (Δ[1] : SSet.{u})) (Category.id_comp _).symm)
  let cond1 {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
    ∀ (c : C _⦋0⦌) (N : FinitePointed.{u}),
      (f ≫ p).app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
      ∀ i : ULift.{u} (Fin N.arity),
        ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
          stdSimplex.δ 1 ≫ e = SSet.const c ∧
          e ≫ f ≫ p = nerveEdge (ρ N i) ∧
          isLocallyCocartesianEdge (f ≫ p) e ∧
          inertEdge p (e ≫ f)
  let cond2 {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
    ∀ (c : C _⦋0⦌) (α : (Δ[1] : SSet.{u}) ⟶ O),
      stdSimplex.δ 0 ≫ α = SSet.const (f.app (op ⦋0⦌) c) →
      activeEdge p α →
      ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
        stdSimplex.δ 0 ≫ e = SSet.const c ∧ e ≫ f = α ∧ IsCartesianEdge f e
  let cond2' {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
    ∀ (c : C _⦋0⦌),
      let OverC : SSet.{u} := simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
      let OverFC : SSet.{u} :=
        simplicialOvercategory (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O)
      let overF : OverC ⟶ OverFC :=
        Functor.whiskerLeft _ (CategoryTheory.yoneda.map (Under.homMk f (SSet.const_comp c f)))
      ∀ αVert : OverFC _⦋0⦌,
        let Underα : SSet.{u} :=
          simplicialUndercategory (SSet.const αVert : (Δ[0] : SSet.{u}) ⟶ OverFC)
        let PBase : SSet.{u} :=
          pullback overF (simplicialUndercategoryProjection
            (SSet.const αVert : (Δ[0] : SSet.{u}) ⟶ OverFC))
        let E : PBase.Subcomplex :=
          fullSubcategory PBase fun x ↦
            let u : Underα _⦋0⦌ :=
              (pullback.snd overF (simplicialUndercategoryProjection
                (SSet.const αVert : (Δ[0] : SSet.{u}) ⟶ OverFC))).app (op ⦋0⦌)
                (HomotopyCategory.objEquiv x)
            let γ : (Δ[1] : SSet.{u}) ⟶ O :=
              (simplicialJoinStdIso 0 0).inv ≫
                (simplicialUndercategoryVertexEquiv
                  (SSet.const αVert : (Δ[0] : SSet.{u}) ⟶ OverFC) u).val ≫
                simplicialOvercategoryProjection
                  (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O)
            inertEdge p γ
        IsWeaklyContractible (E : SSet.{u})
  let isCatFibApprox {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
    IsCategoricalFibration f ∧ cond1 p f ∧ cond2 p f
  let isCatFibWeakApprox {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
    IsCategoricalFibration f ∧ cond1 p f ∧ cond2' p f
  let isApprox {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
    ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (f' : C ⟶ C') (f'' : C' ⟶ O),
      f' ≫ f'' = f ∧ IsCategoricalEquivalence f' ∧ isCatFibApprox p f''
  let isWeakApprox {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
    ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (f' : C ⟶ C') (f'' : C' ⟶ O),
      f' ≫ f'' = f ∧ IsCategoricalEquivalence f' ∧ isCatFibWeakApprox p f''
  ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}), isInfinityOperad O p →
    isCatFibApprox p (𝟙 O) ∧ isCatFibWeakApprox p (𝟙 O) ∧
      isApprox p (𝟙 O) ∧ isWeakApprox p (𝟙 O) ∧
      ∀ (C : SSet.{u}) [C.Quasicategory] (f : C ⟶ O),
        (isCatFibApprox p f → isApprox p f) ∧
        (isCatFibWeakApprox p f → isWeakApprox p f)

end HASpec
