module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.Localizations
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge IsLocalizationMorphism
  IsReflectiveSubcategory evalAtVertex fullSubcategory nerveEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 2.2.4.14 (p. 216). Let `p : C ⟶ O` be a fibration of ∞-operads (with
structure maps `s : C ⟶ N(Fin∗)` and `r : O ⟶ N(Fin∗)`), and let `D := pullback p ev₀` be the
fiber product `C⊗ ×_{Fun({0}, O⊗)} Fun(Δ¹, O⊗)`. The `O`-monoidal envelope `Env_O(C)⊗` is
identified with the full subcategory `EnvSub = fullSubcategory D isActiveObj` spanned by those
objects `(c, g : p(c) ⟶ y)` whose arrow `g` is active in `O`.

The statement asserts:
* `Env` (`pullback p ((Act O r).ι ≫ ev₀)`) is canonically isomorphic to `EnvSub` compatibly with
  the projections to `C` and `Fun(Δ¹, O)`.
* The inclusion `EnvSub ⊆ D` admits a left adjoint (`IsReflectiveSubcategory isActiveObj`).
* A morphism `α : Δ¹ ⟶ D` exhibits its target `α(1)` as an `EnvSub`-localization of its source
  `α(0)` (`IsLocalizationMorphism isActiveObj α`) if and only if:
  (a) `α(1)` lies in `EnvSub` (its arrow in `O` is active),
  (b) the image of `α` in `C` (`α ≫ pullback.fst p ev₀`) is inert, and
  (c) the image of `α` in `O` under evaluation at `{1} ⊆ Δ¹`
      (`α ≫ pullback.snd p ev₀ ≫ evalAtVertex (vertex 1) O`) is an equivalence.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert and active edges are written
out as in Definition 2.1.2.3, and fibrations of ∞-operads as in Definition 2.1.2.10. -/
def monoidalEnvelopeReflective : Prop :=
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
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  let Arrow (O : SSet.{u}) : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj O
  let Act (O : SSet.{u}) (r : O ⟶ FinitePointed.nerve.{u}) : (Arrow O).Subcomplex :=
    fullSubcategory (Arrow O) fun α ↦
      activeEdge r ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O).symm
        (HomotopyCategory.objEquiv α))
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u})
    (s : C ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O), isInfinityOperad O r → isInfinityOperad C s →
    isOperadFibration s r p →
      let ev₀ : Arrow O ⟶ O := evalAtVertex (vertex 0) O
      let ev₁ : Arrow O ⟶ O := evalAtVertex (vertex 1) O
      let D : SSet.{u} := pullback p ev₀
      let Env : SSet.{u} := pullback p ((Act O r).ι ≫ ev₀)
      let isActiveObj : ObjectProperty D.HomotopyCategory := fun d ↦
        activeEdge r ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O).symm
          ((pullback.snd p ev₀).app (op ⦋0⦌) (HomotopyCategory.objEquiv d)))
      let EnvSub : D.Subcomplex := fullSubcategory D isActiveObj
      (∃ e : Env ≅ (EnvSub : SSet.{u}),
        e.hom ≫ EnvSub.ι ≫ pullback.fst p ev₀ = pullback.fst p ((Act O r).ι ≫ ev₀) ∧
        e.hom ≫ EnvSub.ι ≫ pullback.snd p ev₀ =
          pullback.snd p ((Act O r).ι ≫ ev₀) ≫ (Act O r).ι) ∧
      IsReflectiveSubcategory isActiveObj ∧
      ∀ α : (Δ[1] : SSet.{u}) ⟶ D,
        IsLocalizationMorphism isActiveObj α ↔
          isActiveObj (HomotopyCategory.mk (α.app (op ⦋0⦌) (vertex 1))) ∧
          inertEdge s (α ≫ pullback.fst p ev₀) ∧
          IsEquivalenceEdge (α ≫ pullback.snd p ev₀ ≫ ev₁)

end HASpec
