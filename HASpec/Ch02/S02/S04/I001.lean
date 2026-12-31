module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (snd)
open HigherToposTheory (IsCocartesianEdge evalAtVertex fullSubcategory nerveEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Construction 2.2.4.1 (p. 211). Let `r : O ⟶ N(Fin∗)` be an ∞-operad. The
subcomplex `Act O r` is the full subcategory of `Fun(Δ¹, O)` spanned by the active morphisms of
`O`. For a fibration of ∞-operads `p : C ⟶ O` (with structure map `s : C ⟶ N(Fin∗)`), the
`O`-monoidal envelope `Env p r` is the fiber product of `p : C ⟶ O` and evaluation at the vertex
`0` of `Δ¹` restricted to `Act O r`.

The construction prints no theorem, so the statement records its well-definedness and compares the
two presentations of the fiber product:
* `Act O r` is a quasicategory, its inclusion into `Fun(Δ¹, O)` is a categorical fibration (the
  active morphisms are closed under equivalence in `Fun(Δ¹, O)`), and evaluation at `0` restricts
  to a categorical fibration `Act O r ⟶ O`.
* For every fibration of ∞-operads `p : C ⟶ O`, the strict fiber product `Env p r` is a
  quasicategory, both projections `Env p r ⟶ C` and `Env p r ⟶ Act O r` are categorical fibrations,
  and `Env p r` is canonically isomorphic (compatibly with both projections) to the literal fiber
  product over `Fun({0}, O)` formed using restriction along `{0} ↪ Δ¹` (`stdSimplex.δ 1`) and the
  constant-functor isomorphism `O ⟶ Fun(Δ⁰, O)`.
* In the special case of the commutative ∞-operad (`O = N(Fin∗)`, `r = 𝟙 _`), the identity of
  `N(Fin∗)` is an ∞-operad and the structure map of every ∞-operad `C ⟶ N(Fin∗)` is a fibration
  of ∞-operads, so the envelope `Env(C)⊗` is defined for every ∞-operad.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert and active edges are written
out as in Definition 2.1.2.3, and fibrations of ∞-operads as in Definition 2.1.2.10. -/
def monoidalEnvelope : Prop :=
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
  let ev₀ (O : SSet.{u}) : Arrow O ⟶ O := evalAtVertex (vertex 0) O
  let Env {C O : SSet.{u}} (p : C ⟶ O) (r : O ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
    pullback p ((Act O r).ι ≫ ev₀ O)
  (∀ (O : SSet.{u}) [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}), isInfinityOperad O r →
    (Act O r : SSet.{u}).Quasicategory ∧
    IsCategoricalFibration (Act O r).ι ∧
    IsCategoricalFibration ((Act O r).ι ≫ ev₀ O) ∧
    ∀ (C : SSet.{u}) [C.Quasicategory] (s : C ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O),
      isInfinityOperad C s → isOperadFibration s r p →
        (Env p r).Quasicategory ∧
        IsCategoricalFibration (pullback.fst p ((Act O r).ι ≫ ev₀ O)) ∧
        IsCategoricalFibration (pullback.snd p ((Act O r).ι ≫ ev₀ O)) ∧
        let res₀ : Arrow O ⟶ (ihom (Δ[0] : SSet.{u})).obj O := (pre (stdSimplex.δ 1)).app O
        let const₀ : O ⟶ (ihom (Δ[0] : SSet.{u})).obj O := curry (snd (Δ[0] : SSet.{u}) O)
        ∃ e : Env p r ≅ pullback (p ≫ const₀) ((Act O r).ι ≫ res₀),
          e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
          e.hom ≫ pullback.snd _ _ = pullback.snd _ _) ∧
  (isInfinityOperad FinitePointed.nerve.{u} (𝟙 _) ∧
    ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}),
      isInfinityOperad C p → isOperadFibration p (𝟙 _) p)

end HASpec
