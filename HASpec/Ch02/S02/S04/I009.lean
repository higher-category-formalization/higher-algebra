module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration evalAtVertex fullSubcategory
  nerveEdge overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.2.4.9 (p. 213), with the preceding paragraph on the canonical
inclusion `i : C ⟶ Env p r`.

Let `p : C ⟶ O` be a fibration of ∞-operads (with structure maps `s : C ⟶ N(Fin∗)` and
`r : O ⟶ N(Fin∗)`), and let `Env := pullback p ((Act O r).ι ≫ ev₀)` be the `O`-monoidal envelope
of `C` (Construction 2.2.4.1), with target evaluation `p' : Env ⟶ O`. Let `q : D ⟶ O` be a
coCartesian fibration of ∞-operads.

The diagonal embedding `diag : O ⟶ Fun(Δ¹, O)` (`curry (snd Δ¹ O)`) lands in `Act O r` and pulls
back to a canonical inclusion `i : C ⟶ Env`, uniquely determined by `i ≫ pullback.fst = 𝟙 C` and
`i ≫ pullback.snd ≫ (Act O r).ι = p ≫ diag`. It satisfies `i ≫ p' = p` and is a map of ∞-operads.

`Fun a b` is `overMappingSpace (Over.mk a) (Over.mk b)`, the simplicial set of functors over `O`.
* `Mon` is the full subcategory of `Fun p' q` spanned by functors carrying `p'`-coCartesian edges
  to `q`-coCartesian edges (`Fun⊗_O(Env_O(C), D)`).
* `Alg` is the full subcategory of `Fun p q` spanned by maps of ∞-operads (`Alg_{C/O}(D)`).

The statement asserts that the canonical inclusion `i : C ⟶ Env` exists, is a map of ∞-operads
over `O`, and induces by precomposition a functor `R : Mon ⟶ Alg` (uniquely fixed by
`R ≫ Alg.ι ≫ pullback.fst = Mon.ι ≫ pullback.fst ≫ (pre i).app D`) which is a categorical
equivalence.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert and active edges are written
out as in Definition 2.1.2.3, fibrations of ∞-operads as in Definition 2.1.2.10, and coCartesian
fibrations of ∞-operads as in Definition 2.1.2.13. -/
def monoidalEnvelopeUniversalProperty : Prop :=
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
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  let Arrow (O : SSet.{u}) : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj O
  let Act (O : SSet.{u}) (r : O ⟶ FinitePointed.nerve.{u}) : (Arrow O).Subcomplex :=
    fullSubcategory (Arrow O) fun α ↦
      activeEdge r ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O).symm
        (HomotopyCategory.objEquiv α))
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  ∀ (O C D : SSet.{u}) [O.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (s : C ⟶ FinitePointed.nerve.{u})
    (p : C ⟶ O) (q : D ⟶ O),
    isInfinityOperad O r → isInfinityOperad C s → isOperadFibration s r p →
    isOperadCocartesianFibration r q →
      let ev₀ : Arrow O ⟶ O := evalAtVertex (vertex 0) O
      let ev₁ : Arrow O ⟶ O := evalAtVertex (vertex 1) O
      let Env : SSet.{u} := pullback p ((Act O r).ι ≫ ev₀)
      let p' : Env ⟶ O := pullback.snd p ((Act O r).ι ≫ ev₀) ≫ (Act O r).ι ≫ ev₁
      let diag : O ⟶ Arrow O := curry (snd (Δ[1] : SSet.{u}) O)
      let Mon : (Fun p' q).Subcomplex :=
        fullSubcategory (Fun p' q) fun F ↦
          ∀ e : (Δ[1] : SSet.{u}) ⟶ Env, IsCocartesianEdge p' e →
            IsCocartesianEdge q (e ≫ map (HomotopyCategory.objEquiv F))
      let Alg : (Fun p q).Subcomplex :=
        fullSubcategory (Fun p q) fun F ↦
          isOperadMap s (q ≫ r) (map (HomotopyCategory.objEquiv F))
      ∃ i : C ⟶ Env,
        i ≫ pullback.fst p ((Act O r).ι ≫ ev₀) = 𝟙 C ∧
        i ≫ pullback.snd p ((Act O r).ι ≫ ev₀) ≫ (Act O r).ι = p ≫ diag ∧
        i ≫ p' = p ∧
        isOperadMap s (p' ≫ r) i ∧
        ∃ R : (Mon : SSet.{u}) ⟶ (Alg : SSet.{u}),
          R ≫ Alg.ι ≫ pullback.fst _ _ = Mon.ι ≫ pullback.fst _ _ ≫ (pre i).app D ∧
          categoricalEquivalences R

end HASpec
