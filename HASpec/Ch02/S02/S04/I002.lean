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
open CartesianMonoidalCategory (lift)
open HigherToposTheory (IsCocartesianEdge evalAtVertex fullSubcategory nerveEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.2.4.2 (p. 211). For a fibration of ∞-operads `p : C ⟶ O`, the
`O`-monoidal envelope `Env p r` of Construction 2.2.4.1 is identified with the ∞-category of pairs
`(c, α)` where `c` is an object of `C` and `α : p(c) ⟶ x` is an active morphism in `O`.

The remark is stated explicitly on objects and on morphisms (1-simplices):
* `Φ` gives a bijection between the vertices of `Env p r` and the type `ObjPair` of triples
  `(c, x, α)` where `c` is a vertex of `C`, `x` is a vertex of `O`, and `α : Edge (p c) x` is an
  active edge of `O`. The three equations fix `Φ` on the projection to `C`, the target evaluation
  at `{1} ⊆ Δ¹`, and the active arrow in `O`.
* `Ψ` gives a bijection between edges `Δ¹ ⟶ Env p r` and the type `MorPair` of pairs `(f, σ)`
  where `f : Δ¹ ⟶ C` is an edge of `C` and `σ : Δ¹ × Δ¹ ⟶ O` is a square in `O` whose `{0} × Δ¹`
  restriction is `f ≫ p` and whose `Δ¹ × {0}` and `Δ¹ × {1}` restrictions are active edges in `O`.
  The two equations fix `Ψ` by the first projection to `C` and the uncurried second projection to
  `Fun(Δ¹, O)`.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert and active edges are written
out as in Definition 2.1.2.3, and fibrations of ∞-operads as in Definition 2.1.2.10. -/
def monoidalEnvelopeObjects : Prop :=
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
      let Env : SSet.{u} := pullback p ((Act O r).ι ≫ ev₀)
      let fstEnv : Env ⟶ C := pullback.fst p ((Act O r).ι ≫ ev₀)
      let sndEnv : Env ⟶ (Act O r : SSet.{u}) := pullback.snd p ((Act O r).ι ≫ ev₀)
      let ObjPair : Type u :=
        Σ (c : C _⦋0⦌) (x : O _⦋0⦌),
          { α : Edge (p.app (op ⦋0⦌) c) x // activeEdge r (SSet.yonedaEquiv.symm α.edge) }
      let MorPair : Type u :=
        { pair : ((Δ[1] : SSet.{u}) ⟶ C) × ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ O) //
          lift (SSet.const (vertex 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ pair.2 = pair.1 ≫ p ∧
          activeEdge r (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (vertex 0)) ≫ pair.2) ∧
          activeEdge r (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (vertex 1)) ≫ pair.2) }
      (∃ Φ : Env _⦋0⦌ ≃ ObjPair, ∀ e : Env _⦋0⦌,
        (Φ e).1 = fstEnv.app (op ⦋0⦌) e ∧
        (Φ e).2.1 = (sndEnv ≫ (Act O r).ι ≫ ev₁).app (op ⦋0⦌) e ∧
        SSet.yonedaEquiv.symm (Φ e).2.2.1.edge =
          (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O).symm
            ((sndEnv ≫ (Act O r).ι).app (op ⦋0⦌) e)) ∧
      ∃ Ψ : ((Δ[1] : SSet.{u}) ⟶ Env) ≃ MorPair, ∀ h : (Δ[1] : SSet.{u}) ⟶ Env,
        (Ψ h).1.1 = h ≫ fstEnv ∧
        (Ψ h).1.2 = MonoidalClosed.uncurry (h ≫ sndEnv ≫ (Act O r).ι)

end HASpec
