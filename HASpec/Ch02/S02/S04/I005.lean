module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration evalAtVertex fullSubcategory
  nerveEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 2.2.4.5 (p. 212). Let `p : C ⟶ N(Fin∗)` be an ∞-operad. Taking the
base ∞-operad of Proposition 2.2.4.4 to be the commutative ∞-operad `N(Fin∗)` gives a canonical
symmetric monoidal structure on the ∞-category `Cact` of active morphisms of `C`.

Explicitly, `Env` is the monoidal envelope `C ×_{N(Fin∗)} Act(N(Fin∗))` of Construction 2.2.4.1,
and `q : Env ⟶ N(Fin∗)` is evaluation at `{1} ⊆ Δ¹`. The statement asserts:
* `Env` is a quasicategory, and `q : Env ⟶ N(Fin∗)` is a symmetric monoidal ∞-category, i.e., a
  coCartesian fibration of ∞-operads over the commutative ∞-operad (Definition 2.1.2.13 and
  Example 2.1.2.18).
* `Cact` is a quasicategory, and the underlying ∞-category `EnvFiber` of `q` (its strict fiber over
  `⟨1⟩`) is canonically isomorphic to `Cact` compatibly with the projections to `C` (Remark
  2.2.4.3).

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Active edges are written out as in
Definition 2.1.2.3. -/
def activeSymmetricMonoidal : Prop :=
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
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  let Act : ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}).Subcomplex :=
    fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}) fun α ↦
      activeEdge (𝟙 FinitePointed.nerve.{u})
        ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) FinitePointed.nerve.{u}).symm
          (HomotopyCategory.objEquiv α))
  ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}), isInfinityOperad C p →
    let Env : SSet.{u} := pullback p (Act.ι ≫ evalAtVertex (vertex 0) FinitePointed.nerve.{u})
    let q : Env ⟶ FinitePointed.nerve.{u} :=
      pullback.snd _ _ ≫ Act.ι ≫ evalAtVertex (vertex 1) FinitePointed.nerve.{u}
    let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
    let EnvFiber : SSet.{u} :=
      pullback q (SSet.const one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
    let Cact : C.Subcomplex :=
      { obj n := {s | ∀ e : ⦋1⦌ ⟶ n.unop,
          activeEdge p (SSet.yonedaEquiv.symm (C.map e.op s))}
        map f s hs e := by
          have h := hs (e ≫ f.unop)
          rwa [op_comp, Functor.map_comp_apply] at h }
    ∃ _ : Env.Quasicategory,
      isOperadCocartesianFibration (𝟙 FinitePointed.nerve.{u}) q ∧
      (Cact : SSet.{u}).Quasicategory ∧
      ∃ e : EnvFiber ≅ (Cact : SSet.{u}),
        e.hom ≫ Cact.ι = pullback.fst _ _ ≫ pullback.fst _ _

end HASpec
