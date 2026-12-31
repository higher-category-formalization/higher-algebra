module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge evalAtVertex fullSubcategory nerveEdge simplicialLeftCone
  simplicialLeftConeFunctor simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 2.2.4.16 (p. 216). Let `Act` denote the full subcategory of
`Fun(Δ¹, N(Fin∗))` spanned by the active morphisms, and let `p : Act ⟶ N(Fin∗)` be evaluation at
the vertex `1` of `Δ¹`. Let `x` be an object of `Act` with `p(x) = ⟨n⟩`, and let `f i : x ⟶ xᵢ`
(`1 ≤ i ≤ n`) be `p`-coCartesian edges covering the inert maps `ρⁱ : ⟨n⟩ ⟶ ⟨1⟩`.

Then the edges `f i` determine a unique left cone `c : ⟨n⟩°^◁ ⟶ Act` with cone point `x` and legs
`f i`, and every such cone is a `p`-limit diagram.

The index set `⟨n⟩°` is the nerve `I` of the discrete category on `Fin n`. The cone `⟨n⟩°^◁` is
`simplicialLeftCone I = Δ[0] ⋆ I`, and `leg i : Δ[1] ⟶ simplicialLeftCone I` is the edge from the
cone point to the vertex `i`. The library notion `IsRelativeLimitDiagram p` is the dual of HTT
Definition 4.3.1.1. Active morphisms are defined as in Definition 2.1.2.1. -/
def activePointedRelativeLimit : Prop :=
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let activeArrow (e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ active f
  let vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  let Act : ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}).Subcomplex :=
    fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}) fun α ↦
      activeArrow ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) FinitePointed.nerve.{u}).symm
        (HomotopyCategory.objEquiv α))
  let p : (Act : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
    Act.ι ≫ evalAtVertex (vertex 1) FinitePointed.nerve.{u}
  ∀ (N : FinitePointed.{u}) (x : (Act : SSet.{u}) _⦋0⦌)
    (f : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ (Act : SSet.{u}))),
    p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
    (∀ i, stdSimplex.δ 1 ≫ f i = SSet.const x ∧ f i ≫ p = nerveEdge (ρ N i) ∧
      IsCocartesianEdge p (f i)) →
    let I : SSet.{u} := nerve (Discrete (ULift.{u} (Fin N.arity)))
    let leg (i : ULift.{u} (Fin N.arity)) : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone I :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialLeftConeFunctor.map (SSet.const (ComposableArrows.mk₀ (Discrete.mk i)))
    let isCone (c : simplicialLeftCone I ⟶ (Act : SSet.{u})) : Prop :=
      simplicialLeftConePoint.app I ≫ c = SSet.const x ∧ ∀ i, leg i ≫ c = f i
    (∃! c, isCone c) ∧ ∀ c, isCone c → IsRelativeLimitDiagram p c

end HASpec
