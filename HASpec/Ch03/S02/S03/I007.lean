module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.SiftedSimplicialSets
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  IsSifted simplicialRightCone simplicialRightConeDiagram)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 3.2.3.7 (p. 367). Suppose that `K` is sifted and `p : C ⟶ O` is a
coCartesian fibration of ∞-operads compatible with `K`-indexed colimits. For each edge
`f : X ⟶ Y` of `O`, the transport along `f` takes every colimit cone of shape `K` in the strict
fiber over `X` to a colimit cone in the strict fiber over `Y`.

Compatibility is as in Definition 3.1.1.18 and Lemma 3.2.3.4. Each unary fiber admits
`K`-indexed colimits. For each operation `f` over the fold `β N`, the tensor functor determined
by `f` and the inert projections of its source preserves `K`-indexed colimits separately in
each variable. The other coordinates are fixed at the vertices `x j` of their fibers.
An induced transport uses a cylinder over the given edge, with the two fiber endpoint maps
and a `p`-coCartesian edge at each vertex of the source fiber. -/
def siftedColimitPreservationOfOperadicTransports : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity),
      ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
      N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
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
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶
          ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N →
        ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
          (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let AdmitsColimitsOfShape (K A : SSet.{u}) : Prop :=
    ∀ d : K ⟶ A, ∃ c : simplicialRightCone K ⟶ A,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c
  let PreservesColimitsOfShape (K : SSet.{u}) {A B : SSet.{u}} (F : A ⟶ B) : Prop :=
    ∀ c : simplicialRightCone K ⟶ A, IsColimitDiagram c → IsColimitDiagram (c ≫ F)
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O),
    isInfinityOperad O r → IsCocartesianFibration p → isInfinityOperad C (p ≫ r) →
      let fiber (X : O _⦋0⦌) : SSet.{u} :=
        pullback p (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)
      let isSum {N : FinitePointed.{u}} (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌)
          (T : O _⦋0⦌) (g : ∀ i, Edge T (T' i)) : Prop :=
        r.app (op ⦋0⦌) T = ComposableArrows.mk₀ N ∧
          ∀ i, r.app (op ⦋1⦌) (g i).edge = ComposableArrows.mk₁ (ρ N i) ∧
            IsCocartesianEdge r (SSet.yonedaEquiv.symm (g i).edge)
      let multimorphism (N : FinitePointed.{u}) {T U : O _⦋0⦌} (f : Edge T U) : Prop :=
        r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N)
      let induced {T T' : O _⦋0⦌} (g : Edge T T') (F : fiber T ⟶ fiber T') : Prop :=
        ∃ H : fiber T ⊗ Δ[1] ⟶ C,
          ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
          H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
          ∀ c : (fiber T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
      let isTensor {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌}
          {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
          (G : (∏ᶜ fun i ↦ fiber (T' i)) ⟶ fiber U) : Prop :=
        ∃ (F : ∀ i, fiber T ⟶ fiber (T' i)) (L : fiber T ⟶ fiber U),
          (∀ i, induced (g i) (F i)) ∧ induced f L ∧ AreHomotopic (Pi.lift F ≫ G) L
      let sliceMap {N : FinitePointed.{u}} (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌)
          (i : ULift.{u} (Fin N.arity)) (x : ∀ j, (fiber (T' j)) _⦋0⦌) :
          fiber (T' i) ⟶ (∏ᶜ fun j ↦ fiber (T' j)) :=
        Pi.lift fun j ↦
          if h : j = i then eqToHom (congrArg (fun k ↦ fiber (T' k)) h.symm)
          else SSet.const (x j)
      let CompatibleWithColimits (K : SSet.{u}) : Prop :=
        (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
          AdmitsColimitsOfShape K (fiber X)) ∧
        ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
          (g : ∀ i, Edge T (T' i)) (f : Edge T U) (G : (∏ᶜ fun i ↦ fiber (T' i)) ⟶ fiber U),
          isSum T' T g → multimorphism N f → isTensor g f G →
            ∀ (i : ULift.{u} (Fin N.arity)) (x : ∀ j, (fiber (T' j)) _⦋0⦌),
              PreservesColimitsOfShape K (sliceMap T' i x ≫ G)
      ∀ (K : SSet.{u}), IsSifted K → CompatibleWithColimits K →
        ∀ (X Y : O _⦋0⦌) (f : Edge X Y) (F : fiber X ⟶ fiber Y),
          induced f F → PreservesColimitsOfShape K F

end HASpec
