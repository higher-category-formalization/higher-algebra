module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
public import HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter6.SlicePresentability
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsAccessibleQuasicategory IsCocartesianEdge
  IsCocartesianFibration IsColimitDiagram IsKappaFiltered simplicialRightCone
  simplicialRightConeDiagram)
open HigherToposTheory.AccessibleFunctorsDefinition (IsAccessibleFunctor)
open HigherToposTheory.EssentiallySmallInfinityCategories (IsEssentiallySmall)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 3.2.3.4 (p. 366). Let `O^⊗` be an essentially small ∞-operad, and let
`p : C^⊗ ⟶ O^⊗` be a coCartesian fibration of ∞-operads. The following conditions are equivalent:
(1) For each `X ∈ O`, the fiber `C_X` is accessible, and `p` is compatible with `κ`-filtered
    colimits for `κ` sufficiently large.
(2) Each fiber of `p` is accessible, and for every morphism `f : X ⟶ Y` in `O^⊗`, the associated
    functor `f_! : C^⊗_X ⟶ C^⊗_Y` is accessible.

Small refers to the universe `u`, and accessible ∞-categories live in `SSet.{u + 1}`. Essential
smallness of `O^⊗` is `IsEssentiallySmall.{u, u + 1} O` (HTT Definition 5.4.1.3). Accessibility of
∞-categories is `IsAccessibleQuasicategory.{u, u + 1}` (equivalent on `SSet.{u + 1}` to literal
HTT Definition 5.4.2.1 `IsIndAccessible.{u}`), and accessibility of functors is
`AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}` (HTT Definition 5.4.2.5). Compatibility with
`κ`-filtered colimits for `κ` sufficiently large means that there exists a `u`-small regular
cardinal `κ₀` such that for every `u`-small regular cardinal `κ ≥ κ₀` and every `u`-small
`κ`-filtered simplicial set `K`, `p` is compatible with `K`-indexed colimits (Definition 3.1.1.18).
`isInfinityOperad` and `isOperadCocartesianFibration` follow Definitions 2.1.1.10 and 2.1.2.13. -/
def accessibleOperadFibration : Prop :=
  let inert {M N : FinitePointed.{u + 1}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u + 1} (Fin N.arity),
      ∃! x : Option (ULift.{u + 1} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u + 1}) (i : ULift.{u + 1} (Fin N.arity)) :
      N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u + 1}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let isInfinityOperad (X : SSet.{u + 1}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u + 1}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u + 1}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u + 1}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u + 1}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u + 1}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u + 1} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u + 1}) ⟶
          ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u + 1}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u + 1}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u + 1}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N →
        ∀ (z : ULift.{u + 1} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
          (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u + 1}) (z : ULift.{u + 1} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let isOperadCocartesianFibration {X O : SSet.{u + 1}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u + 1}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let AdmitsColimitsOfShape (K A : SSet.{u + 1}) : Prop :=
    ∀ d : K ⟶ A, ∃ c : simplicialRightCone K ⟶ A,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c
  let PreservesColimitsOfShape (K : SSet.{u + 1}) {A B : SSet.{u + 1}} (F : A ⟶ B) : Prop :=
    ∀ c : simplicialRightCone K ⟶ A, IsColimitDiagram c → IsColimitDiagram (c ≫ F)
  ∀ (O C : SSet.{u + 1}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u + 1}) (p : C ⟶ O),
    isInfinityOperad O r → IsEssentiallySmall.{u, u + 1} O → isOperadCocartesianFibration r p →
      let fiber (X : O _⦋0⦌) : SSet.{u + 1} :=
        pullback p (SSet.const X : (Δ[0] : SSet.{u + 1}) ⟶ O)
      let isSum {N : FinitePointed.{u + 1}} (T' : ULift.{u + 1} (Fin N.arity) → O _⦋0⦌)
          (T : O _⦋0⦌) (g : ∀ i, Edge T (T' i)) : Prop :=
        r.app (op ⦋0⦌) T = ComposableArrows.mk₀ N ∧
          ∀ i, r.app (op ⦋1⦌) (g i).edge = ComposableArrows.mk₁ (ρ N i) ∧
            IsCocartesianEdge r (SSet.yonedaEquiv.symm (g i).edge)
      let multimorphism (N : FinitePointed.{u + 1}) {T U : O _⦋0⦌} (f : Edge T U) : Prop :=
        r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N)
      let induced {T T' : O _⦋0⦌} (g : Edge T T') (F : fiber T ⟶ fiber T') : Prop :=
        ∃ H : fiber T ⊗ Δ[1] ⟶ C,
          ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
          H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
          ∀ c : (fiber T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
      let isTensor {N : FinitePointed.{u + 1}} {T' : ULift.{u + 1} (Fin N.arity) → O _⦋0⦌}
          {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
          (G : (∏ᶜ fun i ↦ fiber (T' i)) ⟶ fiber U) : Prop :=
        ∃ (F : ∀ i, fiber T ⟶ fiber (T' i)) (L : fiber T ⟶ fiber U),
          (∀ i, induced (g i) (F i)) ∧ induced f L ∧ AreHomotopic (Pi.lift F ≫ G) L
      let sliceMap {N : FinitePointed.{u + 1}} (T' : ULift.{u + 1} (Fin N.arity) → O _⦋0⦌)
          (i : ULift.{u + 1} (Fin N.arity)) (x : ∀ j, (fiber (T' j)) _⦋0⦌) :
          fiber (T' i) ⟶ (∏ᶜ fun j ↦ fiber (T' j)) :=
        Pi.lift fun j ↦
          if h : j = i then eqToHom (congrArg (fun k ↦ fiber (T' k)) h.symm)
          else SSet.const (x j)
      let CompatibleWithColimits (K : SSet.{u + 1}) : Prop :=
        (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
          AdmitsColimitsOfShape K (fiber X)) ∧
        ∀ (N : FinitePointed.{u + 1}) (T' : ULift.{u + 1} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
          (g : ∀ i, Edge T (T' i)) (f : Edge T U) (G : (∏ᶜ fun i ↦ fiber (T' i)) ⟶ fiber U),
          isSum T' T g → multimorphism N f → isTensor g f G →
            ∀ (i : ULift.{u + 1} (Fin N.arity)) (x : ∀ j, (fiber (T' j)) _⦋0⦌),
              PreservesColimitsOfShape K (sliceMap T' i x ≫ G)
      ((∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
          IsAccessibleQuasicategory.{u, u + 1} (fiber X)) ∧
        ∃ κ₀ : Cardinal.{u}, κ₀.IsRegular ∧
          ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
            ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K],
              IsKappaFiltered K κ → CompatibleWithColimits K) ↔
      ((∀ X : O _⦋0⦌, IsAccessibleQuasicategory.{u, u + 1} (fiber X)) ∧
        ∀ (X Y : O _⦋0⦌) (f : Edge X Y) (F : fiber X ⟶ fiber Y),
          induced f F → IsAccessibleFunctor.{u} F)

end HASpec
