module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CardinalSmallness
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  fullSubcategory nerveEdge overMappingSpace overMappingSpaceVertexEquiv simplicialRightCone
  simplicialRightConeDiagram)
open HigherToposTheory.EssentiallySmallInfinityCategories (IsEssentiallyKappaSmall)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsKappaSmall
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u v

namespace HASpec

/-- Higher Algebra, Corollary 3.2.3.3 (p. 365). Let `κ` be an uncountable regular cardinal and let
`O^⊗` be an essentially `κ`-small ∞-operad. Let `p : C^⊗ ⟶ O^⊗` be a coCartesian fibration of
∞-operads which is compatible with `κ`-small colimits. Then `Alg_{/O}(C)` admits `κ`-small
colimits.

Essential `κ`-smallness of `O^⊗` is `IsEssentiallyKappaSmall O κ` (HTT Definition 5.4.1.3), and
`κ`-smallness of a simplicial set `K` is `IsKappaSmall K κ` (fewer than `κ` nondegenerate
simplices). `isInfinityOperad`, `isOperadCocartesianFibration`, and `AlgO = Alg_{/O}(C)` follow
Definitions 2.1.1.10, 2.1.2.13, and 2.1.3.1. Compatibility with `κ`-small colimits is Variant
3.1.1.19 applied to Definition 3.1.1.18: for every `κ`-small simplicial set `K`, every fiber `C_X`
(`X ∈ O`) admits `K`-indexed colimits and every tensor functor `⊗_f` preserves `K`-indexed colimits
separately in each variable. -/
def kappaSmallColimitsOfAlgebras : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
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
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let AdmitsColimitsOfShape (K A : SSet.{u}) : Prop :=
    ∀ d : K ⟶ A, ∃ c : simplicialRightCone K ⟶ A,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c
  let PreservesColimitsOfShape (K : SSet.{u}) {A B : SSet.{u}} (F : A ⟶ B) : Prop :=
    ∀ c : simplicialRightCone K ⟶ A, IsColimitDiagram c → IsColimitDiagram (c ≫ F)
  ∀ (κ : Cardinal.{v}), κ.IsRegular → Cardinal.aleph0.{v} < κ →
    ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O),
      isInfinityOperad O r → IsEssentiallyKappaSmall O κ → isOperadCocartesianFibration r p →
        let fiber (X : O _⦋0⦌) : SSet.{u} := pullback p (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)
        let isSum {N : FinitePointed.{u}} (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T : O _⦋0⦌)
            (g : ∀ i, Edge T (T' i)) : Prop :=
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
        let isTensor {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌}
            (g : ∀ i, Edge T (T' i)) (f : Edge T U) (G : (∏ᶜ fun i ↦ fiber (T' i)) ⟶ fiber U) :
            Prop :=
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
        let FunO : SSet.{u} := overMappingSpace (Over.mk (𝟙 O)) (Over.mk p)
        let secMap (F : FunO _⦋0⦌) : O ⟶ C :=
          (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk p) F).left
        let AlgO : FunO.Subcomplex :=
          fullSubcategory FunO fun F ↦
            isOperadMap r (p ≫ r) (secMap (HomotopyCategory.objEquiv F))
        (∀ K : SSet.{u}, IsKappaSmall K κ → CompatibleWithColimits K) →
          ∀ K : SSet.{u}, IsKappaSmall K κ → AdmitsColimitsOfShape K (AlgO : SSet.{u})

end HASpec
