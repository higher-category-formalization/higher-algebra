module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.InfinityColimits
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory (IsColimitDiagram simplicialRightCone simplicialRightConeDiagram)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 3.1.1.18 (p. 328), expressed by comparing the conventions
of 3.1.3.5 and 3.4.4.6 for a single simplicial set `K`.

A coCartesian fibration of ∞-operads `q : C ⟶ O` is compatible with `K`-indexed colimits
when every fiber over a color admits them and the tensor functor of every operation
preserves them separately in each input. We use the tensor functor of Remark 2.1.2.16
for the operation `f` (printed `⊗_t`).

On the left we test every representative of the tensor functor and every section fixing
the other inputs. On the right we ask for one representative per operation and use the
explicit product slices. The edges over `ρ` and `β` already force the inputs and output
to lie over `⟨1⟩`. For a nullary operation there is no input to test. -/
def OperadicColimitCompatibilityCriterion : Prop :=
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
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let isSum {X : SSet.{u}} (r : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    r.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, r.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge r (SSet.yonedaEquiv.symm (e i).edge)
  let induced {X O : SSet.{u}} (p : X ⟶ O) {T T' : O _⦋0⦌} (g : Edge T T')
      (F : fiber p T ⟶ fiber p T') : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p T ∧ ι₁ ≫ H = F ≫ inc p T' ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isTensor {X O : SSet.{u}} (p : X ⟶ O) {N : FinitePointed.{u}}
      {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∃ (F : ∀ i, fiber p T ⟶ fiber p (T' i)) (L : fiber p T ⟶ fiber p U),
      (∀ i, induced p (g i) (F i)) ∧ induced p f L ∧ AreHomotopic (Pi.lift F ≫ G) L
  let admitsColimits (K E : SSet.{u}) : Prop :=
    ∀ d : K ⟶ E, ∃ d' : simplicialRightCone K ⟶ E,
      simplicialRightConeDiagram.app K ≫ d' = d ∧ IsColimitDiagram d'
  let preservesColimits (K : SSet.{u}) {E E' : SSet.{u}} (G : E ⟶ E') : Prop :=
    ∀ d' : simplicialRightCone K ⟶ E, IsColimitDiagram d' → IsColimitDiagram (d' ≫ G)
  let preservesColimitsInEach (K : SSet.{u}) {J : Type u} {E : J → SSet.{u}} {E' : SSet.{u}}
      (G : ∏ᶜ E ⟶ E') : Prop :=
    ∀ (i : J) (s : E i ⟶ ∏ᶜ E), s ≫ Pi.π E i = 𝟙 _ →
      (∀ j, j ≠ i → ∃ c, s ≫ Pi.π E j = SSet.const c) → preservesColimits K (s ≫ G)
  let slice {I : Type u} [DecidableEq I] {F : I → SSet.{u}} (i₀ : I) (x : ∀ i, (F i) _⦋0⦌) :
      F i₀ ⟶ ∏ᶜ F :=
    Pi.lift fun i ↦ if h : i = i₀ then eqToHom (by subst h; rfl) else SSet.const (x i)
  let preservesSeparately (K : SSet.{u}) {N : FinitePointed.{u}}
      {A : ULift.{u} (Fin N.arity) → SSet.{u}} {B : SSet.{u}} (G : (∏ᶜ A) ⟶ B) : Prop :=
    ∀ (i₀ : ULift.{u} (Fin N.arity)) (x : ∀ i, (A i) _⦋0⦌)
      (c : simplicialRightCone K ⟶ A i₀),
      IsColimitDiagram c → IsColimitDiagram (c ≫ slice i₀ x ≫ G)
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
    isInfinityOperad O r → isOperadCocartesianFibration r q →
    ∀ K : SSet.{u},
      ((∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = one → admitsColimits K (fiber q X)) ∧
      ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌)
        (T U : O _⦋0⦌) (g : ∀ m, Edge T (T' m)) (f : Edge T U),
        (∀ m, r.app (op ⦋0⦌) (T' m) = one) → r.app (op ⦋0⦌) U = one →
        isSum r T' T g → r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) →
        ∀ G, isTensor q g f G → preservesColimitsInEach K G) ↔
      ((∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = one →
        ∀ d : K ⟶ fiber q X, ∃ c : simplicialRightCone K ⟶ fiber q X,
          simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c) ∧
      (∀ (N : FinitePointed.{u}) (Xi : ULift.{u} (Fin N.arity) → O _⦋0⦌) (X Y : O _⦋0⦌)
        (g : ∀ i, Edge X (Xi i)) (f : Edge X Y), isSum r Xi X g →
        r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) →
        ∃ G, isTensor q g f G ∧ preservesSeparately K G))

end HASpec
