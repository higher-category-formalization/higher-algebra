module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter6.SlicePresentability
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  IsPresentableQuasicategory simplicialRightCone simplicialRightConeDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u v

namespace HASpec

/-- Higher Algebra, Definition 3.4.4.1 (p. 435). Let `r : O ⟶ N(Fin∗)` be an ∞-operad. A fibration
of ∞-operads `q : C ⟶ O` is a *presentable `O`-monoidal ∞-category* (`isPresentableOMonoidal`) if:
1. `q` is a coCartesian fibration of ∞-operads (`IsCocartesianFibration q ∧ isInfinityOperad C (q ≫ r)`).
2. `q` is compatible with small colimits in the sense of Definition 3.1.1.18: for every `u`-small
   simplicial set `K : SSet.{v}` (`FunctorToTypes.Small.{u} K`),
   - for every object `X ∈ O` (lying over `⟨1⟩`), the fiber `C_X` admits `K`-indexed colimits, and
   - for every operation `f ∈ Mul_O({X_i}_{1 ≤ i ≤ n}, Y)`, the induced tensor functor
     `⊗_f : ∏_i C_{X_i} ⟶ C_Y` of Remark 2.1.2.16 preserves `K`-indexed colimits separately in each
     variable.
3. For each `X ∈ O` (lying over `⟨1⟩`), the fiber `C_X` is a presentable ∞-category
   (`IsPresentableQuasicategory.{u, v}`, HTT Definition 5.5.0.1 at smallness universe `u`).

Here `u` is the smallness universe and `v` is the ambient universe of the simplicial sets `O` and
`C`. Since Definition 3.4.4.1 introduces a definition without a separate printed theorem, we include
two canonical well-definedness and comparison assertions:
* Under (1), separate preservation of `K`-indexed colimits by `⊗_f` is independent of the choice of
  representing functor `G` satisfying `isTensor q g f G` (existential vs. universal quantification).
* Because every presentable ∞-category already admits all `u`-small colimits, `isPresentableOMonoidal`
  is equivalent to requiring (1), (3), and separate preservation of all `u`-small colimits for every
  choice of tensor functor `⊗_f`. -/
def presentableOMonoidal : Prop :=
  let inert {M N : FinitePointed.{v}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{v} (Fin N.arity), ∃! x : Option (ULift.{v} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{v}) (i : ULift.{v} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{v}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let isInfinityOperad (X : SSet.{v}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{v}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{v}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{v}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{v}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v' : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v'.op s)) f}
        map g s hs v' := by simpa using hs (v' ≫ g.unop) }
    let comparison {M N : FinitePointed.{v}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{v} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{v}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{v}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{v}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{v}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{v} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{v}) (z : ULift.{v} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let inertEdge {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v})
      (e : (Δ[1] : SSet.{v}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{v}) (f : M ⟶ N), e ≫ p = HigherToposTheory.nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v})
      (q : Y ⟶ FinitePointed.nerve.{v}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{v}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v})
      (q : Y ⟶ FinitePointed.nerve.{v}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let isOperadCocartesianFibration {X O : SSet.{v}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{v}) (q : X ⟶ O) : Prop :=
    IsCocartesianFibration q ∧ isInfinityOperad X (q ≫ r)
  let fiber {X S : SSet.{v}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{v} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{v}) ⟶ S)
  let inc {X S : SSet.{v}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let oneObj : FinitePointed.nerve.{v} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let isSum {X : SSet.{v}} (p : X ⟶ FinitePointed.nerve.{v}) {N : FinitePointed.{v}}
      (z : ULift.{v} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, p.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge p (SSet.yonedaEquiv.symm (e i).edge)
  let induced {X O : SSet.{v}} (q : X ⟶ O) {T T' : O _⦋0⦌} (g : Edge T T')
      (F : fiber q T ⟶ fiber q T') : Prop :=
    ∃ H : fiber q T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc q T ∧ ι₁ ≫ H = F ≫ inc q T' ∧
      H ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber q T) _⦋0⦌, IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ H)
  let isTensor {X O : SSet.{v}} (q : X ⟶ O) {N : FinitePointed.{v}}
      {T' : ULift.{v} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
      (G : (∏ᶜ fun i ↦ fiber q (T' i)) ⟶ fiber q U) : Prop :=
    ∃ (F : ∀ i, fiber q T ⟶ fiber q (T' i)) (L : fiber q T ⟶ fiber q U),
      (∀ i, induced q (g i) (F i)) ∧ induced q f L ∧ AreHomotopic (Pi.lift F ≫ G) L
  let slice {I : Type v} [DecidableEq I] {F : I → SSet.{v}} (i₀ : I) (x : ∀ i, (F i) _⦋0⦌) :
      F i₀ ⟶ ∏ᶜ F :=
    Pi.lift fun i ↦ if h : i = i₀ then eqToHom (by subst h; rfl) else SSet.const (x i)
  let preservesSeparately (K : SSet.{v}) {N : FinitePointed.{v}}
      {A : ULift.{v} (Fin N.arity) → SSet.{v}} {B : SSet.{v}} (G : (∏ᶜ A) ⟶ B) : Prop :=
    ∀ (i₀ : ULift.{v} (Fin N.arity)) (x : ∀ i, (A i) _⦋0⦌)
      (c : simplicialRightCone K ⟶ A i₀),
      IsColimitDiagram c → IsColimitDiagram (c ≫ slice i₀ x ≫ G)
  let compatibleWithColimits {C O : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v}) (q : C ⟶ O)
      (K : SSet.{v}) : Prop :=
    (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = oneObj →
      ∀ d : K ⟶ fiber q X, ∃ c : simplicialRightCone K ⟶ fiber q X,
        simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c) ∧
    (∀ (N : FinitePointed.{v}) (Xi : ULift.{v} (Fin N.arity) → O _⦋0⦌) (X Y : O _⦋0⦌)
      (g : ∀ i, Edge X (Xi i)) (f : Edge X Y), isSum r Xi X g →
      r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) →
      ∃ G, isTensor q g f G ∧ preservesSeparately K G)
  let isPresentableOMonoidal {C O : SSet.{v}} [C.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{v}) (q : C ⟶ O) : Prop :=
    isOperadCocartesianFibration r q ∧
    (∀ (K : SSet.{v}) [FunctorToTypes.Small.{u} K], compatibleWithColimits r q K) ∧
    (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = oneObj → IsPresentableQuasicategory.{u, v} (fiber q X))
  ∀ (O C : SSet.{v}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{v}) (q : C ⟶ O),
    isInfinityOperad O r → isInfinityOperad C (q ≫ r) → isOperadFibration (q ≫ r) r q →
      (isOperadCocartesianFibration r q →
        ∀ (K : SSet.{v}) (N : FinitePointed.{v}) (Xi : ULift.{v} (Fin N.arity) → O _⦋0⦌)
          (X Y : O _⦋0⦌) (g : ∀ i, Edge X (Xi i)) (f : Edge X Y), isSum r Xi X g →
          r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) →
          ((∃ G, isTensor q g f G ∧ preservesSeparately K G) ↔
            (∀ G, isTensor q g f G → preservesSeparately K G))) ∧
      (isPresentableOMonoidal r q ↔
        (isOperadCocartesianFibration r q ∧
          (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = oneObj →
            IsPresentableQuasicategory.{u, v} (fiber q X)) ∧
          (∀ (K : SSet.{v}) [FunctorToTypes.Small.{u} K]
            (N : FinitePointed.{v}) (Xi : ULift.{v} (Fin N.arity) → O _⦋0⦌)
            (X Y : O _⦋0⦌) (g : ∀ i, Edge X (Xi i)) (f : Edge X Y), isSum r Xi X g →
            r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) →
            ∀ G, isTensor q g f G → preservesSeparately K G)))

end HASpec
