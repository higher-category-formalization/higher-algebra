module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.JoinExtensions
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.SimplicialJoin

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  SimplicialMap.IsFullyFaithful fullSubcategory nerveEdge overMappingSpace
  overMappingSpaceHomEquiv overMappingSpaceVertexEquiv trivialKanFibrations)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsInitial joinExtensions
  joinExtensionsArrow joinExtensionsProjection joinExtensionsSimplexEquiv rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 4.8.2.9 (September 2017, p. 719).

Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category with underlying ∞-category `C`. The
unit object `1 ∈ C` admits a trivial commutative algebra structure `triv ∈ CAlg(C)` which is an
initial object of `CAlg(C)`. Consequently the projection `CAlg(C)_{1/} ⟶ CAlg(C)` is a trivial Kan
fibration; for any section `s : CAlg(C) ⟶ CAlg(C)_{1/}`, the composite functor
`θ : CAlg^idem(C) ⊆ CAlg(C) ⟶^s CAlg(C)_{1/} ⟶ C_{1/}`
is fully faithful, and its essential image consists of precisely those objects `e : 1 ⟶ E` of
`C_{1/}` which exhibit `E` as an idempotent object of `C`. -/
def idempotentCommutativeAlgebraEmbedding : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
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
    let oneC : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let twoC : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let threeC : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    oneC ∧ twoC ∧ threeC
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
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let CAlg {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
      (Fun (𝟙 FinitePointed.nerve.{u}) p).Subcomplex :=
    fullSubcategory (Fun (𝟙 FinitePointed.nerve.{u}) p) fun F ↦
      isOperadMap (𝟙 FinitePointed.nerve.{u}) p (map (HomotopyCategory.objEquiv F))
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let induced {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) {M N : FinitePointed.{u}}
      (f : M ⟶ N) (F : fiber p (ComposableArrows.mk₀ M) ⟶ fiber p (ComposableArrows.mk₀ N)) :
      Prop :=
    ∃ H : fiber p (ComposableArrows.mk₀ M) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p _ ∧ ι₁ ≫ H = F ≫ inc p _ ∧
      H ≫ p = snd _ _ ≫ nerveEdge f ∧
      ∀ c : (fiber p (ComposableArrows.mk₀ M)) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isUnit {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (u : (fiber p one) _⦋0⦌) : Prop :=
    ∃ (x₀ : (fiber p (ComposableArrows.mk₀ (FinitePointed.obj 0))) _⦋0⦌)
      (d : Edge ((inc p _).app (op ⦋0⦌) x₀) ((inc p one).app (op ⦋0⦌) u)),
      p.app (op ⦋1⦌) d.edge = ComposableArrows.mk₁ (β (FinitePointed.obj 0)) ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge)
  let isTensor2 {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (T : fiber p one ⊗ fiber p one ⟶ fiber p one) : Prop :=
    ∃ (F₀ F₁ H : fiber p (ComposableArrows.mk₀ (FinitePointed.obj 2)) ⟶ fiber p one),
      induced p (ρ (FinitePointed.obj 2) ⟨0⟩) F₀ ∧
      induced p (ρ (FinitePointed.obj 2) ⟨1⟩) F₁ ∧
      induced p (β (FinitePointed.obj 2)) H ∧
      AreHomotopic (lift F₀ F₁ ≫ T) H
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    isOperadCocartesianFibration (𝟙 FinitePointed.nerve.{u}) p →
    let C : SSet.{u} := fiber p one
    let Fp : SSet.{u} := Fun (𝟙 FinitePointed.nerve.{u}) p
    let evFp := overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) Fp (𝟙 Fp)
    let ev1Fun : Fp ⟶ C :=
      pullback.lift (lift (SSet.const one) (𝟙 Fp) ≫ evFp.val)
        (stdSimplex.isTerminalObj₀.from Fp) (by
          have hev : evFp.val ≫ p = fst FinitePointed.nerve.{u} Fp ≫ 𝟙 _ := evFp.property
          rw [Category.assoc, hev, Category.comp_id, CartesianMonoidalCategory.lift_fst]
          exact (SSet.comp_const _ _).symm)
    let ev1 : (CAlg p : SSet.{u}) ⟶ C := (CAlg p).ι ≫ ev1Fun
    let CAlgIdem : (CAlg p : SSet.{u}).Subcomplex :=
      fullSubcategory (CAlg p : SSet.{u}) fun A ↦
        IsCocartesianEdge p (nerveEdge (β (FinitePointed.obj 2)) ≫
          map (HomotopyCategory.objEquiv A).1)
    (∃ triv : (CAlg p : SSet.{u}) _⦋0⦌,
      IsInitial (CAlg p : SSet.{u}) triv ∧ isUnit p (ev1.app (op ⦋0⦌) triv)) ∧
    ∀ triv : (CAlg p : SSet.{u}) _⦋0⦌, IsInitial (CAlg p : SSet.{u}) triv →
      let CAlgUnder : SSet.{u} := joinExtensions (SSet.const triv)
      let CUnder : SSet.{u} := joinExtensions (SSet.const (ev1.app (op ⦋0⦌) triv))
      let ev1Under : CAlgUnder ⟶ CUnder :=
        ((joinExtensionsArrow (Δ[0] : SSet.{u})).map
          (Under.homMk (U := Under.mk (SSet.const triv))
            (V := Under.mk (SSet.const (ev1.app (op ⦋0⦌) triv)))
            ev1 (SSet.const_comp triv ev1))).left
      trivialKanFibrations
        (joinExtensionsProjection (SSet.const triv : (Δ[0] : SSet.{u}) ⟶ (CAlg p : SSet.{u}))) ∧
      ∀ s : (CAlg p : SSet.{u}) ⟶ CAlgUnder,
        s ≫ joinExtensionsProjection (SSet.const triv) = 𝟙 _ →
        let θ : (CAlgIdem : SSet.{u}) ⟶ CUnder := CAlgIdem.ι ≫ s ≫ ev1Under
        SimplicialMap.IsFullyFaithful θ ∧
        ∀ (T : C ⊗ C ⟶ C), isTensor2 p T →
          ∀ z : CUnder _⦋0⦌,
            let eMap : (Δ[1] : SSet.{u}) ⟶ C :=
              (simplicialJoinStdIso 0 0).inv ≫
                (joinExtensionsSimplexEquiv (SSet.const (ev1.app (op ⦋0⦌) triv)) ⦋0⦌ z).val
            let E : C _⦋0⦌ := eMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
            (∃ a : (CAlgIdem : SSet.{u}) _⦋0⦌,
              Nonempty (HomotopyCategory.mk (θ.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk z)) ↔
              (IsEquivalenceEdge (lift (SSet.const E) eMap ≫ T) ∧
               IsEquivalenceEdge (lift eMap (SSet.const E) ≫ T))

end HASpec
