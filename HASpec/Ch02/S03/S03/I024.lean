module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsWeaklyContractible fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv simplicialOvercategory
  simplicialOvercategoryProjection simplicialUndercategory simplicialUndercategoryProjection
  simplicialUndercategoryVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 2.3.3.24 (p. 269). Let `f : C ⟶ O` be a map of ∞-operads. Assume
that `f` is a weak approximation to `O` (Definition 2.3.3.6, allowing factorization through a
categorical equivalence and a categorical-fibration weak approximation) and that `f` induces a
categorical equivalence `C₁ ⟶ O₁` on underlying ∞-categories (the fibers over `⟨1⟩`). Then `f` is
an equivalence of ∞-operads: `f` is a categorical equivalence, and for every ∞-operad `O'`
precomposition with `f` induces a categorical equivalence `Alg_O(O') ⟶ Alg_C(O')`. -/
def weakApproximationOperadEquivalence : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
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
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let Alg {X Z : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Z ⟶ FinitePointed.nerve.{u}) : (overMappingSpace (Over.mk p) (Over.mk q)).Subcomplex :=
    fullSubcategory (overMappingSpace (Over.mk p) (Over.mk q)) fun F ↦
      isOperadMap p q (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q)
        (HomotopyCategory.objEquiv F)).left
  let isLocallyCocartesianEdge {X S : SSet.{u}} (q : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    IsCocartesianEdge (pullback.snd q (e ≫ q))
      (pullback.lift e (𝟙 (Δ[1] : SSet.{u})) (Category.id_comp _).symm)
  let cond1 {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
    ∀ (c : C _⦋0⦌) (N : FinitePointed.{u}),
      (f ≫ p).app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
      ∀ i : ULift.{u} (Fin N.arity),
        ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
          stdSimplex.δ 1 ≫ e = SSet.const c ∧
          e ≫ f ≫ p = nerveEdge (ρ N i) ∧
          isLocallyCocartesianEdge (f ≫ p) e ∧
          inertEdge p (e ≫ f)
  let cond2' {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
    ∀ (c : C _⦋0⦌),
      let OverC : SSet.{u} := simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
      let OverFC : SSet.{u} :=
        simplicialOvercategory (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O)
      let overF : OverC ⟶ OverFC :=
        Functor.whiskerLeft _ (CategoryTheory.yoneda.map (Under.homMk f (SSet.const_comp c f)))
      ∀ αVert : OverFC _⦋0⦌,
        let Underα : SSet.{u} :=
          simplicialUndercategory (SSet.const αVert : (Δ[0] : SSet.{u}) ⟶ OverFC)
        let PBase : SSet.{u} :=
          pullback overF (simplicialUndercategoryProjection
            (SSet.const αVert : (Δ[0] : SSet.{u}) ⟶ OverFC))
        let E : PBase.Subcomplex :=
          fullSubcategory PBase fun x ↦
            let u : Underα _⦋0⦌ :=
              (pullback.snd overF (simplicialUndercategoryProjection
                (SSet.const αVert : (Δ[0] : SSet.{u}) ⟶ OverFC))).app (op ⦋0⦌)
                (HomotopyCategory.objEquiv x)
            let γ : (Δ[1] : SSet.{u}) ⟶ O :=
              (simplicialJoinStdIso 0 0).inv ≫
                (simplicialUndercategoryVertexEquiv
                  (SSet.const αVert : (Δ[0] : SSet.{u}) ⟶ OverFC) u).val ≫
                simplicialOvercategoryProjection
                  (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O)
            inertEdge p γ
        IsWeaklyContractible (E : SSet.{u})
  let isWeakApprox {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
    ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (f' : C ⟶ C') (f'' : C' ⟶ O),
      f' ≫ f'' = f ∧ IsCategoricalEquivalence f' ∧ IsCategoricalFibration f'' ∧
        cond1 p f'' ∧ cond2' p f''
  ∀ (C O : SSet.{u}) [C.Quasicategory] [O.Quasicategory]
    (r : C ⟶ FinitePointed.nerve.{u}) (p : O ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad C r → isInfinityOperad O p →
    ∀ (f : C ⟶ O) (hf : isOperadMap r p f),
      isWeakApprox p f →
      let one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
        SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
      let C₁ : SSet.{u} := pullback r one
      let O₁ : SSet.{u} := pullback p one
      let f₁ : C₁ ⟶ O₁ :=
        pullback.lift (pullback.fst r one ≫ f) (pullback.snd r one)
          (by rw [Category.assoc, hf.1, pullback.condition])
      IsCategoricalEquivalence f₁ →
        IsCategoricalEquivalence f ∧
        ∀ (O' : SSet.{u}) [O'.Quasicategory] (q : O' ⟶ FinitePointed.nerve.{u}),
          isInfinityOperad O' q →
          ∃ θ : (Alg p q : SSet.{u}) ⟶ (Alg r q : SSet.{u}),
            θ ≫ (Alg r q).ι ≫ pullback.fst _ _ =
              (Alg p q).ι ≫ pullback.fst _ _ ≫ (pre f).app O' ∧
            IsCategoricalEquivalence θ

end HASpec
