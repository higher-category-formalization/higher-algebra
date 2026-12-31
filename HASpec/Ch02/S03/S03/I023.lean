module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge IsWeaklyContractible
  essentialImageSubcategory fullSubcategory nerveEdge overMappingSpace overMappingSpaceVertexEquiv
  sectionSpaceRestrictTo simplicialGeometricWeakEquivalences simplicialOvercategory
  simplicialOvercategoryProjection simplicialUndercategory simplicialUndercategoryProjection
  simplicialUndercategoryVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Theorem 2.3.3.23 (p. 266; with Definitions 2.3.3.6 and 2.3.3.20, pp. 260,
265–266). Let `p : O ⟶ N(Fin∗)` and `q : O' ⟶ N(Fin∗)` be ∞-operads, and let `f : C ⟶ O` be a
weak approximation to `O`. Let `C₁ = C ×_{N(Fin∗)} {⟨1⟩}`, `O₁ = O ×_{N(Fin∗)} {⟨1⟩}`, and
`f₁ : C₁ ⟶ O₁` be the induced map on fibers over `⟨1⟩`.

The proposition states both:
* the direct categorical-fibration case (`IsCategoricalFibration f`, `cond1 p f`, `cond2' p f`),
  where `Alg_C(O')` and `Alg_C^{loc}(O')` are the direct full subcategories of
  `Fun_{N(Fin∗)}(C, O')` defined in Definition 2.3.3.20(a)–(c) (p. 265); and
* the full arbitrary weak-approximation case (`[C.Quasicategory]`, for any factorization
  `f = f' ≫ f''` through a categorical equivalence `f' : C ⟶ C'` and a categorical-fibration weak
  approximation `f'' : C' ⟶ O`, Definition 2.3.3.6, p. 260), where `Alg_C(O')` and
  `Alg_C^{loc}(O')` are defined as the full essential images of `Alg_{C'}(O')` and
  `Alg_{C'}^{loc}(O')` under restriction `Fun_{N(Fin∗)}(C', O') ⟶ Fun_{N(Fin∗)}(C, O')` along
  `f'` (Definition 2.3.3.20, p. 266).

In each case:
(1) If `f₁` is a categorical equivalence, then precomposition with `f` induces a categorical
    equivalence `θ : Alg_O(O') ⟶ Alg_C(O')`.
(2) If `O₁` is a Kan complex and `f₁` is a weak homotopy equivalence, then precomposition with `f`
    induces a categorical equivalence `θloc : Alg_O(O') ⟶ Alg_C^{loc}(O')`. -/
def weakApproximationAlgebraEquivalence : Prop :=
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
  let isCAlgebra {C O O' : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
      (q : O' ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) (A : C ⟶ O') : Prop :=
    A ≫ q = f ≫ p ∧
      ∀ (c : C _⦋0⦌) (N : FinitePointed.{u}),
        (f ≫ p).app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
        ∀ (i : ULift.{u} (Fin N.arity)) (α : (Δ[1] : SSet.{u}) ⟶ C),
          stdSimplex.δ 1 ≫ α = SSet.const c →
          α ≫ f ≫ p = nerveEdge (ρ N i) →
          isLocallyCocartesianEdge (f ≫ p) α →
          inertEdge q (α ≫ A)
  let isLocallyConstantCAlgebra {C O O' : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
      (q : O' ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) (A : C ⟶ O') : Prop :=
    isCAlgebra p q f A ∧
      ∀ α : (Δ[1] : SSet.{u}) ⟶ C,
        α ≫ f ≫ p = nerveEdge (𝟙 (FinitePointed.obj 1)) → IsEquivalenceEdge (α ≫ A)
  let one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
    SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
  let AlgOOf {O O' : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
      (q : O' ⟶ FinitePointed.nerve.{u}) :
      (overMappingSpace (Over.mk p) (Over.mk q)).Subcomplex :=
    fullSubcategory (overMappingSpace (Over.mk p) (Over.mk q)) fun F ↦
      isOperadMap p q (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q)
        (HomotopyCategory.objEquiv F)).left
  let AlgCOf {C O O' : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
      (q : O' ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) :
      (overMappingSpace (Over.mk (f ≫ p)) (Over.mk q)).Subcomplex :=
    fullSubcategory (overMappingSpace (Over.mk (f ≫ p)) (Over.mk q)) fun F ↦
      isCAlgebra p q f (overMappingSpaceVertexEquiv (Over.mk (f ≫ p)) (Over.mk q)
        (HomotopyCategory.objEquiv F)).left
  let AlgClocOf {C O O' : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
      (q : O' ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) :
      (overMappingSpace (Over.mk (f ≫ p)) (Over.mk q)).Subcomplex :=
    fullSubcategory (overMappingSpace (Over.mk (f ≫ p)) (Over.mk q)) fun F ↦
      isLocallyConstantCAlgebra p q f (overMappingSpaceVertexEquiv
        (Over.mk (f ≫ p)) (Over.mk q) (HomotopyCategory.objEquiv F)).left
  let direct : Prop :=
    ∀ (O O' : SSet.{u}) [O.Quasicategory] [O'.Quasicategory]
      (p : O ⟶ FinitePointed.nerve.{u}) (q : O' ⟶ FinitePointed.nerve.{u}),
      isInfinityOperad O p → isInfinityOperad O' q →
      ∀ (C : SSet.{u}) (f : C ⟶ O),
        IsCategoricalFibration f → cond1 p f → cond2' p f →
        let O₁ : SSet.{u} := pullback p one
        let C₁ : SSet.{u} := pullback (f ≫ p) one
        let f₁ : C₁ ⟶ O₁ :=
          pullback.lift (pullback.fst (f ≫ p) one ≫ f) (pullback.snd (f ≫ p) one)
            (by rw [Category.assoc, pullback.condition])
        let AlgO := AlgOOf p q
        let AlgC := AlgCOf p q f
        let AlgCloc := AlgClocOf p q f
        ∃ θ : (AlgO : SSet.{u}) ⟶ (AlgC : SSet.{u}),
          θ ≫ AlgC.ι ≫ pullback.fst _ _ = AlgO.ι ≫ pullback.fst _ _ ≫ (pre f).app O' ∧
          (IsCategoricalEquivalence f₁ → IsCategoricalEquivalence θ) ∧
          (O₁.KanComplex → simplicialGeometricWeakEquivalences f₁ →
            ∃ θloc : (AlgO : SSet.{u}) ⟶ (AlgCloc : SSet.{u}),
              θloc ≫ AlgCloc.ι ≫ pullback.fst _ _ = AlgO.ι ≫ pullback.fst _ _ ≫ (pre f).app O' ∧
              IsCategoricalEquivalence θloc)
  let general : Prop :=
    ∀ (O O' : SSet.{u}) [O.Quasicategory] [O'.Quasicategory]
      (p : O ⟶ FinitePointed.nerve.{u}) (q : O' ⟶ FinitePointed.nerve.{u}),
      isInfinityOperad O p → isInfinityOperad O' q →
      ∀ (C : SSet.{u}) [C.Quasicategory] (f : C ⟶ O)
        (C' : SSet.{u}) (f' : C ⟶ C') (f'' : C' ⟶ O) (hfac : f' ≫ f'' = f),
        IsCategoricalEquivalence f' → IsCategoricalFibration f'' → cond1 p f'' → cond2' p f'' →
        let O₁ : SSet.{u} := pullback p one
        let C₁ : SSet.{u} := pullback (f ≫ p) one
        let f₁ : C₁ ⟶ O₁ :=
          pullback.lift (pullback.fst (f ≫ p) one ≫ f) (pullback.snd (f ≫ p) one)
            (by rw [Category.assoc, pullback.condition])
        let AlgO := AlgOOf p q
        let AlgC' := AlgCOf p q f''
        let AlgC'loc := AlgClocOf p q f''
        let resF' : overMappingSpace (Over.mk (f'' ≫ p)) (Over.mk q) ⟶
            overMappingSpace (Over.mk (f ≫ p)) (Over.mk q) :=
          sectionSpaceRestrictTo q f' (by simp [← Category.assoc, hfac])
        let AlgC : (overMappingSpace (Over.mk (f ≫ p)) (Over.mk q)).Subcomplex :=
          essentialImageSubcategory (AlgC'.ι ≫ resF')
        let AlgCloc : (overMappingSpace (Over.mk (f ≫ p)) (Over.mk q)).Subcomplex :=
          essentialImageSubcategory (AlgC'loc.ι ≫ resF')
        ∃ θ : (AlgO : SSet.{u}) ⟶ (AlgC : SSet.{u}),
          θ ≫ AlgC.ι ≫ pullback.fst _ _ = AlgO.ι ≫ pullback.fst _ _ ≫ (pre f).app O' ∧
          (IsCategoricalEquivalence f₁ → IsCategoricalEquivalence θ) ∧
          (O₁.KanComplex → simplicialGeometricWeakEquivalences f₁ →
            ∃ θloc : (AlgO : SSet.{u}) ⟶ (AlgCloc : SSet.{u}),
              θloc ≫ AlgCloc.ι ≫ pullback.fst _ _ = AlgO.ι ≫ pullback.fst _ _ ≫ (pre f).app O' ∧
              IsCategoricalEquivalence θloc)
  direct ∧ general

end HASpec
