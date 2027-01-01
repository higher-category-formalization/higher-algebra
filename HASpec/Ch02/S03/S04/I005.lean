module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory (IsCartesianEdge IsCocartesianEdge IsLocallyCocartesianEdge
  IsWeaklyContractible fullSubcategory horn22LeftConeIsoSquare nerveEdge
  overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv simplicialJoinStdIso
  simplicialJoinStdIso_inr simplicialOvercategory simplicialOvercategoryHomEquiv
  simplicialOvercategoryProjection simplicialOvercategoryVertexEquiv simplicialUndercategory
  simplicialUndercategoryProjection simplicialUndercategoryVertexEquiv)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge squareRightEdge
  squareTopEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinInr)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.3.4.5 (September 2017, p. 275). Let `p' : O' ⟶ N(Fin∗)` be an
∞-operad, let `p : O ⟶ N(Fin∗)` be a generalized ∞-operad (Definition 2.3.2.1), and let
`f : O ⟶ O'` be a map of generalized ∞-operads (Definition 2.3.2.2). Assume that `O_{⟨0⟩}`,
`O_{⟨1⟩}`, and `O'_{⟨1⟩}` are Kan complexes. Then:
* (1) If `f` is a weak approximation to `O'` (Definition 2.3.3.6) and the induced map
  `O_{⟨1⟩} ⟶ O'_{⟨1⟩}` is a homotopy equivalence of Kan complexes, then `f` exhibits `O'` as an
  assembly of `O` (Definition 2.3.3.1: for every ∞-operad `O''`, precomposition with `f` induces a
  categorical equivalence `Alg_{O'}(O'') ⟶ Alg_O(O'')`).
* (2) Assume that for each object `X ∈ O_{⟨0⟩}`, the ∞-operad `O_{/X}` is unital (Definition
  2.3.1.1). If `f` exhibits `O'` as an assembly of `O`, then `f` is an approximation to `O'`, the
  induced map `O_{⟨1⟩} ⟶ O'_{⟨1⟩}` is a homotopy equivalence of Kan complexes, and `O'` is unital.

Approximations and weak approximations follow Definition 2.3.3.6 directly: a general functor
`f : C ⟶ O'` is a (weak) approximation if it factors as a categorical equivalence followed by a
categorical fibration satisfying (1) and (2) (resp. (1) and (2')). In condition (2'), the iterated
slice `O'_{X/ /f(C)}` is the undercategory `(O'_{/f(C)})_{α/}` of the vertex `α : X ⟶ f(C)` in
`O'_{/f(C)}`. -/
def assemblyApproximationCriterion : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let zero : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 0)
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let mapOver {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
      (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
      (rightMappingSpace x y).Subcomplex :=
    { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
        p.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)).edge =
          ComposableArrows.mk₁ f}
      map g s hs v := by simpa using hs (v ≫ g.unop) }
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver p x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver p x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver p x (z i) (f ≫ ρ N i)).ι =
          (mapOver p x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let c1 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let c2 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let c3 : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    c1 ∧ c2 ∧ c3
  let isInertPushoutSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ (M N M' N' : FinitePointed.{u}) (a : M ⟶ N) (b : M ⟶ M') (c : N ⟶ N') (d : M' ⟶ N'),
      a ≫ c = b ≫ d ∧ inert a ∧ inert b ∧ inert c ∧ inert d ∧
      squareTopEdge σ = nerveEdge a ∧ squareLeftEdge σ = nerveEdge b ∧
      squareRightEdge σ = nerveEdge c ∧ squareBottomEdge σ = nerveEdge d ∧
      (∀ x : ULift.{u} (Fin M.arity), a.toFun (some x) ≠ none ∨ b.toFun (some x) ≠ none) ∧
      ∀ x : ULift.{u} (Fin M.arity), a.toFun (some x) ≠ none → b.toFun (some x) ≠ none →
        (a ≫ c).toFun (some x) ≠ none
  let K : SSet.{u} := (horn 2 (2 : Fin 3) : SSet.{u})
  let incK : K ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ horn22LeftConeIsoSquare.hom
  let isGeneralizedInfinityOperad (X : SSet.{u}) [X.Quasicategory]
      (q : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let g1 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x : X _⦋0⦌, q.app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
        ∃ (y : X _⦋0⦌) (e : Edge x y), q.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f ∧
          IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)
    let g2 : Prop := ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u},
      isInertPushoutSquare σ →
        let sqSpace := overMappingSpace (Over.mk σ) (Over.mk q)
        let kSpace := overMappingSpace (Over.mk (incK ≫ σ)) (Over.mk q)
        let sqCocart : sqSpace.Subcomplex := fullSubcategory sqSpace fun F ↦
          ∀ e : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1],
            IsCocartesianEdge q
              (e ≫ (overMappingSpaceVertexEquiv (Over.mk σ) (Over.mk q)
                (HomotopyCategory.objEquiv F)).left)
        let kCocart : kSpace.Subcomplex := fullSubcategory kSpace fun F ↦
          ∀ e : (Δ[1] : SSet.{u}) ⟶ K,
            IsCocartesianEdge q
              (e ≫ (overMappingSpaceVertexEquiv (Over.mk (incK ≫ σ)) (Over.mk q)
                (HomotopyCategory.objEquiv F)).left)
        let resAll : sqSpace ⟶ kSpace :=
          (overMappingSpaceHomEquiv (Over.mk (incK ≫ σ)) (Over.mk q) sqSpace).symm
            ⟨incK ▷ sqSpace ≫ (overMappingSpaceHomEquiv (Over.mk σ) (Over.mk q) sqSpace (𝟙 _)).val,
              by
                rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property,
                  ← Category.assoc]
                simp [CartesianMonoidalCategory.whiskerRight_fst]⟩
        ∃ res : (sqCocart : SSet.{u}) ⟶ (kCocart : SSet.{u}),
          res ≫ kCocart.ι = sqCocart.ι ≫ resAll ∧ categoricalEquivalences res
    let g3 : Prop := ∀ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})
      (σbar : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X),
      isInertPushoutSquare σ → σbar ≫ q = σ →
        (∀ e : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1], IsCocartesianEdge q (e ≫ σbar)) →
          IsRelativeLimitDiagram q (horn22LeftConeIsoSquare.hom ≫ σbar)
    g1 ∧ g2 ∧ g3
  let inertEdge {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ q = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge q e
  let activeEdge {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ q = nerveEdge f ∧ active f
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isUnital (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∀ (s x : X _⦋0⦌), p.app (op ⦋0⦌) s = zero → p.app (op ⦋0⦌) x = one →
      IsWeaklyContractible (mapOver p s x (β (FinitePointed.obj 0)) : SSet.{u})
  let Alg {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) : (overMappingSpace (Over.mk p) (Over.mk q)).Subcomplex :=
    fullSubcategory (overMappingSpace (Over.mk p) (Over.mk q)) fun F ↦
      isOperadMap p q
        (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) (HomotopyCategory.objEquiv F)).left
  let isAssembly {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (f : X ⟶ Y) (hf : f ≫ q = p) : Prop :=
    ∀ (Z : SSet.{u}) [Z.Quasicategory] (r : Z ⟶ FinitePointed.nerve.{u}), isInfinityOperad Z r →
      let preAll : overMappingSpace (Over.mk q) (Over.mk r) ⟶
          overMappingSpace (Over.mk p) (Over.mk r) :=
        (overMappingSpaceHomEquiv (Over.mk p) (Over.mk r) _).symm
          ⟨f ▷ _ ≫ (overMappingSpaceHomEquiv (Over.mk q) (Over.mk r) _ (𝟙 _)).val, by
            have h := (overMappingSpaceHomEquiv (Over.mk q) (Over.mk r) _ (𝟙 _)).property
            change _ ≫ r = fst _ _ ≫ q at h
            change _ ≫ r = fst _ _ ≫ p
            rw [Category.assoc, h, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              Category.assoc, hf]⟩
      ∃ pre : (Alg q r : SSet.{u}) ⟶ (Alg p r : SSet.{u}),
        pre ≫ (Alg p r).ι = (Alg q r).ι ≫ preAll ∧ categoricalEquivalences pre
  let approxCond1 {C O' : SSet.{u}} (p' : O' ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O') : Prop :=
    ∀ (c : C _⦋0⦌) (N : FinitePointed.{u}),
      (f ≫ p').app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
      ∀ i : ULift.{u} (Fin N.arity),
        ∃ (ci : C _⦋0⦌) (e : Edge c ci),
          (f ≫ p').app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ (ρ N i) ∧
          IsLocallyCocartesianEdge (f ≫ p') (SSet.yonedaEquiv.symm e.edge) ∧
          inertEdge p' (SSet.yonedaEquiv.symm e.edge ≫ f)
  let approxCond2 {C O' : SSet.{u}} (p' : O' ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O') : Prop :=
    ∀ (c : C _⦋0⦌) (x : O' _⦋0⦌) (α : Edge x (f.app (op ⦋0⦌) c)),
      activeEdge p' (SSet.yonedaEquiv.symm α.edge) →
        ∃ (xbar : C _⦋0⦌) (αbar : Edge xbar c),
          f.app (op ⦋1⦌) αbar.edge = α.edge ∧ IsCartesianEdge f (SSet.yonedaEquiv.symm αbar.edge)
  let weakApproxCond2 {C O' : SSet.{u}} (p' : O' ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O') : Prop :=
    ∀ (c : C _⦋0⦌) (x : O' _⦋0⦌) (α : Edge x (f.app (op ⦋0⦌) c)),
      let OC := simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
      let OfC := simplicialOvercategory (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O')
      let fOver : OC ⟶ OfC :=
        (simplicialOvercategoryHomEquiv _ OC).symm
          ⟨(simplicialOvercategoryHomEquiv _ OC (𝟙 OC)).val ≫ f, by
            rw [← Category.assoc, (simplicialOvercategoryHomEquiv _ OC (𝟙 OC)).property,
              SSet.const_comp]⟩
      let αv : OfC _⦋0⦌ :=
        (simplicialOvercategoryVertexEquiv _).symm
          ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm α.edge, by
            rw [← Category.assoc, simplicialJoinStdIso_inr,
              show stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
                (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) by
                congr 1; ext i; fin_cases i; rfl]
            exact α.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)⟩
      let U := simplicialUndercategory (SSet.const αv : (Δ[0] : SSet.{u}) ⟶ OfC)
      let P := pullback fOver (simplicialUndercategoryProjection (SSet.const αv))
      let edgeOf (w : P _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ O' :=
        (simplicialJoinStdIso 0 0).inv ≫
          (simplicialUndercategoryVertexEquiv _
            ((pullback.snd fOver _).app (op ⦋0⦌) w)).val ≫
          simplicialOvercategoryProjection _
      let E : P.Subcomplex :=
        fullSubcategory P fun w ↦ inertEdge p' (edgeOf (HomotopyCategory.objEquiv w))
      IsWeaklyContractible (E : SSet.{u})
  let isApproximation {C O' : SSet.{u}} (p' : O' ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O') : Prop :=
    ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (f' : C ⟶ C') (f'' : C' ⟶ O'),
      f' ≫ f'' = f ∧ categoricalEquivalences f' ∧ IsCategoricalFibration f'' ∧
      approxCond1 p' f'' ∧ approxCond2 p' f''
  let isWeakApproximation {C O' : SSet.{u}} (p' : O' ⟶ FinitePointed.nerve.{u})
      (f : C ⟶ O') : Prop :=
    ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (f' : C ⟶ C') (f'' : C' ⟶ O'),
      f' ≫ f'' = f ∧ categoricalEquivalences f' ∧ IsCategoricalFibration f'' ∧
      approxCond1 p' f'' ∧ weakApproxCond2 p' f''
  ∀ (O O' : SSet.{u}) [O.Quasicategory] [O'.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (p' : O' ⟶ FinitePointed.nerve.{u}) (f : O ⟶ O'),
    isGeneralizedInfinityOperad O p → isInfinityOperad O' p' →
    (hf : isOperadMap p p' f) →
    (fiber p zero).KanComplex → (fiber p one).KanComplex → (fiber p' one).KanComplex →
      let fOne : fiber p one ⟶ fiber p' one :=
        pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
          (by rw [Category.assoc, hf.1, pullback.condition])
      (isWeakApproximation p' f → HasSimplicialHomotopyInverse fOne → isAssembly p p' f hf.1) ∧
      ((∀ X₀ : O _⦋0⦌, p.app (op ⦋0⦌) X₀ = zero →
          let OX : SSet.{u} := simplicialOvercategory (SSet.const X₀ : (Δ[0] : SSet.{u}) ⟶ O)
          ∃ _ : OX.Quasicategory, isUnital OX (simplicialOvercategoryProjection _ ≫ p)) →
        isAssembly p p' f hf.1 →
          isApproximation p' f ∧ HasSimplicialHomotopyInverse fOne ∧ isUnital O' p')

end HASpec
