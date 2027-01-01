module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AdjunctionUnitTransformation AreHomotopic IsCartesianEdge IsCocartesianEdge
  IsCocartesianFibration IsEquivalenceEdge IsLimitDiagram IsLocallyCocartesianEdge
  IsQuasicategoryLeftAdjoint IsWeaklyContractible fullSubcategory nerveEdge overMappingSpace
  overMappingSpaceHomEquiv overMappingSpaceVertexEquiv simplicialJoinStdIso
  simplicialJoinStdIso_inr simplicialOvercategory simplicialOvercategoryHomEquiv
  simplicialOvercategoryProjection simplicialOvercategoryVertexEquiv simplicialUndercategory
  simplicialUndercategoryProjection simplicialUndercategoryVertexEquiv spaces)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoin simplicialJoinBifunctor
  simplicialJoinInl)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HASpec

/-- Higher Algebra, Proposition 2.3.4.8 (September 2017, p. 278), recording the erratum in part (2).

Let `f : O ⟶ O'` be a map between small (`u`-small) ∞-operads with `O'_{⟨1⟩}` a Kan complex, and
let `q : C ⟶ N(Fin∗)` be a symmetric monoidal ∞-category (in ambient universe `max u v`) such that
the underlying ∞-category `C_{⟨1⟩}` admits `u`-small colimits and the tensor product on `C_{⟨1⟩}`
preserves `u`-small colimits in each variable. Let `F : Fun(O, C) ⟶ Alg_O(C)` and
`F' : Fun(O', C) ⟶ Alg_{O'}(C)` be left adjoints to the forgetful functors `U` and `U'` with
units `η` and `η'`, and let `α : θ' ≫ F ⟶ F' ≫ θ` be the Beck–Chevalley mate induced by the
commutative square `θ ≫ U = U' ≫ θ'` (witnessed by a 2-simplex `Fun(O', C) ⊗ Δ[2] ⟶ Fun(O, C)`
exhibiting `(θ' ▷ Δ[1] ≫ η.h) ∘ (α.h ≫ U) ≃ η'.h ≫ θ'`).

* (1) Such left adjoints `F, F'`, restriction `θ`, and mate `α` exist, and if `f` is a weak
  approximation to `O'` (Definition 2.3.3.6), then every component `α(A₀)` is an equivalence in
  `Alg_O(C)`.
* (2, corrected) Conversely, suppose that for a Cartesian symmetric monoidal structure
  `π : S⊗ ⟶ spaces.{u}` on the ∞-category of small spaces (Definition 2.4.1.1), the mate `α`
  evaluated on a constant functor `O' ⟶ S` taking a final value `Δ⁰` is an equivalence in
  `Alg_O(S)`. Then `f` is a *weak approximation* to `O'` (as actually proved on p. 278 via
  Corollary 2.3.3.16), and hence an *approximation* to `O'` whenever `O_{⟨1⟩}` is also a Kan
  complex (Corollary 2.3.3.17).

The counterexample to the printed conclusion is recorded in the erratum discussion
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/5727. -/
def freeAlgebraApproximationCriterion : Prop :=
  -- Small (universe `u`) operadic predicates
  let inertU {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let activeU {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρU (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let oneU : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let fiberU {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let mapOverU {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
      (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
      (rightMappingSpace x y).Subcomplex :=
    { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
        p.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)).edge =
          ComposableArrows.mk₁ f}
      map g s hs v := by simpa using hs (v ≫ g.unop) }
  let isInfinityOperadU (X : SSet.{u}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOverU p x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOverU p x (z i) (f ≫ ρU N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOverU p x (z i) (f ≫ ρU N i)).ι =
          (mapOverU p x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let c1 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inertU f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let c2 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρU N i) ∧ cocartesian (e i)) → comparison f x y z e
    let c3 : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρU N i) ∧ cocartesian (e i)
    c1 ∧ c2 ∧ c3
  let inertEdgeU {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inertU f) ∧
      IsCocartesianEdge p e
  let activeEdgeU {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ activeU f
  let isOperadMapU {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdgeU p e → inertEdgeU q (e ≫ F)
  let approxCond1 {C O' : SSet.{u}} (p' : O' ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O') : Prop :=
    ∀ (c : C _⦋0⦌) (N : FinitePointed.{u}),
      (f ≫ p').app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
      ∀ i : ULift.{u} (Fin N.arity),
        ∃ (ci : C _⦋0⦌) (e : Edge c ci),
          (f ≫ p').app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ (ρU N i) ∧
          IsLocallyCocartesianEdge (f ≫ p') (SSet.yonedaEquiv.symm e.edge) ∧
          inertEdgeU p' (SSet.yonedaEquiv.symm e.edge ≫ f)
  let approxCond2 {C O' : SSet.{u}} (p' : O' ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O') : Prop :=
    ∀ (c : C _⦋0⦌) (x : O' _⦋0⦌) (α : Edge x (f.app (op ⦋0⦌) c)),
      activeEdgeU p' (SSet.yonedaEquiv.symm α.edge) →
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
      let P := pullback fOver (simplicialUndercategoryProjection (SSet.const αv))
      let edgeOf (w : P _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ O' :=
        (simplicialJoinStdIso 0 0).inv ≫
          (simplicialUndercategoryVertexEquiv _
            ((pullback.snd fOver _).app (op ⦋0⦌) w)).val ≫
          simplicialOvercategoryProjection _
      let E : P.Subcomplex :=
        fullSubcategory P fun w ↦ inertEdgeU p' (edgeOf (HomotopyCategory.objEquiv w))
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
  -- (1) Forward direction (exact as printed), ambient universe `max u v`
  (let inertV {M N : FinitePointed.{max u v}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{max u v} (Fin N.arity),
      ∃! x : Option (ULift.{max u v} (Fin M.arity)), f.toFun x = some i
  let ρV (N : FinitePointed.{max u v}) (i : ULift.{max u v} (Fin N.arity)) :
      N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let βV (N : FinitePointed.{max u v}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let oneV : FinitePointed.nerve.{max u v} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let fiberV {X S : SSet.{max u v}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{max u v} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{max u v}) ⟶ S)
  let incV {X S : SSet.{max u v}} (p : X ⟶ S) (T : S _⦋0⦌) : fiberV p T ⟶ X := pullback.fst _ _
  let mapOverV {X : SSet.{max u v}} [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{max u v})
      (x y : X _⦋0⦌) {M N : FinitePointed.{max u v}} (f : M ⟶ N) :
      (rightMappingSpace x y).Subcomplex :=
    { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
        p.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)).edge =
          ComposableArrows.mk₁ f}
      map g s hs v := by simpa using hs (v ≫ g.unop) }
  let isInfinityOperadV (X : SSet.{max u v}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{max u v}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{max u v}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{max u v}} (f : M ⟶ N) :
        Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let comparison {M N : FinitePointed.{max u v}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{max u v} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOverV p x y f : SSet.{max u v}) ⟶
          ∏ᶜ fun i ↦ (mapOverV p x (z i) (f ≫ ρV N i) : SSet.{max u v}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOverV p x (z i) (f ≫ ρV N i)).ι =
          (mapOverV p x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let c1 : Prop := ∀ (M N : FinitePointed.{max u v}) (f : M ⟶ N), inertV f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let c2 : Prop := ∀ (M N : FinitePointed.{max u v}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{max u v} (Fin N.arity) → X _⦋0⦌)
        (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρV N i) ∧ cocartesian (e i)) → comparison f x y z e
    let c3 : Prop := ∀ (N : FinitePointed.{max u v}) (z : ULift.{max u v} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρV N i) ∧ cocartesian (e i)
    c1 ∧ c2 ∧ c3
  let inertEdgeV {X : SSet.{max u v}} (p : X ⟶ FinitePointed.nerve.{max u v})
      (e : (Δ[1] : SSet.{max u v}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{max u v}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inertV f) ∧
      IsCocartesianEdge p e
  let isOperadMapV {X Y : SSet.{max u v}} (p : X ⟶ FinitePointed.nerve.{max u v})
      (q : Y ⟶ FinitePointed.nerve.{max u v}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{max u v}) ⟶ X, inertEdgeV p e → inertEdgeV q (e ≫ F)
  let AlgV {X Y : SSet.{max u v}} (p : X ⟶ FinitePointed.nerve.{max u v})
      (q : Y ⟶ FinitePointed.nerve.{max u v}) :
      (overMappingSpace (Over.mk p) (Over.mk q)).Subcomplex :=
    fullSubcategory (overMappingSpace (Over.mk p) (Over.mk q)) fun F ↦
      isOperadMapV p q
        (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) (HomotopyCategory.objEquiv F)).left
  let uliftFPV : FinitePointed.{u} ⥤ FinitePointed.{max u v} :=
    { obj := fun N ↦ FinitePointed.obj N.arity
      map := fun f ↦
        ⟨fun x ↦ Option.map (fun i ↦ ULift.up i.down) (f.toFun (Option.map (fun j ↦ ULift.up j.down) x)),
          by simp [f.map_point]⟩
      map_id := fun _ ↦ Pointed.Hom.ext (funext fun x ↦ by cases x <;> rfl)
      map_comp := fun f g ↦ Pointed.Hom.ext (funext fun x ↦ by
        change Option.map (fun i ↦ ULift.up i.down)
            (g.toFun (f.toFun (Option.map (fun j ↦ ULift.up j.down) x))) =
          Option.map (fun i ↦ ULift.up i.down)
            (g.toFun (Option.map (fun j ↦ ULift.up j.down)
              (Option.map (fun i ↦ ULift.up i.down)
                (f.toFun (Option.map (fun j ↦ ULift.up j.down) x)))))
        cases f.toFun (Option.map (fun j ↦ ULift.up j.down) x) <;> rfl) }
  let uliftNerveV :
      SSet.uliftFunctor.{max u v, u}.obj FinitePointed.nerve.{u} ⟶
        FinitePointed.nerve.{max u v} :=
    { app := fun n ↦ ↾fun x ↦ (uliftFPV.mapComposableArrows n.unop.len).obj x.down }
  let forgetOneV {X C : SSet.{max u v}} (p : X ⟶ FinitePointed.nerve.{max u v})
      (q : C ⟶ FinitePointed.nerve.{max u v}) :
      (AlgV p q : SSet.{max u v}) ⟶ (ihom (fiberV p oneV)).obj (fiberV q oneV) :=
    curry (pullback.lift
      ((incV p oneV) ▷ (AlgV p q : SSet.{max u v}) ≫
        (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) (AlgV p q : SSet.{max u v})
          (AlgV p q).ι).val)
      (fst (fiberV p oneV) (AlgV p q : SSet.{max u v}) ≫ pullback.snd p (SSet.const oneV))
      (by
        have h := (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) (AlgV p q : SSet.{max u v})
          (AlgV p q).ι).property
        change _ ≫ q = fst _ _ ≫ p at h
        rw [Category.assoc, h, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          Category.assoc, pullback.condition, Category.assoc]))
  let inducedV {X S : SSet.{max u v}} (p : X ⟶ S) {T T' : S _⦋0⦌} (g : Edge T T')
      (F : fiberV p T ⟶ fiberV p T') : Prop :=
    ∃ H : fiberV p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = incV p T ∧ ι₁ ≫ H = F ≫ incV p T' ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiberV p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isProductV {C : SSet.{max u v}} (q : C ⟶ FinitePointed.nerve.{max u v})
      (G : fiberV q oneV ⊗ fiberV q oneV ⟶ fiberV q oneV) : Prop :=
    let two : FinitePointed.{max u v} := FinitePointed.obj 2
    ∃ (F : ∀ i : ULift.{max u v} (Fin 2), fiberV q (ComposableArrows.mk₀ two) ⟶ fiberV q oneV)
      (L : fiberV q (ComposableArrows.mk₀ two) ⟶ fiberV q oneV),
      (∀ i, inducedV q (nerve.edgeMk (ρV two i)) (F i)) ∧
      inducedV q (nerve.edgeMk (βV two)) L ∧
      AreHomotopic (lift (F ⟨0⟩) (F ⟨1⟩) ≫ G) L
  let isMateV {O O' C : SSet.{max u v}} (p : O ⟶ FinitePointed.nerve.{max u v})
      (p' : O' ⟶ FinitePointed.nerve.{max u v}) (q : C ⟶ FinitePointed.nerve.{max u v})
      (f : O ⟶ O') (hf : f ≫ p' = p)
      (θ : (AlgV p' q : SSet.{max u v}) ⟶ (AlgV p q : SSet.{max u v}))
      (F : (ihom (fiberV p oneV)).obj (fiberV q oneV) ⟶ (AlgV p q : SSet.{max u v}))
      (η : AdjunctionUnitTransformation F (forgetOneV p q))
      (F' : (ihom (fiberV p' oneV)).obj (fiberV q oneV) ⟶ (AlgV p' q : SSet.{max u v}))
      (η' : AdjunctionUnitTransformation F' (forgetOneV p' q))
      (α : SSet.Homotopy
        ((pre (pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
          (by rw [Category.assoc, hf, pullback.condition]))).app (fiberV q oneV) ≫ F)
        (F' ≫ θ)) : Prop :=
    let preAll : overMappingSpace (Over.mk p') (Over.mk q) ⟶
        overMappingSpace (Over.mk p) (Over.mk q) :=
      (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) _).symm
        ⟨f ▷ _ ≫ (overMappingSpaceHomEquiv (Over.mk p') (Over.mk q) _ (𝟙 _)).val, by
          have h := (overMappingSpaceHomEquiv (Over.mk p') (Over.mk q) _ (𝟙 _)).property
          change _ ≫ q = fst _ _ ≫ p' at h
          change _ ≫ q = fst _ _ ≫ p
          rw [Category.assoc, h, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            Category.assoc, hf]⟩
    let θ' : (ihom (fiberV p' oneV)).obj (fiberV q oneV) ⟶
        (ihom (fiberV p oneV)).obj (fiberV q oneV) :=
      (pre (pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
        (by rw [Category.assoc, hf, pullback.condition]))).app (fiberV q oneV)
    θ ≫ (AlgV p q).ι = (AlgV p' q).ι ≫ preAll ∧
    ∃ H : (ihom (fiberV p' oneV)).obj (fiberV q oneV) ⊗ (Δ[2] : SSet.{max u v}) ⟶
        (ihom (fiberV p oneV)).obj (fiberV q oneV),
      _ ◁ stdSimplex.δ 2 ≫ H = θ' ▷ Δ[1] ≫ η.h ∧
      _ ◁ stdSimplex.δ 0 ≫ H = α.h ≫ forgetOneV p q ∧
      _ ◁ stdSimplex.δ 1 ≫ H = η'.h ≫ θ'
  ∀ (O O' : SSet.{u}) [O.Quasicategory] [O'.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (p' : O' ⟶ FinitePointed.nerve.{u}) (f : O ⟶ O'),
    isInfinityOperadU O p → isInfinityOperadU O' p' → (hf : isOperadMapU p p' f) →
    (fiberU p' oneU).KanComplex →
    ∀ (C : SSet.{max u v}) [C.Quasicategory] (q : C ⟶ FinitePointed.nerve.{max u v}),
      IsCocartesianFibration q → isInfinityOperadV C q →
      AdmitsSmallColimits.{u} (fiberV q oneV) →
      (∃ G : fiberV q oneV ⊗ fiberV q oneV ⟶ fiberV q oneV, isProductV q G ∧
        ∀ x : (fiberV q oneV) _⦋0⦌,
          PreservesSmallColimits.{u} (lift (SSet.const x) (𝟙 _) ≫ G) ∧
          PreservesSmallColimits.{u} (lift (𝟙 _) (SSet.const x) ≫ G)) →
        let pw : SSet.uliftFunctor.{max u v, u}.obj O ⟶ FinitePointed.nerve.{max u v} :=
          SSet.uliftFunctor.{max u v, u}.map p ≫ uliftNerveV
        let p'w : SSet.uliftFunctor.{max u v, u}.obj O' ⟶ FinitePointed.nerve.{max u v} :=
          SSet.uliftFunctor.{max u v, u}.map p' ≫ uliftNerveV
        let fw : SSet.uliftFunctor.{max u v, u}.obj O ⟶ SSet.uliftFunctor.{max u v, u}.obj O' :=
          SSet.uliftFunctor.{max u v, u}.map f
        have hfw : fw ≫ p'w = pw := by
          dsimp only [fw, pw, p'w]
          rw [← Category.assoc, ← Functor.map_comp, hf.1]
        (∃ (_ : ((ihom (fiberV pw oneV)).obj (fiberV q oneV)).Quasicategory)
          (_ : ((ihom (fiberV p'w oneV)).obj (fiberV q oneV)).Quasicategory),
          ∃ θ F η F' η' α,
          IsQuasicategoryLeftAdjoint F (forgetOneV pw q) ∧ η.IsUnit ∧
          IsQuasicategoryLeftAdjoint F' (forgetOneV p'w q) ∧ η'.IsUnit ∧
          isMateV pw p'w q fw hfw θ F η F' η' α) ∧
        (isWeakApproximation p' f →
          ∀ [((ihom (fiberV pw oneV)).obj (fiberV q oneV)).Quasicategory]
            [((ihom (fiberV p'w oneV)).obj (fiberV q oneV)).Quasicategory],
            ∀ θ F η F' η' α,
            IsQuasicategoryLeftAdjoint F (forgetOneV pw q) → η.IsUnit →
            IsQuasicategoryLeftAdjoint F' (forgetOneV p'w q) → η'.IsUnit →
            isMateV pw p'w q fw hfw θ F η F' η' α →
              ∀ A₀ : ((ihom (fiberV p'w oneV)).obj (fiberV q oneV)) _⦋0⦌,
                IsEquivalenceEdge
                  (lift (SSet.const A₀) (𝟙 (Δ[1] : SSet.{max u v})) ≫ α.h))) ∧
  -- (2, corrected) Converse yields a weak approximation (and an approximation when O is a Kan complex)
  (let inertS {M N : FinitePointed.{u + 1}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u + 1} (Fin N.arity),
      ∃! x : Option (ULift.{u + 1} (Fin M.arity)), f.toFun x = some i
  let ρS (N : FinitePointed.{u + 1}) (i : ULift.{u + 1} (Fin N.arity)) :
      N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let βS (N : FinitePointed.{u + 1}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let oneS : FinitePointed.nerve.{u + 1} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let fiberS {X S : SSet.{u + 1}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u + 1} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u + 1}) ⟶ S)
  let incS {X S : SSet.{u + 1}} (p : X ⟶ S) (T : S _⦋0⦌) : fiberS p T ⟶ X := pullback.fst _ _
  let mapOverS {X : SSet.{u + 1}} [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u + 1})
      (x y : X _⦋0⦌) {M N : FinitePointed.{u + 1}} (f : M ⟶ N) :
      (rightMappingSpace x y).Subcomplex :=
    { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
        p.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)).edge =
          ComposableArrows.mk₁ f}
      map g s hs v := by simpa using hs (v ≫ g.unop) }
  let isInfinityOperadS (X : SSet.{u + 1}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u + 1}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u + 1}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u + 1}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let comparison {M N : FinitePointed.{u + 1}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u + 1} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOverS p x y f : SSet.{u + 1}) ⟶
          ∏ᶜ fun i ↦ (mapOverS p x (z i) (f ≫ ρS N i) : SSet.{u + 1}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOverS p x (z i) (f ≫ ρS N i)).ι =
          (mapOverS p x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let c1 : Prop := ∀ (M N : FinitePointed.{u + 1}) (f : M ⟶ N), inertS f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let c2 : Prop := ∀ (M N : FinitePointed.{u + 1}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u + 1} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρS N i) ∧ cocartesian (e i)) → comparison f x y z e
    let c3 : Prop := ∀ (N : FinitePointed.{u + 1}) (z : ULift.{u + 1} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρS N i) ∧ cocartesian (e i)
    c1 ∧ c2 ∧ c3
  let inertEdgeS {X : SSet.{u + 1}} (p : X ⟶ FinitePointed.nerve.{u + 1})
      (e : (Δ[1] : SSet.{u + 1}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u + 1}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inertS f) ∧
      IsCocartesianEdge p e
  let isOperadMapS {X Y : SSet.{u + 1}} (p : X ⟶ FinitePointed.nerve.{u + 1})
      (q : Y ⟶ FinitePointed.nerve.{u + 1}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ X, inertEdgeS p e → inertEdgeS q (e ≫ F)
  let AlgS {X Y : SSet.{u + 1}} (p : X ⟶ FinitePointed.nerve.{u + 1})
      (q : Y ⟶ FinitePointed.nerve.{u + 1}) :
      (overMappingSpace (Over.mk p) (Over.mk q)).Subcomplex :=
    fullSubcategory (overMappingSpace (Over.mk p) (Over.mk q)) fun F ↦
      isOperadMapS p q
        (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) (HomotopyCategory.objEquiv F)).left
  let uliftFPS : FinitePointed.{u} ⥤ FinitePointed.{u + 1} :=
    { obj := fun N ↦ FinitePointed.obj N.arity
      map := fun f ↦
        ⟨fun x ↦ Option.map (fun i ↦ ULift.up i.down) (f.toFun (Option.map (fun j ↦ ULift.up j.down) x)),
          by simp [f.map_point]⟩
      map_id := fun _ ↦ Pointed.Hom.ext (funext fun x ↦ by cases x <;> rfl)
      map_comp := fun f g ↦ Pointed.Hom.ext (funext fun x ↦ by
        change Option.map (fun i ↦ ULift.up i.down)
            (g.toFun (f.toFun (Option.map (fun j ↦ ULift.up j.down) x))) =
          Option.map (fun i ↦ ULift.up i.down)
            (g.toFun (Option.map (fun j ↦ ULift.up j.down)
              (Option.map (fun i ↦ ULift.up i.down)
                (f.toFun (Option.map (fun j ↦ ULift.up j.down) x)))))
        cases f.toFun (Option.map (fun j ↦ ULift.up j.down) x) <;> rfl) }
  let uliftNerveS :
      SSet.uliftFunctor.{u + 1, u}.obj FinitePointed.nerve.{u} ⟶
        FinitePointed.nerve.{u + 1} :=
    { app := fun n ↦ ↾fun x ↦ (uliftFPS.mapComposableArrows n.unop.len).obj x.down }
  let forgetOneS {X C : SSet.{u + 1}} (p : X ⟶ FinitePointed.nerve.{u + 1})
      (q : C ⟶ FinitePointed.nerve.{u + 1}) :
      (AlgS p q : SSet.{u + 1}) ⟶ (ihom (fiberS p oneS)).obj (fiberS q oneS) :=
    curry (pullback.lift
      ((incS p oneS) ▷ (AlgS p q : SSet.{u + 1}) ≫
        (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) (AlgS p q : SSet.{u + 1})
          (AlgS p q).ι).val)
      (fst (fiberS p oneS) (AlgS p q : SSet.{u + 1}) ≫ pullback.snd p (SSet.const oneS))
      (by
        have h := (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) (AlgS p q : SSet.{u + 1})
          (AlgS p q).ι).property
        change _ ≫ q = fst _ _ ≫ p at h
        rw [Category.assoc, h, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          Category.assoc, pullback.condition, Category.assoc]))
  let isMateS {O O' C : SSet.{u + 1}} (p : O ⟶ FinitePointed.nerve.{u + 1})
      (p' : O' ⟶ FinitePointed.nerve.{u + 1}) (q : C ⟶ FinitePointed.nerve.{u + 1})
      (f : O ⟶ O') (hf : f ≫ p' = p)
      (θ : (AlgS p' q : SSet.{u + 1}) ⟶ (AlgS p q : SSet.{u + 1}))
      (F : (ihom (fiberS p oneS)).obj (fiberS q oneS) ⟶ (AlgS p q : SSet.{u + 1}))
      (η : AdjunctionUnitTransformation F (forgetOneS p q))
      (F' : (ihom (fiberS p' oneS)).obj (fiberS q oneS) ⟶ (AlgS p' q : SSet.{u + 1}))
      (η' : AdjunctionUnitTransformation F' (forgetOneS p' q))
      (α : SSet.Homotopy
        ((pre (pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
          (by rw [Category.assoc, hf, pullback.condition]))).app (fiberS q oneS) ≫ F)
        (F' ≫ θ)) : Prop :=
    let preAll : overMappingSpace (Over.mk p') (Over.mk q) ⟶
        overMappingSpace (Over.mk p) (Over.mk q) :=
      (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) _).symm
        ⟨f ▷ _ ≫ (overMappingSpaceHomEquiv (Over.mk p') (Over.mk q) _ (𝟙 _)).val, by
          have h := (overMappingSpaceHomEquiv (Over.mk p') (Over.mk q) _ (𝟙 _)).property
          change _ ≫ q = fst _ _ ≫ p' at h
          change _ ≫ q = fst _ _ ≫ p
          rw [Category.assoc, h, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            Category.assoc, hf]⟩
    let θ' : (ihom (fiberS p' oneS)).obj (fiberS q oneS) ⟶
        (ihom (fiberS p oneS)).obj (fiberS q oneS) :=
      (pre (pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
        (by rw [Category.assoc, hf, pullback.condition]))).app (fiberS q oneS)
    θ ≫ (AlgS p q).ι = (AlgS p' q).ι ≫ preAll ∧
    ∃ H : (ihom (fiberS p' oneS)).obj (fiberS q oneS) ⊗ (Δ[2] : SSet.{u + 1}) ⟶
        (ihom (fiberS p oneS)).obj (fiberS q oneS),
      _ ◁ stdSimplex.δ 2 ≫ H = θ' ▷ Δ[1] ≫ η.h ∧
      _ ◁ stdSimplex.δ 0 ≫ H = α.h ≫ forgetOneS p q ∧
      _ ◁ stdSimplex.δ 1 ≫ H = η'.h ≫ θ'
  let isCartesianSpaces (S : SSet.{u + 1}) [S.Quasicategory]
      (q : S ⟶ FinitePointed.nerve.{u + 1}) (π : S ⟶ spaces.{u}) : Prop :=
    IsCocartesianFibration q ∧ isInfinityOperadS S q ∧
    (∀ (N : FinitePointed.{u + 1}) (x : S _⦋0⦌),
      q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
      ∀ (z : ULift.{u + 1} (Fin N.arity) → S _⦋0⦌) (e : ∀ i, Edge x (z i)),
        (∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρS N i) ∧
          IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)) →
        let D : SSet.{u + 1} := ∐ fun _ : ULift.{u + 1} (Fin N.arity) ↦ (Δ[0] : SSet.{u + 1})
        ∀ c : simplicialJoin (Δ[0] : SSet.{u + 1}) D ⟶ spaces.{u},
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) D ≫ c = SSet.const (π.app (op ⦋0⦌) x) →
          (∀ i, simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ Sigma.ι _ i) ≫ c =
            (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (e i).edge ≫ π) →
          IsLimitDiagram c) ∧
    (∀ (N : FinitePointed.{u + 1}) (e : (Δ[1] : SSet.{u + 1}) ⟶ S),
      e ≫ q = nerveEdge (βS N) → IsCocartesianEdge q e → IsEquivalenceEdge (e ≫ π)) ∧
    categoricalEquivalences (incS q oneS ≫ π)
  ∀ (O O' : SSet.{u}) [O.Quasicategory] [O'.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (p' : O' ⟶ FinitePointed.nerve.{u}) (f : O ⟶ O'),
    isInfinityOperadU O p → isInfinityOperadU O' p' → (hf : isOperadMapU p p' f) →
    (fiberU p' oneU).KanComplex →
    ∀ (S : SSet.{u + 1}) [S.Quasicategory] (q : S ⟶ FinitePointed.nerve.{u + 1})
      (π : S ⟶ spaces.{u}), isCartesianSpaces S q π →
      let pu : SSet.uliftFunctor.{u + 1, u}.obj O ⟶ FinitePointed.nerve.{u + 1} :=
        SSet.uliftFunctor.{u + 1, u}.map p ≫ uliftNerveS
      let p'u : SSet.uliftFunctor.{u + 1, u}.obj O' ⟶ FinitePointed.nerve.{u + 1} :=
        SSet.uliftFunctor.{u + 1, u}.map p' ≫ uliftNerveS
      let fu : SSet.uliftFunctor.{u + 1, u}.obj O ⟶ SSet.uliftFunctor.{u + 1, u}.obj O' :=
        SSet.uliftFunctor.{u + 1, u}.map f
      have hfu : fu ≫ p'u = pu := by
        dsimp only [fu, pu, p'u]
        rw [← Category.assoc, ← Functor.map_comp, hf.1]
      ∀ [((ihom (fiberS pu oneS)).obj (fiberS q oneS)).Quasicategory]
        [((ihom (fiberS p'u oneS)).obj (fiberS q oneS)).Quasicategory],
        ∀ θ F η F' η' α,
        IsQuasicategoryLeftAdjoint F (forgetOneS pu q) → η.IsUnit →
        IsQuasicategoryLeftAdjoint F' (forgetOneS p'u q) → η'.IsUnit →
        isMateS pu p'u q fu hfu θ F η F' η' α →
        ∀ pt : (fiberS q oneS) _⦋0⦌, IsFinal (fiberS q oneS) pt →
          IsEquivalenceEdge
            (lift (SSet.const (SSet.functionSpaceVertexEquiv (fiberS p'u oneS) (fiberS q oneS)
              (SSet.const pt))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ α.h) →
            isWeakApproximation p' f ∧ ((fiberU p oneU).KanComplex → isApproximation p' f))

end HASpec
