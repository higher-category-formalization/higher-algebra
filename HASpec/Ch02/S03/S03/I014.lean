module

public import HASpec.Ch04.S05.S01.I001
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
public import LeanFormalizations.Quasicategories.EquivalenceCore

@[expose] public section

noncomputable section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsLocallyCocartesianEdge IsWeaklyContractible
  fullSubcategory nerveEdge simplicialGeometricWeakEquivalences simplicialOvercategory
  simplicialOvercategoryProjection simplicialOvercategoryVertexEquiv
  simplicialUndercategoryProjection simplicialUndercategoryVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open LeanFormalizations.Quasicategories (simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

open Ch04S05S01

namespace Ch02S03S03

variable {C O : SSet.{u}}

/-- The slice at a vertex and its map under a functor. -/
abbrev sliceAt (c : C _⦋0⦌) : SSet.{u} :=
  simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)

def onSlice (f : C ⟶ O) (c : C _⦋0⦌) : sliceAt c ⟶ sliceAt (f.app (op ⦋0⦌) c) :=
  Functor.whiskerLeft _ (CategoryTheory.yoneda.map (Under.homMk f (SSet.const_comp c f)))

/-- Read a vertex of the slice as an arrow to b. Activity means that only
the basepoint maps to the basepoint. -/
def isActiveVertex {b : FinitePointed.nerve.{u} _⦋0⦌} (α : (sliceAt b) _⦋0⦌) : Prop :=
  let e := (simplicialJoinStdIso 0 0).inv ≫
    (simplicialOvercategoryVertexEquiv (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _) α).val
  ∃ (M N : FinitePointed.{u}) (g : M ⟶ N), e = nerveEdge g ∧ g.toFun ⁻¹' {none} = {none}

/-- Tup at b (notation before HA 2.3.3.13). In the nerve of the ordinary
slice, equivalences are precisely the triangles with bijective input map.
Restrict the core to active objects, retaining all such bijections. -/
def tuples (b : FinitePointed.nerve.{u} _⦋0⦌) :
    (equivalenceCore (sliceAt b) : SSet.{u}).Subcomplex :=
  fullSubcategory _ fun x ↦
    isActiveVertex ((equivalenceCore (sliceAt b)).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv x))

def tupleInclusion (b : FinitePointed.nerve.{u} _⦋0⦌) :
    (tuples b : SSet.{u}) ⟶ sliceAt b :=
  (tuples b).ι ≫ (equivalenceCore (sliceAt b)).ι

variable (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O)

/-- Base change of the slice map along t. The source structure map is
the composite on slices, so the two target vertices agree strictly. -/
def comparison (c : C _⦋0⦌) {K : SSet.{u}}
    (t : K ⟶ sliceAt (p.app (op ⦋0⦌) (f.app (op ⦋0⦌) c))) :
    pullback (onSlice f c ≫ onSlice p (f.app (op ⦋0⦌) c)) t ⟶
      pullback (onSlice p (f.app (op ⦋0⦌) c)) t :=
  pullback.lift (pullback.fst _ _ ≫ onSlice f c) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

/-- Only the fiber over the one-element arity is required to be Kan. -/
def unaryKan : Prop :=
  (pullback p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})).KanComplex

/-- Condition (∗) of HA 2.3.3.11. -/
def hasInertLifts : Prop :=
  ∀ (c : C _⦋0⦌) (M N : FinitePointed.{u}) (β : M ⟶ N),
    (f ≫ p).app (op ⦋0⦌) c = ComposableArrows.mk₀ M → isInertFinStar β →
    ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
      stdSimplex.δ 1 ≫ e = SSet.const c ∧ e ≫ f ≫ p = nerveEdge β ∧
      IsCocartesianEdge (f ≫ p) e ∧ isInertEdge p (e ≫ f)

/-- HA 2.3.3.6 (1) and (2′) for a categorical fibration. In (2′) the
vertex α can be any arrow into f(c). The edge tested for inertness is
the leg from its source to the image of the source of a lift. -/
def weakApproximationConditions : Prop :=
  let one : Prop :=
    ∀ (c : C _⦋0⦌) (N : FinitePointed.{u}),
      (f ≫ p).app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
      ∀ i : ULift.{u} (Fin N.arity),
        ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
          stdSimplex.δ 1 ≫ e = SSet.const c ∧ e ≫ f ≫ p = nerveEdge (finStarRho N i) ∧
          IsLocallyCocartesianEdge (f ≫ p) e ∧ isInertEdge p (e ≫ f)
  let two : Prop :=
    ∀ (c : C _⦋0⦌) (α : (sliceAt (f.app (op ⦋0⦌) c)) _⦋0⦌),
      let a := (SSet.const α : (Δ[0] : SSet.{u}) ⟶ sliceAt (f.app (op ⦋0⦌) c))
      let q := simplicialUndercategoryProjection a
      let E := fullSubcategory (pullback (onSlice f c) q) fun x ↦
        let v := (pullback.snd (onSlice f c) q).app (op ⦋0⦌) (HomotopyCategory.objEquiv x)
        let γ := (simplicialJoinStdIso 0 0).inv ≫
          (simplicialUndercategoryVertexEquiv a v).val ≫
          simplicialOvercategoryProjection (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O)
        isInertEdge p γ
      IsWeaklyContractible (E : SSet.{u})
  one ∧ two

/-- The general functor clause of HA 2.3.3.6. -/
def isWeakApproximation : Prop :=
  ∃ (D : SSet.{u}) (_ : D.Quasicategory) (i : C ⟶ D) (g : D ⟶ O),
    i ≫ g = f ∧ IsCategoricalEquivalence i ∧ IsCategoricalFibration g ∧
      weakApproximationConditions p g

end Ch02S03S03

open Ch02S03S03

/-- Higher Algebra, Proposition 2.3.3.14 (September 2017, p. 263).
Test weak approximation over Tup at the arity of each object. -/
def weakApproximationIffTupleEquivalences : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad O p → unaryKan p →
    ∀ (C : SSet.{u}) [C.Quasicategory] (f : C ⟶ O), hasInertLifts p f →
      (isWeakApproximation p f ↔ ∀ c : C _⦋0⦌,
        simplicialGeometricWeakEquivalences
          (comparison p f c (tupleInclusion ((f ≫ p).app (op ⦋0⦌) c))))

end HASpec
