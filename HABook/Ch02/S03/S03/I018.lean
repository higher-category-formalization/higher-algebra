module

public import HASpec.Ch02.S03.S03.I018
import HABook.Ch02.S03.S03.I007
import HABook.Ch02.S03.S03.I010
import HABook.Ch02.S03.S03.I014
import HigherAlgebra.Operad.ApproximationCancellation
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.TupleReplacement
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

open CategoryTheory Limits Opposite SSet HigherAlgebra HigherToposTheory
open HigherAlgebra.Operad HomotopicalAlgebra
open HASpec.Ch02S03S03 HASpec.Ch04S05S01
open scoped Simplicial

universe u

namespace HABook

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem hasInertLifts_of_operadMap {C O : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ FinitePointed.nerve.{u}} {p : O ⟶ FinitePointed.nerve.{u}}
    (f : C ⟶ O) (hq : isInfinityOperad C q) (hf : isOperadMap q p f) :
    hasInertLifts p f := by
  intro c M N β hc hβ
  have hc' : q.app (op ⦋0⦌) c = ComposableArrows.mk₀ M := by
    rw [← hf.1]
    exact hc
  obtain ⟨y, e, he, hco⟩ := hq.1 M N β hβ c hc'
  have hover : SSet.yonedaEquiv.symm e.edge ≫ q = nerveEdge β := by
    rw [SSet.yonedaEquiv_symm_comp, he]
    rfl
  have hover' : SSet.yonedaEquiv.symm e.edge ≫ f ≫ p = nerveEdge β := by
    rw [hf.1]
    exact hover
  refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, hover', ?_, hf.2 _ ⟨⟨M, N, β, hover, hβ⟩, hco⟩⟩
  · rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [hf.1]
    exact hco

private theorem isOperadMap_comp {C D O : SSet.{u}}
    {s : C ⟶ FinitePointed.nerve.{u}} {q : D ⟶ FinitePointed.nerve.{u}}
    {p : O ⟶ FinitePointed.nerve.{u}} {f : C ⟶ D} {g : D ⟶ O}
    (hf : isOperadMap s q f) (hg : isOperadMap q p g) :
    isOperadMap s p (f ≫ g) :=
  ⟨by rw [Category.assoc, hg.1, hf.1], fun e he ↦ by
    rw [← Category.assoc]
    exact hg.2 _ (hf.2 e he)⟩

private theorem weakApproximationCancellation
    (C D O : SSet.{u}) [C.Quasicategory] [D.Quasicategory] [O.Quasicategory]
    (s : C ⟶ FinitePointed.nerve.{u}) (q : D ⟶ FinitePointed.nerve.{u})
    (p : O ⟶ FinitePointed.nerve.{u})
    (hs : isInfinityOperad C s) (hq : isInfinityOperad D q) (hp : isInfinityOperad O p)
    (huq : unaryKan q) (hup : unaryKan p)
    (f : C ⟶ D) (g : D ⟶ O)
    (hf : isOperadMap s q f) (hg : isOperadMap q p g)
    (hwg : isWeakApproximation p g) :
    isWeakApproximation q f ↔ isWeakApproximation p (f ≫ g) := by
  have hfg : isOperadMap s p (f ≫ g) := isOperadMap_comp hf hg
  have hlf : hasInertLifts q f := hasInertLifts_of_operadMap f hs hf
  have hlg : hasInertLifts p g := hasInertLifts_of_operadMap g hq hg
  have hlfg : hasInertLifts p (f ≫ g) := hasInertLifts_of_operadMap (f ≫ g) hs hfg
  rw [weakApproximationIffTupleEquivalences D q hq huq C f hlf,
    weakApproximationIffTupleEquivalences O p hp hup C (f ≫ g) hlfg]
  have htg := (weakApproximationIffTupleEquivalences O p hp hup D g hlg).1 hwg
  obtain rfl : g ≫ p = q := hg.1
  apply forall_congr'
  intro c
  let t := Tuples.tupleInclusion (((f ≫ g) ≫ p).app (op ⦋0⦌) c)
  have hcomp : Tuples.comparison p (f ≫ g) c t =
      Tuples.comparison (g ≫ p) f c t ≫ Tuples.comparison p g (f.app (op ⦋0⦌) c) t :=
    Tuples.comparison_comp p g f c t
  have hgc : simplicialGeometricWeakEquivalences
      (Tuples.comparison p g (f.app (op ⦋0⦌) c) t) := htg (f.app (op ⦋0⦌) c)
  change simplicialGeometricWeakEquivalences (Tuples.comparison (g ≫ p) f c t) ↔
    simplicialGeometricWeakEquivalences (Tuples.comparison p (f ≫ g) c t)
  rw [hcomp]
  exact ⟨fun a ↦ simplicialGeometricWeakEquivalences.comp_mem _ _ a hgc,
    fun a ↦ simplicialGeometricWeakEquivalences.of_postcomp _ _ hgc a⟩

private theorem factorCategoricalFibration {C O : SSet.{u}} (f : C ⟶ O) :
    ∃ (D : SSet.{u}) (i : C ⟶ D) (g : D ⟶ O),
      i ≫ g = f ∧ categoricalEquivalences i ∧ categoricalFibrations g := by
  let := joyalModelCategory.{u}
  let d := MorphismProperty.factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) f
  refine ⟨_, d.i, d.p, d.fac, ?_, ?_⟩
  · rw [← joyalModelCategory_classes.2.1]
    exact d.hi.2
  · rw [← joyalModelCategory_classes.2.2]
    exact d.hp

/-- Higher Algebra, Corollary 2.3.3.18 (September 2017, p. 265).
When all three unary fibers are Kan, approximation coincides with weak
approximation, so cancellation reduces to the tuple comparison criterion. -/
public theorem approximationCancellation : HASpec.approximationCancellation.{u} := by
  have hiff : ∀ (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory]
      (q : A ⟶ FinitePointed.nerve.{u}) (p : B ⟶ FinitePointed.nerve.{u}),
      isInfinityOperad A q → isInfinityOperad B p → unaryKan q → unaryKan p →
      ∀ (h : A ⟶ B), isOperadMap q p h →
        (isApproximation p h ↔ isWeakApproximation p h) := by
    intro A B _ _ q p hq hp huq hup h hh
    constructor
    · exact approximationImpliesWeakApproximation B p hp A h
    · intro hwh
      obtain ⟨E, i, k, w, hi, hk⟩ := factorCategoricalFibration h
      have : InnerFibration k := ((quasicategoryIsofibrations_iff k).1
        (categoricalFibrations_le_quasicategoryIsofibrations k hk)).1
      have : E.Quasicategory := SSet.quasicategory_of_innerFibration k
      have hi' : SimplicialMap.IsCategoricalEquivalence i :=
        (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences i).2 hi
      have hk' : SimplicialMap.IsCategoricalFibration k :=
        (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations k).2 hk
      have hind := approximationFactorizationIndependence B p hp A h E i k w hi' hk'
      have hwk : weakApproximationConditions p k := hind.2.1 hwh
      have hlh : hasInertLifts p h := hasInertLifts_of_operadMap h hq hh
      have hop : IsInfinityOperad p := hp
      have hoq : IsInfinityOperad q := hq
      have hpk : categoricalFibrations (k ≫ p) :=
        categoricalFibrations.comp_mem _ _ hk hop.categoricalFibrations
      have hhp : categoricalFibrations ((i ≫ k) ≫ p) := by
        rw [w, hh.1]
        exact hoq.categoricalFibrations
      have hrep := Tuples.iff_of_equivalence p i k hop.categoricalFibrations hi hhp hpk
      have hlk : HasCompatibleInertLifts p k := hrep.1.1 (by rwa [w])
      have hth : Tuples.IsTupleEquivalence p h :=
        (weakApproximationIffTupleEquivalences B p hp hup A h hlh).1 hwh
      have htk : Tuples.IsTupleEquivalence p k := hrep.2.1 (by rwa [w])
      have hfibE : ∀ N : FinitePointed.{u}, (Quasicategory.nerveFiber (k ≫ p) N).KanComplex :=
        kanComplex_nerveFiber_of_equivalence i
          (by rw [← Category.assoc, w, hh.1]) hoq huq hi hpk
      exact hind.1.2 ⟨hwk.1,
        hasActiveCartesianLifts_of_tupleEquivalence p k hop hup hk hlk hfibE htk⟩
  intro C D O hC hD hO s q p hs hq hp hus huq hup f g hf hg hagg
  have hwg := (hiff D O q p hq hp huq hup g hg).1 hagg
  have hfg : isOperadMap s p (f ≫ g) := isOperadMap_comp hf hg
  rw [hiff C D s q hs hq hus huq f hf, hiff C O s p hs hp hus hup (f ≫ g) hfg]
  exact weakApproximationCancellation C D O s q p hs hq hp huq hup f g hf hg hwg

end HABook
