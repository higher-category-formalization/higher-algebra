module

public import HigherAlgebra.Operad.InertFactorizations
public import HigherAlgebra.Operad.Tuples
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.ModelCategory.FibrantComparisons
import HigherAlgebra.Operad.FiberProducts
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import Mathlib.AlgebraicTopology.ModelCategory.Over

/-!
# Replacing the source of the tuple comparison

A categorical equivalence of sources over the target operad need not
be surjective on vertices. To compare the IsTupleEquivalence at all objects, view
both conditions as properties of maps in the Joyal model category over
the arity nerve. We check invariance under trivial fibrations on either
side. The comparison of fibrant objects then gives invariance under
precomposition by any categorical equivalence of sources.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.Tuples

open HomotopicalAlgebra
attribute [local instance] joyalModelCategory ModelCategory.over

variable {A B D : Over FinitePointed.nerve.{u}}

private theorem fibrant {S : SSet.{u}} (T : Over S) :
    IsFibrant T ↔ categoricalFibrations T.hom := by
  rw [isFibrant_iff_of_isTerminal (Over.homMk T.hom (Category.comp_id _) : T ⟶ Over.mk (𝟙 _))
    Over.mkIdTerminal, fibrations_over_iff, fibration_iff, joyalModelCategory_classes.2.2]
  rfl

private theorem domainQuasicategory (T : Over FinitePointed.nerve.{u}) [h : IsFibrant T] :
    T.left.Quasicategory := by
  have : InnerFibration T.hom := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _ ((fibrant T).1 h))).1
  exact SSet.quasicategory_of_innerFibration T.hom

private theorem categoricalEquivalence (i : A ⟶ B) [h : WeakEquivalence i] :
    categoricalEquivalences i.left := by
  rwa [weakEquivalences_over_iff, weakEquivalence_iff, joyalModelCategory_classes.2.1] at h

private theorem rlp (i : A ⟶ B) [Fibration i] [WeakEquivalence i] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp i.left := by
  rw [← joyalModelCategory_classes.1, MorphismProperty.rlp_eq_of_wfs
    (cofibrations SSet.{u}) (trivialFibrations SSet.{u})]
  exact mem_trivialFibrations _

private theorem surjective (i : A ⟶ B) [Fibration i] [WeakEquivalence i] :
    Function.Surjective (i.left.app (op ⦋0⦌)) := by
  have h := rlp i
  rw [SSet.rlp_monomorphisms] at h
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations h
  exact fun x ↦ ⟨s.app _ x, by rw [← NatTrans.comp_app_apply, hs]; rfl⟩

private theorem preservesCocartesian [ha : IsFibrant A] [hb : IsFibrant B] (i : A ⟶ B) [WeakEquivalence i]
    (e : (Δ[1] : SSet.{u}) ⟶ A.left) :
    IsCocartesianEdge A.hom e ↔ IsCocartesianEdge B.hom (e ≫ i.left) := by
  rw [← Over.w i]
  exact CartesianIntervalCorrespondence.isCocartesianEdge_iff_of_equivalence_over
    _ _ ((fibrant B).1 hb) (by rw [Over.w]; exact (fibrant A).1 ha) (categoricalEquivalence i) e

/-- Condition (∗) in the slice. The final image lies over the same inert
map, so only its cocartesian property remains to be tested. -/
private def liftTest : MorphismProperty (Over FinitePointed.nerve.{u}) := fun {A B} g ↦
  ∀ (c : A.left _⦋0⦌) (M N : FinitePointed.{u}) (β : M ⟶ N),
    A.hom.app (op ⦋0⦌) c = ComposableArrows.mk₀ M → FinitePointed.IsInert β →
    ∃ e : (Δ[1] : SSet.{u}) ⟶ A.left,
      stdSimplex.δ 1 ≫ e = SSet.const c ∧ e ≫ A.hom = nerveEdge β ∧
      IsCocartesianEdge A.hom e ∧ IsCocartesianEdge B.hom (e ≫ g.left)

private theorem liftTest_iff (f : A ⟶ B) : liftTest f ↔ HasCompatibleInertLifts B.hom f.left := by
  unfold HasCompatibleInertLifts
  rw [Over.w]
  constructor
  · intro h c M N β hc hβ
    obtain ⟨e, he, hv, h₁, h₂⟩ := h c M N β hc hβ
    exact ⟨e, he, hv, h₁, ⟨⟨M, N, β, by rw [Category.assoc, Over.w, hv], hβ⟩, h₂⟩⟩
  · intro h c M N β hc hβ
    obtain ⟨e, he, hv, h₁, h₂⟩ := h c M N β hc hβ
    exact ⟨e, he, hv, h₁, h₂.2⟩

private theorem liftTest_postcomp [IsFibrant B] [IsFibrant D] (f : A ⟶ B) (v : B ⟶ D)
    [WeakEquivalence v] : liftTest (f ≫ v) ↔ liftTest f := by
  simp only [liftTest, Over.comp_left, ← Category.assoc, ← preservesCocartesian v]

/-- Lift an edge along the trivial fibration starting at the given object. -/
private theorem liftTest_precomp [IsFibrant A] [IsFibrant B] (i : A ⟶ B) (f : B ⟶ D)
    [Fibration i] [WeakEquivalence i] : liftTest (i ≫ f) ↔ liftTest f := by
  constructor
  · intro h c M N β hc hβ
    obtain ⟨x, rfl⟩ := surjective i c
    rw [← NatTrans.comp_app_apply, Over.w] at hc
    obtain ⟨e, he, hv, h₁, h₂⟩ := h x M N β hc hβ
    exact ⟨e ≫ i.left, by rw [← Category.assoc, he, SSet.const_comp],
      by rw [Category.assoc, Over.w, hv], (preservesCocartesian i e).1 h₁, by rw [Category.assoc]; exact h₂⟩
  · intro h x M N β hx hβ
    obtain ⟨e, he, hv, h₁, h₂⟩ := h (i.left.app (op ⦋0⦌) x) M N β
      (by rw [← NatTrans.comp_app_apply, Over.w, hx]) hβ
    have : HasLiftingProperty (stdSimplex.δ (1 : Fin 2)) i.left :=
      rlp i _ (by infer_instance)
    have sq : CommSq (SSet.const x) (stdSimplex.δ (1 : Fin 2)) i.left e :=
      ⟨by rw [he, SSet.const_comp]⟩
    exact ⟨sq.lift, sq.fac_left, by rw [← Over.w i, sq.fac_right_assoc, hv],
      (preservesCocartesian i sq.lift).2 (by rw [sq.fac_right]; exact h₁),
      by rw [Over.comp_left, sq.fac_right_assoc]; exact h₂⟩

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

section

variable {C D O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (g : D ⟶ O)

/-- The comparison for a composite is the composite of the two comparisons,
including after restriction to an arbitrary family in the arity slice. -/
public theorem comparison_comp (i : C ⟶ D) (c : C _⦋0⦌) {K : SSet.{u}}
    (t : K ⟶ sliceAt (((i ≫ g) ≫ p).app (op ⦋0⦌) c)) :
    comparison p (i ≫ g) c t =
      comparison (g ≫ p) i c t ≫ comparison p g (i.app (op ⦋0⦌) c) t := by
  apply pullback.hom_ext
  · unfold comparison
    erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rfl
  · unfold comparison
    erw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rfl

private theorem comparison_precomp [C.Quasicategory] [D.Quasicategory]
    (i : C ⟶ D) (hi : categoricalEquivalences i)
    (hC : categoricalFibrations (i ≫ g ≫ p)) (hD : categoricalFibrations (g ≫ p))
    (c : C _⦋0⦌) {K : SSet.{u}} (t : K ⟶ sliceAt (((i ≫ g) ≫ p).app (op ⦋0⦌) c)) :
    simplicialGeometricWeakEquivalences (comparison p (i ≫ g) c t) ↔
      simplicialGeometricWeakEquivalences (comparison p g (i.app (op ⦋0⦌) c) t) := by
  have he : categoricalEquivalences (comparison (g ≫ p) i c t) :=
    categoricalEquivalences_restrictOvercategoryMap
      (SSet.const_comp (X := (Δ[0] : SSet.{u})) c i) (SSet.const_comp _ (g ≫ p)) hi hC hD t
  have hf := simplicialGeometricWeakEquivalences_of_categoricalEquivalences he
  rw [comparison_comp p g i c t]
  exact ⟨fun a ↦ simplicialGeometricWeakEquivalences.of_precomp _ _ hf a,
    fun a ↦ simplicialGeometricWeakEquivalences.comp_mem _ _ hf a⟩

private theorem comparison_postcomp [D.Quasicategory] [O.Quasicategory] (i : C ⟶ D)
    (hg : categoricalEquivalences g) (hb : categoricalFibrations (g ≫ p))
    (hp : categoricalFibrations p) :
    IsTupleEquivalence p (i ≫ g) ↔ IsTupleEquivalence (g ≫ p) i := by
  apply forall_congr'
  intro c
  let t := tupleInclusion (((i ≫ g) ≫ p).app (op ⦋0⦌) c)
  have he : categoricalEquivalences (comparison p g (i.app (op ⦋0⦌) c) t) :=
    categoricalEquivalences_restrictOvercategoryMap
      (SSet.const_comp (X := (Δ[0] : SSet.{u})) _ g) (SSet.const_comp _ p) hg hb hp t
  have hf := simplicialGeometricWeakEquivalences_of_categoricalEquivalences he
  rw [comparison_comp p g i c]
  exact ⟨fun a ↦ simplicialGeometricWeakEquivalences.of_postcomp _ _ hf a,
    fun a ↦ simplicialGeometricWeakEquivalences.comp_mem _ _ a hf⟩

end

/-- The tuple test as a property of arrows over the arity nerve. -/
private def tupleTest : MorphismProperty (Over FinitePointed.nerve.{u}) :=
  fun {_ B} f ↦ IsTupleEquivalence B.hom f.left

private theorem tupleTest_precomp [ha : IsFibrant A] [hb : IsFibrant B] (i : A ⟶ B) (f : B ⟶ D)
    [Fibration i] [WeakEquivalence i] : tupleTest (i ≫ f) ↔ tupleTest f := by
  have := domainQuasicategory A
  have := domainQuasicategory B
  have hc : categoricalFibrations (i.left ≫ f.left ≫ D.hom) := by
    rw [Over.w, Over.w]
    exact (fibrant A).1 ha
  have hd : categoricalFibrations (f.left ≫ D.hom) := by rw [Over.w]; exact (fibrant B).1 hb
  have he := fun c ↦ comparison_precomp D.hom f.left i.left (categoricalEquivalence i) hc hd c
    (tupleInclusion (((i.left ≫ f.left) ≫ D.hom).app (op ⦋0⦌) c))
  constructor
  · intro h d
    obtain ⟨c, rfl⟩ := surjective i d
    exact (he c).1 (h c)
  · intro h c
    exact (he c).2 (h _)

private theorem tupleTest_postcomp [hb : IsFibrant B] [hd : IsFibrant D] (f : A ⟶ B) (v : B ⟶ D)
    [WeakEquivalence v] : tupleTest (f ≫ v) ↔ tupleTest f := by
  have := domainQuasicategory B
  have := domainQuasicategory D
  have e := comparison_postcomp D.hom v.left f.left (categoricalEquivalence v)
    (by rw [Over.w]; exact (fibrant B).1 hb) ((fibrant D).1 hd)
  rw [Over.w] at e
  exact e

/-! ### Passing to an arbitrary functor -/

/-- Compatible lifts make the composite to the arity nerve a categorical fibration. -/
public theorem categoricalFibrations_of_lifts {C O : SSet.{u}} [C.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O)
    (hl : HasCompatibleInertLifts p f) : categoricalFibrations (f ≫ p) := by
  apply Operad.HasInertLifts.categoricalFibrations
  intro M N β hβ c hc
  obtain ⟨e, he, hv, h₁, _⟩ := hl c M N β hc hβ
  let a := SSet.yonedaEquiv e
  have hs : C.δ 1 a = c := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    simpa [a] using he
  let b : Edge c (C.δ 0 a) := Edge.mk a hs rfl
  have e' : SSet.yonedaEquiv.symm b.edge = e := SSet.yonedaEquiv.symm_apply_apply e
  exact ⟨_, b, (Operad.symm_edge_comp_eq_nerveEdge_iff b β).1 (by rw [e', hv]),
    by rw [e']; exact h₁⟩

/-- The two predicates survive any change of the source by an equivalence over O,
provided the composite structure maps are categorical fibrations. -/
public theorem iff_of_equivalence {C D O : SSet.{u}}
    (p : O ⟶ FinitePointed.nerve.{u}) (i : C ⟶ D) (g : D ⟶ O)
    (hp : categoricalFibrations p) (hi : categoricalEquivalences i)
    (hc : categoricalFibrations ((i ≫ g) ≫ p)) (hd : categoricalFibrations (g ≫ p)) :
    (HasCompatibleInertLifts p (i ≫ g) ↔ HasCompatibleInertLifts p g) ∧
      (IsTupleEquivalence p (i ≫ g) ↔ IsTupleEquivalence p g) := by
  let A := Over.mk (i ≫ g ≫ p)
  let B := Over.mk (g ≫ p)
  let D' := Over.mk p
  let a : A ⟶ B := Over.homMk i rfl
  let b : B ⟶ D' := Over.homMk g rfl
  have : IsFibrant A := (fibrant _).2 hc
  have : IsFibrant B := (fibrant _).2 hd
  have : IsFibrant D' := (fibrant _).2 hp
  have : WeakEquivalence a := by
    rw [weakEquivalences_over_iff, weakEquivalence_iff, joyalModelCategory_classes.2.1]
    exact hi
  -- Both tests satisfy the trivial-fibration hypotheses in the slice.
  have hL := HigherAlgebra.ModelCategory.iff_precomp_of_weakEquivalence liftTest
    (by intro X Y Z hX hY hZ i f hi he; exact liftTest_precomp i f)
    (by intro X Y Z hX hY hZ f v hv he; exact liftTest_postcomp f v) a b
  rw [liftTest_iff, liftTest_iff] at hL
  exact ⟨hL, HigherAlgebra.ModelCategory.iff_precomp_of_weakEquivalence tupleTest
    (by intro X Y Z hX hY hZ i f hi he; exact tupleTest_precomp i f)
    (by intro X Y Z hX hY hZ f v hv he; exact tupleTest_postcomp f v) a b⟩

end HigherAlgebra.Operad.Tuples
