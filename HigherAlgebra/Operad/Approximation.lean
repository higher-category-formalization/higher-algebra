module

public import HigherAlgebra.Operad.InertEdge
public import HigherAlgebra.Quasicategory.OvercategoryBaseChange
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherAlgebra.FactorizationSystems.FinalFactorization
import HigherAlgebra.ModelCategory.FibrantComparisons
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.Quasicategory.RelativeLimitFinality
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SmallLimitReduction

/-!
# Approximation conditions for functors into an ∞-operad

We compare three conditions from Higher Algebra, Definition 2.3.3.6.
A trivial fibration of sources preserves and reflects each one. Comparing
two fibration factorizations through a common refinement proves the
independence assertion of Remark 2.3.3.7.

For Lemma 2.3.3.10 we use a final inert–active factorization of each incoming
arrow. Only the active second leg needs a Cartesian lift. Both arguments
use the same identification of the full subcategory in condition (2′).
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory HigherAlgebra
open HigherAlgebra.Quasicategory HigherAlgebra.FactorizationSystems HomotopicalAlgebra
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open HigherToposTheory.CartesianIntervalCorrespondence
  (isCartesianEdge_iff_of_equivalence_over isCocartesianEdge_iff_of_equivalence_over)
open scoped Simplicial
universe u

namespace HigherAlgebra.Operad

attribute [local instance] joyalModelCategory

variable {A B C D O S : SSet.{u}}

private theorem fib {p : A ⟶ B} [h : Fibration p] : categoricalFibrations p := by
  rwa [fibration_iff, joyalModelCategory_classes.2.2] at h

private theorem we {p : A ⟶ B} [h : WeakEquivalence p] : categoricalEquivalences p := by
  rwa [weakEquivalence_iff, joyalModelCategory_classes.2.1] at h

private theorem trivial {t : A ⟶ B} [Fibration t] [WeakEquivalence t] :
    trivialKanFibrations t := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← joyalModelCategory_classes.1,
    MorphismProperty.rlp_eq_of_wfs (cofibrations SSet.{u}) (trivialFibrations SSet.{u})]
  exact mem_trivialFibrations t

private theorem vertices (t : A ⟶ B) [Fibration t] [WeakEquivalence t] :
    Function.Surjective (t.app (op ⦋0⦌)) := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations (trivial (t := t))
  exact fun x ↦ ⟨s.app _ x, by rw [← NatTrans.comp_app_apply, hs]; rfl⟩

private theorem liftEdge (t : A ⟶ B) [Fibration t] [WeakEquivalence t] (i : Fin 2)
    (e : (Δ[1] : SSet.{u}) ⟶ B) (x : A _⦋0⦌)
    (h : stdSimplex.δ i ≫ e = SSet.const (t.app (op ⦋0⦌) x)) :
    ∃ d : (Δ[1] : SSet.{u}) ⟶ A, stdSimplex.δ i ≫ d = SSet.const x ∧ d ≫ t = e := by
  have ht : (MorphismProperty.monomorphisms SSet.{u}).rlp t := by
    rw [SSet.rlp_monomorphisms]
    exact trivial
  have : HasLiftingProperty (stdSimplex.δ i) t := ht _ (by infer_instance)
  have sq : CommSq (SSet.const x) (stdSimplex.δ i) t e := ⟨by rw [h, SSet.const_comp]⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

private theorem coOver {p : A ⟶ S} {q : B ⟶ S} (t : A ⟶ B) (w : t ≫ q = p)
    (hp : categoricalFibrations p) (hq : categoricalFibrations q)
    (ht : categoricalEquivalences t) (e : (Δ[1] : SSet.{u}) ⟶ A) :
    IsCocartesianEdge p e ↔ IsCocartesianEdge q (e ≫ t) := by
  subst p
  exact isCocartesianEdge_iff_of_equivalence_over _ _ hq hp ht _

/-- Change the source in both pullbacks to the edge. The map between them
is a trivial fibration and carries one diagonal lift to the other. -/
private theorem localEdge (t : A ⟶ B) (q : B ⟶ S) [Fibration t] [WeakEquivalence t]
    (hq : categoricalFibrations q) (e : (Δ[1] : SSet.{u}) ⟶ A) :
    IsLocallyCocartesianEdge (t ≫ q) e ↔ IsLocallyCocartesianEdge q (e ≫ t) := by
  let w : t ≫ q = t ≫ q := rfl
  let v := e ≫ t ≫ q
  let i := baseChangeMap w v
  let z := locallyCartesianEdgeLift (t ≫ q) e
  have h : trivialKanFibrations i := trivialKanFibrations.of_isPullback
    (isPullback_baseChangeMap w v) trivial
  have hw : z ≫ i = locallyCartesianEdgeLift q (e ≫ t) := by
    apply pullback.hom_ext
    · erw [Category.assoc, baseChangeMap_fst, pullback.lift_fst_assoc, pullback.lift_fst]
    · erw [Category.assoc, baseChangeMap_snd, pullback.lift_snd, pullback.lift_snd]
  have he := coOver i (baseChangeMap_snd w v)
    (categoricalFibrations.pullback_snd _ _ (categoricalFibrations.comp_mem _ _ fib hq))
    (categoricalFibrations.pullback_snd _ _ hq)
    (SSet.categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms])) z
  rw [hw] at he
  exact he

variable (p : O ⟶ FinitePointed.nerve.{u})

/-- Condition (1). The elementary projections have locally coCartesian lifts
over the arity nerve, with inert image in the operad. -/
@[expose] public def HasProjectionLifts (f : C ⟶ O) : Prop :=
  ∀ (c : C _⦋0⦌) (N : FinitePointed.{u}), (f ≫ p).app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
    ∀ i : ULift.{u} (Fin N.arity), ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
      stdSimplex.δ 1 ≫ e = SSet.const c ∧ e ≫ f ≫ p = nerveEdge (FinitePointed.ρ N i) ∧
      IsLocallyCocartesianEdge (f ≫ p) e ∧ IsInertEdge p (e ≫ f)

/-- Condition (2). Every incoming active arrow lifts to a Cartesian
arrow with prescribed target. -/
@[expose] public def HasActiveCartesianLifts (f : C ⟶ O) : Prop :=
  ∀ (c : C _⦋0⦌) (α : (Δ[1] : SSet.{u}) ⟶ O),
    stdSimplex.δ 0 ≫ α = SSet.const (f.app (op ⦋0⦌) c) →
    (∃ (M N : FinitePointed.{u}) (g : M ⟶ N),
      α ≫ p = nerveEdge g ∧ g.toFun ⁻¹' {none} = {none}) →
    ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
      stdSimplex.δ 0 ≫ e = SSet.const c ∧ e ≫ f = α ∧ IsCartesianEdge f e

/-- Condition (2′). In the pullback of the source slice with the
undercategory of an incoming arrow, retain the objects whose first leg
is inert. Require the resulting full subcategory to be weakly contractible. -/
@[expose] public def HasContractibleInertFactorizations (f : C ⟶ O) : Prop :=
  ∀ (c : C _⦋0⦌),
    let y := (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O)
    let F := overcategoryMap (SSet.const_comp (X := (Δ[0] : SSet.{u})) c f)
    ∀ α : (simplicialOvercategory y) _⦋0⦌,
      let a := (SSet.const α : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory y)
      let q := simplicialUndercategoryProjection a
      let E := fullSubcategory (pullback F q) fun x ↦
        let v := (pullback.snd F q).app (op ⦋0⦌) (HomotopyCategory.objEquiv x)
        IsInertEdge p ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
          (simplicialUndercategoryVertexEquiv a v).val ≫ simplicialOvercategoryProjection y)
      IsWeaklyContractible (E : SSet.{u})

private noncomputable abbrev sliceAt (c : C _⦋0⦌) :=
  simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)

private noncomputable abbrev onSlice (f : C ⟶ O) (c : C _⦋0⦌) :=
  overcategoryMap (SSet.const_comp (X := (Δ[0] : SSet.{u})) c f)

variable (t : A ⟶ B) (g : B ⟶ O) [Fibration t] [WeakEquivalence t] [Fibration g]

/-- Lift from the prescribed source, then compare local coCartesianity. -/
private theorem projections_iff (hp : categoricalFibrations p) :
    HasProjectionLifts p (t ≫ g) ↔ HasProjectionLifts p g := by
  have he := localEdge t (g ≫ p) (categoricalFibrations.comp_mem _ _ fib hp)
  constructor
  · intro h b N hb i
    obtain ⟨a, rfl⟩ := vertices t b
    obtain ⟨d, hd, hv, hc, hi⟩ := h a N hb i
    exact ⟨d ≫ t, by rw [← Category.assoc, hd, SSet.const_comp], by rw [Category.assoc]; exact hv,
      (he d).1 hc, by rw [Category.assoc]; exact hi⟩
  · intro h a N ha i
    obtain ⟨d, hd, hv, hc, hi⟩ := h (t.app _ a) N ha i
    obtain ⟨e, hs, he'⟩ := liftEdge t 1 d a hd
    refine ⟨e, hs, ?_, (he e).2 (by rw [he']; exact hc), ?_⟩
    · rw [Category.assoc, ← Category.assoc, ← Category.assoc, he', Category.assoc, hv]
    · rw [← Category.assoc, he']
      exact hi

/-- Cartesian lifts instead prescribe the target of the lifted edge. -/
private theorem cartesianLifts_iff :
    HasActiveCartesianLifts p (t ≫ g) ↔ HasActiveCartesianLifts p g := by
  have he := isCartesianEdge_iff_of_equivalence_over t g fib fib we
  constructor
  · intro h b α hb hα
    obtain ⟨a, rfl⟩ := vertices t b
    obtain ⟨d, hd, hv, hc⟩ := h a α hb hα
    exact ⟨d ≫ t, by rw [← Category.assoc, hd, SSet.const_comp],
      by rw [Category.assoc, hv], (he d).1 hc⟩
  · intro h a α ha hα
    obtain ⟨d, hd, hv, hc⟩ := h (t.app _ a) α ha hα
    obtain ⟨e, hs, he'⟩ := liftEdge t 0 d a hd
    exact ⟨e, hs, by rw [← Category.assoc, he', hv], (he e).2 (by rw [he']; exact hc)⟩

private def factorizationTests (f : C ⟶ O) : Prop :=
  ∀ (c : C _⦋0⦌) (α : (sliceAt (f.app (op ⦋0⦌) c)) _⦋0⦌),
    let y := (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O)
    let a := (SSet.const α : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory y)
    IsWeaklyContractible (pullback (onSlice f c) (secondLegProjection y a {e | IsInertEdge p e}))

-- The two standard identifications of the join of points agree because
-- the ordered simplex has no nonidentity automorphism.
private theorem joinInv : (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv =
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
  let j := HigherToposTheory.simplicialJoinStdIso.{u} 0 0
  let k := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let e : (Δ[1] : SSet.{u}) ≅ Δ[1] := j.symm ≪≫ k
  let ff := SSet.stdSimplex.fullyFaithful.{u}
  have h := SimplexCategory.eq_id_of_isIso (ff.preimageIso e).hom
  have he : e.hom = 𝟙 _ := by
    rw [← ff.map_preimage e.hom]
    change SSet.stdSimplex.map (ff.preimageIso e).hom = _
    rw [h, CategoryTheory.Functor.map_id]
  apply (cancel_mono k.hom).mp
  exact he.trans k.inv_hom_id.symm

/-- Move the full subcategory of the pullback into the second factor. -/
private theorem weak_iff (f : C ⟶ O) :
    HasContractibleInertFactorizations p f ↔ factorizationTests p f := by
  simp only [HasContractibleInertFactorizations, ← joinInv]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro α
  let y := (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O)
  let a := (SSet.const α : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory y)
  let i := leftFactorizationsPullbackIso y a {e | IsInertEdge p e} (onSlice f c)
  exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map i.hom).2
      (by infer_instance))

private theorem sliceTrivial {d : (Δ[0] : SSet.{u}) ⟶ A} {d' : (Δ[0] : SSet.{u}) ⟶ B}
    (w : d ≫ t = d') : trivialKanFibrations (overcategoryMap w) := by
  subst d'
  rw [overcategoryMap_eq_postcomp]
  have hr := isRightFibration_of_trivialKanFibrations (trivial (t := t))
  exact hr.trivialKanFibrations_simplicialOvercategoryPostcomp_point d

omit [Fibration g] in
/-- The induced map on slices is a trivial fibration. This remains true
after restricting to the chosen factorizations of each incoming arrow. -/
private theorem factorizationTests_iff : factorizationTests p (t ≫ g) ↔ factorizationTests p g := by
  have h (x : A _⦋0⦌) {K : SSet.{u}} (k : K ⟶ sliceAt ((t ≫ g).app (op ⦋0⦌) x)) :
      IsWeaklyContractible (pullback (onSlice (t ≫ g) x) k) ↔
        IsWeaklyContractible (pullback (onSlice g (t.app (op ⦋0⦌) x)) k) := by
    have h₀ : trivialKanFibrations (onSlice t x) :=
      sliceTrivial t (SSet.const_comp (X := (Δ[0] : SSet.{u})) x t)
    have w : onSlice t x ≫ onSlice g (t.app (op ⦋0⦌) x) = onSlice (t ≫ g) x := rfl
    exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
        (trivialKanFibrations.of_isPullback (isPullback_baseChangeMap w k) h₀))
  constructor
  · intro ha b α
    obtain ⟨x, rfl⟩ := vertices t b
    let y := (SSet.const ((t ≫ g).app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ O)
    exact (h x (secondLegProjection y (SSet.const α) {e | IsInertEdge p e})).1 (ha x α)
  · intro hb x α
    let y := (SSet.const ((t ≫ g).app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ O)
    exact (h x (secondLegProjection y (SSet.const α) {e | IsInertEdge p e})).2
      (hb (t.app _ x) α)

section

variable [O.Quasicategory] (hp : HasInertLifts p)
  {f : C ⟶ O} {i : C ⟶ A} {j : C ⟶ B} {g₁ : A ⟶ O} {g₂ : B ⟶ O}
  (w₁ : i ≫ g₁ = f) (w₂ : j ≫ g₂ = f)
  (hi : IsCategoricalEquivalence i) (hj : IsCategoricalEquivalence j)
  (h₁ : IsCategoricalFibration g₁) (h₂ : IsCategoricalFibration g₂)

include hp w₁ w₂ hi hj h₁ h₂ in
/-- Two factorizations of a map into an operad, each by a categorical equivalence
followed by a categorical fibration, agree on the strong and weak approximation tests. -/
public theorem approximationConditions_iff_of_factorizations :
    (HasProjectionLifts p g₁ ∧ HasActiveCartesianLifts p g₁ ↔
      HasProjectionLifts p g₂ ∧ HasActiveCartesianLifts p g₂) ∧
    (HasProjectionLifts p g₁ ∧ HasContractibleInertFactorizations p g₁ ↔
      HasProjectionLifts p g₂ ∧ HasContractibleInertFactorizations p g₂) := by
  have hpf := hp.categoricalFibrations
  have : WeakEquivalence i := by
    rw [weakEquivalence_iff, joyalModelCategory_classes.2.1]
    exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hi
  have : WeakEquivalence j := by
    rw [weakEquivalence_iff, joyalModelCategory_classes.2.1]
    exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hj
  have : Fibration g₁ := by
    rw [fibration_iff, joyalModelCategory_classes.2.2]
    exact (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 h₁
  have : Fibration g₂ := by
    rw [fibration_iff, joyalModelCategory_classes.2.2]
    exact (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 h₂
  have w := w₁.trans w₂.symm
  have proj := HigherAlgebra.ModelCategory.iff_of_fibration_factorizations
    (fun {_} g ↦ HasProjectionLifts p g)
    (by intro _ _ t g _ _ _; exact projections_iff p t g hpf) w
  have cart := HigherAlgebra.ModelCategory.iff_of_fibration_factorizations
    (fun {_} g ↦ HasActiveCartesianLifts p g)
    (by intro _ _ t g _ _ _; exact cartesianLifts_iff p t g) w
  have weak := HigherAlgebra.ModelCategory.iff_of_fibration_factorizations
    (fun {_} g ↦ factorizationTests p g)
    (by intro _ _ t g _ _ _; exact factorizationTests_iff p t g) w
  rw [weak_iff, weak_iff]
  exact ⟨and_congr proj cart, and_congr proj weak⟩

end

variable (f : C ⟶ O)

private theorem finalFiber {A : SSet.{u}} {d : (Δ[0] : SSet.{u}) ⟶ C}
    {y : (Δ[0] : SSet.{u}) ⟶ O} (w : d ≫ f = y)
    (t : A ⟶ simplicialOvercategory y) (a : A _⦋0⦌)
    (ha : LeanFormalizations.Quasicategories.IsFinal A a)
    (e : (Δ[1] : SSet.{u}) ⟶ C) (hd : stdSimplex.δ 0 ≫ e = d) (he : IsCartesianEdge f e)
    (h : e ≫ f = (simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv y (t.app (op ⦋0⦌) a)).val) :
    IsWeaklyContractible (pullback (overcategoryMap w) t) := by
  subst y
  rw [overcategoryMap_eq_postcomp]
  exact isWeaklyContractible_overcategoryPullback_of_cartesianEdge f d t a ha e hd he h

/-- Cartesian lifts of active arrows give the weak contractibility
condition for all incoming arrows. The target needs only inert lifts. -/
public theorem HasActiveCartesianLifts.hasContractibleInertFactorizations [O.Quasicategory]
    (hp : HasInertLifts p) (hf : HasActiveCartesianLifts p f) :
    HasContractibleInertFactorizations p f := by
  apply (weak_iff p f).2
  intro c α
  let y := (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O)
  let a := (SSet.const α : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory y)
  let L : Set ((Δ[1] : SSet.{u}) ⟶ O) := {e | IsInertEdge p e}
  obtain ⟨z, hz, hfinal⟩ := exists_finalFactorization y a hp.isFactorizationSystem
  have ht : stdSimplex.δ 0 ≫ secondLeg y a z.val = y := by
    rw [secondLeg, ← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv]
    exact (simplicialOvercategoryVertexEquiv y _).property
  obtain ⟨e, hd, he, hc⟩ := hf c (secondLeg y a z.val) ht hz
  exact finalFiber f (SSet.const_comp (X := (Δ[0] : SSet.{u})) c f)
    (secondLegProjection y a L) z hfinal e hd hc he

end HigherAlgebra.Operad
