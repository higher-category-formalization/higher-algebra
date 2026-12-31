module

public import HigherAlgebra.Operad.InertCommaProjection
public import HigherAlgebra.Operad.TrivialOperadAlgebras
public import HigherAlgebra.Quasicategory.NerveFiberMap
public import HigherToposTheory.Chapter2.CartesianMappingFibers
public import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Operad.InertCones
import HigherToposTheory.Chapter2.FullSubcategoryBoundarySections
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
-- Unfold the identity vertex to compute its underlying edge.
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange

/-!
# Comparing unary targets in the inert comma category

In the proof of [HA 2.4.2.11, p. 296](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=296),
consider the pairs of an object `e` of `E` and an inert arrow `x ⟶ f(e)` with unary target.
If `f` is a categorical fibration inducing an equivalence on unary fibers, forgetting `e`
gives a trivial Kan fibration onto the inert arrows from `x` with unary target.

Before restricting to unary targets, the identity of `x` is initial among inert arrows from `x`.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategory (nerveFiber nerveFiberι nerveFiberMap
  categoricalFibrations_baseChangeMap)
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

section UnaryFiber

variable {E O : SSet.{u}} {f : E ⟶ O} {p : O ⟶ FinitePointed.nerve.{u}}

/-- A categorical fibration inducing an equivalence on the unary fiber induces
a trivial Kan fibration on that fiber. -/
theorem trivialKanFibrations_unaryFiberMap (hf : categoricalFibrations f)
    (he : categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1))) :
    trivialKanFibrations (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences]
  let t : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve :=
    SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
  exact ⟨categoricalFibrations_baseChangeMap (q := p) rfl hf t, he⟩

/-- A lifting problem against a monomorphism admits a solution whenever its
bottom map lies in the unary fiber. -/
theorem exists_lift_over_unary (hf : categoricalFibrations f)
    (he : categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)))
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (a : K ⟶ E) (v : L ⟶ O)
    (w : a ≫ f = i ≫ v) (hv : v ≫ p = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) :
    ∃ l : L ⟶ E, i ≫ l = a ∧ l ≫ f = v := by
  have ht := trivialKanFibrations_unaryFiberMap hf he
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  let M := FinitePointed.obj.{u} 1
  let t : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve := SSet.const (ComposableArrows.mk₀ M)
  let b : L ⟶ nerveFiber p M := pullback.lift v (stdSimplex.isTerminalObj₀.from L)
    (hv.trans (SSet.comp_const (stdSimplex.isTerminalObj₀.from L) _).symm)
  have hb : b ≫ nerveFiberι p M = v := pullback.lift_fst _ _ _
  have hpb : IsPullback (nerveFiberι (f ≫ p) M) (nerveFiberMap f (p := p) rfl M) f
      (nerveFiberι p M) := isPullback_baseChangeMap rfl t
  have wa : a ≫ f = (i ≫ b) ≫ nerveFiberι p M := by rw [Category.assoc, hb, w]
  have sq : CommSq (hpb.lift a (i ≫ b) wa) i (nerveFiberMap f (p := p) rfl M) b :=
    ⟨hpb.lift_snd _ _ _⟩
  obtain ⟨⟨l, hl, hl'⟩⟩ := ((ht i inferInstance).sq_hasLift sq).exists_lift
  refine ⟨l ≫ nerveFiberι (f ≫ p) M, ?_, ?_⟩
  · rw [← Category.assoc, hl, hpb.lift_fst]
  · rw [Category.assoc, hpb.w, ← Category.assoc, hl', hb]

end UnaryFiber

noncomputable section

variable {E O K : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : E ⟶ O)
  (x : (Δ[0] : SSet.{u}) ⟶ O)

/-- The full subcategory of inert pairs `(e, x ⟶ f(e))` for which `f(e)` lies over `⟨1⟩`. -/
abbrev unaryInertComma : (inertCommaSubcomplex p f x : SSet.{u}).Subcomplex :=
  fullSubcategory (inertCommaSubcomplex p f x : SSet.{u}) (overOne
    ((inertCommaSubcomplex p f x).ι ≫ pullback.fst f (simplicialUndercategoryProjection x) ≫ f ≫ p))

/-- The projection sending a unary inert pair `(e, x ⟶ f(e))` to `e`. -/
abbrev unaryInertCommaToSource : (unaryInertComma p f x : SSet.{u}) ⟶ E :=
  ((unaryInertComma p f x).ι ≫ (inertCommaSubcomplex p f x).ι) ≫
    pullback.fst f (simplicialUndercategoryProjection x)

/-- The projection sending a unary inert pair `(e, x ⟶ f(e))` to its arrow under `x`. -/
abbrev unaryInertCommaToUnder : (unaryInertComma p f x : SSet.{u}) ⟶ simplicialUndercategory x :=
  ((unaryInertComma p f x).ι ≫ (inertCommaSubcomplex p f x).ι) ≫
    pullback.snd f (simplicialUndercategoryProjection x)

private abbrev unaryCommaInclusion :=
  (unaryInertComma p f x).ι ≫ (inertCommaSubcomplex p f x).ι

private abbrev inertAr (z : (simplicialUndercategory x) _⦋0⦌) :=
  IsInertEdge p ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    (simplicialUndercategoryVertexEquiv x z).val)

private theorem inertProj (b : (unaryInertComma p f x : SSet.{u}) _⦋0⦌) :
    inertAr p x ((unaryInertCommaToUnder p f x).app (op ⦋0⦌) b) :=
  (mem_fullSubcategory_obj_zero _ _).mp b.val.property

private theorem unitProj [O.Quasicategory] :
    unaryInertCommaToSource p f x ≫ f ≫ p = SSet.const (nerveVertex (FinitePointed.obj 1)) := by
  unfold unaryInertCommaToSource
  simp only [Category.assoc]
  have h := isPullback_fullSubcategory_overOne (range_inertCommaProjection p f x)
  exact h.w.trans (SSet.comp_const _ _)

private theorem squareProj :
    unaryInertCommaToSource p f x ≫ f =
      unaryInertCommaToUnder p f x ≫ simplicialUndercategoryProjection x := by
  simp only [unaryInertCommaToSource, unaryInertCommaToUnder, Category.assoc, pullback.condition]

private theorem unitExt {a b : K ⟶ (unaryInertComma p f x : SSet.{u})}
    (he : a ≫ unaryInertCommaToSource p f x = b ≫ unaryInertCommaToSource p f x)
    (ha : a ≫ unaryInertCommaToUnder p f x = b ≫ unaryInertCommaToUnder p f x) : a = b := by
  rw [← cancel_mono (unaryCommaInclusion p f x)]
  exact pullback.hom_ext (by rw [Category.assoc, Category.assoc]; exact he)
    (by rw [Category.assoc, Category.assoc]; exact ha)

/-- Assemble the two projections into a diagram of unary inert pairs. -/
private theorem assembleUnit [O.Quasicategory] (a : K ⟶ E) (b : K ⟶ simplicialUndercategory x)
    (w : a ≫ f = b ≫ simplicialUndercategoryProjection x)
    (ha : a ≫ f ≫ p = SSet.const (nerveVertex (FinitePointed.obj 1)))
    (hb : ∀ v, inertAr p x (b.app (op ⦋0⦌) v)) :
    ∃ m : K ⟶ (unaryInertComma p f x : SSet.{u}),
      m ≫ unaryInertCommaToSource p f x = a ∧ m ≫ unaryInertCommaToUnder p f x = b := by
  let π := simplicialUndercategoryProjection x
  let c := pullback.lift a b w
  have h : Subcomplex.range c ≤ inertCommaSubcomplex p f x := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hv := hb v
    rw [← show c ≫ pullback.snd f π = b from pullback.lift_snd _ _ _] at hv
    exact hv
  let t := Subcomplex.lift c h
  have ht : t ≫ (inertCommaSubcomplex p f x).ι = c := Subcomplex.lift_ι _ _
  have hc : t ≫ (inertCommaSubcomplex p f x).ι ≫ pullback.fst f π ≫ f ≫ p =
      SSet.const (nerveVertex (FinitePointed.obj 1)) := by
    rw [reassoc_of% ht, show c ≫ pullback.fst f π ≫ f ≫ p = _ from pullback.lift_fst_assoc _ _ _ _]
    exact ha
  have sq := isPullback_fullSubcategory_overOne (range_inertCommaProjection p f x)
  let m := sq.lift t (stdSimplex.isTerminalObj₀.from K) (hc.trans (SSet.comp_const _ _).symm)
  have hm : m ≫ (unaryInertComma p f x).ι = t := sq.lift_fst _ _ _
  have hpair : m ≫ unaryCommaInclusion p f x = c := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (inertCommaSubcomplex p f x).ι) hm).trans ht)
  exact ⟨m, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst f π) hpair).trans (pullback.lift_fst _ _ _)),
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.snd f π) hpair).trans (pullback.lift_snd _ _ _))⟩

/-- Forgetting the object of `E` is a trivial Kan fibration on pairs with unary target.
A lift keeps the entire diagram of arrows under `x` and lifts its targets in the unary fiber. -/
theorem exists_trivialKanFibrations_unaryInertComma [O.Quasicategory]
    (hf : categoricalFibrations f)
    (he : categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1))) :
    ∃ m : (unaryInertComma p f x : SSet.{u}) ⟶ (unaryInertComma p (𝟙 O) x : SSet.{u}),
      m ≫ unaryInertCommaToSource p (𝟙 O) x = unaryInertCommaToSource p f x ≫ f ∧
      m ≫ unaryInertCommaToUnder p (𝟙 O) x = unaryInertCommaToUnder p f x ∧
      trivialKanFibrations m := by
  have hunit (g : E ⟶ O) : (unaryInertCommaToSource p g x ≫ g) ≫ p =
      SSet.const (nerveVertex (FinitePointed.obj 1)) := by rw [Category.assoc, unitProj]
  obtain ⟨m, h₁, h₂⟩ := assembleUnit p (𝟙 O) x (unaryInertCommaToSource p f x ≫ f)
    (unaryInertCommaToUnder p f x) (by rw [Category.comp_id, squareProj]) (hunit f)
    (inertProj p f x)
  refine ⟨m, h₁, h₂, ?_⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro K L i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hw : (a ≫ unaryInertCommaToSource p f x) ≫ f =
      i ≫ b ≫ unaryInertCommaToSource p (𝟙 O) x := by
    rw [Category.assoc, ← h₁, ← Category.assoc, sq.w, Category.assoc]
  have hb : (b ≫ unaryInertCommaToSource p (𝟙 O) x) ≫ p =
      SSet.const (nerveVertex (FinitePointed.obj 1)) := by
    have hp := unitProj p (𝟙 O) x
    rw [Category.id_comp] at hp
    rw [Category.assoc, hp, SSet.comp_const]
  obtain ⟨e, hei, hef⟩ := exists_lift_over_unary hf he i _ _ hw hb
  have har : e ≫ f =
      (b ≫ unaryInertCommaToUnder p (𝟙 O) x) ≫ simplicialUndercategoryProjection x := by
    rw [hef, Category.assoc, ← squareProj, Category.comp_id]
  obtain ⟨l, hl, hl'⟩ := assembleUnit p f x e (b ≫ unaryInertCommaToUnder p (𝟙 O) x) har
    (by rw [← Category.assoc, hef, hb]) (fun z ↦ inertProj p (𝟙 O) x _)
  refine CommSq.HasLift.mk' ⟨l, unitExt p f x ?_ ?_, unitExt p (𝟙 O) x ?_ ?_⟩
  · rw [Category.assoc, hl, hei]
  · rw [Category.assoc, hl', ← Category.assoc, ← sq.w, Category.assoc, h₂]
  · rw [Category.assoc, h₁, ← Category.assoc, hl, hef]
  · rw [Category.assoc, h₂, hl']

end

/-! ### The identity arrow in the inert comma category -/

/-- An initial vertex remains initial in any full subcategory containing it. -/
private theorem exists_isInitial_fullSubcategory {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {c : C _⦋0⦌}
    (hc : IsInitial C c) (hP : P (HomotopyCategory.mk c)) :
    ∃ b, IsInitial (fullSubcategory C P : SSet.{u}) b ∧ b.val = c := by
  refine ⟨⟨c, (mem_fullSubcategory_obj_zero P c).2 hP⟩, isInitial_iff_boundary.2 ?_, rfl⟩
  intro n f hf
  obtain ⟨l, hl⟩ := isInitial_iff_boundary.1 hc n (f ≫ (fullSubcategory C P).ι)
    (congrArg ((fullSubcategory C P).ι.app (op ⦋0⦌)) hf)
  obtain ⟨l', hl', -⟩ := exists_fullSubcategoryBoundaryLift_of_ambient (𝟙 C) P f l hl
    (Category.comp_id l)
  exact ⟨l', hl'⟩

/-- The identity of `x` is initial among inert arrows with source `x`. -/
private theorem identityVertex {O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (a : O _⦋0⦌) :
    let x : (Δ[0] : SSet.{u}) ⟶ O := SSet.const a
    ∃ b, IsInitial (inertCommaSubcomplex p (𝟙 O) x : SSet.{u}) b ∧
      (pullback.snd (𝟙 O) (simplicialUndercategoryProjection x)).app (op ⦋0⦌) b.val =
        simplicialUndercategoryIdVertex a := by
  intro x
  let t := simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ O)
  let e := asIso (pullback.snd (𝟙 O) t)
  let c := simplicialUndercategoryIdVertex a
  have hc := (isInitial_iff_of_iso e.symm c).1 (isInitial_simplicialUndercategoryIdVertex a)
  unfold inertCommaSubcomplex
  suffices h : ∃ b, IsInitial (inertCommaSubcomplex p (𝟙 O) x : SSet.{u}) b ∧
      b.val = e.inv.app (op ⦋0⦌) c by
    obtain ⟨b, hb, hb'⟩ := h
    exact ⟨b, hb, by rw [hb']; exact ConcreteCategory.congr_hom (congr_app e.inv_hom_id _) c⟩
  unfold inertCommaSubcomplex
  refine exists_isInitial_fullSubcategory _ hc ?_
  change IsInertEdge p ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    (simplicialUndercategoryVertexEquiv (SSet.const a)
      (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) c))).val)
  rw [← NatTrans.comp_app_apply, e.inv_hom_id, NatTrans.id_app, types_id_apply]
  simp only [c, simplicialUndercategoryIdVertex, Equiv.apply_symm_apply]
  change IsInertEdge p (SSet.const a)
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 ‹_›
  refine ⟨?_, (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_const p a)⟩
  rw [SSet.const_comp]
  exact const_mem_inertEdges _

/-- The category of inert arrows from `x`, with unrestricted targets, has an initial object. -/
theorem exists_isInitial_inertCommaSubcomplex_id {O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (x : (Δ[0] : SSet.{u}) ⟶ O) :
    ∃ b, IsInitial (inertCommaSubcomplex p (𝟙 O) x : SSet.{u}) b := by
  obtain ⟨a, rfl⟩ : ∃ a, x = SSet.const a :=
    ⟨SSet.yonedaEquiv x, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  obtain ⟨b, hb, -⟩ := identityVertex p a
  exact ⟨b, hb⟩

end HigherAlgebra.Operad
