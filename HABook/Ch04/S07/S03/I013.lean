module

public import HASpec.Ch04.S07.S03.I013
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import all HABook.Ch04.S07.S02.I004
import all HigherAlgebra.Limits.SplitSimplicialColimits
import all HigherToposTheory.Chapter6.SplitAugmentedSimplicialColimits
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherAlgebra.Adjunction.FreeDiagramLifts
import HigherAlgebra.Adjunction.UniversalEquivalences
import HigherAlgebra.Adjunction.UniversalArrowCancellation
import HigherAlgebra.Adjunction.UniversalArrowColimits
import HigherAlgebra.BarrBeck.ComparisonLeftAdjoint.FullyFaithfulAdjoint
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherAlgebra.BarrBeck.ComparisonLeftAdjoint.FreeResolution
import HigherAlgebra.Module.AbsoluteColimits
import HigherAlgebra.Module.ForgetfulFibration
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Module.LeftModuleReflection
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.Generalized.Families
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.ProductProjection
import HigherAlgebra.Quasicategory.RelativeNerveCylinder
import HigherAlgebra.Quasicategories.Triangles
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherAlgebra.Quasicategories.TransformationComponents
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import all HigherToposTheory.Chapter3.RelativeNerve
import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointIdentity
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import HigherToposTheory.Chapter3.RelativeNerveCocartesian
import HigherToposTheory.Chapter3.RelativeNerveFibrations
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Operad.Associative
import HigherAlgebra.Operad.AssociativeFiberOrders
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

open CategoryTheory HigherToposTheory in
private theorem barNerveEdge_value {A : Type _} [SmallCategory A] {x y : A} (f : x ⟶ y) :
    SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f :=
  SSet.yonedaEquiv.apply_symm_apply _

/-!
# HA 4.7.3.13, comparison with modules

The choices of operator categories and the fixed module fibers come from the
statement. We compare these with the library models before forming the free
module functor and its augmented simplicial resolution.
-/

section
open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

/-! ### Part 1: Strict isomorphism between `AssocObj`/`LMObj` and `FiberOrderedOperators`/`LeftModuleOperators` -/

/-- The fiberwise order relation induced by a morphism in `HASpec.BarrBeck.AssocObj`. -/
def assocRel {X Y : AssocObj.{u}} (α : X ⟶ Y)
    (a b : ULift.{u} (Fin X.base.arity)) : Prop :=
  ∃ j, listRel (α.1.2 j) a b

theorem isFiberwiseOrder_assocRel {X Y : AssocObj.{u}} (α : X ⟶ Y) :
    FinitePointed.IsFiberwiseOrder α.1.1 (assocRel α) := by
  let : BEq (ULift.{u} (Fin X.base.arity)) := instBEqOfDecidableEq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨j, ha, hb, -⟩
    exact ⟨j, (α.2.2 j a).1 ha, (α.2.2 j b).1 hb⟩
  · intro a j hj
    exact ⟨j, (α.2.2 j a).2 hj, (α.2.2 j a).2 hj, le_rfl⟩
  · rintro a b c ⟨j, ha, hb, h1⟩ ⟨k, hb', hc, h2⟩
    obtain rfl : j = k := Option.some.inj (((α.2.2 j b).1 hb).symm.trans ((α.2.2 k b).1 hb'))
    exact ⟨j, ha, hc, le_trans h1 h2⟩
  · rintro a b ⟨j, ha, hb, h1⟩ ⟨k, hb', ha', h2⟩
    obtain rfl : j = k := Option.some.inj (((α.2.2 j a).1 ha).symm.trans ((α.2.2 k a).1 ha'))
    exact (List.idxOf_inj ha).1 (le_antisymm h1 h2)
  · intro a b j ha hb
    have ha' := (α.2.2 j a).2 ha
    have hb' := (α.2.2 j b).2 hb
    exact (le_total ((α.1.2 j).idxOf a) ((α.1.2 j).idxOf b)).imp
      (fun h ↦ ⟨j, ha', hb', h⟩) (fun h ↦ ⟨j, hb', ha', h⟩)

/-- Object map from `AssocObj` to `FiberOrderedOperators`. -/
abbrev assocObjToFO (X : AssocObj.{u}) : FiberOrderedOperators.{u} := ⟨X.base.arity⟩

/-- Morphism map from `AssocObj` to `FiberOrderedOperators`. -/
def assocMapToFiberOrd {X Y : AssocObj.{u}} (α : X ⟶ Y) :
    assocObjToFO X ⟶ assocObjToFO Y :=
  FiberOrderedOperators.Hom.ofRel (S := assocObjToFO X) (T := assocObjToFO Y)
    α.1.1 (assocRel α) (isFiberwiseOrder_assocRel α)

theorem assocMapToFiberOrd_rel_iff {X Y : AssocObj.{u}} (α : X ⟶ Y)
    (a b : ULift.{u} (Fin X.base.arity)) :
    FiberOrderedOperators.Hom.rel (assocMapToFiberOrd α) a b ↔ assocRel α a b :=
  FiberOrderedOperators.Hom.rel_ofRel (S := assocObjToFO X) (T := assocObjToFO Y)
    (isFiberwiseOrder_assocRel α) a b

private theorem assocMapToFiberOrd_toAssociative {X Y : AssocObj.{u}} (α : X ⟶ Y) :
    FiberOrderedOperators.Hom.toAssociative (assocMapToFiberOrd α) =
      ⟨(α.1.1, assocRel α), isFiberwiseOrder_assocRel α⟩ :=
  Subtype.ext (Prod.ext rfl (funext fun a ↦ funext fun b ↦
    propext (assocMapToFiberOrd_rel_iff α a b)))

/-- Strict isomorphism from `HASpec.BarrBeck.AssocObj` to `HigherAlgebra.FiberOrderedOperators`. -/
def assocObjToFiberOrd : AssocObj.{u} ⥤ FiberOrderedOperators.{u} where
  obj := assocObjToFO
  map α := assocMapToFiberOrd α
  map_id X := by
    apply FiberOrderedOperators.Hom.toAssociative_injective
    change (assocMapToFiberOrd (assocId X)).toAssociative =
      (FiberOrderedOperators.id (assocObjToFO X)).toAssociative
    rw [assocMapToFiberOrd_toAssociative, FiberOrderedOperators.toAssociative_id]
    refine Subtype.ext (Prod.ext rfl (funext fun a ↦ funext fun b ↦ propext ⟨?_, ?_⟩))
    · rintro ⟨j, ha, hb, -⟩
      simp only [assocId, List.mem_singleton] at ha hb
      exact ha.trans hb.symm
    · rintro rfl
      exact ⟨a, by simp [assocId], by simp [assocId], le_rfl⟩
  map_comp {X Y Z} α β := by
    apply FiberOrderedOperators.Hom.toAssociative_injective
    change (assocMapToFiberOrd (assocComp α β)).toAssociative =
      (FiberOrderedOperators.comp (assocMapToFiberOrd α) (assocMapToFiberOrd β)).toAssociative
    rw [FiberOrderedOperators.toAssociative_comp, assocMapToFiberOrd_toAssociative,
      assocMapToFiberOrd_toAssociative, assocMapToFiberOrd_toAssociative]
    refine Subtype.ext (Prod.ext rfl (funext fun a ↦ funext fun b ↦ propext ?_))
    have hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → (α.1.2 j₁).Disjoint (α.1.2 j₂) := by
      intro j₁ j₂ hne z hz1 hz2
      exact hne (Option.some.inj (((α.2.2 j₁ z).1 hz1).symm.trans ((α.2.2 j₂ z).1 hz2)))
    constructor
    · rintro ⟨k, h⟩
      change listRel ((β.1.2 k).flatMap α.1.2) a b at h
      rw [listRel_flatMap_iff (β.2.1 k) hdisj] at h
      obtain ⟨i, j, hi, hj, hij, hEq⟩ := h
      exact ⟨i, j, (α.2.2 i a).1 hi, (α.2.2 j b).1 hj, ⟨k, hij⟩, fun h' ↦ ⟨i, hEq h'⟩⟩
    · rintro ⟨i, j, hi, hj, ⟨k, hij⟩, hEq⟩
      refine ⟨k, (listRel_flatMap_iff (β.2.1 k) hdisj).2
        ⟨i, j, (α.2.2 i a).2 hi, (α.2.2 j b).2 hj, hij, fun h' ↦ ?_⟩⟩
      obtain ⟨m, hm⟩ := hEq h'
      obtain rfl : m = i := Option.some.inj (((α.2.2 m a).1 hm.1).symm.trans hi)
      exact hm

private noncomputable def fiberSortedList {X Y : AssocObj.{u}}
    (g : assocObjToFO X ⟶ assocObjToFO Y) (j : ULift.{u} (Fin Y.base.arity)) :
    List (FinitePointed.Fiber g.1 j) := by
  classical
  let r := (g.2 j).1
  have : IsTrans (FinitePointed.Fiber g.1 j) r := ⟨(g.2 j).2.2.1⟩
  have : Std.Antisymm r := ⟨(g.2 j).2.2.2.1⟩
  have : Std.Total r := ⟨(g.2 j).2.2.2.2⟩
  exact Finset.univ.sort r

private theorem fiberSortedList_nodup {X Y : AssocObj.{u}}
    (g : assocObjToFO X ⟶ assocObjToFO Y) (j : ULift.{u} (Fin Y.base.arity)) :
    (fiberSortedList g j).Nodup := by
  classical
  let r := (g.2 j).1
  have : IsTrans (FinitePointed.Fiber g.1 j) r := ⟨(g.2 j).2.2.1⟩
  have : Std.Antisymm r := ⟨(g.2 j).2.2.2.1⟩
  have : Std.Total r := ⟨(g.2 j).2.2.2.2⟩
  exact Finset.sort_nodup Finset.univ r

private theorem mem_fiberSortedList {X Y : AssocObj.{u}}
    (g : assocObjToFO X ⟶ assocObjToFO Y) (j : ULift.{u} (Fin Y.base.arity))
    (a : FinitePointed.Fiber g.1 j) :
    a ∈ fiberSortedList g j := by
  classical
  let r := (g.2 j).1
  have : IsTrans (FinitePointed.Fiber g.1 j) r := ⟨(g.2 j).2.2.1⟩
  have : Std.Antisymm r := ⟨(g.2 j).2.2.2.1⟩
  have : Std.Total r := ⟨(g.2 j).2.2.2.2⟩
  exact (Finset.mem_sort r).2 (Finset.mem_univ a)

private theorem pairwise_fiberSortedList {X Y : AssocObj.{u}}
    (g : assocObjToFO X ⟶ assocObjToFO Y) (j : ULift.{u} (Fin Y.base.arity)) :
    (fiberSortedList g j).Pairwise (g.2 j).1 := by
  classical
  let r := (g.2 j).1
  have : IsTrans (FinitePointed.Fiber g.1 j) r := ⟨(g.2 j).2.2.1⟩
  have : Std.Antisymm r := ⟨(g.2 j).2.2.2.1⟩
  have : Std.Total r := ⟨(g.2 j).2.2.2.2⟩
  exact Finset.pairwise_sort Finset.univ r

private noncomputable def fiberOrdToAssocMap {X Y : AssocObj.{u}}
    (g : assocObjToFO X ⟶ assocObjToFO Y) : X ⟶ Y :=
  ⟨(g.1, fun j ↦ (fiberSortedList g j).map Subtype.val),
    ⟨fun j ↦ (fiberSortedList_nodup g j).map Subtype.val_injective,
     fun j i ↦ by
      rw [List.mem_map]
      exact ⟨fun ⟨a, _, ha⟩ ↦ ha ▸ a.2, fun h ↦ ⟨⟨i, h⟩, mem_fiberSortedList g j ⟨i, h⟩, rfl⟩⟩⟩⟩

private theorem assocMapToFiberOrd_fiberOrdToAssocMap {X Y : AssocObj.{u}}
    (g : assocObjToFO X ⟶ assocObjToFO Y) :
    assocMapToFiberOrd (fiberOrdToAssocMap g) = g := by
  let : BEq (ULift.{u} (Fin X.base.arity)) := instBEqOfDecidableEq
  refine FiberOrderedOperators.Hom.ext_rel (S := assocObjToFO X) (T := assocObjToFO Y)
    (f := assocMapToFiberOrd (fiberOrdToAssocMap g)) (g := g) rfl fun a b ↦ ?_
  rw [assocMapToFiberOrd_rel_iff]
  change (∃ j, listRel ((fiberSortedList g j).map Subtype.val) a b) ↔ g.rel a b
  constructor
  · rintro ⟨j, ha, hb, hle⟩
    have ha' : g.1.toFun (some a) = some j := ((fiberOrdToAssocMap g).2.2 j a).1 ha
    have hb' : g.1.toFun (some b) = some j := ((fiberOrdToAssocMap g).2.2 j b).1 hb
    let L := fiberSortedList g j
    have hP : L.Pairwise (g.2 j).1 := pairwise_fiberSortedList g j
    have haL : ⟨a, ha'⟩ ∈ L := mem_fiberSortedList g j ⟨a, ha'⟩
    have hbL : ⟨b, hb'⟩ ∈ L := mem_fiberSortedList g j ⟨b, hb'⟩
    let : BEq (FinitePointed.Fiber g.1 j) := instBEqOfDecidableEq
    have hidxA : (L.map Subtype.val).idxOf a = L.idxOf ⟨a, ha'⟩ :=
      idxOf_map_injective Subtype.val_injective L ⟨a, ha'⟩
    have hidxB : (L.map Subtype.val).idxOf b = L.idxOf ⟨b, hb'⟩ :=
      idxOf_map_injective Subtype.val_injective L ⟨b, hb'⟩
    change (L.map Subtype.val).idxOf a ≤ (L.map Subtype.val).idxOf b at hle
    rw [hidxA, hidxB] at hle
    rw [FiberOrderedOperators.Hom.rel_iff g ha' hb']
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hget := List.pairwise_iff_getElem.1 hP (L.idxOf ⟨a, ha'⟩) (L.idxOf ⟨b, hb'⟩)
        (List.idxOf_lt_length_of_mem haL) (List.idxOf_lt_length_of_mem hbL) hlt
      simpa [List.getElem_idxOf] using hget
    · have hEq : (⟨a, ha'⟩ : FinitePointed.Fiber g.1 j) = ⟨b, hb'⟩ :=
        (List.idxOf_inj haL).1 heq
      rw [hEq]; exact (g.2 j).2.1 _
  · intro hab
    obtain ⟨j, ha', hb', hr⟩ := hab
    let L := fiberSortedList g j
    have hP : L.Pairwise (g.2 j).1 := pairwise_fiberSortedList g j
    have haL : ⟨a, ha'⟩ ∈ L := mem_fiberSortedList g j ⟨a, ha'⟩
    have hbL : ⟨b, hb'⟩ ∈ L := mem_fiberSortedList g j ⟨b, hb'⟩
    let : BEq (FinitePointed.Fiber g.1 j) := instBEqOfDecidableEq
    refine ⟨j, ((fiberOrdToAssocMap g).2.2 j a).2 ha', ((fiberOrdToAssocMap g).2.2 j b).2 hb', ?_⟩
    change (L.map Subtype.val).idxOf a ≤ (L.map Subtype.val).idxOf b
    rw [idxOf_map_injective Subtype.val_injective L ⟨a, ha'⟩,
      idxOf_map_injective Subtype.val_injective L ⟨b, hb'⟩]
    by_contra hlt
    have hlt' : L.idxOf ⟨b, hb'⟩ < L.idxOf ⟨a, ha'⟩ := Nat.lt_of_not_le hlt
    have hba := List.pairwise_iff_getElem.1 hP (L.idxOf ⟨b, hb'⟩) (L.idxOf ⟨a, ha'⟩)
      (List.idxOf_lt_length_of_mem hbL) (List.idxOf_lt_length_of_mem haL) hlt'
    simp only [List.getElem_idxOf] at hba
    have hEq := (g.2 j).2.2.2.1 _ _ hr hba
    rw [hEq] at hlt'
    exact Nat.lt_irrefl _ hlt'

private theorem assocMapToFiberOrd_injective {X Y : AssocObj.{u}} :
    Function.Injective (assocMapToFiberOrd (X := X) (Y := Y)) := by
  let : BEq (ULift.{u} (Fin X.base.arity)) := instBEqOfDecidableEq
  intro α β h
  have h1 : α.1.1 = β.1.1 := congrArg Sigma.fst h
  refine Subtype.ext (Prod.ext h1 (funext fun j ↦ ?_))
  have hrel : ∀ a b, listRel (α.1.2 j) a b ↔ listRel (β.1.2 j) a b := by
    intro a b
    have hEq : assocRel α a b ↔ assocRel β a b := by
      rw [← assocMapToFiberOrd_rel_iff α, ← assocMapToFiberOrd_rel_iff β, h]
    constructor
    · intro hab
      obtain ⟨k, hk⟩ := hEq.1 ⟨j, hab⟩
      have hjk : k = j := Option.some.inj (((β.2.2 k a).1 hk.1).symm.trans
        ((congrArg (fun f : X.base ⟶ Y.base ↦ f.toFun (some a)) h1).symm.trans
          ((α.2.2 j a).1 hab.1)))
      exact hjk ▸ hk
    · intro hab
      obtain ⟨k, hk⟩ := hEq.2 ⟨j, hab⟩
      have hjk : k = j := Option.some.inj (((α.2.2 k a).1 hk.1).symm.trans
        ((congrArg (fun f : X.base ⟶ Y.base ↦ f.toFun (some a)) h1).trans
          ((β.2.2 j a).1 hab.1)))
      exact hjk ▸ hk
  have hperm : (α.1.2 j).Perm (β.1.2 j) :=
    (List.perm_ext_iff_of_nodup (α.2.1 j) (β.2.1 j)).2 fun z ↦ by
      rw [α.2.2, β.2.2, h1]
  have hpw (l : List (ULift.{u} (Fin X.base.arity))) (hl : l.Nodup) :
      l.Pairwise (fun a b ↦ listRel l a b ∧ a ≠ b) := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    have hpm : l[p] ∈ l := List.getElem_mem hp
    have hqm : l[q] ∈ l := List.getElem_mem hq
    refine ⟨⟨hpm, hqm, ?_⟩, fun he ↦ Nat.ne_of_lt hpq ((List.Nodup.getElem_inj_iff hl).1 he)⟩
    rw [List.Nodup.idxOf_getElem hl p hp, List.Nodup.idxOf_getElem hl q hq]
    exact Nat.le_of_lt hpq
  have hpwβ : (β.1.2 j).Pairwise (fun a b ↦ listRel (α.1.2 j) a b ∧ a ≠ b) :=
    (hpw (β.1.2 j) (β.2.1 j)).imp fun hab ↦ ⟨(hrel _ _).2 hab.1, hab.2⟩
  exact hperm.eq_of_pairwise (fun a _ b _ h1 h2 ↦
    absurd ((List.idxOf_inj h1.1.1).1 (le_antisymm h1.1.2.2 h2.1.2.2)) h1.2)
    (hpw (α.1.2 j) (α.2.1 j)) hpwβ

theorem isIso_nerveMap_assocObjToFiberOrd : IsIso (nerveMap assocObjToFiberOrd.{u}) := by
  have : assocObjToFiberOrd.{u}.Full :=
    ⟨fun g ↦ ⟨fiberOrdToAssocMap g, assocMapToFiberOrd_fiberOrdToAssocMap g⟩⟩
  have : assocObjToFiberOrd.{u}.Faithful :=
    ⟨fun h ↦ assocMapToFiberOrd_injective h⟩
  refine Nerve.isIso_nerveMap assocObjToFiberOrd ⟨?_, fun n ↦ ⟨⟨FinitePointed.obj n.down⟩, rfl⟩⟩
  intro a b h
  rcases a with ⟨⟨na⟩⟩
  rcases b with ⟨⟨nb⟩⟩
  have hn : na = nb := congrArg ULift.down h
  subst hn; rfl

/-- Object map from `LMObj` to `LeftModuleOperators`. -/
abbrev lmObjToLeftModObj (X : LMObj.{u}) : LeftModuleOperators.{u} :=
  ⟨assocObjToFO ⟨X.base⟩, {i | X.isModule i = true}⟩

/-- Morphism map from `LMObj` to `LeftModuleOperators`. -/
def lmMapToLeftMod {X Y : LMObj.{u}} (α : X ⟶ Y) :
    lmObjToLeftModObj X ⟶ lmObjToLeftModObj Y := by
  let : BEq (ULift.{u} (Fin X.base.arity)) := instBEqOfDecidableEq
  refine ⟨assocMapToFiberOrd α.1, (LeftModuleOperators.isOperation_iff _).2 ?_⟩
  refine ⟨fun i hi j hij ↦ α.2.1 i j hi hij, fun j hj ↦ ?_⟩
  obtain ⟨es, m, hα, hes, hm⟩ := α.2.2 j hj
  have hmMem : m ∈ α.1.1.2 j := by rw [hα]; simp
  refine ⟨m, hm, (α.1.2.2 j m).1 hmMem, fun i' hi' hij' ↦ ?_, fun x hx ↦ ?_⟩
  · have hiMem : i' ∈ α.1.1.2 j := (α.1.2.2 j i').2 hij'
    rw [hα] at hiMem
    rcases List.mem_append.1 hiMem with hiEs | hiM
    · exact absurd (hi'.symm.trans (hes i' hiEs)) (by decide)
    · exact List.mem_singleton.1 hiM
  · rw [assocMapToFiberOrd_rel_iff]
    have hxMem : x ∈ α.1.1.2 j := (α.1.2.2 j x).2 hx
    refine ⟨j, hxMem, hmMem, ?_⟩
    have hmNot : m ∉ es := fun h ↦ absurd (hm.symm.trans (hes m h)) (by decide)
    have hidxM : (α.1.1.2 j).idxOf m = es.length := by
      rw [hα, List.idxOf_append_of_notMem hmNot, List.idxOf_cons_self, Nat.add_zero]
    change (α.1.1.2 j).idxOf x ≤ (α.1.1.2 j).idxOf m
    rw [hidxM]
    have hlt := List.idxOf_lt_length_of_mem hxMem
    have hlen : (α.1.1.2 j).length = es.length + 1 := by
      rw [hα, List.length_append, List.length_singleton]
    rw [hlen] at hlt
    exact Nat.le_of_lt_succ hlt

/-- Strict isomorphism from `HASpec.BarrBeck.LMObj` to `HigherAlgebra.LeftModuleOperators`. -/
def lmObjToLeftMod : LMObj.{u} ⥤ LeftModuleOperators.{u} where
  obj := lmObjToLeftModObj
  map α := lmMapToLeftMod α
  map_id X := by
    apply Subtype.ext
    exact assocObjToFiberOrd.map_id ⟨X.base⟩
  map_comp α β := by
    apply Subtype.ext
    exact assocObjToFiberOrd.map_comp α.1 β.1

private noncomputable def leftModToLMMap {X Y : LMObj.{u}}
    (g : lmObjToLeftModObj X ⟶ lmObjToLeftModObj Y) : X ⟶ Y := by
  let : BEq (ULift.{u} (Fin X.base.arity)) := instBEqOfDecidableEq
  let α : (⟨X.base⟩ : AssocObj.{u}) ⟶ ⟨Y.base⟩ := fiberOrdToAssocMap g.1
  have hα : assocMapToFiberOrd α = g.1 := assocMapToFiberOrd_fiberOrdToAssocMap g.1
  have hg := (LeftModuleOperators.isOperation_iff g.1).1 g.2
  refine ⟨α, ⟨fun i j hi hij ↦ hg.1 i hi j hij, fun j hj ↦ ?_⟩⟩
  obtain ⟨m, hm, hmj, huniq, hmax⟩ := hg.2 j hj
  have hmMem : m ∈ α.1.2 j := (α.2.2 j m).2 hmj
  have hne : α.1.2 j ≠ [] := fun h ↦ by rw [h] at hmMem; exact List.not_mem_nil hmMem
  have hlast : (α.1.2 j).getLast hne = m := by
    let last := (α.1.2 j).getLast hne
    have hlastMem : last ∈ α.1.2 j := List.getLast_mem hne
    have hlastj : α.1.1.toFun (some last) = some j := (α.2.2 j last).1 hlastMem
    have hrel := hmax last hlastj
    rw [← hα, assocMapToFiberOrd_rel_iff] at hrel
    obtain ⟨k, h1, h2, hle⟩ := hrel
    have hkj : k = j := Option.some.inj (((α.2.2 k last).1 h1).symm.trans hlastj)
    rw [hkj] at hle
    have hidxLast : (α.1.2 j).idxOf last = (α.1.2 j).length - 1 := by
      have hlen : 0 < (α.1.2 j).length := List.length_pos_of_ne_nil hne
      have hget : (α.1.2 j)[(α.1.2 j).length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = last :=
        (List.getLast_eq_getElem hne).symm
      simpa only [hget] using
        List.Nodup.idxOf_getElem (α.2.1 j) ((α.1.2 j).length - 1) (Nat.sub_lt hlen Nat.zero_lt_one)
    have hmLt := List.idxOf_lt_length_of_mem hmMem
    have hidxEq : (α.1.2 j).idxOf last = (α.1.2 j).idxOf m :=
      le_antisymm hle (by omega)
    exact (List.idxOf_inj hlastMem).1 hidxEq
  refine ⟨(α.1.2 j).dropLast, m, ?_, fun i hi ↦ ?_, hm⟩
  · rw [← hlast, List.dropLast_append_getLast hne]
  · cases hci : X.isModule i with
    | false => rfl
    | true =>
      have hiMem : i ∈ α.1.2 j := List.dropLast_subset _ hi
      obtain rfl : i = m := huniq i hci ((α.2.2 j i).1 hiMem)
      have hnd := α.2.1 j
      rw [← List.dropLast_append_getLast hne, hlast, List.nodup_append] at hnd
      exact False.elim (hnd.2.2 i hi i List.mem_cons_self rfl)

theorem isIso_nerveMap_lmObjToLeftMod : IsIso (nerveMap lmObjToLeftMod.{u}) := by
  classical
  have : lmObjToLeftMod.{u}.Full := ⟨fun g ↦
    ⟨leftModToLMMap g, Subtype.ext (assocMapToFiberOrd_fiberOrdToAssocMap g.1)⟩⟩
  have : lmObjToLeftMod.{u}.Faithful :=
    ⟨fun h ↦ Subtype.ext (assocMapToFiberOrd_injective (congrArg Subtype.val h))⟩
  refine Nerve.isIso_nerveMap lmObjToLeftMod ⟨?_, ?_⟩
  · rintro ⟨⟨na⟩, ma⟩ ⟨⟨nb⟩, mb⟩ h
    have hn : na = nb := congrArg (fun t : LeftModuleOperators ↦ t.1.down) h
    subst hn
    congr 1
    funext i
    have hset : ({z | ma z = true} : Set (ULift.{u} (Fin na))) = {z | mb z = true} :=
      eq_of_heq (Sigma.ext_iff.1 h).2
    have hiff : ma i = true ↔ mb i = true := by
      have := Set.ext_iff.1 hset i
      simpa only [Set.mem_ofPred_eq] using this
    cases ha : ma i <;> cases hb : mb i <;> simp_all
  · intro X
    refine ⟨⟨FinitePointed.obj X.1.down, fun i ↦ decide (i ∈ X.2)⟩, ?_⟩
    refine Sigma.ext rfl (heq_of_eq (Set.ext fun i ↦ ?_))
    change decide (i ∈ X.2) = true ↔ i ∈ X.2
    exact decide_eq_true_iff

/-- The isomorphism `LM ≅ nerve LeftModuleOperators` induced by `lmObjToLeftMod`. -/
def lmNerveIso : LM.{u} ≅ nerve LeftModuleOperators.{u} :=
  have := isIso_nerveMap_lmObjToLeftMod.{u}
  asIso (nerveMap lmObjToLeftMod.{u})

/-- The isomorphism `Assoc ≅ nerve FiberOrderedOperators` induced by `assocObjToFiberOrd`. -/
def assocNerveIso : Assoc.{u} ≅ nerve FiberOrderedOperators.{u} :=
  have := isIso_nerveMap_assocObjToFiberOrd.{u}
  asIso (nerveMap assocObjToFiberOrd.{u})

theorem lmNerveIso_hom_comp_leftModuleOperad :
    lmNerveIso.{u}.hom ≫ leftModuleOperad = lmMap := by
  ext n x
  rfl

theorem assocIncl_comp_lmNerveIso_hom :
    assocIncl.{u} ≫ lmNerveIso.hom = assocNerveIso.hom ≫ associativeInclusion := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  change (x ⋙ assocToLM) ⋙ lmObjToLeftMod =
    (x ⋙ assocObjToFiberOrd) ⋙ LeftModuleOperators.ofAssociative
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · refine Sigma.ext rfl (heq_of_eq (Set.ext fun k ↦ ?_))
    change (false = true) ↔ k ∈ (∅ : Set _)
    simp
  · apply Subtype.ext
    have hEq : ∀ {A B A' B' : LeftModuleOperators.{u}} (hA : A = A') (hB : B' = B) (f : A' ⟶ B'),
        (eqToHom hA ≫ f ≫ eqToHom hB).1 =
          eqToHom (congrArg Sigma.fst hA) ≫ f.1 ≫ eqToHom (congrArg Sigma.fst hB) := by
      rintro _ _ _ _ rfl rfl _; simp
    refine Eq.trans ?_ (hEq _ _ _).symm
    change assocMapToFiberOrd (x.map hij) = eqToHom rfl ≫ assocMapToFiberOrd (x.map hij) ≫ eqToHom rfl
    simp

theorem lmNerveIso_hom_objM :
    lmNerveIso.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm objM) = moduleVertex := by
  refine ComposableArrows.ext₀ ?_
  refine Sigma.ext rfl (heq_of_eq (Set.ext fun i ↦ ?_))
  change (true = true) ↔ i ∈ Set.univ
  simp

/-! ### Part 2: `ActObjProj C` is a coCartesian fibration of ∞-operads -/

/-- The fiber simplicial set for a single color (`true` = module `C`, `false` = algebra `End(C)`). -/
abbrev colorFiber (C : SSet.{u}) (b : Bool) : SSet.{u} :=
  match b with
  | true => C
  | false => (ihom C).obj C

/-- Extract a value in `colorFiber C b` from a tagged sum element. -/
def colorExtract (C : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (b : Bool) (u : ((ihom C).obj C).obj d ⊕ C.obj d) (hu : u.isRight = b) :
    (colorFiber C b).obj d :=
  match b, u, hu with
  | true, Sum.inr c, _ => c
  | false, Sum.inl f, _ => f
  | true, Sum.inl _, h => False.elim (by cases h)
  | false, Sum.inr _, h => False.elim (by cases h)

/-- Embed a value of `colorFiber C b` into the tagged sum. -/
def colorEmbed (C : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (b : Bool) (v : (colorFiber C b).obj d) : ((ihom C).obj C).obj d ⊕ C.obj d :=
  match b, v with
  | true, c => Sum.inr c
  | false, f => Sum.inl f

theorem colorEmbed_isRight (C : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (b : Bool) (v : (colorFiber C b).obj d) :
    (colorEmbed C b v).isRight = b := by
  cases b <;> rfl

theorem colorExtract_colorEmbed (C : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (b : Bool) (v : (colorFiber C b).obj d) :
    colorExtract C b (colorEmbed C b v) (colorEmbed_isRight C b v) = v := by
  cases b <;> rfl

theorem colorEmbed_colorExtract (C : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (b : Bool) (u : ((ihom C).obj C).obj d ⊕ C.obj d) (hu : u.isRight = b) :
    colorEmbed C b (colorExtract C b u hu) = u := by
  cases b <;> cases u <;> first | rfl | cases hu

theorem colorExtract_map (C : SSet.{u}) {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
    (b : Bool) (u : ((ihom C).obj C).obj d₁ ⊕ C.obj d₁) (hu : u.isRight = b)
    (hu' : (Sum.map (((ihom C).obj C).map θ) (C.map θ) u).isRight = b) :
    colorExtract C b (Sum.map (((ihom C).obj C).map θ) (C.map θ) u) hu' =
      (colorFiber C b).map θ (colorExtract C b u hu) := by
  cases b <;> cases u <;> first | rfl | cases hu

theorem colorEmbed_map (C : SSet.{u}) {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
    (b : Bool) (v : (colorFiber C b).obj d₁) :
    colorEmbed C b ((colorFiber C b).map θ v) =
      Sum.map (((ihom C).obj C).map θ) (C.map θ) (colorEmbed C b v) := by
  cases b <;> rfl

/-- Coordinate projection from `(FObj C).obj X` to `colorFiber C (X.isModule i)`. -/
def colorProj (C : SSet.{u}) (X : LMObj.{u}) (i : ULift.{u} (Fin X.base.arity)) :
    (FObj C).obj X ⟶ colorFiber C (X.isModule i) where
  app d := ↾fun x ↦ colorExtract C (X.isModule i) (x.1 i) (x.2 i)
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext; intro x
    exact colorExtract_map C θ (X.isModule i) (x.1 i) (x.2 i) _

/-- The fiber of `FObj C` at `X` is strictly isomorphic to the finite product of `C` and `End(C)`. -/
def actionObjIsoPi (C : SSet.{u}) (X : LMObj.{u}) :
    (FObj C).obj X ≅ ∏ᶜ (fun i : ULift.{u} (Fin X.base.arity) ↦ colorFiber C (X.isModule i)) := by
  let F (i : ULift.{u} (Fin X.base.arity)) : SSet.{u} := colorFiber C (X.isModule i)
  let mkHom : (∏ᶜ F) ⟶ (FObj C).obj X :=
    { app := fun d ↦ ↾fun p ↦
        ⟨fun i ↦ colorEmbed C (X.isModule i) ((Pi.π F i).app d p),
         fun i ↦ colorEmbed_isRight C (X.isModule i) _⟩
      naturality := fun d₁ d₂ θ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        apply Subtype.ext; funext i
        have hnat : (Pi.π F i).app d₂ ((∏ᶜ F).map θ p) = (F i).map θ ((Pi.π F i).app d₁ p) :=
          ConcreteCategory.congr_hom ((Pi.π F i).naturality θ) p
        change colorEmbed C (X.isModule i) ((Pi.π F i).app d₂ ((∏ᶜ F).map θ p)) =
          Sum.map (((ihom C).obj C).map θ) (C.map θ)
            (colorEmbed C (X.isModule i) ((Pi.π F i).app d₁ p))
        rw [hnat, colorEmbed_map] }
  refine ⟨Pi.lift (colorProj C X), mkHom, ?_, ?_⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext i
    have hπ : (Pi.π F i).app d ((Pi.lift (colorProj C X)).app d x) = (colorProj C X i).app d x := by
      change ((Pi.lift (colorProj C X) ≫ Pi.π F i).app d) x = _
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_comp_π (colorProj C X) i) d) x
    change colorEmbed C (X.isModule i) ((Pi.π F i).app d ((Pi.lift (colorProj C X)).app d x)) =
      x.1 i
    rw [hπ]
    exact colorEmbed_colorExtract C (X.isModule i) (x.1 i) (x.2 i)
  · apply Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro p
    exact colorExtract_colorEmbed C (X.isModule i) ((Pi.π F i).app d p)

theorem quasicategory_fObj (C : SSet.{u}) [C.Quasicategory] (X : LMObj.{u}) :
    ((FObj C).obj X).Quasicategory := by
  have hF : ∀ i : ULift.{u} (Fin X.base.arity), (colorFiber C (X.isModule i)).Quasicategory := by
    intro i; cases X.isModule i
    · exact functorSimplicialSet_quasicategory C C
    · exact ‹C.Quasicategory›
  have : (∏ᶜ fun i : ULift.{u} (Fin X.base.arity) ↦ colorFiber C (X.isModule i)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors hF
  let : InnerFibration (actionObjIsoPi C X).hom :=
    (innerFibration_iff _).2 (MorphismProperty.of_isIso _ _)
  exact quasicategory_of_innerFibration (actionObjIsoPi C X).hom

theorem quasicategory_actObj (C : SSet.{u}) [C.Quasicategory] :
    (ActObj C).Quasicategory :=
  RelativeNerve.quasicategory_relativeNerve (quasicategory_fObj C)

theorem isCocartesianFibration_actObjProj (C : SSet.{u}) [C.Quasicategory] :
    IsCocartesianFibration (ActObjProj C) :=
  RelativeNerve.isCocartesianFibration_relativeNerveProjection (quasicategory_fObj C)

/-- The projection `ActObj C ⟶ nerve LeftModuleOperators` obtained by transporting `ActObjProj C`
along `lmNerveIso`. -/
def actObjLeftModProj (C : SSet.{u}) : ActObj C ⟶ nerve LeftModuleOperators.{u} :=
  ActObjProj C ≫ lmNerveIso.hom

theorem isCocartesianFibration_actObjLeftModProj (C : SSet.{u}) [C.Quasicategory] :
    IsCocartesianFibration (actObjLeftModProj C) := by
  have hpb : IsPullback (𝟙 (ActObj C)) (actObjLeftModProj C) (ActObjProj C) lmNerveIso.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, actObjLeftModProj, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]⟩
  exact isCocartesianFibration_of_isPullback hpb (isCocartesianFibration_actObjProj C)

private abbrev lmColorObj (b : Bool) : LMObj.{u} :=
  ⟨FinitePointed.obj 1, fun _ ↦ b⟩

private def lmLeg (X : LMObj.{u}) (i : ULift.{u} (Fin X.base.arity)) :
    X ⟶ lmColorObj (X.isModule i) := by
  refine ⟨⟨(FinitePointed.ρ X.base i, fun _ ↦ [i]),
    ⟨fun _ ↦ by simp, fun j k ↦ by
      have hj : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      subst hj
      change k ∈ [i] ↔ (FinitePointed.ρ X.base i).toFun (some k) = some ⟨0⟩
      simp [FinitePointed.ρ]⟩⟩,
    ⟨fun k j hk hkj ↦ ?_, fun j hj ↦ ?_⟩⟩
  · have hki : k = i := by
      change (FinitePointed.ρ X.base i).toFun (some k) = some j at hkj
      simp [FinitePointed.ρ] at hkj
      exact hkj.1
    subst hki
    exact hk
  · refine ⟨[], i, rfl, ?_, hj⟩
    intro _ h; cases h

theorem isInfinityOperad_actObjLeftModProj (C : SSet.{u}) [C.Quasicategory] :
    let : (ActObj C).Quasicategory := quasicategory_actObj C
    IsInfinityOperad (actObjLeftModProj C ≫ leftModuleOperad) := by
  let : (ActObj C).Quasicategory := quasicategory_actObj C
  have hq := isCocartesianFibration_actObjProj C
  have hLM : IsInfinityOperad lmMap.{u} :=
    (IsInfinityOperad.of_isIso isInfinityOperad_leftModule lmNerveIso.hom
      lmNerveIso_hom_comp_leftModuleOperad).choose_spec
  change IsInfinityOperad ((ActObjProj C ≫ lmNerveIso.hom) ≫ leftModuleOperad)
  rw [Category.assoc, lmNerveIso_hom_comp_leftModuleOperad]
  refine hLM.comp_of_categoricalEquivalences hq fun N T hT ↦ ?_
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective T
  obtain rfl : X.base = N := by
    have h : ComposableArrows.mk₀ X.base = ComposableArrows.mk₀ N :=
      (ComposableArrows.ext₀ rfl).symm.trans hT
    exact congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) h
  have hInert (i : ULift.{u} (Fin X.base.arity)) :
      IsCocartesianEdge lmMap (SSet.yonedaEquiv.symm (nerve.edgeMk (lmLeg X i)).edge) := by
    have := LeftModuleOperators.isStronglyCocartesian_of_isInert (lmObjToLeftMod.map (lmLeg X i))
      (FinitePointed.isInert_ρ X.base i)
    have hCoc := Quasicategory.isCocartesianEdge_nerveMap LeftModuleOperators.projection
      (lmObjToLeftMod.map (lmLeg X i))
    have hEdge : SSet.yonedaEquiv.symm (nerve.edgeMk (lmObjToLeftMod.map (lmLeg X i))).edge =
        SSet.yonedaEquiv.symm (nerve.edgeMk (lmLeg X i)).edge ≫ lmNerveIso.hom := by
      rw [SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ lmObjToLeftMod (lmLeg X i)).symm
    change IsCocartesianEdge leftModuleOperad
      (SSet.yonedaEquiv.symm (nerve.edgeMk (lmObjToLeftMod.map (lmLeg X i))).edge) at hCoc
    rw [hEdge] at hCoc
    have hpb : IsPullback lmNerveIso.{u}.hom lmMap leftModuleOperad (𝟙 FinitePointed.nerve.{u}) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, lmNerveIso_hom_comp_leftModuleOperad]⟩
    exact isCocartesianEdge_of_isPullback hpb _ hCoc
  refine ⟨fun i ↦ nerveEquiv.symm (lmColorObj (X.isModule i)),
    fun i ↦ nerve.edgeMk (lmLeg X i),
    fun i ↦ (relativeNerveFiberIso (FObj C) X).hom ≫ (FObj C).map (lmLeg X i) ≫
      (relativeNerveFiberIso (FObj C) (lmColorObj (X.isModule i))).inv,
    ⟨hT, fun i ↦ ⟨nerveMap_app_mk₁ lmForget (lmLeg X i), hInert i⟩⟩,
    fun i ↦ ⟨_, isEdgeTransport_relativeNerveProjection (FObj C) (lmLeg X i) (quasicategory_fObj C)⟩,
    ?_⟩
  have hIsoLeg : IsIso (Pi.lift fun i : ULift.{u} (Fin X.base.arity) ↦ (FObj C).map (lmLeg X i)) := by
    let G (i : ULift.{u} (Fin X.base.arity)) : SSet.{u} :=
      (FObj C).obj (lmColorObj (X.isModule i))
    let invHom : (∏ᶜ G) ⟶ (FObj C).obj X :=
      { app := fun d ↦ ↾fun p ↦
          ⟨fun i ↦ (((Pi.π G i).app d p).1 ⟨0⟩), fun i ↦ ((Pi.π G i).app d p).2 ⟨0⟩⟩
        naturality := fun d₁ d₂ θ ↦ by
          apply ConcreteCategory.hom_ext; intro p
          apply Subtype.ext; funext i
          have hnat : (Pi.π G i).app d₂ ((∏ᶜ G).map θ p) = (G i).map θ ((Pi.π G i).app d₁ p) :=
            ConcreteCategory.congr_hom ((Pi.π G i).naturality θ) p
          exact congrArg (fun z : (G i).obj d₂ ↦ z.1 ⟨0⟩) hnat }
    refine ⟨invHom, ?_, ?_⟩
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      apply Subtype.ext; funext i
      let liftLeg : (FObj C).obj X ⟶ ∏ᶜ G := Pi.lift fun j ↦ (FObj C).map (lmLeg X j)
      have hπ : (Pi.π G i).app d (liftLeg.app d x) = ((FObj C).map (lmLeg X i)).app d x := by
        change ((liftLeg ≫ Pi.π G i).app d) x = _
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (Pi.lift_comp_π (fun j ↦ (FObj C).map (lmLeg X j)) i) d) x
      change (((Pi.π G i).app d (liftLeg.app d x)).1 ⟨0⟩) = x.1 i
      rw [hπ]
      change actionCombine (@actOnObj C) (x.1 i) (Sum.inl (eOne d)) = x.1 i
      cases x.1 i with
      | inl f => exact congrArg Sum.inl (eMul_one f)
      | inr _ => rfl
    · apply Pi.hom_ext; intro i
      rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro p
      apply Subtype.ext; funext j
      obtain rfl : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      change actionCombine (@actOnObj C) (((Pi.π G i).app d p).1 ⟨0⟩) (Sum.inl (eOne d)) =
        ((Pi.π G i).app d p).1 ⟨0⟩
      cases ((Pi.π G i).app d p).1 ⟨0⟩ with
      | inl f => exact congrArg Sum.inl (eMul_one f)
      | inr _ => rfl
  let E := Pi.mapIso fun i : ULift.{u} (Fin X.base.arity) ↦
    (relativeNerveFiberIso (FObj C) (lmColorObj (X.isModule i))).symm
  have hFactor : Pi.lift (fun i ↦ (relativeNerveFiberIso (FObj C) X).hom ≫
      (FObj C).map (lmLeg X i) ≫
      (relativeNerveFiberIso (FObj C) (lmColorObj (X.isModule i))).inv) =
        (relativeNerveFiberIso (FObj C) X).hom ≫
          (Pi.lift fun i ↦ (FObj C).map (lmLeg X i)) ≫ E.hom :=
    Pi.hom_ext _ _ fun i ↦ by simp [E]
  rw [hFactor]
  exact MorphismProperty.of_isIso _ _

/-! ### Part 3: Basic equivalences on `overMap`, `ModuleFiber`, and `inducedRaw` -/

theorem overMap_eq_vertexEquiv {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S}
    (F : (FunOver a p) _⦋0⦌) :
    overMap F = (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left := by
  have h1 : fst P Δ[0] ≫ overMap F =
      fst P Δ[0] ≫ (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left := by
    rw [fst_comp_overMap]
    have hV := overMappingSpaceVertexEquiv_symm_apply (Over.mk a) (Over.mk p)
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F)
    rw [Equiv.symm_apply_apply] at hV
    exact hV
  have hsec : lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P) ≫ fst P Δ[0] = 𝟙 P :=
    lift_fst _ _
  have := congrArg (lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P) ≫ ·) h1
  simpa only [← Category.assoc, hsec, Category.id_comp] using this

theorem barrBeck_isOperadMap_iff {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) :
    HASpec.BarrBeck.isOperadMap p q F ↔ HigherAlgebra.Operad.IsOperadMap p q F :=
  Iff.rfl

/-- The strict isomorphism from `ModuleFiber (actObjLeftModProj C)` to `C`. -/
def moduleFiberIsoC (C : SSet.{u}) : ModuleFiber (actObjLeftModProj C) ≅ C := by
  let pt : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  have hpt : pt ≫ lmNerveIso.hom = SSet.const moduleVertex :=
    (SSet.const_comp _ _).trans (congrArg SSet.const lmNerveIso_hom_objM)
  let hPB : IsPullback (relativeNerveFiberInclusion (FObj C) objM)
      (stdSimplex.isTerminalObj₀.from _) (actObjLeftModProj C)
      (SSet.const moduleVertex : (Δ[0] : SSet.{u}) ⟶ _) := by
    have h1 := isPullback_relativeNerveFiber (FObj C) objM
    have h2 : IsPullback (relativeNerveFiberInclusion (FObj C) objM)
        (stdSimplex.isTerminalObj₀.from _) (ActObjProj C ≫ lmNerveIso.hom) (pt ≫ lmNerveIso.hom) :=
      ⟨⟨by rw [← Category.assoc, h1.w, Category.assoc]⟩,
        ⟨PullbackCone.isLimitOfCompMono _ _ lmNerveIso.hom _ h1.isLimit⟩⟩
    rwa [hpt] at h2
  let projMIso : (FObj C).obj objM ≅ C :=
    { hom := projM (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C)
      inv :=
        { app := fun d ↦ ↾fun c ↦ ⟨fun _ ↦ Sum.inr c, fun _ ↦ rfl⟩
          naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
      hom_inv_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; funext i
        obtain rfl : i = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
        have hgr : ∀ (u : ((ihom C).obj C).obj d ⊕ C.obj d) (hu : u.isRight = true),
            Sum.inr (getRight u hu) = u := by
          rintro (_ | v) hu
          · cases hu
          · rfl
        exact hgr (x.1 ⟨0⟩) (x.2 ⟨0⟩)
      inv_hom_id := rfl }
  exact hPB.isoPullback.symm ≪≫ projMIso

theorem inducedRaw_over_vertex {C D : SSet.{u}}
    (Gbar : (LModFun C D : SSet.{u}) _⦋0⦌) (y : D _⦋0⦌) :
    overMap ((inducedRaw Gbar).app (op ⦋0⦌) y) =
      lift (SSet.const y) (overMap ((LModFun C D).ι.app (op ⦋0⦌) Gbar)) ≫ evalActFun C D := by
  let g : LM ⟶ ActFun C D := overMap ((LModFun C D).ι.app (op ⦋0⦌) Gbar)
  have hraw : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) D (inducedRaw Gbar)).val =
      (β_ LM D).hom ≫ (D ◁ g) ≫ evalActFun C D :=
    congrArg Subtype.val
      ((overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk (ActObjProj C)) D).apply_symm_apply _)
  have h1 : fst LM Δ[0] ≫ overMap ((inducedRaw Gbar).app (op ⦋0⦌) y) =
      (LM ◁ SSet.const y) ≫ (β_ LM D).hom ≫ (D ◁ g) ≫ evalActFun C D := by
    rw [fst_comp_overMap, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
      sectionSpaceHomEquiv_comp_parameter, hraw]
  have h2 : lift (𝟙 LM) (stdSimplex.isTerminalObj₀.from LM) ≫ (LM ◁ SSet.const y) ≫
      (β_ LM D).hom ≫ (D ◁ g) = lift (SSet.const y) g := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp
  have h3 := congrArg (lift (𝟙 LM) (stdSimplex.isTerminalObj₀.from LM) ≫ ·) h1
  rw [← Category.assoc, lift_fst, Category.id_comp, ← Category.assoc, ← Category.assoc,
    ← Category.assoc] at h3
  simpa only [Category.assoc] using h3.trans (congrArg (· ≫ evalActFun C D) h2)

/-! ### Part 4: Identification of `LModObjOfMonad C T` with `LeftModulesOver` -/

/-- Strict natural isomorphism `FEnd C ≅ assocToLM ⋙ FObj C`. -/
def fEndIsoAssocFObj (C : SSet.{u}) : FEnd C ≅ assocToLM ⋙ FObj C where
  hom :=
    { app := fun X ↦
        { app := fun d ↦ ↾fun x ↦
            ⟨fun i ↦ Sum.inl (getLeft (x.1 i) (x.2 i)), fun _ ↦ rfl⟩
          naturality := fun {d₁ d₂} θ ↦ by
            apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
            have hu : ∀ (u : ((ihom C).obj C).obj d₁ ⊕ PEmpty.{u + 1}) (hu : u.isRight = false)
                (hu' : (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u).isRight = false),
                (Sum.inl (getLeft (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u) hu') :
                  ((ihom C).obj C).obj d₂ ⊕ C.obj d₂) =
                Sum.map (((ihom C).obj C).map θ) (C.map θ) (Sum.inl (getLeft u hu)) := by
              rintro (f | e) _ _
              · rfl
              · exact e.elim
            exact hu (x.1 i) (x.2 i) _ }
      naturality := fun {X Y} α ↦ by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; funext j
        have hstep : ∀ (L : List (ULift.{u} (Fin X.base.arity)))
            (hL : ((L.map x.1).foldr (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim))
              (Sum.inl (eOne d))).isRight = false),
            (Sum.inl (getLeft ((L.map x.1).foldr
              (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim))
              (Sum.inl (eOne d))) hL) : ((ihom C).obj C).obj d ⊕ C.obj d) =
            (L.map fun i ↦ Sum.inl (getLeft (x.1 i) (x.2 i))).foldr
              (actionCombine (@actOnObj C)) (Sum.inl (eOne d)) := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons a t ih =>
            intro hL
            have htf : ((t.map x.1).foldr
                (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim))
                (Sum.inl (eOne d))).isRight = false := by
              cases ht : (t.map x.1).foldr
                  (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim))
                  (Sum.inl (eOne d)) with
              | inl _ => rfl
              | inr e => exact e.elim
            have hcomb : ∀ (u v : ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1})
                (hu : u.isRight = false) (hv : v.isRight = false)
                (huv : (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim) u v).isRight = false),
                (Sum.inl (getLeft (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim) u v) huv) :
                  ((ihom C).obj C).obj d ⊕ C.obj d) =
                actionCombine (@actOnObj C) (Sum.inl (getLeft u hu)) (Sum.inl (getLeft v hv)) := by
              rintro (f | e) (g | e') _ _ _
              · rfl
              · exact e'.elim
              · exact e.elim
              · exact e.elim
            simp only [List.map_cons, List.foldr_cons]
            exact (hcomb _ _ (x.2 a) htf hL).trans (congrArg _ (ih htf))
        exact hstep (α.1.2 j) _ }
  inv :=
    { app := fun X ↦
        { app := fun d ↦ ↾fun x ↦
            ⟨fun i ↦ Sum.inl (getLeft (x.1 i) (x.2 i)), fun _ ↦ rfl⟩
          naturality := fun {d₁ d₂} θ ↦ by
            apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
            have hu : ∀ (u : ((ihom C).obj C).obj d₁ ⊕ C.obj d₁) (hu : u.isRight = false)
                (hu' : (Sum.map (((ihom C).obj C).map θ) (C.map θ) u).isRight = false),
                (Sum.inl (getLeft (Sum.map (((ihom C).obj C).map θ) (C.map θ) u) hu') :
                  ((ihom C).obj C).obj d₂ ⊕ PEmpty.{u + 1}) =
                Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) (Sum.inl (getLeft u hu)) := by
              rintro (f | _) hu _
              · rfl
              · cases hu
            exact hu (x.1 i) (x.2 i) _ }
      naturality := fun {X Y} α ↦ by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; funext j
        have hstep : ∀ (L : List (ULift.{u} (Fin X.base.arity)))
            (hL : ((L.map x.1).foldr (actionCombine (@actOnObj C))
              (Sum.inl (eOne d))).isRight = false),
            (Sum.inl (getLeft ((L.map x.1).foldr (actionCombine (@actOnObj C))
              (Sum.inl (eOne d))) hL) : ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) =
            (L.map fun i ↦ Sum.inl (getLeft (x.1 i) (x.2 i))).foldr
              (actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim)) (Sum.inl (eOne d)) := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons a t ih =>
            intro hL
            have ha0 := x.2 a
            have htf : ((t.map x.1).foldr (actionCombine (@actOnObj C))
                (Sum.inl (eOne d))).isRight = false := by
              cases ha : x.1 a with
              | inr _ => simp [ha] at ha0
              | inl _ =>
                cases ht : (t.map x.1).foldr (actionCombine (@actOnObj C))
                    (Sum.inl (eOne d)) with
                | inl _ => rfl
                | inr _ => simp [List.map_cons, List.foldr_cons, ha, ht, actionCombine] at hL
            have hcomb : ∀ (u v : ((ihom C).obj C).obj d ⊕ C.obj d)
                (hu : u.isRight = false) (hv : v.isRight = false)
                (huv : (actionCombine (@actOnObj C) u v).isRight = false),
                (Sum.inl (getLeft (actionCombine (@actOnObj C) u v) huv) :
                  ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) =
                actionCombine (C := C) (M := emptySSet) (fun _ y ↦ y.elim)
                  (Sum.inl (getLeft u hu)) (Sum.inl (getLeft v hv)) := by
              rintro (f | _) (g | _) hu hv _
              · rfl
              · cases hv
              · cases hu
              · cases hu
            simp only [List.map_cons, List.foldr_cons]
            exact (hcomb _ _ (x.2 a) htf hL).trans (congrArg _ (ih htf))
        exact hstep (α.1.2 j) _ }
  hom_inv_id := by
    apply NatTrans.ext; funext X; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
    have hgl : ∀ (u : ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) (hu : u.isRight = false),
        Sum.inl (getLeft u hu) = u := by
      rintro (_ | e) _
      · rfl
      · exact e.elim
    exact hgl (x.1 i) (x.2 i)
  inv_hom_id := by
    apply NatTrans.ext; funext X; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
    have hgl : ∀ (u : ((ihom C).obj C).obj d ⊕ C.obj d) (hu : u.isRight = false),
        Sum.inl (getLeft u hu) = u := by
      rintro (_ | _) hu
      · rfl
      · cases hu
    exact hgl (x.1 i) (x.2 i)

/-- Canonical map `EndOp C ⟶ ActObj C` exhibiting `EndOp C` as the pullback of `ActObj C`
along `assocIncl`. -/
def endOpToActObj (C : SSet.{u}) : EndOp C ⟶ ActObj C :=
  relativeNerveMap (fEndIsoAssocFObj C).hom ≫ relativeNerveReindex assocToLM (FObj C)

theorem isPullback_endOpToActObj (C : SSet.{u}) :
    IsPullback (endOpToActObj C) (EndProj C) (ActObjProj C) assocIncl := by
  have h1 := isPullback_relativeNerveReindex assocToLM (FObj C)
  let e : EndOp C ≅ relativeNerve (assocToLM ⋙ FObj C) :=
    { hom := relativeNerveMap (fEndIsoAssocFObj C).hom
      inv := relativeNerveMap (fEndIsoAssocFObj C).inv
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
        change (s.value j ≫ (fEndIsoAssocFObj C).hom.app _) ≫ (fEndIsoAssocFObj C).inv.app _ =
          s.value j
        rw [Category.assoc, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app, Category.comp_id]
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
        change (s.value j ≫ (fEndIsoAssocFObj C).inv.app _) ≫ (fEndIsoAssocFObj C).hom.app _ =
          s.value j
        rw [Category.assoc, ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app, Category.comp_id] }
  refine h1.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · dsimp only [e, Iso.symm, Iso.refl, endOpToActObj]
    rw [Category.comp_id, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  · change relativeNerveMap (fEndIsoAssocFObj C).inv ≫ relativeNerveProjection (FEnd C) =
      relativeNerveProjection (assocToLM ⋙ FObj C) ≫ 𝟙 _
    rw [HigherToposTheory.relativeNerveMap_projection, Category.comp_id]
  · simp
  · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl

/-- Isomorphism `FunOver (𝟙 Assoc) (EndProj C) ≅ FunOver associativeInclusion (actObjLeftModProj C)`. -/
def funOverEndIso (C : SSet.{u}) :
    FunOver (𝟙 Assoc.{u}) (EndProj C) ≅
      overMappingSpace (Over.mk associativeInclusion.{u}) (Over.mk (actObjLeftModProj C)) := by
  let pb := isPullback_endOpToActObj C
  let A1 := FunOver (𝟙 Assoc.{u}) (EndProj C)
  let A2 := overMappingSpace (Over.mk associativeInclusion.{u}) (Over.mk (actObjLeftModProj C))
  let toA2 : A1 ⟶ A2 :=
    (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A1).symm
      ⟨(assocNerveIso.inv ▷ A1) ≫
          (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).val ≫
          endOpToActObj C, by
        have hfam := (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).property
        change (assocNerveIso.inv ▷ A1 ≫
            (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).val ≫
            endOpToActObj C) ≫ ActObjProj C ≫ lmNerveIso.hom =
          fst _ A1 ≫ associativeInclusion
        rw [Category.assoc, Category.assoc, ← Category.assoc (endOpToActObj C), pb.w,
          Category.assoc, ← Category.assoc _ (EndProj C), hfam, Category.comp_id,
          ← Category.assoc, whiskerRight_fst, Category.assoc, assocIncl_comp_lmNerveIso_hom,
          Iso.inv_hom_id_assoc]⟩
  let toA1 : A2 ⟶ A1 :=
    (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A2).symm
      ⟨pb.lift
          ((assocNerveIso.hom ▷ A2) ≫
            (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A2 (𝟙 A2)).val)
          (fst Assoc A2)
          (by
            have hfam := (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u}
              A2 (𝟙 A2)).property
            apply (cancel_mono lmNerveIso.hom).1
            rw [Category.assoc, Category.assoc]
            change (assocNerveIso.hom ▷ A2) ≫ _ ≫ actObjLeftModProj C =
              (fst Assoc A2 ≫ assocIncl) ≫ lmNerveIso.hom
            rw [hfam, whiskerRight_fst_assoc, Category.assoc, assocIncl_comp_lmNerveIso_hom]),
        by
          rw [pb.lift_snd, Category.comp_id]⟩
  refine ⟨toA2, toA1, ?_, ?_⟩
  · apply (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1).injective
    apply Subtype.ext
    apply pb.hom_ext
    · rw [sectionSpaceHomEquiv_comp_parameter]
      have h1 : (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A2 toA1).val = pb.lift _ _ _ :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [h1, Category.assoc, pb.lift_fst, ← Category.assoc, whisker_exchange, Category.assoc]
      have h2 : (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A1 toA2).val =
          (assocNerveIso.inv ▷ A1) ≫
            (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).val ≫
            endOpToActObj C :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have h3 : (nerve FiberOrderedOperators ◁ toA2) ≫
            (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A2 (𝟙 A2)).val =
          (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A1 toA2).val := by
        simpa only [Category.comp_id] using
          (sectionSpaceHomEquiv_comp_parameter (actObjLeftModProj C) associativeInclusion
            (𝟙 A2) toA2).symm
      rw [h3, h2, ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
        Category.id_comp]
    · rw [(sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (toA2 ≫ toA1)).property,
        (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).property]
  · apply (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A2).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    have h2 : (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion.{u} A1 toA2).val =
        (assocNerveIso.inv ▷ A1) ≫
          (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).val ≫
          endOpToActObj C :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h2, ← Category.assoc, whisker_exchange, Category.assoc]
    have h3 : (Assoc ◁ toA1) ≫
          (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A1 (𝟙 A1)).val =
        (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A2 toA1).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (EndProj C) (𝟙 Assoc.{u}) (𝟙 A1) toA1).symm
    rw [← Category.assoc _ _ (endOpToActObj C), h3]
    have h1 : (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A2 toA1).val = pb.lift _ _ _ :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h1, pb.lift_fst, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]

/-- Isomorphism `FunOver (𝟙 LM) (ActObjProj C) ≅ FunOver (𝟙 _) (actObjLeftModProj C)`. -/
def funOverLMIso (C : SSet.{u}) :
    FunOver (𝟙 LM.{u}) (ActObjProj C) ≅
      overMappingSpace (Over.mk (𝟙 (nerve LeftModuleOperators.{u})))
        (Over.mk (actObjLeftModProj C)) := by
  let M1 := FunOver (𝟙 LM.{u}) (ActObjProj C)
  let M2 := overMappingSpace (Over.mk (𝟙 (nerve LeftModuleOperators.{u})))
    (Over.mk (actObjLeftModProj C))
  let toM2 : M1 ⟶ M2 :=
    (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M1).symm
      ⟨(lmNerveIso.inv ▷ M1) ≫
          (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M1 (𝟙 M1)).val,
        by
          have hfam := (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M1 (𝟙 M1)).property
          change (lmNerveIso.inv ▷ M1 ≫ _) ≫ ActObjProj C ≫ lmNerveIso.hom = fst _ M1 ≫ 𝟙 _
          rw [Category.assoc, ← Category.assoc _ (ActObjProj C), hfam, Category.comp_id,
            whiskerRight_fst_assoc, Iso.inv_hom_id, Category.comp_id]⟩
  let toM1 : M2 ⟶ M1 :=
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M2).symm
      ⟨(lmNerveIso.hom ▷ M2) ≫
          (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M2 (𝟙 M2)).val,
        by
          have hfam := (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M2 (𝟙 M2)).property
          apply (cancel_mono lmNerveIso.hom).1
          rw [Category.assoc, Category.assoc]
          change (lmNerveIso.hom ▷ M2) ≫ _ ≫ actObjLeftModProj C = (fst LM M2 ≫ 𝟙 LM) ≫ lmNerveIso.hom
          rw [hfam, Category.comp_id, whiskerRight_fst, Category.comp_id]⟩
  refine ⟨toM2, toM1, ?_, ?_⟩
  · apply (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M1).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    have h1 : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M2 toM1).val =
        (lmNerveIso.hom ▷ M2) ≫ (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M2 (𝟙 M2)).val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h1, ← Category.assoc, whisker_exchange, Category.assoc]
    have h3 : (nerve LeftModuleOperators ◁ toM2) ≫
          (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M2 (𝟙 M2)).val =
        (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M1 toM2).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (actObjLeftModProj C) (𝟙 _) (𝟙 M2) toM2).symm
    rw [h3]
    have h2 : (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M1 toM2).val =
        (lmNerveIso.inv ▷ M1) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M1 (𝟙 M1)).val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h2, ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  · apply (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M2).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    have h2 : (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M1 toM2).val =
        (lmNerveIso.inv ▷ M1) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M1 (𝟙 M1)).val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h2, ← Category.assoc, whisker_exchange, Category.assoc]
    have h3 : (LM ◁ toM1) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M1 (𝟙 M1)).val =
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M2 toM1).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (ActObjProj C) (𝟙 LM.{u}) (𝟙 M1) toM1).symm
    rw [h3]
    have h1 : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) M2 toM1).val =
        (lmNerveIso.hom ▷ M2) ≫ (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) M2 (𝟙 M2)).val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h1, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]

theorem funOverLMIso_vertex (C : SSet.{u}) (x : (FunOver (𝟙 LM.{u}) (ActObjProj C)) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk (𝟙 (nerve LeftModuleOperators.{u})))
      (Over.mk (actObjLeftModProj C)) ((funOverLMIso C).hom.app (op ⦋0⦌) x)).left =
      lmNerveIso.inv ≫ overMap x := by
  have h1 := overMap_eq_vertexEquiv ((funOverLMIso C).hom.app (op ⦋0⦌) x)
  rw [← h1]
  have h2 : fst (nerve LeftModuleOperators) Δ[0] ≫ overMap ((funOverLMIso C).hom.app (op ⦋0⦌) x) =
      fst (nerve LeftModuleOperators) Δ[0] ≫ lmNerveIso.inv ≫ overMap x := by
    rw [fst_comp_overMap, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
      sectionSpaceHomEquiv_comp_parameter]
    have hhom : (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) _ (funOverLMIso C).hom).val =
        (lmNerveIso.inv ▷ _) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _)).val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hwc : (nerve LeftModuleOperators ◁ SSet.const x) ≫
          (lmNerveIso.inv ▷ FunOver (𝟙 LM.{u}) (ActObjProj C)) =
        (lmNerveIso.inv ▷ Δ[0]) ≫ (LM ◁ SSet.const x) :=
      (MonoidalCategory.whisker_exchange lmNerveIso.inv (SSet.const x)).symm
    have h3 : (LM ◁ SSet.const x) ≫
          (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _)).val =
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) Δ[0] (SSet.const x)).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (ActObjProj C) (𝟙 LM.{u})
          (𝟙 (LeanFormalizations.Quasicategories.sectionSpace (ActObjProj C) (𝟙 LM.{u})))
          (SSet.const x)).symm
    rw [hhom, ← Category.assoc]
    erw [hwc]
    rw [Category.assoc]
    erw [h3]
    rw [← SSet.yonedaEquiv_symm_zero, ← fst_comp_overMap, whiskerRight_fst_assoc]
  have hsec : lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
      fst (nerve LeftModuleOperators) Δ[0] = 𝟙 _ := lift_fst _ _
  have := congrArg (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ ·) h2
  rw [← Category.assoc, hsec, Category.id_comp, ← Category.assoc, hsec, Category.id_comp] at this
  exact this

theorem funOverEndIso_vertex (C : SSet.{u}) (x : (FunOver (𝟙 Assoc.{u}) (EndProj C)) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk associativeInclusion.{u})
      (Over.mk (actObjLeftModProj C)) ((funOverEndIso C).hom.app (op ⦋0⦌) x)).left =
      assocNerveIso.inv ≫ overMap x ≫ endOpToActObj C := by
  have h1 := overMap_eq_vertexEquiv ((funOverEndIso C).hom.app (op ⦋0⦌) x)
  rw [← h1]
  have h2 : fst (nerve FiberOrderedOperators) Δ[0] ≫ overMap ((funOverEndIso C).hom.app (op ⦋0⦌) x) =
      fst (nerve FiberOrderedOperators) Δ[0] ≫ assocNerveIso.inv ≫ overMap x ≫ endOpToActObj C := by
    rw [fst_comp_overMap, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
      sectionSpaceHomEquiv_comp_parameter]
    have hhom : (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion _
          (funOverEndIso C).hom).val =
        (assocNerveIso.inv ▷ _) ≫ (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) _ (𝟙 _)).val ≫
          endOpToActObj C :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hwc : (nerve FiberOrderedOperators ◁ SSet.const x) ≫
          (assocNerveIso.inv ▷ FunOver (𝟙 Assoc.{u}) (EndProj C)) =
        (assocNerveIso.inv ▷ Δ[0]) ≫ (Assoc ◁ SSet.const x) :=
      (MonoidalCategory.whisker_exchange assocNerveIso.inv (SSet.const x)).symm
    have h3 : (Assoc ◁ SSet.const x) ≫
          (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) _ (𝟙 _)).val =
        (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) Δ[0] (SSet.const x)).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (EndProj C) (𝟙 Assoc.{u})
          (𝟙 (LeanFormalizations.Quasicategories.sectionSpace (EndProj C) (𝟙 Assoc.{u})))
          (SSet.const x)).symm
    rw [hhom, ← Category.assoc, ← Category.assoc]
    erw [hwc]
    simp only [Category.assoc]
    rw [← Category.assoc (Assoc ◁ _)]
    erw [h3]
    rw [← SSet.yonedaEquiv_symm_zero, ← fst_comp_overMap, Category.assoc,
      whiskerRight_fst_assoc]
  have hsec : lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
      fst (nerve FiberOrderedOperators) Δ[0] = 𝟙 _ := lift_fst _ _
  have := congrArg (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ ·) h2
  rw [← Category.assoc, hsec, Category.id_comp, ← Category.assoc, hsec, Category.id_comp] at this
  exact this

/-- Isomorphism `(LModObj C : SSet) ≅ LeftModules (actObjLeftModProj C)`. -/
def lModObjIsoLeftModules (C : SSet.{u}) :
    (LModObj C : SSet.{u}) ≅ LeftModules (actObjLeftModProj C) := by
  have hPred : ∀ x : (FunOver (𝟙 LM.{u}) (ActObjProj C)) _⦋0⦌,
      x ∈ (LModObj C).obj (op ⦋0⦌) ↔
        (funOverLMIso C).hom.app (op ⦋0⦌) x ∈
          (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).obj (op ⦋0⦌) := by
    intro x
    dsimp only [LModObj, AlgOver, relativeAlgebraSubcomplex, mapsOverSubcomplex]
    rw [mem_fullSubcategory_obj_zero, mem_fullSubcategory_obj_zero]
    change HASpec.BarrBeck.isOperadMap (𝟙 LM ≫ lmMap) (ActObjProj C ≫ lmMap) (overMap x) ↔
      IsOperadMap (𝟙 _ ≫ leftModuleOperad) (actObjLeftModProj C ≫ leftModuleOperad)
        (overMappingSpaceVertexEquiv _ _ ((funOverLMIso C).hom.app (op ⦋0⦌) x)).left
    rw [funOverLMIso_vertex, Category.id_comp, Category.id_comp, actObjLeftModProj, Category.assoc,
      lmNerveIso_hom_comp_leftModuleOperad]
    have he : lmNerveIso.inv ≫ lmMap = leftModuleOperad := by
      rw [← lmNerveIso_hom_comp_leftModuleOperad, Iso.inv_hom_id_assoc]
    exact (isOperadMap_iff_precomp_iso leftModuleOperad lmMap (ActObjProj C ≫ lmMap)
      lmNerveIso.symm he (overMap x)).symm
  let toLM : (LModObj C : SSet.{u}) ⟶ LeftModules (actObjLeftModProj C) :=
    Subcomplex.lift ((LModObj C).ι ≫ (funOverLMIso C).hom)
      (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
        have hx := (hPred x.1).1 x.2
        dsimp only [relativeAlgebraSubcomplex, mapsOverSubcomplex] at hx
        exact (mem_fullSubcategory_obj_zero _ _).1 hx)
  let fromLM : LeftModules (actObjLeftModProj C) ⟶ (LModObj C : SSet.{u}) :=
    Subcomplex.lift ((relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι ≫
        (funOverLMIso C).inv)
      (range_le_fullSubcategory_of_vertices _ _ fun y ↦ by
        have hy : (funOverLMIso C).hom.app (op ⦋0⦌) ((funOverLMIso C).inv.app (op ⦋0⦌) y.1) = y.1 :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (funOverLMIso C).inv_hom_id (op ⦋0⦌)) y.1
        have hx := (hPred _).2 (hy.symm ▸ y.2)
        dsimp only [LModObj, AlgOver] at hx
        exact (mem_fullSubcategory_obj_zero _ _).1 hx)
  refine ⟨toLM, fromLM, ?_, ?_⟩
  · apply (cancel_mono (LModObj C).ι).1
    have h1 : fromLM ≫ (LModObj C).ι =
        (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι ≫
          (funOverLMIso C).inv := Subcomplex.lift_ι _ _
    have h2 : toLM ≫ (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι =
        (LModObj C).ι ≫ (funOverLMIso C).hom := Subcomplex.lift_ι _ _
    rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  · apply (cancel_mono (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι).1
    have h1 : fromLM ≫ (LModObj C).ι =
        (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι ≫
          (funOverLMIso C).inv := Subcomplex.lift_ι _ _
    have h2 : toLM ≫ (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι =
        (LModObj C).ι ≫ (funOverLMIso C).hom := Subcomplex.lift_ι _ _
    rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.id_comp]

theorem quasicategory_fEnd (C : SSet.{u}) [C.Quasicategory] (X : AssocObj.{u}) :
    ((FEnd C).obj X).Quasicategory := by
  let : ((assocToLM ⋙ FObj C).obj X).Quasicategory := quasicategory_fObj C (assocToLM.obj X)
  let : InnerFibration ((fEndIsoAssocFObj C).hom.app X) :=
    (innerFibration_iff _).2 (MorphismProperty.of_isIso _ _)
  exact quasicategory_of_innerFibration ((fEndIsoAssocFObj C).hom.app X)

theorem quasicategory_fFun (C D : SSet.{u}) [C.Quasicategory] (X : LMObj.{u}) :
    ((FFun C D).obj X).Quasicategory := by
  let fiber (b : Bool) : SSet.{u} := match b with
    | false => (ihom C).obj C
    | true => (ihom D).obj C
  let F (i : ULift.{u} (Fin X.base.arity)) : SSet.{u} := fiber (X.isModule i)
  have hF : ∀ i : ULift.{u} (Fin X.base.arity), (F i).Quasicategory := by
    intro i; dsimp only [F]; cases X.isModule i <;> exact functorSimplicialSet_quasicategory _ C
  have : (∏ᶜ F).Quasicategory := HigherToposTheory.quasicategory_pi_of_factors hF
  let extB (b : Bool) {d : SimplexCategoryᵒᵖ}
      (u : ((ihom C).obj C).obj d ⊕ ((ihom D).obj C).obj d) (hu : u.isRight = b) :
      (fiber b).obj d :=
    match b, u, hu with
    | false, Sum.inl f, _ => f
    | true, Sum.inr x, _ => x
  let embB (b : Bool) {d : SimplexCategoryᵒᵖ} (y : (fiber b).obj d) :
      ((ihom C).obj C).obj d ⊕ ((ihom D).obj C).obj d :=
    match b, y with
    | false, f => Sum.inl f
    | true, x => Sum.inr x
  have hemb_right : ∀ (b : Bool) {d : SimplexCategoryᵒᵖ} (y : (fiber b).obj d),
      (embB b y).isRight = b := by
    rintro (_ | _) _ _ <;> rfl
  have hemb_ext : ∀ (b : Bool) {d : SimplexCategoryᵒᵖ}
      (u : ((ihom C).obj C).obj d ⊕ ((ihom D).obj C).obj d) (hu : u.isRight = b),
      embB b (extB b u hu) = u := by
    rintro (_ | _) _ (_ | _) hu <;> first | rfl | cases hu
  have hext_emb : ∀ (b : Bool) {d : SimplexCategoryᵒᵖ} (y : (fiber b).obj d)
      (h : (embB b y).isRight = b), extB b (embB b y) h = y := by
    rintro (_ | _) _ _ _ <;> rfl
  have hext_map : ∀ (b : Bool) {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
      (u : ((ihom C).obj C).obj d₁ ⊕ ((ihom D).obj C).obj d₁) (hu : u.isRight = b)
      (hu' : (Sum.map (((ihom C).obj C).map θ) (((ihom D).obj C).map θ) u).isRight = b),
      (fiber b).map θ (extB b u hu) =
        extB b (Sum.map (((ihom C).obj C).map θ) (((ihom D).obj C).map θ) u) hu' := by
    rintro (_ | _) _ _ _ (_ | _) hu _ <;> first | rfl | cases hu
  have hemb_map : ∀ (b : Bool) {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂) (y : (fiber b).obj d₁),
      embB b ((fiber b).map θ y) =
        Sum.map (((ihom C).obj C).map θ) (((ihom D).obj C).map θ) (embB b y) := by
    rintro (_ | _) _ _ _ _ <;> rfl
  let proj (i : ULift.{u} (Fin X.base.arity)) : (FFun C D).obj X ⟶ F i :=
    { app := fun _ ↦ ↾fun x ↦ extB (X.isModule i) (x.1 i) (x.2 i)
      naturality := fun _ _ θ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        exact (hext_map (X.isModule i) θ (x.1 i) (x.2 i) _).symm }
  let mkHom : (∏ᶜ F) ⟶ (FFun C D).obj X :=
    { app := fun d ↦ ↾fun p ↦
        ⟨fun i ↦ embB (X.isModule i) ((Pi.π F i).app d p),
          fun i ↦ hemb_right (X.isModule i) ((Pi.π F i).app d p)⟩
      naturality := fun {d₁ d₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext; funext i
        have hnat : (Pi.π F i).app d₂ ((∏ᶜ F).map θ p) = (F i).map θ ((Pi.π F i).app d₁ p) :=
          ConcreteCategory.congr_hom ((Pi.π F i).naturality θ) p
        change embB (X.isModule i) ((Pi.π F i).app d₂ ((∏ᶜ F).map θ p)) = _
        rw [hnat, hemb_map]; rfl }
  let iso : (FFun C D).obj X ≅ ∏ᶜ F :=
    ⟨Pi.lift proj, mkHom,
      by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; funext i
        have hπ : (Pi.π F i).app d ((Pi.lift proj).app d x) = (proj i).app d x := by
          change ((Pi.lift proj ≫ Pi.π F i).app d) x = _
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_comp_π proj i) d) x
        change embB (X.isModule i) ((Pi.π F i).app d ((Pi.lift proj).app d x)) = x.1 i
        erw [hπ]
        exact hemb_ext (X.isModule i) (x.1 i) (x.2 i),
      by
        apply Pi.hom_ext; intro i
        rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro p
        exact hext_emb (X.isModule i) ((Pi.π F i).app d p) _⟩
  have : IsIso iso.hom := Iso.isIso_hom iso
  let : InnerFibration iso.hom := (innerFibration_iff _).2 (MorphismProperty.of_isIso _ _)
  exact quasicategory_of_innerFibration iso.hom

/-- Natural transformation `FFun C D ⟶ FObj C` given by evaluating at a vertex `y : D _⦋0⦌`. -/
def evalActFunAtVertexNat (C D : SSet.{u}) (y : D _⦋0⦌) : FFun C D ⟶ FObj C where
  app X := lift (SSet.const y) (𝟙 ((FFun C D).obj X)) ≫ evalActionObj C D X
  naturality {X Y} α := by
    rw [Category.assoc, ← evalActionObj_naturality, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ evalActionObj C D Y) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · simp)

theorem evalActFun_at_vertex_eq_relativeNerveMap (C D : SSet.{u}) (y : D _⦋0⦌)
    {K : SSet.{u}} (g : K ⟶ ActFun C D) :
    lift (SSet.const y) g ≫ evalActFun C D =
      g ≫ relativeNerveMap (evalActFunAtVertexNat C D y) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro k
  let s : RelativeNerve.Simplex (FFun C D) d.unop.len := g.app d k
  have hfst : (fst D (ActFun C D)).app d ((lift (SSet.const y) g).app d k) =
      (SSet.const y : K ⟶ D).app d k :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (lift_fst (SSet.const y) g) d) k
  have hsnd : (snd D (ActFun C D)).app d ((lift (SSet.const y) g).app d k) = s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (lift_snd (SSet.const y) g) d) k
  change evalActFunSimplex C D ((fst D (ActFun C D)).app d ((lift (SSet.const y) g).app d k))
      ((snd D (ActFun C D)).app d ((lift (SSet.const y) g).app d k)) =
    (relativeNerveMap (evalActFunAtVertexNat C D y)).app d s
  rw [hfst, hsnd]
  refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  have hval : lift (stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
        SSet.yonedaEquiv.symm ((SSet.const y : K ⟶ D).app d k)) (s.value j) =
      s.value j ≫ lift (SSet.const y) (𝟙 ((FFun C D).obj (s.base.obj j))) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, lift_fst]
      have hconst : SSet.yonedaEquiv.symm ((SSet.const y : K ⟶ D).app d k) = SSet.const y := by
        change SSet.yonedaEquiv.symm (D.map (SimplexCategory.const d.unop ⦋0⦌ 0).op y) =
          SSet.const y
        rw [HASpec.BarrBeck.yonedaEquiv_symm_map, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [hconst, SSet.comp_const, SSet.comp_const]
    · rw [lift_snd, Category.assoc, lift_snd, Category.comp_id]
  change lift (stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
      SSet.yonedaEquiv.symm ((SSet.const y : K ⟶ D).app d k)) (s.value j) ≫
      evalActionObj C D (s.base.obj j) =
    s.value j ≫ (evalActFunAtVertexNat C D y).app (s.base.obj j)
  dsimp only [evalActFunAtVertexNat]
  rw [← Category.assoc, hval]

theorem algOfMonad_mem (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (funOverEndIso C).hom.app (op ⦋0⦌) ((AlgEnd C).ι.app (op ⦋0⦌) T) ∈
      (relativeAlgebraSubcomplex leftModuleOperad associativeInclusion (actObjLeftModProj C)).obj
        (op ⦋0⦌) := by
  dsimp only [relativeAlgebraSubcomplex, mapsOverSubcomplex]
  rw [mem_fullSubcategory_obj_zero]
  change IsOperadMap (associativeInclusion ≫ leftModuleOperad)
    (actObjLeftModProj C ≫ leftModuleOperad)
    (overMappingSpaceVertexEquiv _ _ ((funOverEndIso C).hom.app (op ⦋0⦌)
      ((AlgEnd C).ι.app (op ⦋0⦌) T))).left
  rw [funOverEndIso_vertex]
  have hT : IsOperadMap (𝟙 Assoc ≫ assocMap) (EndProj C ≫ assocMap)
      (overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) :=
    (mem_fullSubcategory_obj_zero _ _).1 T.2
  rw [Category.id_comp] at hT
  have he : assocNerveIso.inv ≫ assocMap = associativeInclusion ≫ leftModuleOperad := by
    apply (cancel_epi assocNerveIso.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← assocIncl_comp_lmNerveIso_hom, Category.assoc,
      lmNerveIso_hom_comp_leftModuleOperad]
    rfl
  rw [← Category.assoc]
  have hEndInner : InnerFibration (EndProj C) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fEnd C)
  have hActInner : InnerFibration (ActObjProj C) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fObj C)
  have hAssocOp : IsOperadMap (associativeInclusion ≫ leftModuleOperad) leftModuleOperad
      associativeInclusion :=
    (LeftModuleOperators.exists_isOperadicReflection.{u}).choose_spec.1.isOperadMap
  refine (isOperadMap_iff_precomp_iso (associativeInclusion ≫ leftModuleOperad) assocMap
    (actObjLeftModProj C ≫ leftModuleOperad) assocNerveIso.symm he
    (overMap ((AlgEnd C).ι.app (op ⦋0⦌) T) ≫ endOpToActObj C)).2 ?_
  refine ⟨?_, fun e hInert ↦ ?_⟩
  · have hpb := isPullback_endOpToActObj C
    rw [Category.assoc, actObjLeftModProj, ← Category.assoc (endOpToActObj C),
      ← Category.assoc (endOpToActObj C), hpb.w, Category.assoc, Category.assoc,
      lmNerveIso_hom_comp_leftModuleOperad]
    change overMap _ ≫ EndProj C ≫ assocMap = assocMap
    rw [← Category.assoc, overMap_over, Category.id_comp]
  · have heEnd : IsCocartesianEdge (EndProj C ≫ assocMap)
        (e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) :=
      (hT.2 e hInert).2
    have hProjEq : (e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ EndProj C = e := by
      rw [Category.assoc, overMap_over, Category.comp_id]
    have heCocEnd : IsCocartesianEdge (EndProj C)
        (e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) :=
      (isCocartesianEdge_comp_iff_of_image (EndProj C) assocMap _
        (by rw [hProjEq]; exact hInert.2)).1 heEnd
    have heCocAct : IsCocartesianEdge (ActObjProj C)
        ((e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ endOpToActObj C) := by
      rw [endOpToActObj, ← Category.assoc]
      exact (isCocartesianEdge_relativeNerveReindex assocToLM (quasicategory_fObj C) _).1
        (isCocartesianEdge_relativeNerveMap (quasicategory_fEnd C)
          (fun X ↦ quasicategory_fObj C (assocToLM.obj X)) (fEndIsoAssocFObj C).hom _ heCocEnd)
    have hImgInert : IsCocartesianEdge leftModuleOperad
        (((e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ endOpToActObj C) ≫
          actObjLeftModProj C) := by
      have h1 : ((e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ endOpToActObj C) ≫
          actObjLeftModProj C = (e ≫ assocNerveIso.hom) ≫ associativeInclusion := by
        rw [actObjLeftModProj, ← Category.assoc _ (ActObjProj C),
          Category.assoc _ (endOpToActObj C), (isPullback_endOpToActObj C).w,
          ← Category.assoc _ (EndProj C), hProjEq, Category.assoc, assocIncl_comp_lmNerveIso_hom,
          Category.assoc]
      rw [h1]
      apply (hAssocOp.2 (e ≫ assocNerveIso.hom) _).2
      have hpbAssoc : IsPullback assocNerveIso.inv (associativeInclusion ≫ leftModuleOperad)
          assocMap (𝟙 FinitePointed.nerve.{u}) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, he]⟩
      refine ⟨?_, isCocartesianEdge_of_isPullback hpbAssoc (e ≫ assocNerveIso.hom) ?_⟩
      · obtain ⟨M, N, f, hf, hfi⟩ := hInert.1
        refine ⟨M, N, f, ?_, hfi⟩
        rw [Category.assoc, ← he, Iso.hom_inv_id_assoc, hf]
      · simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hInert.2
    have heCocLM : IsCocartesianEdge (actObjLeftModProj C)
        ((e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ endOpToActObj C) := by
      have hpbLM : IsPullback (𝟙 (ActObj C)) (actObjLeftModProj C) (ActObjProj C) lmNerveIso.inv :=
        IsPullback.of_horiz_isIso ⟨by
          rw [Category.id_comp, actObjLeftModProj, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
      exact isCocartesianEdge_of_isPullback hpbLM _ (by simpa only [Category.comp_id] using heCocAct)
    let : (ActObj C).Quasicategory := quasicategory_actObj C
    have : InnerFibration (actObjLeftModProj C) :=
      HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
        (isOperadFibration_leftModule (isCocartesianFibration_actObjLeftModProj C)).2
    refine ⟨?_, ?_⟩
    · obtain ⟨M, N, f, hf, hfi⟩ := hInert.1
      refine ⟨M, N, f, ?_, hfi⟩
      calc
        (e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T) ≫ endOpToActObj C) ≫
            actObjLeftModProj C ≫ leftModuleOperad
          = (e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ (endOpToActObj C ≫ ActObjProj C) ≫
              (lmNerveIso.hom ≫ leftModuleOperad) := by
            simp only [actObjLeftModProj, Category.assoc]
        _ = (e ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ (EndProj C ≫ assocIncl) ≫ lmMap := by
            rw [(isPullback_endOpToActObj C).w, lmNerveIso_hom_comp_leftModuleOperad]
        _ = e ≫ assocMap := by
            rw [← Category.assoc, ← Category.assoc _ (EndProj C), hProjEq, Category.assoc]
            rfl
        _ = nerveEdge f := hf
    · simpa only [Category.assoc] using
        (isCocartesianEdge_comp_iff_of_image (actObjLeftModProj C) leftModuleOperad _ hImgInert).2
          heCocLM

/-- The algebra vertex in `LeftModuleAlgebras (actObjLeftModProj C)` corresponding to `T : AlgEnd C`. -/
def algOfMonad (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (LeftModuleAlgebras (actObjLeftModProj C)) _⦋0⦌ :=
  ⟨(funOverEndIso C).hom.app (op ⦋0⦌) ((AlgEnd C).ι.app (op ⦋0⦌) T), algOfMonad_mem C T⟩

private theorem sectionSpaceHomEquiv_restrictObj_comp_endOpToActObj (C : SSet.{u}) :
    (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (LModObj C : SSet.{u})
      (restrictObj C)).val ≫ endOpToActObj C =
    (assocIncl ▷ (LModObj C : SSet.{u})) ≫
      (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val := by
  have hcond : ((assocIncl ▷ (LModObj C : SSet.{u})) ≫
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val) ≫
        relativeNerveProjection (FObj C) =
      fst Assoc (LModObj C : SSet.{u}) ≫ nerveMap assocToLM := by
    have hfam : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u})
          (LModObj C).ι).val ≫ ActObjProj C = fst LM (LModObj C : SSet.{u}) := by
      simpa using (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u})
        (LModObj C).ι).property
    rw [Category.assoc, hfam, whiskerRight_fst]; rfl
  let reind := (isPullback_relativeNerveReindex assocToLM (FObj C)).lift
    ((assocIncl ▷ (LModObj C : SSet.{u})) ≫
      (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val)
    (fst Assoc (LModObj C : SSet.{u})) hcond
  have hres0 : (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (LModObj C : SSet.{u})
        (restrictObj C)).val = reind ≫ relativeNerveMap _ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hinv : (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (LModObj C : SSet.{u})
        (restrictObj C)).val ≫ relativeNerveMap (fEndIsoAssocFObj C).hom = reind := by
    rw [hres0, Category.assoc]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
    refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; funext i
    let lhs := reind.app d p
    have hgl : ∀ (u : ((ihom C).obj C).obj e ⊕ C.obj e) (hu : u.isRight = false),
        (Sum.inl (getLeft (Sum.inl (getLeft u hu) :
          ((ihom C).obj C).obj e ⊕ PEmpty.{u + 1}) rfl) : ((ihom C).obj C).obj e ⊕ C.obj e) = u := by
      rintro (_ | _) hu
      · rfl
      · cases hu
    exact hgl ((lhs.value j).app e s |>.1 i) ((lhs.value j).app e s |>.2 i)
  rw [endOpToActObj, ← Category.assoc, hinv]
  exact IsPullback.lift_fst _ _ _ _

/-- `lModObjIsoLeftModules` intertwines `HigherAlgebra.forgetModule` with `restrictObj`. -/
theorem lModObjIsoLeftModules_comp_forgetModule (C : SSet.{u}) :
    (lModObjIsoLeftModules C).hom ≫ HigherAlgebra.forgetModule (actObjLeftModProj C) ≫
      (relativeAlgebraSubcomplex leftModuleOperad associativeInclusion (actObjLeftModProj C)).ι =
    restrictObj C ≫ (funOverEndIso C).hom := by
  let AlgSub := relativeAlgebraSubcomplex leftModuleOperad associativeInclusion (actObjLeftModProj C)
  have hMonoFst : Mono (pullback.fst ((ihom (nerve FiberOrderedOperators.{u})).map
      (actObjLeftModProj C))
      (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint associativeInclusion.{u})) := by
    have hSplit : SplitMono (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint
        associativeInclusion.{u}) :=
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have : Mono (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint
        associativeInclusion.{u}) := hSplit.mono
    exact pullback.fst_of_mono
  apply (cancel_mono (pullback.fst ((ihom (nerve FiberOrderedOperators.{u})).map
    (actObjLeftModProj C))
    (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint associativeInclusion.{u}))).1
  have h1 : AlgSub.ι ≫ pullback.fst ((ihom (nerve FiberOrderedOperators.{u})).map
      (actObjLeftModProj C))
      (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint associativeInclusion.{u}) =
      relativeAlgebraInclusion leftModuleOperad associativeInclusion (actObjLeftModProj C) := rfl
  rw [Category.assoc, Category.assoc]
  erw [h1]
  rw [forgetModule_comp_inclusion]
  apply uncurry_injective
  have huncurry_lmod : uncurry ((lModObjIsoLeftModules C).hom ≫
        relativeAlgebraInclusion leftModuleOperad (𝟙 _) (actObjLeftModProj C)) =
      (lmNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val := by
    have hL0 : (lModObjIsoLeftModules C).hom ≫
        (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι =
        (LModObj C).ι ≫ (funOverLMIso C).hom := by
      dsimp only [lModObjIsoLeftModules]
      exact Subcomplex.lift_ι _ _
    have hL : (lModObjIsoLeftModules C).hom ≫
        relativeAlgebraInclusion leftModuleOperad (𝟙 _) (actObjLeftModProj C) =
        ((LModObj C).ι ≫ (funOverLMIso C).hom) ≫ pullback.fst _ _ := by
      change ((lModObjIsoLeftModules C).hom ≫
          (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι) ≫
        pullback.fst _ _ = _
      rw [hL0]
    rw [hL, Category.assoc]
    change (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) (LModObj C : SSet.{u})
      ((LModObj C).ι ≫ (funOverLMIso C).hom)).val = _
    rw [sectionSpaceHomEquiv_comp_parameter]
    have hhom : (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) _ (funOverLMIso C).hom).val =
        (lmNerveIso.inv ▷ _) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _)).val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hwc : (nerve LeftModuleOperators ◁ (LModObj C).ι) ≫
          (lmNerveIso.inv ▷ FunOver (𝟙 LM.{u}) (ActObjProj C)) =
        (lmNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫ (LM ◁ (LModObj C).ι) :=
      (MonoidalCategory.whisker_exchange lmNerveIso.inv (LModObj C).ι).symm
    have h3 : (LM ◁ (LModObj C).ι) ≫
          (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _)).val =
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (ActObjProj C) (𝟙 LM.{u})
          (𝟙 (LeanFormalizations.Quasicategories.sectionSpace (ActObjProj C) (𝟙 LM.{u})))
          (LModObj C).ι).symm
    rw [hhom, ← Category.assoc]
    erw [hwc]
    rw [Category.assoc]
    erw [h3]
  have hLHS : uncurry ((lModObjIsoLeftModules C).hom ≫
        relativeAlgebraInclusion leftModuleOperad (𝟙 _) (actObjLeftModProj C) ≫
        (pre associativeInclusion).app (ActObj C)) =
      (associativeInclusion ▷ (LModObj C : SSet.{u})) ≫
        (lmNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val := by
    rw [← Category.assoc, ← curry_uncurry ((lModObjIsoLeftModules C).hom ≫ _),
      curry_pre_app, uncurry_curry, huncurry_lmod]
  have hRHS : uncurry ((restrictObj C ≫ (funOverEndIso C).hom) ≫ pullback.fst _ _) =
      (assocNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫
        (assocIncl ▷ (LModObj C : SSet.{u})) ≫
        (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val := by
    change (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion (LModObj C : SSet.{u})
      (restrictObj C ≫ (funOverEndIso C).hom)).val = _
    rw [sectionSpaceHomEquiv_comp_parameter]
    have hhom : (sectionSpaceHomEquiv (actObjLeftModProj C) associativeInclusion _
          (funOverEndIso C).hom).val =
        (assocNerveIso.inv ▷ _) ≫ (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) _ (𝟙 _)).val ≫
          endOpToActObj C :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hwc : (nerve FiberOrderedOperators ◁ restrictObj C) ≫
          (assocNerveIso.inv ▷ FunOver (𝟙 Assoc.{u}) (EndProj C)) =
        (assocNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫ (Assoc ◁ restrictObj C) :=
      (MonoidalCategory.whisker_exchange assocNerveIso.inv (restrictObj C)).symm
    have h3 : (Assoc ◁ restrictObj C) ≫
          (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) _ (𝟙 _)).val =
        (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (LModObj C : SSet.{u}) (restrictObj C)).val := by
      simpa only [Category.comp_id] using
        (sectionSpaceHomEquiv_comp_parameter (EndProj C) (𝟙 Assoc.{u})
          (𝟙 (LeanFormalizations.Quasicategories.sectionSpace (EndProj C) (𝟙 Assoc.{u})))
          (restrictObj C)).symm
    rw [hhom, ← Category.assoc, ← Category.assoc]
    erw [hwc]
    simp only [Category.assoc]
    rw [← Category.assoc (Assoc ◁ _)]
    erw [h3]
    rw [sectionSpaceHomEquiv_restrictObj_comp_endOpToActObj]
  rw [Category.assoc, hLHS]
  erw [hRHS]
  rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  congr 2
  apply (cancel_mono lmNerveIso.hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, assocIncl_comp_lmNerveIso_hom,
    Iso.inv_hom_id_assoc]

/-- `lModObjIsoLeftModules` intertwines `HigherAlgebra.underlyingModule` with `forgetObj`. -/
theorem lModObjIsoLeftModules_comp_underlyingModule (C : SSet.{u}) :
    (lModObjIsoLeftModules C).hom ≫ HigherAlgebra.underlyingModule (actObjLeftModProj C) ≫
      (moduleFiberIsoC C).hom = forgetObj C := by
  let pt : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  let fam : LM ⊗ (LModObj C : SSet.{u}) ⟶ ActObj C :=
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  let liftM : (LModObj C : SSet.{u}) ⟶ (FObj C).obj objM :=
    (isPullback_relativeNerveFiber (FObj C) objM).lift
      ((λ_ (LModObj C : SSet.{u})).inv ≫ (e0.inv ▷ _) ≫ (pt ▷ _) ≫ fam)
      (stdSimplex.isTerminalObj₀.from _)
      (by
        have hfam : fam ≫ ActObjProj C = fst LM _ := by
          simpa using (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u})
            (LModObj C).ι).property
        rw [Category.assoc, Category.assoc, Category.assoc, hfam]
        simp only [← Category.assoc, whiskerRight_fst]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _; rfl)
  change _ = liftM ≫ projM (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C)
  have hModIso : ∃ φ : ModuleFiber (actObjLeftModProj C) ⟶ (FObj C).obj objM,
      φ ≫ relativeNerveFiberInclusion (FObj C) objM = pullback.fst (actObjLeftModProj C) _ ∧
      (moduleFiberIsoC C).hom =
        φ ≫ projM (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C) := by
    have hpt : pt ≫ lmNerveIso.hom = SSet.const moduleVertex :=
      (SSet.const_comp _ _).trans (congrArg SSet.const lmNerveIso_hom_objM)
    let hPB : IsPullback (relativeNerveFiberInclusion (FObj C) objM)
        (stdSimplex.isTerminalObj₀.from _) (actObjLeftModProj C)
        (SSet.const moduleVertex : (Δ[0] : SSet.{u}) ⟶ _) := by
      have h1 := isPullback_relativeNerveFiber (FObj C) objM
      have h2 : IsPullback (relativeNerveFiberInclusion (FObj C) objM)
          (stdSimplex.isTerminalObj₀.from _) (ActObjProj C ≫ lmNerveIso.hom) (pt ≫ lmNerveIso.hom) :=
        ⟨⟨by rw [← Category.assoc, h1.w, Category.assoc]⟩,
          ⟨PullbackCone.isLimitOfCompMono _ _ lmNerveIso.hom _ h1.isLimit⟩⟩
      rwa [hpt] at h2
    refine ⟨hPB.isoPullback.inv, hPB.isoPullback_inv_fst, rfl⟩
  obtain ⟨φ, hφ, hmod⟩ := hModIso
  rw [hmod, ← Category.assoc (HigherAlgebra.underlyingModule _), ← Category.assoc]
  congr 1
  apply (isPullback_relativeNerveFiber (FObj C) objM).hom_ext
  · rw [Category.assoc, Category.assoc, hφ, underlyingModule_fst, IsPullback.lift_fst]
    rw [← Category.assoc, HigherToposTheory.comp_evalAtVertex]
    have huncurry : uncurry ((lModObjIsoLeftModules C).hom ≫
          relativeAlgebraInclusion leftModuleOperad (𝟙 _) (actObjLeftModProj C)) =
        (lmNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫ fam := by
      have hL0 : (lModObjIsoLeftModules C).hom ≫
          (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι =
          (LModObj C).ι ≫ (funOverLMIso C).hom := by
        dsimp only [lModObjIsoLeftModules]
        exact Subcomplex.lift_ι _ _
      have hL : (lModObjIsoLeftModules C).hom ≫
          relativeAlgebraInclusion leftModuleOperad (𝟙 _) (actObjLeftModProj C) =
          ((LModObj C).ι ≫ (funOverLMIso C).hom) ≫ pullback.fst _ _ := by
        change ((lModObjIsoLeftModules C).hom ≫
            (relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) (actObjLeftModProj C)).ι) ≫
          pullback.fst _ _ = _
        rw [hL0]
      rw [hL, Category.assoc]
      change (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) (LModObj C : SSet.{u})
        ((LModObj C).ι ≫ (funOverLMIso C).hom)).val = _
      rw [sectionSpaceHomEquiv_comp_parameter]
      have hhom : (sectionSpaceHomEquiv (actObjLeftModProj C) (𝟙 _) _ (funOverLMIso C).hom).val =
          (lmNerveIso.inv ▷ _) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _)).val :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hwc : (nerve LeftModuleOperators ◁ (LModObj C).ι) ≫
            (lmNerveIso.inv ▷ FunOver (𝟙 LM.{u}) (ActObjProj C)) =
          (lmNerveIso.inv ▷ (LModObj C : SSet.{u})) ≫ (LM ◁ (LModObj C).ι) :=
        (MonoidalCategory.whisker_exchange lmNerveIso.inv (LModObj C).ι).symm
      have h3 : (LM ◁ (LModObj C).ι) ≫
            (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _)).val = fam := by
        simpa only [Category.comp_id] using
          (sectionSpaceHomEquiv_comp_parameter (ActObjProj C) (𝟙 LM.{u})
            (𝟙 (LeanFormalizations.Quasicategories.sectionSpace (ActObjProj C) (𝟙 LM.{u})))
            (LModObj C).ι).symm
      rw [hhom, ← Category.assoc]
      erw [hwc]
      rw [Category.assoc]
      erw [h3]
    rw [huncurry]
    simp only [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst]
      rw [← Category.assoc, lift_fst, SSet.const_comp]
      have hinv : lmNerveIso.inv.app (op ⦋0⦌) moduleVertex = nerveEquiv.symm objM := by
        rw [← lmNerveIso_hom_objM]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app lmNerveIso.hom_inv_id (op ⦋0⦌)) _
      rw [hinv]
      have hterm : ((λ_ (LModObj C : SSet.{u})).inv ≫ fst (𝟙_ SSet.{u}) _) ≫ e0.inv =
          stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc (e0.inv ▷ _), whiskerRight_fst, ← Category.assoc, ← Category.assoc,
        hterm]
      exact (SSet.comp_const _ _).symm
    · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Strict isomorphism `LModObjOfMonad C T ≅ LeftModulesOver (actObjLeftModProj C) (algOfMonad C T)`. -/
def lModObjOfMonadIsoLeftModulesOver (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    LModObjOfMonad C T ≅ LeftModulesOver (actObjLeftModProj C) (algOfMonad C T) := by
  let q := actObjLeftModProj C
  let A := algOfMonad C T
  let AlgSub := relativeAlgebraSubcomplex leftModuleOperad associativeInclusion q
  let tEnd : (Δ[0] : SSet.{u}) ⟶ FunOver (𝟙 Assoc.{u}) (EndProj C) :=
    SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T)
  have hConst : SSet.const A ≫ AlgSub.ι = tEnd ≫ (funOverEndIso C).hom := by
    rw [SSet.const_comp, SSet.const_comp]; rfl
  let toOver : LModObjOfMonad C T ⟶ LeftModulesOver q A :=
    pullback.lift (pullback.fst (restrictObj C) tEnd ≫ (lModObjIsoLeftModules C).hom)
      (pullback.snd (restrictObj C) tEnd)
      (by
        apply (cancel_mono AlgSub.ι).1
        rw [Category.assoc, Category.assoc, lModObjIsoLeftModules_comp_forgetModule,
          Category.assoc, hConst, ← Category.assoc (pullback.fst _ _), pullback.condition,
          Category.assoc])
  let fromOver : LeftModulesOver q A ⟶ LModObjOfMonad C T :=
    pullback.lift (pullback.fst (HigherAlgebra.forgetModule q) (SSet.const A) ≫
        (lModObjIsoLeftModules C).inv)
      (pullback.snd (HigherAlgebra.forgetModule q) (SSet.const A))
      (by
        apply (cancel_mono (funOverEndIso C).hom).1
        rw [Category.assoc, Category.assoc, ← lModObjIsoLeftModules_comp_forgetModule,
          ← Category.assoc ((lModObjIsoLeftModules C).inv), Iso.inv_hom_id, Category.id_comp,
          ← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc, hConst,
          Category.assoc])
  refine ⟨toOver, fromOver, ?_, ?_⟩
  · apply pullback.hom_ext
    · dsimp only [toOver, fromOver, tEnd]; simp
    · dsimp only [toOver, fromOver, tEnd]; simp
  · apply pullback.hom_ext
    · dsimp only [toOver, fromOver, q, A, tEnd]; simp
    · dsimp only [toOver, fromOver, q, A, tEnd]; simp

theorem lModObjOfMonadIsoLeftModulesOver_comp_underlying (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (lModObjOfMonadIsoLeftModulesOver C T).hom ≫
      underlyingModuleOver (actObjLeftModProj C) (algOfMonad C T) ≫ (moduleFiberIsoC C).hom =
    forgetModObj C T := by
  dsimp only [lModObjOfMonadIsoLeftModulesOver, underlyingModuleOver, forgetModObj]
  rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
    lModObjIsoLeftModules_comp_underlyingModule]

/-- `LModObjOfMonad C T` is a quasicategory. -/
theorem quasicategory_lModObjOfMonad (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) : (LModObjOfMonad C T).Quasicategory := by
  let : (ActObj C).Quasicategory := quasicategory_actObj C
  have hq := isCocartesianFibration_actObjLeftModProj C
  have := innerFibration_forgetModule hq
  have : (LeftModulesOver (actObjLeftModProj C) (algOfMonad C T)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (HigherAlgebra.forgetModule _) _)
  let : InnerFibration (lModObjOfMonadIsoLeftModulesOver C T).hom :=
    (innerFibration_iff _).2 (MorphismProperty.of_isIso _ _)
  exact quasicategory_of_innerFibration (lModObjOfMonadIsoLeftModulesOver C T).hom

/-- Conservativity of `forgetModObj C T`: an edge of `LModObjOfMonad C T` is an equivalence
if its underlying edge in `C` is an equivalence. -/
theorem isEquivalenceEdge_of_forgetModObj (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ LModObjOfMonad C T)
    (hf : IsEquivalenceEdge (f ≫ forgetModObj C T)) : IsEquivalenceEdge f := by
  let q := actObjLeftModProj C
  let A := algOfMonad C T
  let : (ActObj C).Quasicategory := quasicategory_actObj C
  have hq := isCocartesianFibration_actObjLeftModProj C
  have hX := isInfinityOperad_actObjLeftModProj C
  have := quasicategory_moduleFiber hq
  have := innerFibration_forgetModule hq
  have : (LeftModulesOver q A).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (HigherAlgebra.forgetModule q) (SSet.const A))
  have : (LModObjOfMonad C T).Quasicategory := quasicategory_lModObjOfMonad C T
  let e := lModObjOfMonadIsoLeftModulesOver C T
  have hf' : IsEquivalenceEdge ((f ≫ e.hom) ≫ underlyingModuleOver q A) := by
    have h1 : ((f ≫ e.hom) ≫ underlyingModuleOver q A) ≫ (moduleFiberIsoC C).hom =
        f ≫ forgetModObj C T := by
      rw [Category.assoc, Category.assoc, lModObjOfMonadIsoLeftModulesOver_comp_underlying]
    have h2 : ((f ≫ e.hom) ≫ underlyingModuleOver q A) =
        (f ≫ forgetModObj C T) ≫ (moduleFiberIsoC C).inv := by
      simp only [← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ forgetModObj C T)))) := hf
    have hMap : IsIso (SSet.HomotopyCategory.homMk
        ((Edge.mk' (SSet.yonedaEquiv (f ≫ forgetModObj C T))).map (moduleFiberIsoC C).inv)) :=
      Functor.map_isIso (SSet.mapHomotopyCategory (moduleFiberIsoC C).inv)
        (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ forgetModObj C T))))
    have hEq : ((Edge.mk' (SSet.yonedaEquiv (f ≫ forgetModObj C T))).map (moduleFiberIsoC C).inv).edge =
        SSet.yonedaEquiv ((f ≫ e.hom) ≫ underlyingModuleOver q A) := by
      rw [h2, SSet.yonedaEquiv_comp]; rfl
    exact HigherToposTheory.isIso_homMk_of_edge_eq _ _ hEq hMap
  have hCart : IsCartesianEdge (HigherAlgebra.forgetModule q) ((f ≫ e.hom) ≫ pullback.fst _ _) :=
    (isCartesianEdge_forgetModule_iff hq hX _).2
      ((congrArg IsEquivalenceEdge (Category.assoc _ _ _)).mpr hf')
  have hEqOver : IsEquivalenceEdge (f ≫ e.hom) :=
    (isCartesianEdge_iff_isIso_homMk_of_isTerminal (pullback.snd _ _) stdSimplex.isTerminalObj₀
      (Edge.mk' (SSet.yonedaEquiv (f ≫ e.hom)))).1
      ((congrArg _ (Equiv.symm_apply_apply _ _)).mpr
        (isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) (f ≫ e.hom) hCart))
  have : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ e.hom)))) := hEqOver
  have hfEq : ((Edge.mk' (SSet.yonedaEquiv (f ≫ e.hom))).map e.inv).edge = SSet.yonedaEquiv f := by
    have : f = (f ≫ e.hom) ≫ e.inv := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    conv_rhs => rw [this]
    rw [SSet.yonedaEquiv_comp]; rfl
  exact HigherToposTheory.isIso_homMk_of_edge_eq _ _ hfEq
    (Functor.map_isIso (SSet.mapHomotopyCategory e.inv)
      (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (f ≫ e.hom)))))

/-- Absolute colimits lift along `forgetModObj C T` and are preserved by it. -/
theorem exists_isColimitDiagram_lModObjOfMonad_of_absolute (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) {K : SSet.{u}}
    (p : K ⟶ LModObjOfMonad C T) {p₀ : simplicialRightCone K ⟶ C}
    (hp : simplicialRightConeDiagram.app K ≫ p₀ = p ≫ forgetModObj C T)
    (hp₀ : IsColimitDiagram p₀) (hpres : ∀ F : C ⟶ C, IsColimitDiagram (p₀ ≫ F)) :
    ∃ c : simplicialRightCone K ⟶ LModObjOfMonad C T,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ forgetModObj C T) := by
  let q := actObjLeftModProj C
  let A := algOfMonad C T
  let : (ActObj C).Quasicategory := quasicategory_actObj C
  have hq := isCocartesianFibration_actObjLeftModProj C
  have hX := isInfinityOperad_actObjLeftModProj C
  have := quasicategory_moduleFiber hq
  have := innerFibration_forgetModule hq
  have : (LeftModulesOver q A).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (HigherAlgebra.forgetModule q) (SSet.const A))
  have : (LModObjOfMonad C T).Quasicategory := quasicategory_lModObjOfMonad C T
  let e := lModObjOfMonadIsoLeftModulesOver C T
  let m := moduleFiberIsoC C
  have hp' : simplicialRightConeDiagram.app K ≫ (p₀ ≫ m.inv) =
      (p ≫ e.hom) ≫ underlyingModuleOver q A := by
    rw [← Category.assoc, hp, ← lModObjOfMonadIsoLeftModulesOver_comp_underlying,
      Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.assoc]
  have hp₀' : IsColimitDiagram (p₀ ≫ m.inv) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso m.inv) p₀).2 hp₀
  have hpres' : ∀ F : ModuleFiber q ⟶ ModuleFiber q, IsColimitDiagram ((p₀ ≫ m.inv) ≫ F) := by
    intro F
    have h1 : (p₀ ≫ m.inv) ≫ F = (p₀ ≫ (m.inv ≫ F ≫ m.hom)) ≫ m.inv := by
      simp [Category.assoc]
    exact (congrArg IsColimitDiagram h1).mpr
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso m.inv) _).2 (hpres (m.inv ≫ F ≫ m.hom)))
  obtain ⟨c', hc'd, hc'col, hc'und⟩ :=
    exists_isColimitDiagram_leftModulesOver_of_absolute hq hX (p ≫ e.hom) hp' hp₀' hpres'
  refine ⟨c' ≫ e.inv, ?_,
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.inv) c').2 hc'col, ?_⟩
  · rw [← Category.assoc, hc'd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · have hEq : (c' ≫ e.inv) ≫ forgetModObj C T = (c' ≫ underlyingModuleOver q A) ≫ m.hom := by
      rw [← lModObjOfMonadIsoLeftModulesOver_comp_underlying, Category.assoc,
        ← Category.assoc e.inv, Iso.inv_hom_id, Category.id_comp, Category.assoc]
      simp only [Category.assoc, q, A, m, underlyingModuleOver]
    exact (congrArg IsColimitDiagram hEq).mpr
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso m.hom) _).2 hc'und)

/-- For a diagram whose underlying diagram admits an absolute colimit in `C`, a cone in
`LModObjOfMonad C T` is a colimit iff its image under `forgetModObj C T` is a colimit. -/
theorem isColimitDiagram_lModObjOfMonad_iff_of_absolute (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) {K : SSet.{u}}
    (c : simplicialRightCone K ⟶ LModObjOfMonad C T) {p₀ : simplicialRightCone K ⟶ C}
    (hp : simplicialRightConeDiagram.app K ≫ p₀ =
      simplicialRightConeDiagram.app K ≫ c ≫ forgetModObj C T)
    (hp₀ : IsColimitDiagram p₀) (hpres : ∀ F : C ⟶ C, IsColimitDiagram (p₀ ≫ F)) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ forgetModObj C T) := by
  let q := actObjLeftModProj C
  let A := algOfMonad C T
  let : (ActObj C).Quasicategory := quasicategory_actObj C
  have hq := isCocartesianFibration_actObjLeftModProj C
  have hX := isInfinityOperad_actObjLeftModProj C
  have := quasicategory_moduleFiber hq
  have := innerFibration_forgetModule hq
  have : (LeftModulesOver q A).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (HigherAlgebra.forgetModule q) (SSet.const A))
  have : (LModObjOfMonad C T).Quasicategory := quasicategory_lModObjOfMonad C T
  let e := lModObjOfMonadIsoLeftModulesOver C T
  let m := moduleFiberIsoC C
  have hp' : simplicialRightConeDiagram.app K ≫ (p₀ ≫ m.inv) =
      simplicialRightConeDiagram.app K ≫ (c ≫ e.hom) ≫ underlyingModuleOver q A := by
    rw [← Category.assoc, hp, ← lModObjOfMonadIsoLeftModulesOver_comp_underlying,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.assoc]
  have hp₀' : IsColimitDiagram (p₀ ≫ m.inv) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso m.inv) p₀).2 hp₀
  have hpres' : ∀ F : ModuleFiber q ⟶ ModuleFiber q, IsColimitDiagram ((p₀ ≫ m.inv) ≫ F) := by
    intro F
    have h1 : (p₀ ≫ m.inv) ≫ F = (p₀ ≫ (m.inv ≫ F ≫ m.hom)) ≫ m.inv := by
      simp [Category.assoc]
    exact (congrArg IsColimitDiagram h1).mpr
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso m.inv) _).2 (hpres (m.inv ≫ F ≫ m.hom)))
  have hiff := isColimitDiagram_leftModulesOver_iff_of_absolute hq hX (c ≫ e.hom) hp' hp₀' hpres'
  have hEq : c ≫ forgetModObj C T = ((c ≫ e.hom) ≫ underlyingModuleOver q A) ≫ m.hom := by
    rw [← lModObjOfMonadIsoLeftModulesOver_comp_underlying]
    simp only [Category.assoc, e, q, A, m, underlyingModuleOver]
  calc
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ e.hom) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso e.hom) c).symm
    _ ↔ IsColimitDiagram ((c ≫ e.hom) ≫ underlyingModuleOver q A) := hiff
    _ ↔ IsColimitDiagram (((c ≫ e.hom) ≫ underlyingModuleOver q A) ≫ m.hom) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso m.hom) _).symm
    _ ↔ IsColimitDiagram (c ≫ forgetModObj C T) := (congrArg IsColimitDiagram hEq).to_iff.symm

/-! ### Part 5: Existence and underlying functor of `inducedModFunctor` -/

/-- Every `Hbar ∈ LMod_T(Fun(D, C))` induces a unique functor `G' : D ⟶ LModObjOfMonad C T`
factoring `inducedRaw (fst Hbar)`. -/
theorem exists_inducedModFunctor {C D : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Hbar : (LModFunOfMonad C D T) _⦋0⦌) :
    ∃! G' : D ⟶ LModObjOfMonad C T, IsInducedModFunctor Hbar G' := by
  let tEnd : (Δ[0] : SSet.{u}) ⟶ FunOver (𝟙 Assoc.{u}) (EndProj C) :=
    SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let hfun : (LModFun C D : SSet.{u}) _⦋0⦌ :=
    (pullback.fst (restrictFun C D) tEnd).app (op ⦋0⦌) Hbar
  let g : LM ⟶ ActFun C D := overMap ((LModFun C D).ι.app (op ⦋0⦌) hfun)
  have hgOp : IsOperadMap (𝟙 LM ≫ lmMap) (ActFunProj C D ≫ lmMap) g :=
    (mem_fullSubcategory_obj_zero _ _).1 hfun.2
  rw [Category.id_comp] at hgOp
  have hFunInner : InnerFibration (ActFunProj C D) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fFun C D)
  have hObjInner : InnerFibration (ActObjProj C) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fObj C)
  have hVert : ∀ y : D _⦋0⦌,
      (inducedRaw hfun).app (op ⦋0⦌) y ∈ (LModObj C).obj (op ⦋0⦌) := by
    intro y
    dsimp only [LModObj, AlgOver]
    rw [mem_fullSubcategory_obj_zero]
    change IsOperadMap (𝟙 LM ≫ lmMap) (ActObjProj C ≫ lmMap)
      (overMap ((inducedRaw hfun).app (op ⦋0⦌) y))
    rw [Category.id_comp, inducedRaw_over_vertex, evalActFun_at_vertex_eq_relativeNerveMap]
    refine ⟨?_, fun e hInert ↦ ?_⟩
    · rw [Category.assoc, ← Category.assoc (relativeNerveMap _),
        HigherToposTheory.relativeNerveMap_projection, ← Category.assoc, overMap_over,
        Category.id_comp]
    · have heFun : IsCocartesianEdge (ActFunProj C D ≫ lmMap) (e ≫ g) := (hgOp.2 e hInert).2
      have hProj : (e ≫ g) ≫ ActFunProj C D = e := by
        rw [Category.assoc, overMap_over, Category.comp_id]
      have heCocFun : IsCocartesianEdge (ActFunProj C D) (e ≫ g) :=
        (isCocartesianEdge_comp_iff_of_image (ActFunProj C D) lmMap _
          (by rw [hProj]; exact hInert.2)).1 heFun
      have heCocObj : IsCocartesianEdge (ActObjProj C)
          ((e ≫ g) ≫ relativeNerveMap (evalActFunAtVertexNat C D y)) :=
        isCocartesianEdge_relativeNerveMap (quasicategory_fFun C D) (quasicategory_fObj C)
          (evalActFunAtVertexNat C D y) (e ≫ g) heCocFun
      have hProjObj : ((e ≫ g) ≫ relativeNerveMap (evalActFunAtVertexNat C D y)) ≫ ActObjProj C =
          e := by
        rw [Category.assoc, HigherToposTheory.relativeNerveMap_projection, hProj]
      refine ⟨?_, ?_⟩
      · obtain ⟨M, N, f, hf, hfi⟩ := hInert.1
        refine ⟨M, N, f, ?_, hfi⟩
        rw [← Category.assoc, ← Category.assoc]
        exact (congrArg (· ≫ lmMap) hProjObj).trans hf
      · simpa only [Category.assoc] using
          (isCocartesianEdge_comp_iff_of_image (ActObjProj C) lmMap _
            (by rw [hProjObj]; exact hInert.2)).2 heCocObj
  let liftLMod : D ⟶ (LModObj C : SSet.{u}) :=
    Subcomplex.lift (inducedRaw hfun)
      (range_le_fullSubcategory_of_vertices _ _ fun y ↦
        (mem_fullSubcategory_obj_zero _ _).1 (hVert y))
  have hLift : liftLMod ≫ (LModObj C).ι = inducedRaw hfun := Subcomplex.lift_ι _ _
  have hRestr : liftLMod ≫ restrictObj C = stdSimplex.isTerminalObj₀.from D ≫ tEnd := by
    apply (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) D).injective
    apply Subtype.ext
    have hTcond : (restrictFun C D).app (op ⦋0⦌) hfun = (AlgEnd C).ι.app (op ⦋0⦌) T := by
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := restrictFun C D) (g := tEnd)) (op ⦋0⦌)) Hbar
      change (restrictFun C D).app (op ⦋0⦌) hfun =
        tEnd.app (op ⦋0⦌) ((pullback.snd (restrictFun C D) tEnd).app (op ⦋0⦌) Hbar) at hc
      rw [hc]
      simp [tEnd, SSet.const_app]
    have hConstEq : stdSimplex.isTerminalObj₀.from D ≫ tEnd =
        (stdSimplex.isTerminalObj₀.from D ≫ SSet.yonedaEquiv.symm hfun) ≫ restrictFun C D := by
      have hsec : SSet.yonedaEquiv.symm hfun ≫ restrictFun C D = tEnd := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hTcond, SSet.yonedaEquiv_const]
      rw [Category.assoc, hsec]
    rw [hConstEq, sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_parameter]
    apply (isPullback_endOpToActObj C).hom_ext
    · rw [Category.assoc, sectionSpaceHomEquiv_restrictObj_comp_endOpToActObj, ← Category.assoc,
        whisker_exchange, Category.assoc, ← sectionSpaceHomEquiv_comp_parameter, hLift]
      have hind : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) D (inducedRaw hfun)).val =
          (β_ LM D).hom ≫ (D ◁ g) ≫ evalActFun C D :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [hind, ← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_left,
        Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
      have hcondFun : ((assocIncl ▷ (LModFun C D : SSet.{u})) ≫
            (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _ (LModFun C D).ι).val) ≫
            relativeNerveProjection (FFun C D) =
          fst Assoc (LModFun C D : SSet.{u}) ≫ nerveMap assocToLM := by
        have hfam : (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _ (LModFun C D).ι).val ≫
              ActFunProj C D = fst LM (LModFun C D : SSet.{u}) := by
          simpa using (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _
            (LModFun C D).ι).property
        rw [Category.assoc, hfam, whiskerRight_fst]; rfl
      let reindFun := (isPullback_relativeNerveReindex assocToLM (FFun C D)).lift
        ((assocIncl ▷ _) ≫ (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _
          (LModFun C D).ι).val)
        (fst Assoc _) hcondFun
      have hFunVal : (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (LModFun C D : SSet.{u})
            (restrictFun C D)).val = reindFun ≫ relativeNerveMap _ :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hRHS_fam : (Assoc ◁ (stdSimplex.isTerminalObj₀.from D ≫ SSet.yonedaEquiv.symm hfun)) ≫
          reindFun ≫ relativeNerveReindex assocToLM (FFun C D) =
          fst Assoc D ≫ assocIncl ≫ g := by
        dsimp only [reindFun]
        rw [IsPullback.lift_fst, ← Category.assoc, whisker_exchange, Category.assoc,
          ← sectionSpaceHomEquiv_comp_parameter]
        have hfamH : (LM ◁ SSet.yonedaEquiv.symm hfun) ≫
            (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _ (LModFun C D).ι).val =
            fst LM Δ[0] ≫ g := by
          rw [← sectionSpaceHomEquiv_comp_parameter]
          have hcomp : SSet.yonedaEquiv.symm hfun ≫ (LModFun C D).ι =
              SSet.yonedaEquiv.symm ((LModFun C D).ι.app (op ⦋0⦌) hfun) := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rw [hcomp]
          exact (fst_comp_overMap _).symm
        rw [Category.assoc _ (SSet.yonedaEquiv.symm hfun), sectionSpaceHomEquiv_comp_parameter,
          sectionSpaceHomEquiv_comp_parameter, hfamH, ← Category.assoc,
          Category.assoc (assocIncl ▷ D), whiskerLeft_fst_assoc, whiskerRight_fst_assoc]
      rw [Category.assoc, hFunVal, ← Category.assoc (Assoc ◁ _)]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
      let lhsS := ((Assoc ◁ (stdSimplex.isTerminalObj₀.from D ≫ SSet.yonedaEquiv.symm hfun)) ≫
        reindFun).app d p
      have hpR : (relativeNerveReindex assocToLM (FFun C D)).app d lhsS =
          (assocIncl ≫ g).app d ((fst Assoc D).app d p) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hRHS_fam d) p
      have hLHS_app : ((β_ Assoc D).hom ≫ (D ◁ (assocIncl ≫ g)) ≫ evalActFun C D).app d p =
          evalActFunSimplex C D ((snd Assoc D).app d p)
            ((assocIncl ≫ g).app d ((fst Assoc D).app d p)) := rfl
      rw [hLHS_app, ← hpR]
      refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
      apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; funext i
      have hgl : ∀ (y : D.obj e) (u : ((ihom C).obj C).obj e ⊕ ((ihom D).obj C).obj e)
          (hu : u.isRight = false),
          Sum.map id (evalFunObj y) u =
            (Sum.inl (getLeft (Sum.inl (getLeft u hu) :
              ((ihom C).obj C).obj e ⊕ PEmpty.{u + 1}) rfl) : ((ihom C).obj C).obj e ⊕ C.obj e) := by
        rintro _ (_ | _) hu
        · rfl
        · cases hu
      exact hgl _ ((lhsS.value j).app e s |>.1 i) ((lhsS.value j).app e s |>.2 i)
    · rw [← sectionSpaceHomEquiv_comp_parameter, ← sectionSpaceHomEquiv_comp_parameter,
        (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) D (liftLMod ≫ restrictObj C)).property,
        (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) D
          ((stdSimplex.isTerminalObj₀.from D ≫ SSet.yonedaEquiv.symm hfun) ≫
            restrictFun C D)).property]
  refine ⟨pullback.lift liftLMod (stdSimplex.isTerminalObj₀.from D) hRestr, ?_, fun G' hG' ↦ ?_⟩
  · change pullback.lift liftLMod (stdSimplex.isTerminalObj₀.from D) hRestr ≫
      pullback.fst (restrictObj C) tEnd ≫ (LModObj C).ι = inducedRaw hfun
    rw [← Category.assoc, pullback.lift_fst, hLift]
  · apply pullback.hom_ext
    · apply (cancel_mono (LModObj C).ι).1
      rw [pullback.lift_fst, hLift, Category.assoc]
      exact hG'
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The canonical induced functor `D ⟶ LModObjOfMonad C T` of a module `Hbar ∈ LMod_T(Fun(D, C))`. -/
def inducedModFunctor {C D : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Hbar : (LModFunOfMonad C D T) _⦋0⦌) :
    D ⟶ LModObjOfMonad C T :=
  (exists_inducedModFunctor Hbar).choose

theorem isInducedModFunctor_inducedModFunctor {C D : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Hbar : (LModFunOfMonad C D T) _⦋0⦌) :
    IsInducedModFunctor Hbar (inducedModFunctor Hbar) :=
  (exists_inducedModFunctor Hbar).choose_spec.1

theorem inducedModFunctor_unique {C D : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Hbar : (LModFunOfMonad C D T) _⦋0⦌)
    {G' : D ⟶ LModObjOfMonad C T} (hG' : IsInducedModFunctor Hbar G') :
    G' = inducedModFunctor Hbar :=
  (exists_inducedModFunctor Hbar).choose_spec.2 G' hG'

/-- Any induced module functor `G'` satisfies `G' ≫ forgetModObj C T = G`, where `G` is the
underlying functor of `Hbar`. -/
theorem inducedModFunctor_comp_forgetModObj {C D : SSet.{u}}
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Hbar : (LModFunOfMonad C D T) _⦋0⦌)
    {G' : D ⟶ LModObjOfMonad C T} (hG' : IsInducedModFunctor Hbar G') :
    G' ≫ forgetModObj C T =
      (SSet.functionSpaceVertexEquiv D C).symm
        ((forgetFun C D).app (op ⦋0⦌)
          ((pullback.fst (restrictFun C D)
            (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app
              (op ⦋0⦌) Hbar)) := by
  let tEnd : (Δ[0] : SSet.{u}) ⟶ FunOver (𝟙 Assoc.{u}) (EndProj C) :=
    SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let hfun : (LModFun C D : SSet.{u}) _⦋0⦌ :=
    (pullback.fst (restrictFun C D) tEnd).app (op ⦋0⦌) Hbar
  let g : LM ⟶ ActFun C D := overMap ((LModFun C D).ι.app (op ⦋0⦌) hfun)
  let pt : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  let famObj : LM ⊗ (LModObj C : SSet.{u}) ⟶ ActObj C :=
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val
  let famFun : LM ⊗ (LModFun C D : SSet.{u}) ⟶ ActFun C D :=
    (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) (LModFun C D : SSet.{u}) (LModFun C D).ι).val
  -- Pull back `G' ≫ pullback.fst` along `isPullback_relativeNerveFiber (FObj C) objM`
  let liftObj : (LModObj C : SSet.{u}) ⟶ (FObj C).obj objM :=
    (isPullback_relativeNerveFiber (FObj C) objM).lift
      ((λ_ (LModObj C : SSet.{u})).inv ≫ (e0.inv ▷ _) ≫ (pt ▷ _) ≫ famObj)
      (stdSimplex.isTerminalObj₀.from _)
      (by
        have hfam : famObj ≫ ActObjProj C = fst LM _ := by
          simpa using (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u})
            (LModObj C).ι).property
        rw [Category.assoc, Category.assoc, Category.assoc, hfam]
        simp only [← Category.assoc, whiskerRight_fst]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _; rfl)
  let liftFun : (LModFun C D : SSet.{u}) ⟶ (FFun C D).obj objM :=
    (isPullback_relativeNerveFiber (FFun C D) objM).lift
      ((λ_ (LModFun C D : SSet.{u})).inv ≫ (e0.inv ▷ _) ≫ (pt ▷ _) ≫ famFun)
      (stdSimplex.isTerminalObj₀.from _)
      (by
        have hfam : famFun ≫ ActFunProj C D = fst LM _ := by
          simpa using (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) (LModFun C D : SSet.{u})
            (LModFun C D).ι).property
        rw [Category.assoc, Category.assoc, Category.assoc, hfam]
        simp only [← Category.assoc, whiskerRight_fst]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _; rfl)
  have h1 : G' ≫ pullback.fst (restrictObj C) tEnd ≫ liftObj =
      lift (𝟙 D) (SSet.const (liftFun.app (op ⦋0⦌) hfun)) ≫ evalActionObj C D objM := by
    apply (isPullback_relativeNerveFiber (FObj C) objM).hom_ext
    · rw [Category.assoc, Category.assoc, IsPullback.lift_fst]
      have hLHS : G' ≫ pullback.fst (restrictObj C) tEnd ≫ (λ_ _).inv ≫ (e0.inv ▷ _) ≫
          (pt ▷ _) ≫ famObj = lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D ≫ pt ≫ g) ≫
          evalActFun C D := by
        rw [← Category.assoc G', ← Category.assoc _ (λ_ _).inv, leftUnitor_inv_naturality,
          Category.assoc, ← Category.assoc _ (e0.inv ▷ _), MonoidalCategory.whisker_exchange,
          Category.assoc, ← Category.assoc _ (pt ▷ _), MonoidalCategory.whisker_exchange,
          Category.assoc, ← sectionSpaceHomEquiv_comp_parameter]
        have hG'eq : G' ≫ pullback.fst (restrictObj C) tEnd ≫ (LModObj C).ι = inducedRaw hfun :=
          hG'
        have hcomp : (G' ≫ pullback.fst (restrictObj C) tEnd) ≫ (LModObj C).ι =
            inducedRaw hfun := (Category.assoc _ _ _).trans hG'eq
        rw [hcomp]
        have hind : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) D (inducedRaw hfun)).val =
            (β_ LM D).hom ≫ (D ◁ g) ≫ evalActFun C D :=
          congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        rw [hind]
        simp only [← Category.assoc]
        congr 1
      have hFunPt : SSet.const (liftFun.app (op ⦋0⦌) hfun) ≫
          relativeNerveFiberInclusion (FFun C D) objM = stdSimplex.isTerminalObj₀.from D ≫ pt ≫ g := by
        have hpt0 : SSet.yonedaEquiv.symm (liftFun.app (op ⦋0⦌) hfun) ≫
            relativeNerveFiberInclusion (FFun C D) objM = pt ≫ g := by
          have hval : SSet.yonedaEquiv.symm (liftFun.app (op ⦋0⦌) hfun) =
              SSet.yonedaEquiv.symm hfun ≫ liftFun := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rw [hval, Category.assoc, IsPullback.lift_fst, ← Category.assoc _ (λ_ _).inv,
            leftUnitor_inv_naturality, Category.assoc, ← Category.assoc _ (e0.inv ▷ _),
            MonoidalCategory.whisker_exchange, Category.assoc, ← Category.assoc _ (pt ▷ _),
            MonoidalCategory.whisker_exchange, Category.assoc,
            ← sectionSpaceHomEquiv_comp_parameter]
          have hfam : (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) Δ[0]
              (SSet.yonedaEquiv.symm hfun ≫ (LModFun C D).ι)).val = fst LM Δ[0] ≫ g := by
            have hcomp : SSet.yonedaEquiv.symm hfun ≫ (LModFun C D).ι =
                SSet.yonedaEquiv.symm ((LModFun C D).ι.app (op ⦋0⦌) hfun) := by
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rw [hcomp]
            exact (fst_comp_overMap _).symm
          rw [hfam]
          have hterm : ((λ_ (Δ[0] : SSet.{u})).inv ≫ fst (𝟙_ SSet.{u}) Δ[0]) ≫ e0.inv = 𝟙 Δ[0] :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← Category.assoc, ← Category.assoc,
            ← Category.assoc, hterm, Category.id_comp]
        have hconst0 : SSet.yonedaEquiv.symm (liftFun.app (op ⦋0⦌) hfun) =
            SSet.const (liftFun.app (op ⦋0⦌) hfun) := SSet.yonedaEquiv_symm_zero _
        rw [hconst0] at hpt0
        have := congrArg (stdSimplex.isTerminalObj₀.from D ≫ ·) hpt0
        simpa only [← Category.assoc, SSet.comp_const] using this
      rw [hLHS, ← hFunPt]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
      let φL := lift (𝟙 D) (SSet.const (liftFun.app (op ⦋0⦌) hfun) ≫
        relativeNerveFiberInclusion (FFun C D) objM)
      have hfstL : (fst D (ActFun C D)).app d (φL.app d y) = y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (lift_fst (𝟙 D) _) d) y
      have hsndL : (snd D (ActFun C D)).app d (φL.app d y) =
          (relativeNerveFiberInclusion (FFun C D) objM).app d
            ((SSet.const (liftFun.app (op ⦋0⦌) hfun) : D ⟶ _).app d y) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (lift_snd (𝟙 D) _) d) y
      change evalActFunSimplex C D ((fst D (ActFun C D)).app d (φL.app d y))
          ((snd D (ActFun C D)).app d (φL.app d y)) = _
      rw [hfstL, hsndL]
      refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
      change lift (stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
            SSet.yonedaEquiv.symm y)
          (stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
            SSet.yonedaEquiv.symm ((SSet.const (liftFun.app (op ⦋0⦌) hfun) : D ⟶ _).app d y)) ≫
          evalActionObj C D objM =
        stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
          SSet.yonedaEquiv.symm ((evalActionObj C D objM).app d
            (y, (SSet.const (liftFun.app (op ⦋0⦌) hfun) : D ⟶ _).app d y))
      rw [← comp_lift, Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      congr 1
      let pairHom := lift (SSet.yonedaEquiv.symm y)
        (SSet.yonedaEquiv.symm ((SSet.const (liftFun.app (op ⦋0⦌) hfun) : D ⟶ _).app d y))
      apply Prod.ext
      · exact (SSet.yonedaEquiv_comp pairHom (fst D ((FFun C D).obj objM))).symm.trans
          (by dsimp only [pairHom]; rw [lift_fst, Equiv.apply_symm_apply])
      · exact (SSet.yonedaEquiv_comp pairHom (snd D ((FFun C D).obj objM))).symm.trans
          (by dsimp only [pairHom]; rw [lift_snd, Equiv.apply_symm_apply])
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  change (G' ≫ pullback.fst (restrictObj C) tEnd ≫ liftObj) ≫
      projM (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C) = _
  rw [h1]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
  have hRHS : ((SSet.functionSpaceVertexEquiv D C).symm
      ((forgetFun C D).app (op ⦋0⦌) hfun)).app d y =
      evalFunObj y (((ihom D).obj C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        ((projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)).app
          (op ⦋0⦌) (liftFun.app (op ⦋0⦌) hfun))) := by
    let f0 : ((ihom D).obj C) _⦋0⦌ := (forgetFun C D).app (op ⦋0⦌) hfun
    change ((SSet.functionSpaceVertexEquiv D C).symm f0).app d y =
      evalFunObj y (((ihom D).obj C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op f0)
    dsimp only [evalFunObj]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, HASpec.BarrBeck.yonedaEquiv_symm_map, uncurry_natural_left,
      ← Category.assoc]
    have hL : lift (SSet.yonedaEquiv.symm y) (𝟙 _) ≫
          (D ◁ stdSimplex.map (SimplexCategory.const d.unop ⦋0⦌ 0)) =
        SSet.yonedaEquiv.symm y ≫ lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    erw [hL]
    rw [Category.assoc]
    have hF0 : lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) ≫ uncurry (SSet.yonedaEquiv.symm f0) =
        (SSet.functionSpaceVertexEquiv D C).symm f0 := by
      let R : (Δ[0] : SSet.{u}) ⊗ D ⟶ C :=
        (β_ (Δ[0] : SSet.{u}) D).hom ≫ uncurry (SSet.yonedaEquiv.symm f0)
      have htr : HigherAlgebra.Limits.transpose R = SSet.yonedaEquiv.symm f0 := by
        rw [HigherAlgebra.Limits.transpose, SymmetricCategory.symmetry_assoc, curry_uncurry]
      have hval := HigherAlgebra.Limits.functionSpaceVertexEquiv_symm_transpose_app R
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
      rw [htr] at hval
      have happ : (SSet.yonedaEquiv.symm f0).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) =
          f0 := by
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
      rw [happ] at hval
      rw [hval]
      dsimp only [HigherToposTheory.ColimitPreservingBifunctors.sliceRight, R]
      rw [← Category.assoc]
      congr 1
    rw [hF0, ← SSet.yonedaEquiv_symm_comp]
  rw [hRHS]
  have hnat : ((ihom D).obj C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      ((projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)).app
        (op ⦋0⦌) (liftFun.app (op ⦋0⦌) hfun)) =
      (projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)).app d
        (((FFun C D).obj objM).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (liftFun.app (op ⦋0⦌) hfun)) := by
    have hn := ConcreteCategory.congr_hom
      ((projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)).naturality
        (SimplexCategory.const d.unop ⦋0⦌ 0).op) (liftFun.app (op ⦋0⦌) hfun)
    exact hn.symm
  rw [hnat]
  have hgr : ∀ (u : ((ihom C).obj C).obj d ⊕ ((ihom D).obj C).obj d) (hu : u.isRight = true)
      (hu' : (Sum.map id (evalFunObj y) u).isRight = true),
      getRight (Sum.map id (evalFunObj y) u) hu' = evalFunObj y (getRight u hu) := by
    rintro (_ | _) hu _
    · cases hu
    · rfl
  exact hgr _ _ _

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section
open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter
  simplicialHomotopyOfCylinder)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

/-! ### Part 1: Free module functor `freeModObj C T` and unit `freeModUnit C T` -/

/-- Auxiliary fold of `eMul` over a list of endomorphisms. -/
private def foldEnd {C : SSet.{u}} {d : SimplexCategoryᵒᵖ} {α : Type u}
    (l : List α) (f : α → ((ihom C).obj C).obj d) : ((ihom C).obj C).obj d :=
  (l.map f).foldr eMul (eOne d)

private theorem foldr_emptyAct_eq_inl {C : SSet.{u}} {d : SimplexCategoryᵒᵖ} {α : Type u}
    (l : List α) (x : α → ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1})
    (hx : ∀ i, (x i).isRight = false) :
    (l.map x).foldr
        (actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim)) (Sum.inl (eOne d)) =
      Sum.inl (foldEnd l (fun i ↦ getLeft (x i) (hx i))) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim) (x a)
        ((t.map x).foldr (actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim)) (Sum.inl (eOne d))) =
      Sum.inl (eMul (getLeft (x a) (hx a)) (foldEnd t (fun i ↦ getLeft (x i) (hx i))))
    rw [ih]
    have ha : ∀ (u : ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) (hu : u.isRight = false)
        (v : ((ihom C).obj C).obj d),
        actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim) u (Sum.inl v) =
          Sum.inl (eMul (getLeft u hu) v) := by
      rintro (f | e) hu v
      · rfl
      · exact e.elim
    exact ha (x a) (hx a) _

private theorem foldr_actOnFun_all_false {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    {X : LMObj.{u}} (l : List (ULift.{u} (Fin X.base.arity)))
    (hl : ∀ i ∈ l, X.isModule i = false)
    (f : ULift.{u} (Fin X.base.arity) → ((ihom C).obj C).obj d) :
    (l.map fun i ↦ if X.isModule i then Sum.inr (f i) else Sum.inl (f i)).foldr
        (actionCombine (@actOnFun C C)) (Sum.inl (eOne d)) =
      Sum.inl (foldEnd l f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : X.isModule a = false := hl a List.mem_cons_self
    have ht : ∀ i ∈ t, X.isModule i = false := fun i hi ↦ hl i (List.mem_cons_of_mem _ hi)
    rw [List.map_cons, List.foldr_cons, ih ht]
    dsimp only [foldEnd]
    rw [List.map_cons, List.foldr_cons, ha]
    rfl

private theorem foldr_actOnFun_append_mod {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    {X : LMObj.{u}} (es : List (ULift.{u} (Fin X.base.arity)))
    (m0 : ULift.{u} (Fin X.base.arity))
    (hes : ∀ i ∈ es, X.isModule i = false) (hm0 : X.isModule m0 = true)
    (f : ULift.{u} (Fin X.base.arity) → ((ihom C).obj C).obj d) :
    ((es ++ [m0]).map fun i ↦ if X.isModule i then Sum.inr (f i) else Sum.inl (f i)).foldr
        (actionCombine (@actOnFun C C)) (Sum.inl (eOne d)) =
      Sum.inr (foldEnd (es ++ [m0]) f) := by
  induction es with
  | nil =>
    dsimp only [foldEnd]
    simp only [List.nil_append, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      hm0, ↓reduceIte]
    change Sum.inr (f m0) = Sum.inr (eMul (f m0) (eOne d))
    exact congrArg Sum.inr (eMul_one (f m0)).symm
  | cons a t ih =>
    have ha : X.isModule a = false := hes a List.mem_cons_self
    have ht : ∀ i ∈ t, X.isModule i = false := fun i hi ↦ hes i (List.mem_cons_of_mem _ hi)
    change actionCombine (@actOnFun C C)
        (if X.isModule a = true then Sum.inr (f a) else Sum.inl (f a))
        (((t ++ [m0]).map fun i ↦ if X.isModule i then Sum.inr (f i) else Sum.inl (f i)).foldr
          (actionCombine (@actOnFun C C)) (Sum.inl (eOne d))) =
      Sum.inr (eMul (f a) (foldEnd (t ++ [m0]) f))
    rw [ih ht, ha]
    rfl

/-- Forward natural transformation `lmToAssoc ⋙ FEnd C ⟶ FFun C C`. -/
def endToFunHom (C : SSet.{u}) : lmToAssoc ⋙ FEnd C ⟶ FFun C C where
  app X :=
    { app := fun d ↦ ↾fun x ↦
        ⟨fun i ↦ if X.isModule i then Sum.inr (getLeft (x.1 i) (x.2 i))
          else Sum.inl (getLeft (x.1 i) (x.2 i)),
         fun i ↦ by dsimp only; cases X.isModule i <;> rfl⟩
      naturality := fun {d₁ d₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
        have hu : ∀ (u : ((ihom C).obj C).obj d₁ ⊕ PEmpty.{u + 1}) (hu : u.isRight = false)
            (hu' : (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u).isRight = false)
            (b : Bool),
            (if b then
                (Sum.inr (getLeft (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u) hu') :
                  ((ihom C).obj C).obj d₂ ⊕ ((ihom C).obj C).obj d₂)
              else
                Sum.inl (getLeft (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u) hu')) =
              Sum.map (((ihom C).obj C).map θ) (((ihom C).obj C).map θ)
                (if b then Sum.inr (getLeft u hu) else Sum.inl (getLeft u hu)) := by
          rintro (f | e) hu hu' b
          · cases b <;> rfl
          · exact e.elim
        exact hu (x.1 i) (x.2 i) _ (X.isModule i) }
  naturality {X Y} α := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext j
    have hLHS := foldr_emptyAct_eq_inl (α.1.1.2 j) x.1 x.2
    have hget : ∀ (u : ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) (hu : u.isRight = false)
        (v : ((ihom C).obj C).obj d), u = Sum.inl v → getLeft u hu = v := by
      rintro (f | e) _ v hv
      · exact Sum.inl.inj hv
      · exact e.elim
    have hgl : ∀ hu, getLeft
        (((α.1.1.2 j).map x.1).foldr
          (actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim)) (Sum.inl (eOne d)))
        hu = foldEnd (α.1.1.2 j) (fun i ↦ getLeft (x.1 i) (x.2 i)) :=
      fun hu ↦ hget _ hu _ hLHS
    have hGoal : (if Y.isModule j then
          Sum.inr (foldEnd (α.1.1.2 j) (fun i ↦ getLeft (x.1 i) (x.2 i)))
        else
          Sum.inl (foldEnd (α.1.1.2 j) (fun i ↦ getLeft (x.1 i) (x.2 i)))) =
      ((α.1.1.2 j).map fun i ↦ if X.isModule i then Sum.inr (getLeft (x.1 i) (x.2 i))
        else Sum.inl (getLeft (x.1 i) (x.2 i))).foldr
        (actionCombine (@actOnFun C C)) (Sum.inl (eOne d)) := by
      cases hj : Y.isModule j with
      | false =>
        have hall : ∀ i ∈ α.1.1.2 j, X.isModule i = false := by
          intro i hi
          cases hx : X.isModule i with
          | false => rfl
          | true =>
            exact absurd ((α.2.1 i j hx ((α.1.2.2 j i).1 hi)).symm.trans hj) (by decide)
        exact (foldr_actOnFun_all_false (α.1.1.2 j) hall _).symm
      | true =>
        obtain ⟨es, m0, hα, hes, hm0⟩ := α.2.2 j hj
        rw [hα]
        exact (foldr_actOnFun_append_mod es m0 hes hm0 _).symm
    change (if Y.isModule j then
          Sum.inr (getLeft (((α.1.1.2 j).map x.1).foldr
            (actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim)) (Sum.inl (eOne d))) _)
        else
          Sum.inl (getLeft (((α.1.1.2 j).map x.1).foldr
            (actionCombine (M := emptySSet.{u}) (fun _ y ↦ y.elim)) (Sum.inl (eOne d))) _)) = _
    erw [hgl]
    exact hGoal

/-- Inverse natural transformation `FFun C C ⟶ lmToAssoc ⋙ FEnd C`. -/
def endToFunInv (C : SSet.{u}) : FFun C C ⟶ lmToAssoc ⋙ FEnd C where
  app X :=
    { app := fun d ↦ ↾fun y ↦
        ⟨fun i ↦ Sum.inl (Sum.elim id id (y.1 i)), fun _ ↦ rfl⟩
      naturality := fun {d₁ d₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext; funext i
        change (Sum.inl (Sum.elim id id
            (Sum.map (((ihom C).obj C).map θ) (((ihom C).obj C).map θ) (y.1 i))) :
            ((ihom C).obj C).obj d₂ ⊕ PEmpty.{u + 1}) =
          Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ)
            (Sum.inl (Sum.elim id id (y.1 i)))
        cases y.1 i <;> rfl }
  naturality {X Y} α := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
    apply Subtype.ext; funext j
    have hsum : ∀ (l : List (ULift.{u} (Fin X.base.arity))),
        (l.map fun i ↦ (Sum.inl (Sum.elim id id (y.1 i)) :
            ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1})).foldr
          (actionCombine (M := emptySSet.{u}) (fun _ z ↦ z.elim)) (Sum.inl (eOne d)) =
        Sum.inl (foldEnd l (fun i ↦ Sum.elim id id (y.1 i))) := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        change actionCombine (M := emptySSet.{u}) (fun _ z ↦ z.elim)
            (Sum.inl (Sum.elim id id (y.1 a)))
            ((t.map fun i ↦ (Sum.inl (Sum.elim id id (y.1 i)) :
              ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1})).foldr
              (actionCombine (M := emptySSet.{u}) (fun _ z ↦ z.elim)) (Sum.inl (eOne d))) =
          Sum.inl (eMul (Sum.elim id id (y.1 a)) (foldEnd t (fun i ↦ Sum.elim id id (y.1 i))))
        rw [ih]; rfl
    have hy : ∀ i, y.1 i = if X.isModule i then Sum.inr (Sum.elim id id (y.1 i))
        else Sum.inl (Sum.elim id id (y.1 i)) := by
      intro i
      have h2 := y.2 i
      cases h : y.1 i with
      | inl f => rw [h] at h2; simp [← h2]
      | inr g => rw [h] at h2; simp [← h2]
    change (Sum.inl (Sum.elim id id
        (((α.1.1.2 j).map y.1).foldr (actionCombine (@actOnFun C C)) (Sum.inl (eOne d)))) :
          ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) =
      ((α.1.1.2 j).map fun i ↦ (Sum.inl (Sum.elim id id (y.1 i)) :
          ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1})).foldr
        (actionCombine (M := emptySSet.{u}) (fun _ z ↦ z.elim)) (Sum.inl (eOne d))
    rw [hsum (α.1.1.2 j)]
    have hmap : (α.1.1.2 j).map y.1 = (α.1.1.2 j).map
        (fun i ↦ if X.isModule i then Sum.inr (Sum.elim id id (y.1 i))
          else Sum.inl (Sum.elim id id (y.1 i))) :=
      List.map_congr_left (fun i _ ↦ hy i)
    rw [hmap]
    cases hj : Y.isModule j with
    | false =>
      have hall : ∀ i ∈ α.1.1.2 j, X.isModule i = false := by
        intro i hi
        cases hx : X.isModule i with
        | false => rfl
        | true =>
          exact absurd ((α.2.1 i j hx ((α.1.2.2 j i).1 hi)).symm.trans hj) (by decide)
      rw [foldr_actOnFun_all_false (α.1.1.2 j) hall]; rfl
    | true =>
      obtain ⟨es, m0, hα, hes, hm0⟩ := α.2.2 j hj
      rw [hα, foldr_actOnFun_append_mod es m0 hes hm0]; rfl

/-- Strict natural isomorphism `lmToAssoc ⋙ FEnd C ≅ FFun C C` exhibiting `Fun(C, C)` as a left
module over itself. -/
def endToFunNat (C : SSet.{u}) : lmToAssoc ⋙ FEnd C ≅ FFun C C where
  hom := endToFunHom C
  inv := endToFunInv C
  hom_inv_id := by
    apply NatTrans.ext; funext X; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
    change (Sum.inl (Sum.elim id id (if X.isModule i then (Sum.inr (getLeft (x.1 i) (x.2 i)) :
        ((ihom C).obj C).obj d ⊕ ((ihom C).obj C).obj d) else Sum.inl (getLeft (x.1 i) (x.2 i)))) :
      ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) = x.1 i
    have hu : ∀ (u : ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) (hu : u.isRight = false) (b : Bool),
        (Sum.inl (Sum.elim id id (if b then (Sum.inr (getLeft u hu) :
            ((ihom C).obj C).obj d ⊕ ((ihom C).obj C).obj d) else Sum.inl (getLeft u hu))) :
          ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) = u := by
      rintro (f | e) hu b
      · cases b <;> rfl
      · exact e.elim
    exact hu (x.1 i) (x.2 i) (X.isModule i)
  inv_hom_id := by
    apply NatTrans.ext; funext X; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext; funext i
    have h2 := y.2 i
    change (if X.isModule i then Sum.inr (Sum.elim id id (y.1 i))
      else Sum.inl (Sum.elim id id (y.1 i))) = y.1 i
    cases h : y.1 i with
    | inl f => rw [h] at h2; simp [← h2]
    | inr g => rw [h] at h2; simp [← h2]

/-- The nerve of `FiberOrderedOperators.toAssociativeOperators` is an isomorphism. -/
private theorem isIso_nerveMap_toAssociativeOperators :
    IsIso (nerveMap FiberOrderedOperators.toAssociativeOperators.{u}) := by
  refine Nerve.isIso_nerveMap FiberOrderedOperators.toAssociativeOperators ⟨?_, ?_⟩
  · intro a b h
    exact ULift.ext (congrArg (fun S : AssociativeOperators.{u} ↦ S.1.arity) h)
  · intro S
    refine ⟨⟨S.1.arity⟩, ?_⟩
    rcases S with ⟨⟨n⟩, f⟩
    exact Sigma.ext rfl (heq_of_eq (funext fun _ ↦ rfl))

/-- The forgetful functor `LM⊗ ⟶ Assoc⊗` is a map of ∞-operads. -/
theorem lmToAssoc_isOperadMap :
    HASpec.BarrBeck.isOperadMap lmMap.{u} assocMap.{u} (nerveMap lmToAssoc.{u}) := by
  have hcomp : nerveMap lmToAssoc.{u} ≫ assocMap = lmMap := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  refine ⟨hcomp, fun e he ↦ ?_⟩
  obtain ⟨⟨M, N, f, hf_eq, hf_in⟩, _⟩ := he
  refine ⟨⟨M, N, f, by rw [Category.assoc, hcomp]; exact hf_eq, hf_in⟩, ?_⟩
  let Φ : AssocObj.{u} ⥤ AssociativeOperators.{u} :=
    assocObjToFiberOrd ⋙ FiberOrderedOperators.toAssociativeOperators
  have hΦ_iso : IsIso (nerveMap Φ) := by
    have : IsIso (nerveMap assocObjToFiberOrd.{u}) := isIso_nerveMap_assocObjToFiberOrd
    have : IsIso (nerveMap FiberOrderedOperators.toAssociativeOperators.{u}) :=
      isIso_nerveMap_toAssociativeOperators
    have hEq : nerveMap Φ = nerveMap assocObjToFiberOrd ≫
        nerveMap FiberOrderedOperators.toAssociativeOperators := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [hEq]; infer_instance
  have hΦ_proj : nerveMap Φ ≫ nerveMap AssociativeOperators.projection = assocMap := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  let eA : (Δ[1] : SSet.{u}) ⟶ Assoc := e ≫ nerveMap lmToAssoc
  let arr := ComposableArrows.arrowEquiv (SSet.yonedaEquiv eA)
  have heA : eA = nerveEdge arr.hom := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv eA = ComposableArrows.arrowEquiv.symm arr
    exact (Equiv.symm_apply_apply _ _).symm
  have hInert : FinitePointed.IsInert (AssociativeOperators.projection.map (Φ.map arr.hom)) := by
    have hImg : AssociativeOperators.projection.map (Φ.map arr.hom) = assocForget.map arr.hom := rfl
    rw [hImg]
    have hedge : nerveEdge (assocForget.map arr.hom) = nerveEdge f := by
      have h1 : nerveEdge arr.hom ≫ assocMap = nerveEdge (assocForget.map arr.hom) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        exact nerveMap_app_mk₁ assocForget arr.hom
      rw [← h1, ← heA]
      change (e ≫ nerveMap lmToAssoc) ≫ assocMap = nerveEdge f
      rw [Category.assoc, hcomp]; exact hf_eq
    have hArr : Arrow.mk (assocForget.map arr.hom) = Arrow.mk f :=
      ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective hedge)
    have hIn : ∀ {A B : FinitePointed.{u}} (g : A ⟶ B),
        Arrow.mk g = Arrow.mk f → FinitePointed.IsInert g := by
      rintro A B g h; cases h; exact hf_in
    exact hIn _ hArr
  have := AssociativeOperators.isStronglyCocartesian_of_isInert (Φ.map arr.hom) hInert
  have hCoc := Quasicategory.isCocartesianEdge_nerveMap AssociativeOperators.projection
    (Φ.map arr.hom)
  have hEdgeEq : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (Φ.map arr.hom)) =
      eA ≫ nerveMap Φ := by
    rw [heA]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]
    exact (nerveMap_app_mk₁ Φ arr.hom).symm
  rw [hEdgeEq] at hCoc
  have hpb : IsPullback (nerveMap Φ) assocMap
      (nerveMap AssociativeOperators.projection) (𝟙 FinitePointed.nerve.{u}) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hΦ_proj]⟩
  exact isCocartesianEdge_of_isPullback hpb eA hCoc

/-- The objects `⟨0⟩` and `⟨1⟩` in `AssocObj`. -/
abbrev obj0 : AssocObj.{u} := ⟨FinitePointed.obj 0⟩
abbrev obj1 : AssocObj.{u} := ⟨FinitePointed.obj 1⟩

/-- The unique active unit morphism `⟨0⟩ ⟶ ⟨1⟩` in `AssocObj`. -/
def assocUnitMor : obj0.{u} ⟶ obj1.{u} :=
  ⟨(⟨fun _ ↦ none, rfl⟩, fun _ ↦ []),
   ⟨fun _ ↦ List.nodup_nil, fun _ i ↦ i.down.elim0⟩⟩

/-- Projection from `(FEnd C).obj obj1` to `Fun(C, C)`. -/
def projEnd (C : SSet.{u}) : (FEnd C).obj obj1 ⟶ (ihom C).obj C where
  app _ := ↾fun x ↦ getLeft (x.1 ⟨0⟩) (x.2 ⟨0⟩)
  naturality d₁ d₂ θ := by
    apply ConcreteCategory.hom_ext; intro x
    have hu : ∀ (u : ((ihom C).obj C).obj d₁ ⊕ PEmpty.{u + 1}) (hu : u.isRight = false)
        (hu' : (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u).isRight = false),
        getLeft (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u) hu' =
          ((ihom C).obj C).map θ (getLeft u hu) := by
      rintro (f | e) hu hu'
      · rfl
      · exact e.elim
    exact hu (x.1 ⟨0⟩) (x.2 ⟨0⟩) _

/-- The `LM⊗`-section `LM ⟶ ActFun C C` induced by a monad `T ∈ Alg(End(C))`. -/
def freeModLift {C : SSet.{u}} (T : (AlgEnd C : SSet.{u}) _⦋0⦌) : LM.{u} ⟶ ActFun C C :=
  let t : Assoc.{u} ⟶ EndOp C := overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  (isPullback_relativeNerveReindex lmToAssoc.{u} (FEnd C)).lift
    (nerveMap lmToAssoc.{u} ≫ t) (𝟙 LM.{u})
    (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) ≫
    relativeNerveMap (endToFunNat C).hom

theorem freeModLift_over {C : SSet.{u}} (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    freeModLift T ≫ ActFunProj C C = 𝟙 LM.{u} := by
  dsimp only [freeModLift]
  rw [Category.assoc, relativeNerveMap_projection]
  exact (isPullback_relativeNerveReindex lmToAssoc.{u} (FEnd C)).lift_snd _ _ _

theorem freeModLift_isOperadMap {C : SSet.{u}} [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    HASpec.BarrBeck.isOperadMap lmMap.{u} (ActFunProj C C ≫ lmMap.{u}) (freeModLift T) := by
  refine ⟨by rw [← Category.assoc, freeModLift_over, Category.id_comp], fun e he ↦ ?_⟩
  have hT : HASpec.BarrBeck.isOperadMap (𝟙 Assoc.{u} ≫ assocMap.{u}) (EndProj C ≫ assocMap.{u})
      (overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) :=
    (mem_fullSubcategory_obj_zero _ _).1 T.2
  rw [Category.id_comp] at hT
  have hInertA : HASpec.BarrBeck.inertEdge assocMap.{u} (e ≫ nerveMap lmToAssoc.{u}) :=
    lmToAssoc_isOperadMap.2 e he
  have hTe : HASpec.BarrBeck.inertEdge (EndProj C ≫ assocMap.{u})
      ((e ≫ nerveMap lmToAssoc.{u}) ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) :=
    hT.2 _ hInertA
  have hEndInner : InnerFibration (EndProj C) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fEnd C)
  have hFunInner : InnerFibration (ActFunProj C C) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fFun C C)
  have hProjEnd : ((e ≫ nerveMap lmToAssoc.{u}) ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫
      EndProj C = e ≫ nerveMap lmToAssoc.{u} := by
    rw [Category.assoc, overMap_over, Category.comp_id]
  have hCocEnd : IsCocartesianEdge (EndProj C)
      ((e ≫ nerveMap lmToAssoc.{u}) ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) :=
    (isCocartesianEdge_comp_iff_of_image (EndProj C) assocMap.{u} _
      (by rw [hProjEnd]; exact hInertA.2)).1 hTe.2
  let reindLift := (isPullback_relativeNerveReindex lmToAssoc.{u} (FEnd C)).lift
    (nerveMap lmToAssoc.{u} ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) (𝟙 LM.{u})
    (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp])
  have hCocReind : IsCocartesianEdge (relativeNerveProjection (lmToAssoc ⋙ FEnd C))
      (e ≫ reindLift) := by
    rw [isCocartesianEdge_relativeNerveReindex lmToAssoc (quasicategory_fEnd C)]
    rw [Category.assoc]
    have hfst : reindLift ≫ relativeNerveReindex lmToAssoc.{u} (FEnd C) =
        nerveMap lmToAssoc.{u} ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T) :=
      (isPullback_relativeNerveReindex lmToAssoc.{u} (FEnd C)).lift_fst _ _ _
    rw [hfst, ← Category.assoc]
    exact hCocEnd
  have hCocFun : IsCocartesianEdge (ActFunProj C C) (e ≫ freeModLift T) := by
    dsimp only [freeModLift]
    rw [← Category.assoc]
    exact isCocartesianEdge_relativeNerveMap (fun X ↦ quasicategory_fEnd C (lmToAssoc.obj X))
      (quasicategory_fFun C C) (endToFunNat C).hom (e ≫ reindLift) hCocReind
  have hImg : (e ≫ freeModLift T) ≫ ActFunProj C C = e := by
    rw [Category.assoc, freeModLift_over, Category.comp_id]
  refine ⟨?_, ?_⟩
  · obtain ⟨M, N, f, hf_eq, hf_in⟩ := he.1
    exact ⟨M, N, f, by rw [← Category.assoc, hImg]; exact hf_eq, hf_in⟩
  · exact (isCocartesianEdge_comp_iff_of_image (ActFunProj C C) lmMap.{u} (e ≫ freeModLift T)
      (by rw [hImg]; exact he.2)).2 hCocFun

/-- The raw vertex of `LModFun C C` corresponding to `freeModLift T`. -/
def freeModFunRaw {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (LModFun C C : SSet.{u}) _⦋0⦌ :=
  let v : (FunOver (𝟙 LM.{u}) (ActFunProj C C)) _⦋0⦌ :=
    SSet.yonedaEquiv
      ((sectionSpaceHomEquiv (ActFunProj C C) (𝟙 LM.{u}) Δ[0]).symm
        ⟨fst LM.{u} Δ[0] ≫ freeModLift T, by
          rw [Category.assoc, freeModLift_over, Category.comp_id]⟩)
  have hv : overMap v = freeModLift T := by
    unfold overMap
    dsimp only [v]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]
  ⟨v, (mem_fullSubcategory_obj_zero _ _).2 (by
    change HASpec.BarrBeck.isOperadMap (𝟙 LM.{u} ≫ lmMap.{u}) (ActFunProj C C ≫ lmMap.{u})
      (overMap v)
    rw [Category.id_comp, hv]
    exact freeModLift_isOperadMap T)⟩

theorem overMap_freeModFunRaw {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    overMap ((LModFun C C).ι.app (op ⦋0⦌) (freeModFunRaw T)) = freeModLift T := by
  unfold overMap
  dsimp only [freeModFunRaw]
  change lift (𝟙 LM.{u}) (stdSimplex.isTerminalObj₀.from LM.{u}) ≫
      (sectionSpaceHomEquiv (ActFunProj C C) (𝟙 LM.{u}) Δ[0]
        (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val = freeModLift T
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, Category.id_comp]

theorem restrictFun_freeModFunRaw {C : SSet.{u}} [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (restrictFun C C).app (op ⦋0⦌) (freeModFunRaw T) = (AlgEnd C).ι.app (op ⦋0⦌) T := by
  apply SSet.yonedaEquiv.symm.injective
  apply (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) Δ[0]).injective
  apply Subtype.ext
  have hL : SSet.yonedaEquiv.symm ((restrictFun C C).app (op ⦋0⦌) (freeModFunRaw T)) =
      SSet.yonedaEquiv.symm (freeModFunRaw T) ≫ restrictFun C C := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hL]
  erw [sectionSpaceHomEquiv_comp_parameter]
  dsimp only [restrictFun, restrictToEnd]
  erw [Equiv.apply_symm_apply (overMappingSpaceHomEquiv (Over.mk (𝟙 Assoc.{u}))
    (Over.mk (EndProj C)) (LModFun C C : SSet.{u}))]
  have hfam : (Assoc ◁ SSet.yonedaEquiv.symm (freeModFunRaw T)) ≫
      ((assocIncl ▷ (LModFun C C : SSet.{u})) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk (ActFunProj C C))
          (LModFun C C : SSet.{u}) (LModFun C C).ι).val) =
      fst Assoc Δ[0] ≫ assocIncl ≫ freeModLift T := by
    rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]
    have hcomp : (LM ◁ SSet.yonedaEquiv.symm (freeModFunRaw T)) ≫
        (sectionSpaceHomEquiv (ActFunProj C C) (𝟙 LM.{u}) (LModFun C C : SSet.{u})
          (LModFun C C).ι).val =
        fst LM Δ[0] ≫ freeModLift T := by
      rw [← sectionSpaceHomEquiv_comp_parameter]
      have h1 : SSet.yonedaEquiv.symm (freeModFunRaw T) ≫ (LModFun C C).ι =
          SSet.yonedaEquiv.symm ((LModFun C C).ι.app (op ⦋0⦌) (freeModFunRaw T)) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [h1, ← fst_comp_overMap, overMap_freeModFunRaw]
    erw [hcomp]
    rw [whiskerRight_fst_assoc]
  rw [← Category.assoc]
  have hreind : ∀ w, (Assoc ◁ SSet.yonedaEquiv.symm (freeModFunRaw T)) ≫
      (isPullback_relativeNerveReindex assocToLM (FFun C C)).lift
        (assocIncl ▷ (LModFun C C : SSet.{u}) ≫
          (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk (ActFunProj C C))
            (LModFun C C : SSet.{u}) (LModFun C C).ι).val)
        (fst Assoc (LModFun C C : SSet.{u})) w =
      (isPullback_relativeNerveReindex assocToLM (FFun C C)).lift
        (fst Assoc Δ[0] ≫ assocIncl ≫ freeModLift T) (fst Assoc Δ[0])
        (by rw [Category.assoc, Category.assoc, freeModLift_over, Category.comp_id]; rfl) := by
    intro w
    apply (isPullback_relativeNerveReindex assocToLM (FFun C C)).hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst]
      exact hfam
    · rw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd, whiskerLeft_fst]
  erw [hreind]
  have hR := (fst_comp_overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)).symm
  erw [hR]
  let t : Assoc.{u} ⟶ EndOp C := overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let ηAssoc : FEnd C ⟶ assocToLM ⋙ FFun C C :=
    { app := fun A ↦ (endToFunNat C).hom.app (assocToLM.obj A)
      naturality := fun _ _ f ↦ (endToFunNat C).hom.naturality (assocToLM.map f) }
  let rAssoc : EndOp C ⟶ relativeNerve (lmToAssoc ⋙ FEnd C) :=
    relativeNerveReindex assocToLM (lmToAssoc ⋙ FEnd C)
  have hbase : assocIncl.{u} ≫ freeModLift T =
      t ≫ relativeNerveMap ηAssoc ≫
        relativeNerveReindex assocToLM (FFun C C) := by
    dsimp only [freeModLift]
    rw [← Category.assoc]
    have hpb : assocIncl.{u} ≫
        (isPullback_relativeNerveReindex lmToAssoc (FEnd C)).lift
          (nerveMap lmToAssoc ≫ t) (𝟙 LM.{u})
          (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) =
        t ≫ rAssoc := by
      apply (isPullback_relativeNerveReindex lmToAssoc (FEnd C)).hom_ext
      · rw [Category.assoc, IsPullback.lift_fst, Category.assoc]
        have hcomp : rAssoc ≫ relativeNerveReindex lmToAssoc (FEnd C) = 𝟙 (EndOp C) := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
          exact RelativeNerve.Simplex.ext_value rfl fun _ ↦ HEq.rfl
        rw [hcomp, Category.comp_id, ← Category.assoc]
        have hid : assocIncl.{u} ≫ nerveMap lmToAssoc.{u} = 𝟙 Assoc.{u} := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
        rw [hid, Category.id_comp]
      · rw [Category.assoc, IsPullback.lift_snd, Category.comp_id, Category.assoc]
        have hproj : rAssoc ≫ relativeNerveProjection (lmToAssoc ⋙ FEnd C) =
            EndProj C ≫ assocIncl.{u} := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
        rw [hproj, ← Category.assoc, overMap_over, Category.id_comp]
    rw [hpb, Category.assoc]
    congr 1
  have hlift : (isPullback_relativeNerveReindex assocToLM (FFun C C)).lift
      (fst Assoc Δ[0] ≫ assocIncl ≫ freeModLift T) (fst Assoc Δ[0])
      (by rw [Category.assoc, Category.assoc, freeModLift_over, Category.comp_id]; rfl) =
      fst Assoc Δ[0] ≫ t ≫ relativeNerveMap ηAssoc := by
    apply (isPullback_relativeNerveReindex assocToLM (FFun C C)).hom_ext
    · rw [IsPullback.lift_fst, hbase, Category.assoc, Category.assoc]
    · rw [IsPullback.lift_snd, Category.assoc, Category.assoc, relativeNerveMap_projection,
        overMap_over, Category.comp_id]
  rw [hlift, Category.assoc, Category.assoc]
  congr 1
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; intro k
  apply Subtype.ext; funext i
  have hu : ∀ (u : ((ihom C).obj C).obj e ⊕ PEmpty.{u + 1}) (hu : u.isRight = false),
      (Sum.inl (getLeft (Sum.inl (getLeft u hu) :
          ((ihom C).obj C).obj e ⊕ ((ihom C).obj C).obj e) rfl) :
        ((ihom C).obj C).obj e ⊕ PEmpty.{u + 1}) = u := by
    rintro (f | e') hu
    · rfl
    · exact e'.elim
  exact hu ((t.app d s |>.value j).app e k |>.1 i) ((t.app d s |>.value j).app e k |>.2 i)

/-- The canonical free `T`-module vertex in `LModFunOfMonad C C T`. -/
def freeModFunVertex {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (LModFunOfMonad C C T) _⦋0⦌ :=
  SSet.yonedaEquiv
    (pullback.lift (SSet.yonedaEquiv.symm (freeModFunRaw T)) (𝟙 (Δ[0] : SSet.{u})) (by
      rw [Category.id_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, restrictFun_freeModFunRaw,
        SSet.yonedaEquiv_const]))

theorem fst_freeModFunVertex {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (pullback.fst (restrictFun C C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋0⦌)
        (freeModFunVertex T) = freeModFunRaw T := by
  dsimp only [freeModFunVertex]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The free `T`-module functor `F'' : C ⟶ LModObjOfMonad C T`. -/
def freeModObj (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    C ⟶ LModObjOfMonad C T :=
  inducedModFunctor (freeModFunVertex T)

/-- The underlying endofunctor vertex `T₀ ∈ Fun(C, C)₀` of a monad `T ∈ Alg(End(C))`. -/
def monadEndoVertex (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    ((ihom C).obj C) _⦋0⦌ :=
  let t : Assoc.{u} ⟶ EndOp C := overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let lift1 : (Δ[0] : SSet.{u}) ⟶ (FEnd C).obj obj1 :=
    (isPullback_relativeNerveFiber (FEnd C) obj1).lift
      (SSet.const (nerveEquiv.symm obj1) ≫ t) (𝟙 Δ[0])
      (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp])
  (projEnd C).app (op ⦋0⦌) (SSet.yonedaEquiv lift1)

theorem forgetFun_freeModFunRaw {C : SSet.{u}} [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (forgetFun C C).app (op ⦋0⦌) (freeModFunRaw T) = monadEndoVertex C T := by
  let ptM : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  let pt1 : (Δ[0] : SSet.{u}) ⟶ Assoc := SSet.const (nerveEquiv.symm obj1)
  let t : Assoc.{u} ⟶ EndOp C := overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  let lift1 : (Δ[0] : SSet.{u}) ⟶ (lmToAssoc ⋙ FEnd C).obj objM :=
    (isPullback_relativeNerveFiber (FEnd C) obj1).lift (pt1 ≫ t) (𝟙 Δ[0])
      (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp])
  let fam : LM ⊗ (LModFun C C : SSet.{u}) ⟶ ActFun C C :=
    (sectionSpaceHomEquiv (ActFunProj C C) (𝟙 LM.{u}) (LModFun C C : SSet.{u}) (LModFun C C).ι).val
  let liftM : (LModFun C C : SSet.{u}) ⟶ (FFun C C).obj objM :=
    (isPullback_relativeNerveFiber (FFun C C) objM).lift
      ((λ_ (LModFun C C : SSet.{u})).inv ≫ (e0.inv ▷ _) ≫ (ptM ▷ _) ≫ fam)
      (stdSimplex.isTerminalObj₀.from _)
      (by
        have hfam : fam ≫ ActFunProj C C = fst LM _ := by
          simpa using (sectionSpaceHomEquiv (ActFunProj C C) (𝟙 LM.{u}) (LModFun C C : SSet.{u})
            (LModFun C C).ι).property
        rw [Category.assoc, Category.assoc, Category.assoc, hfam]
        simp only [← Category.assoc, whiskerRight_fst]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _; rfl)
  have hfib : SSet.yonedaEquiv.symm (freeModFunRaw T) ≫ liftM =
      lift1 ≫ (endToFunNat C).hom.app objM := by
    apply (isPullback_relativeNerveFiber (FFun C C) objM).hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc _ (λ_ _).inv,
        leftUnitor_inv_naturality, Category.assoc, ← Category.assoc _ (e0.inv ▷ _),
        MonoidalCategory.whisker_exchange, Category.assoc, ← Category.assoc _ (ptM ▷ _),
        MonoidalCategory.whisker_exchange, Category.assoc,
        ← sectionSpaceHomEquiv_comp_parameter]
      have h1 : SSet.yonedaEquiv.symm (freeModFunRaw T) ≫ (LModFun C C).ι =
          SSet.yonedaEquiv.symm ((LModFun C C).ι.app (op ⦋0⦌) (freeModFunRaw T)) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [h1, ← fst_comp_overMap, overMap_freeModFunRaw]
      have hterm : ((λ_ (Δ[0] : SSet.{u})).inv ≫ fst (𝟙_ SSet.{u}) Δ[0]) ≫ e0.inv = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← Category.assoc, ← Category.assoc,
        ← Category.assoc, hterm, Category.id_comp]
      have hnat : (endToFunNat C).hom.app objM ≫ relativeNerveFiberInclusion (FFun C C) objM =
          relativeNerveFiberInclusion (lmToAssoc ⋙ FEnd C) objM ≫
            relativeNerveMap (endToFunNat C).hom := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
        change stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
            SSet.yonedaEquiv.symm (((endToFunNat C).hom.app objM).app d x) =
          (stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
            SSet.yonedaEquiv.symm x) ≫ (endToFunNat C).hom.app objM
        rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
      rw [Category.assoc, hnat]
      dsimp only [freeModLift]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply (isPullback_relativeNerveReindex lmToAssoc (FEnd C)).hom_ext
      · rw [Category.assoc, IsPullback.lift_fst, Category.assoc]
        have hre : relativeNerveFiberInclusion (lmToAssoc ⋙ FEnd C) objM ≫
            relativeNerveReindex lmToAssoc (FEnd C) =
            relativeNerveFiberInclusion (FEnd C) obj1 := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
          exact RelativeNerve.Simplex.ext_value rfl fun _ ↦ HEq.rfl
        erw [hre, IsPullback.lift_fst, ← Category.assoc]
      · rw [Category.assoc, IsPullback.lift_snd, Category.comp_id, Category.assoc]
        have hproj : relativeNerveFiberInclusion (lmToAssoc ⋙ FEnd C) objM ≫
            relativeNerveProjection (lmToAssoc ⋙ FEnd C) =
            stdSimplex.isTerminalObj₀.from _ ≫ ptM := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
        rw [hproj, ← Category.assoc]
        exact (congrArg (· ≫ ptM)
          (stdSimplex.isTerminalObj₀.hom_ext
            (lift1 ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]))).trans (Category.id_comp _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have happ := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ (FFun C C).obj objM ↦
    (projM (@actOnFun C C) (@actOnFun_one C C) (@actOnFun_mul C C) (@actOnFun_nat C C)).app
      (op ⦋0⦌) (SSet.yonedaEquiv f)) hfib
  have hLHS : (forgetFun C C).app (op ⦋0⦌) (freeModFunRaw T) =
      (projM (@actOnFun C C) (@actOnFun_one C C) (@actOnFun_mul C C) (@actOnFun_nat C C)).app
        (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (freeModFunRaw T) ≫ liftM)) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  rw [hLHS, happ, SSet.yonedaEquiv_comp]
  change getLeft ((SSet.yonedaEquiv lift1).1 ⟨(0 : Fin 1)⟩)
      ((SSet.yonedaEquiv lift1).2 ⟨(0 : Fin 1)⟩) = monadEndoVertex C T
  rfl

theorem freeModObj_comp_forgetModObj (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    freeModObj C T ≫ forgetModObj C T =
      (SSet.functionSpaceVertexEquiv C C).symm (monadEndoVertex C T) := by
  dsimp only [freeModObj]
  rw [inducedModFunctor_comp_forgetModObj (freeModFunVertex T)
    (isInducedModFunctor_inducedModFunctor _), fst_freeModFunVertex, forgetFun_freeModFunRaw]

theorem freeModUnitBaseEq (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (SSet.yonedaEquiv (nerveEdge assocUnitMor ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T))).base =
      ComposableArrows.mk₁ assocUnitMor := by
  have hproj : (nerveEdge assocUnitMor ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)) ≫ EndProj C =
      nerveEdge assocUnitMor := by
    rw [Category.assoc, overMap_over, Category.comp_id]
  exact (congrArg SSet.yonedaEquiv hproj).trans (Equiv.apply_symm_apply _ _)

/-- The edge `id_C ⟶ T₀` in `Fun(C, C)` obtained by evaluating `T` on the unit morphism
`assocUnitMor : ⟨0⟩ ⟶ ⟨1⟩`. -/
def freeModUnitEdge (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ (ihom C).obj C :=
  let e := nerveEdge assocUnitMor ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let h1 : (SSet.yonedaEquiv e).base.obj 1 = obj1 :=
    congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) (freeModUnitBaseEq C T)
  (SSet.yonedaEquiv e).value 1 ≫ eqToHom (congrArg (FEnd C).obj h1) ≫ projEnd C

theorem freeModUnitEdge_zero (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    stdSimplex.δ 1 ≫ freeModUnitEdge C T = SSet.const (eOne (op ⦋0⦌)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  dsimp only [freeModUnitEdge]
  let e := nerveEdge assocUnitMor ≫ overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  have hBaseEq : (SSet.yonedaEquiv e).base = ComposableArrows.mk₁ assocUnitMor :=
    freeModUnitBaseEq C T
  have h0 : stdSimplex.δ 1 ≫ (SSet.yonedaEquiv e).value 1 =
      (SSet.yonedaEquiv e).value 0 ≫
        (FEnd C).map ((SSet.yonedaEquiv e).base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) := by
    have hcomp := (SSet.yonedaEquiv e).compatible (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have hpre : stdSimplex.map (RelativeNerve.prefixInclusion
        (show (0 : Fin 2).val ≤ (1 : Fin 2).val by decide)) = stdSimplex.δ 1 := by
      congr 1; apply SimplexCategory.Hom.ext; ext x; fin_cases x; rfl
    rw [hpre] at hcomp
    exact hcomp
  rw [← Category.assoc, h0]
  have hy1 : SSet.yonedaEquiv (((SSet.yonedaEquiv e).value 0 ≫
        (FEnd C).map ((SSet.yonedaEquiv e).base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))) ≫
        eqToHom (congrArg (FEnd C).obj
          (congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) (freeModUnitBaseEq C T))) ≫
        projEnd C) =
      (projEnd C).app (op ⦋0⦌)
        ((eqToHom (congrArg (FEnd C).obj
          (congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) (freeModUnitBaseEq C T)))).app
          (op ⦋0⦌)
          (((FEnd C).map ((SSet.yonedaEquiv e).base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))).app
            (op ⦋0⦌) (SSet.yonedaEquiv ((SSet.yonedaEquiv e).value 0)))) := by
    have ha := SSet.yonedaEquiv_comp
      ((SSet.yonedaEquiv e).value 0 ≫
        (FEnd C).map ((SSet.yonedaEquiv e).base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))))
      (eqToHom (congrArg (FEnd C).obj
        (congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) (freeModUnitBaseEq C T))) ≫
        projEnd C)
    have hb := SSet.yonedaEquiv_comp ((SSet.yonedaEquiv e).value 0)
      ((FEnd C).map ((SSet.yonedaEquiv e).base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))))
    exact ha.trans (by rw [hb]; rfl)
  rw [hy1]
  have hval : ∀ {A B : AssocObj.{u}} (f : A ⟶ B) (hA : A = obj0) (hB : B = obj1)
      (hf : HEq f assocUnitMor) (x : ((FEnd C).obj A) _⦋0⦌),
      (projEnd C).app (op ⦋0⦌) ((eqToHom (congrArg (FEnd C).obj hB)).app (op ⦋0⦌)
        (((FEnd C).map f).app (op ⦋0⦌) x)) = eOne (op ⦋0⦌) := by
    rintro A B f rfl rfl hf x
    obtain rfl : f = assocUnitMor := eq_of_heq hf
    rfl
  exact hval _ (congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 0) hBaseEq)
    (congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) hBaseEq)
    (by
      have hmap : HEq ((SSet.yonedaEquiv e).base.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
          ((ComposableArrows.mk₁ assocUnitMor).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) := by
        rw [hBaseEq]
      exact hmap)
    (SSet.yonedaEquiv ((SSet.yonedaEquiv e).value 0))

theorem freeModUnitEdge_one (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    stdSimplex.δ 0 ≫ freeModUnitEdge C T = SSet.const (monadEndoVertex C T) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  dsimp only [freeModUnitEdge, monadEndoVertex]
  let t : Assoc.{u} ⟶ EndOp C := overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let e : (Δ[1] : SSet.{u}) ⟶ EndOp C := nerveEdge assocUnitMor ≫ t
  let h1 : (SSet.yonedaEquiv e).base.obj 1 = obj1 :=
    congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) (freeModUnitBaseEq C T)
  let lift1 : (Δ[0] : SSet.{u}) ⟶ (FEnd C).obj obj1 :=
    (isPullback_relativeNerveFiber (FEnd C) obj1).lift
      (SSet.const (nerveEquiv.symm obj1) ≫ t) (𝟙 Δ[0])
      (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp])
  rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  congr 1
  suffices hEq : stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
      eqToHom (congrArg (FEnd C).obj h1) = lift1 by
    rw [Category.assoc, hEq]
  apply (isPullback_relativeNerveFiber (FEnd C) obj1).hom_ext
  · rw [IsPullback.lift_fst]
    have hδ0 : stdSimplex.δ 0 ≫ nerveEdge assocUnitMor = SSet.const (nerveEquiv.symm obj1) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      erw [SSet.yonedaEquiv_const]
      exact ComposableArrows.ext₀ rfl
    rw [← hδ0, Category.assoc]
    change (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫ eqToHom (congrArg (FEnd C).obj h1)) ≫
        relativeNerveFiberInclusion (FEnd C) obj1 = stdSimplex.δ 0 ≫ e
    apply SSet.yonedaEquiv.injective
    have hbase : (SSet.yonedaEquiv ((stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
          eqToHom (congrArg (FEnd C).obj h1)) ≫
          relativeNerveFiberInclusion (FEnd C) obj1)).base =
        (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)).base := by
      have hproj : (stdSimplex.δ 0 ≫ e) ≫ EndProj C = SSet.const (nerveEquiv.symm obj1) := by
        rw [Category.assoc]
        have he : e ≫ EndProj C = nerveEdge assocUnitMor := by
          dsimp only [e]; rw [Category.assoc, overMap_over, Category.comp_id]
        rw [he, hδ0]
      have hR := (congrArg SSet.yonedaEquiv hproj).trans (SSet.yonedaEquiv_const _)
      exact hR.symm
    refine RelativeNerve.Simplex.ext_value hbase fun j ↦ ?_
    have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    subst hj
    have hL : HEq ((SSet.yonedaEquiv ((stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
          eqToHom (congrArg (FEnd C).obj h1)) ≫
          relativeNerveFiberInclusion (FEnd C) obj1)).value 0)
        (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫ eqToHom (congrArg (FEnd C).obj h1)) := by
      have h1' : SSet.yonedaEquiv ((stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
            eqToHom (congrArg (FEnd C).obj h1)) ≫
            relativeNerveFiberInclusion (FEnd C) obj1) =
          (relativeNerveFiberInclusion (FEnd C) obj1).app (op ⦋0⦌)
            (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
              eqToHom (congrArg (FEnd C).obj h1))) :=
        SSet.yonedaEquiv_comp _ _
      have h1'' : HEq ((SSet.yonedaEquiv ((stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
            eqToHom (congrArg (FEnd C).obj h1)) ≫
            relativeNerveFiberInclusion (FEnd C) obj1)).value 0)
          (((relativeNerveFiberInclusion (FEnd C) obj1).app (op ⦋0⦌)
            (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1 ≫
              eqToHom (congrArg (FEnd C).obj h1)))).value 0) := by
        rw [h1']
      refine h1''.trans (heq_of_eq ?_)
      change stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_refl 0)) ≫
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
      rw [Equiv.symm_apply_apply]
      have hpre : RelativeNerve.prefixInclusion (Nat.le_refl 0) = 𝟙 ⦋0⦌ := by
        apply SimplexCategory.Hom.ext; ext x
        exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      erw [hpre, CategoryTheory.Functor.map_id stdSimplex ⦋0⦌, Category.id_comp]
    have hsim : SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e) =
        (EndOp C).map (SimplexCategory.δ (n := 0) 0).op (SSet.yonedaEquiv e) :=
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ (n := 0) 0) e).symm
    have hR : HEq ((SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)).value 0)
        (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1) := by
      have hpr : RelativeNerve.prefixRestriction (SimplexCategory.δ (n := 0) 0) 0 =
          SimplexCategory.δ (n := 0) 0 := by
        apply SimplexCategory.Hom.ext; ext x; fin_cases x; rfl
      have hEq : HEq ((SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)).value 0)
          (((EndOp C).map (SimplexCategory.δ (n := 0) 0).op (SSet.yonedaEquiv e)).value 0) := by
        rw [hsim]
      refine hEq.trans ?_
      change HEq (stdSimplex.map (RelativeNerve.prefixRestriction (SimplexCategory.δ (n := 0) 0) 0) ≫
          (SSet.yonedaEquiv e).value 1) _
      rw [hpr]
      exact HEq.rfl
    have hheq : ∀ {X Y : AssocObj.{u}} (hXY : X = Y) (g : (Δ[0] : SSet.{u}) ⟶ (FEnd C).obj X),
        HEq (g ≫ eqToHom (congrArg (FEnd C).obj hXY)) g := by
      rintro X _ rfl g
      rw [eqToHom_refl, Category.comp_id]
    refine hL.trans ?_
    rw [← Category.assoc]
    exact (hheq h1 (stdSimplex.δ 0 ≫ (SSet.yonedaEquiv e).value 1)).trans hR.symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Helper identifying `ι₀` and `ι₁` on `uncurry e` with the two endpoints of an edge `e`
in `Fun(C, C)`. -/
theorem functionSpaceVertexEquiv_symm_eOne (C : SSet.{u}) :
    (SSet.functionSpaceVertexEquiv C C).symm (eOne (C := C) (op ⦋0⦌)) = 𝟙 C := by
  let R : (Δ[0] : SSet.{u}) ⊗ C ⟶ C :=
    (β_ (Δ[0] : SSet.{u}) C).hom ≫ uncurry (SSet.yonedaEquiv.symm (eOne (C := C) (op ⦋0⦌)))
  have htr : HigherAlgebra.Limits.transpose R = SSet.yonedaEquiv.symm (eOne (C := C) (op ⦋0⦌)) := by
    rw [HigherAlgebra.Limits.transpose, SymmetricCategory.symmetry_assoc, curry_uncurry]
  have hval := HigherAlgebra.Limits.functionSpaceVertexEquiv_symm_transpose_app R
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  rw [htr] at hval
  have happ : (SSet.yonedaEquiv.symm (eOne (C := C) (op ⦋0⦌))).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = eOne (C := C) (op ⦋0⦌) := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  rw [happ] at hval
  rw [hval]
  dsimp only [HigherToposTheory.ColimitPreservingBifunctors.sliceRight, R, eOne]
  rw [Equiv.symm_apply_apply, uncurry_curry,
    CartesianMonoidalCategory.braiding_hom_fst, CartesianMonoidalCategory.lift_snd]

private theorem lift_uncurry_eq_functionSpaceVertexEquiv_symm {C D : SSet.{u}}
    (v : ((ihom D).obj C) _⦋0⦌) :
    lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) ≫ uncurry (SSet.yonedaEquiv.symm v) =
      (SSet.functionSpaceVertexEquiv D C).symm v := by
  let R : (Δ[0] : SSet.{u}) ⊗ D ⟶ C :=
    (β_ (Δ[0] : SSet.{u}) D).hom ≫ uncurry (SSet.yonedaEquiv.symm v)
  have htr : HigherAlgebra.Limits.transpose R = SSet.yonedaEquiv.symm v := by
    rw [HigherAlgebra.Limits.transpose, SymmetricCategory.symmetry_assoc, curry_uncurry]
  have hval := HigherAlgebra.Limits.functionSpaceVertexEquiv_symm_transpose_app R
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  rw [htr] at hval
  have happ : (SSet.yonedaEquiv.symm v).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = v := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  rw [happ] at hval
  rw [hval]
  dsimp only [HigherToposTheory.ColimitPreservingBifunctors.sliceRight, R]
  rw [← Category.assoc]
  congr 1

/-- The unit transformation `η'' : 𝟙 C ⟶ F'' ≫ G''` of the free-forgetful adjunction on
`LModObjOfMonad C T`. -/
def freeModUnit (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    AdjunctionUnitTransformation (freeModObj C T) (forgetModObj C T) :=
  simplicialHomotopyOfCylinder (uncurry (freeModUnitEdge C T))
    (by
      have h0 : (ι₀ : C ⟶ C ⊗ Δ[1]) =
          lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫ (C ◁ stdSimplex.δ 1) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, whiskerLeft_snd]
          change SSet.const (stdSimplex.obj₀Equiv.symm 0) =
            stdSimplex.isTerminalObj₀.from C ≫ stdSimplex.δ 1
          rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from C)]
          congr 1
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective
          apply Fin.ext; rfl
      rw [h0, Category.assoc, ← uncurry_natural_left, freeModUnitEdge_zero]
      have hconst : (SSet.const (eOne (C := C) (op ⦋0⦌)) : (Δ[0] : SSet.{u}) ⟶ (ihom C).obj C) =
          SSet.yonedaEquiv.symm (eOne (C := C) (op ⦋0⦌)) := (SSet.yonedaEquiv_symm_zero _).symm
      rw [hconst, lift_uncurry_eq_functionSpaceVertexEquiv_symm, functionSpaceVertexEquiv_symm_eOne])
    (by
      have h1 : (ι₁ : C ⟶ C ⊗ Δ[1]) =
          lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫ (C ◁ stdSimplex.δ 0) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, whiskerLeft_snd]
          change SSet.const (stdSimplex.obj₀Equiv.symm 1) =
            stdSimplex.isTerminalObj₀.from C ≫ stdSimplex.δ 0
          rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from C)]
          congr 1
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective
          apply Fin.ext; rfl
      rw [h1, Category.assoc, ← uncurry_natural_left, freeModUnitEdge_one,
        freeModObj_comp_forgetModObj]
      have hconst : (SSet.const (monadEndoVertex C T) : (Δ[0] : SSet.{u}) ⟶ (ihom C).obj C) =
          SSet.yonedaEquiv.symm (monadEndoVertex C T) := (SSet.yonedaEquiv_symm_zero _).symm
      rw [hconst, lift_uncurry_eq_functionSpaceVertexEquiv_symm])

/-! ### Part 2: Strict bar operators (`cutPullback`, `barNegInfFunctor`, `barOp`, `barCollapse`) -/

/-- Inclusion functor `Δ_+ ⥤ Δ_{-∞}` sending `[-1] ↦ ⟨0⟩` and `[n] ↦ ⟨n + 1⟩`. -/
def augToNegInf : AugmentedSimplexCategory ⥤ NegInfSimplexCategory where
  obj
    | .star => ⟨0⟩
    | .of n => ⟨n.len + 1⟩
  map {a b} f :=
    match a, b, f with
    | .star, _, _ => ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩, rfl⟩
    | .of _, .star, f => (WithInitial.false_of_to_star f).elim
    | .of _, .of _, f => NegInfSimplexCategory.inclusion.map (WithInitial.down f)
  map_id a := by
    cases a with
    | star =>
      apply Subtype.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
    | of n =>
      exact NegInfSimplexCategory.inclusion.map_id n
  map_comp {a b c} f g := by
    cases a with
    | star =>
      apply Subtype.ext; apply OrderHom.ext; funext i; fin_cases i
      change (0 : Fin _) = _
      exact (match b, c, g with
        | .star, _, _ => rfl
        | .of _, .star, g => (WithInitial.false_of_to_star g).elim
        | .of _, .of _, _ => rfl)
    | of n =>
      cases b with
      | star => exact (WithInitial.false_of_to_star f).elim
      | of m =>
        cases c with
        | star => exact (WithInitial.false_of_to_star g).elim
        | of k =>
          exact NegInfSimplexCategory.inclusion.map_comp (WithInitial.down f) (WithInitial.down g)

theorem augToNegInf_succ_ne_zero {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    (i : Fin (augToNegInf.obj a).size) :
    (augToNegInf.map f).1 i.succ ≠ 0 := by
  cases a with
  | star => exact i.elim0
  | of n =>
    cases b with
    | star => exact (WithInitial.false_of_to_star f).elim
    | of m =>
      exact Fin.succ_ne_zero _

/-- Cyclic shift bijection `Fin (1 + k) ≃ Fin (k + 1)` putting `Fin.last k` at index `0` and
`q : Fin k` at index `q + 1`. -/
def barShiftEquiv (k : ℕ) : Fin (1 + k) ≃ Fin (k + 1) where
  toFun p :=
    if h : p.val = 0 then Fin.last k
    else ⟨p.val - 1, by omega⟩
  invFun c :=
    if h : c = Fin.last k then ⟨0, by omega⟩
    else ⟨c.val + 1, by have := c.isLt; have : c.val ≠ k := fun he ↦ h (Fin.ext he); omega⟩
  left_inv p := by
    by_cases h : p.val = 0
    · simp [h, Fin.ext_iff]
    · have hne : (⟨p.val - 1, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := by
        intro he; have := congrArg Fin.val he; dsimp at this; omega
      simp [h, hne, Fin.ext_iff]; omega
  right_inv c := by
    dsimp only
    by_cases h : c = Fin.last k
    · rw [dite_eq_left h, dite_eq_left rfl, h]
    · have hne : c.val + 1 ≠ 0 := Nat.succ_ne_zero _
      rw [dite_eq_right h, dite_eq_right hne]
      apply Fin.ext; dsimp only; omega

theorem barShiftEquiv_zero (k : ℕ) (p : Fin (1 + k)) (hp : p.val = 0) :
    barShiftEquiv k p = Fin.last k := by
  change (if h : p.val = 0 then Fin.last k else _) = Fin.last k
  rw [dite_eq_left hp]

theorem barShiftEquiv_symm_last (k : ℕ) :
    ((barShiftEquiv k).symm (Fin.last k)).val = 0 := by
  change (if h : Fin.last k = Fin.last k then (⟨0, by omega⟩ : Fin (1 + k)) else _).val = 0
  rw [dite_eq_left rfl]

theorem barShiftEquiv_symm_ne_zero (k : ℕ) (c : Fin (k + 1)) (hc : c ≠ Fin.last k) :
    ((barShiftEquiv k).symm c).val ≠ 0 := by
  change (if h : c = Fin.last k then (⟨0, by omega⟩ : Fin (1 + k)) else _).val ≠ 0
  rw [dite_eq_right hc]
  exact Nat.succ_ne_zero _

private theorem filter_finRange_getLast_eq_last {k : ℕ} (p : Fin (k + 1) → Bool)
    (hp : p (Fin.last k) = true) :
    ∃ hne : ((List.finRange (k + 1)).filter p) ≠ [],
      ((List.finRange (k + 1)).filter p).getLast hne = Fin.last k := by
  set L := (List.finRange (k + 1)).filter p
  have hmem : Fin.last k ∈ L := List.mem_filter.2 ⟨List.mem_finRange _, hp⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hmem
  refine ⟨hne, le_antisymm (Fin.le_last _) ?_⟩
  have hpw : L.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  by_contra hlt
  have hlt' : L.getLast hne < Fin.last k := not_le.1 hlt
  let idx := L.idxOf (Fin.last k)
  have hidx : idx < L.length := List.idxOf_lt_length_of_mem hmem
  have hget : L[idx]'hidx = Fin.last k := List.getElem_idxOf hidx
  rcases lt_or_eq_of_le (Nat.le_pred_of_lt hidx) with hlti | heqi
  · have hlt2 := List.pairwise_iff_getElem.1 hpw idx (L.length - 1) hidx
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) hlti
    rw [hget, ← List.getLast_eq_getElem hne] at hlt2
    exact absurd (lt_trans hlt2 hlt') (lt_irrefl _)
  · have heq : L[idx]'hidx = L.getLast hne := by
      rw [List.getLast_eq_getElem hne]; congr 1
    rw [hget] at heq
    exact absurd (heq ▸ hlt') (lt_irrefl _)

/-- Object of `barNegInfFunctor` at `k : Δ_{-∞}ᵒᵖ`. -/
abbrev barNegInfObj (k : NegInfSimplexCategoryᵒᵖ) : LMObj.{u} :=
  ⟨FinitePointed.obj (1 + k.unop.size), fun p ↦ decide (p.down.val = 0)⟩

/-- The strict functor `barNegInfFunctor : Δ_{-∞}ᵒᵖ ⥤ LM⊗` sending `k` to `(⟨1 + k⟩, {0})`
(with module slot at `0` = `Fin.last k`, algebra slots at `1..k` = `0..k-1`, ordered by
`barShiftEquiv`). -/
def barNegInfFunctor : NegInfSimplexCategoryᵒᵖ ⥤ LMObj.{u} where
  obj := barNegInfObj
  map {b a} f :=
    let g := f.unop
    let toF : Option (ULift.{u} (Fin (1 + b.unop.size))) →
        Option (ULift.{u} (Fin (1 + a.unop.size))) :=
      Option.map fun p ↦ ULift.up ((barShiftEquiv a.unop.size).symm
        (cutPullback g.1 g.2 (barShiftEquiv b.unop.size p.down)))
    let fib (d : ULift.{u} (Fin (1 + a.unop.size))) :
        List (ULift.{u} (Fin (1 + b.unop.size))) :=
      ((List.finRange (b.unop.size + 1)).filter
        (fun c ↦ decide (cutPullback g.1 g.2 c = barShiftEquiv a.unop.size d.down))).map
        (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c))
    ⟨⟨(⟨toF, rfl⟩, fib),
      ⟨fun d ↦ ((List.nodup_finRange _).filter _).map (fun c₁ c₂ h ↦
          (barShiftEquiv b.unop.size).symm.injective (congrArg ULift.down h)),
       fun d p ↦ by
        simp only [fib, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, toF, Option.map_some, Option.some.injEq]
        constructor
        · rintro ⟨c, hc, rfl⟩
          exact congrArg ULift.up (by simp [hc])
        · intro hp
          refine ⟨barShiftEquiv b.unop.size p.down, ?_, by simp⟩
          have := congrArg (fun x ↦ barShiftEquiv a.unop.size x.down) hp
          simpa using this⟩⟩,
     ⟨fun p d hp hpd ↦ by
        simp only [decide_eq_true_eq] at hp ⊢
        simp only [toF, Option.map_some, Option.some.injEq] at hpd
        rw [barShiftEquiv_zero _ _ hp, cutPullback_last] at hpd
        have hd : d.down = (barShiftEquiv a.unop.size).symm (Fin.last a.unop.size) :=
          (congrArg ULift.down hpd).symm
        rw [hd, barShiftEquiv_symm_last],
      fun d hd ↦ by
        simp only [decide_eq_true_eq] at hd
        have hd' : barShiftEquiv a.unop.size d.down = Fin.last a.unop.size :=
          barShiftEquiv_zero _ _ hd
        let P : Fin (b.unop.size + 1) → Bool :=
          fun c ↦ decide (cutPullback g.1 g.2 c = Fin.last a.unop.size)
        obtain ⟨hL_ne, hgetLast⟩ := filter_finRange_getLast_eq_last P
          (by simp [P, cutPullback_last])
        refine ⟨((List.finRange (b.unop.size + 1)).filter P).dropLast.map
            (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c)),
          ULift.up ((barShiftEquiv b.unop.size).symm (Fin.last b.unop.size)), ?_, ?_, ?_⟩
        · have hfib : fib d = ((List.finRange (b.unop.size + 1)).filter P).map
              (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c)) := by
            dsimp only [fib, P]; rw [hd']
          change fib d = _
          rw [hfib]
          conv_lhs => rw [← List.dropLast_append_getLast hL_ne, hgetLast]
          rw [List.map_append, List.map_singleton]
        · intro i hi
          rw [List.mem_map] at hi
          obtain ⟨c, hc, rfl⟩ := hi
          have hne : c ≠ Fin.last b.unop.size := by
            intro hceq
            have hnd : ((List.finRange (b.unop.size + 1)).filter P).Nodup :=
              (List.nodup_finRange _).filter _
            rw [← List.dropLast_append_getLast hL_ne, hgetLast, List.nodup_append] at hnd
            exact hnd.2.2 c hc (Fin.last b.unop.size) (List.mem_singleton_self _) hceq
          change decide (((barShiftEquiv b.unop.size).symm c).val = 0) = false
          exact decide_eq_false (barShiftEquiv_symm_ne_zero _ _ hne)
        · change decide (((barShiftEquiv b.unop.size).symm (Fin.last b.unop.size)).val = 0) = true
          exact decide_eq_true (barShiftEquiv_symm_last _)⟩⟩
  map_id k := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none => rfl
      | some p =>
        change some (ULift.up ((barShiftEquiv k.unop.size).symm
          (cutPullback OrderHom.id rfl (barShiftEquiv k.unop.size p.down)))) = some p
        simp [cutPullback_id]
    · funext d
      change ((List.finRange (k.unop.size + 1)).filter
        (fun c ↦ decide (cutPullback OrderHom.id rfl c = barShiftEquiv k.unop.size d.down))).map
        (fun c ↦ ULift.up ((barShiftEquiv k.unop.size).symm c)) = [d]
      have hnd : ((List.finRange (k.unop.size + 1)).filter
          (fun c ↦ decide (cutPullback OrderHom.id rfl c = barShiftEquiv k.unop.size d.down))).Nodup :=
        (List.nodup_finRange _).filter _
      have hfilt : (List.finRange (k.unop.size + 1)).filter
          (fun c ↦ decide (cutPullback OrderHom.id rfl c = barShiftEquiv k.unop.size d.down)) =
          [barShiftEquiv k.unop.size d.down] :=
        List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hnd
          (List.nodup_singleton _)).2 fun c ↦ by simp [cutPullback_id])
      rw [hfilt]; simp
  map_comp {c b a} g f := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none => rfl
      | some p =>
        change some (ULift.up ((barShiftEquiv a.unop.size).symm
          (cutPullback (g.unop.1.comp f.unop.1) _ (barShiftEquiv c.unop.size p.down)))) =
          some (ULift.up ((barShiftEquiv a.unop.size).symm
            (cutPullback f.unop.1 f.unop.2 (barShiftEquiv b.unop.size
              ((barShiftEquiv b.unop.size).symm
                (cutPullback g.unop.1 g.unop.2 (barShiftEquiv c.unop.size p.down)))))))
        rw [Equiv.apply_symm_apply, cutPullback_comp]
    · funext d
      change ((List.finRange (c.unop.size + 1)).filter
          (fun x ↦ decide (cutPullback (g.unop.1.comp f.unop.1) _ x =
            barShiftEquiv a.unop.size d.down))).map
          (fun x ↦ ULift.up ((barShiftEquiv c.unop.size).symm x)) =
        (((List.finRange (b.unop.size + 1)).filter
            (fun y ↦ decide (cutPullback f.unop.1 f.unop.2 y =
              barShiftEquiv a.unop.size d.down))).map
            (fun y ↦ ULift.up ((barShiftEquiv b.unop.size).symm y))).flatMap
          (fun y ↦ ((List.finRange (c.unop.size + 1)).filter
            (fun x ↦ decide (cutPullback g.unop.1 g.unop.2 x =
              barShiftEquiv b.unop.size y.down))).map
            (fun x ↦ ULift.up ((barShiftEquiv c.unop.size).symm x)))
      rw [List.flatMap_map]
      simp only [Equiv.apply_symm_apply]
      have hfm :
          (((List.finRange (b.unop.size + 1)).filter
              (fun y ↦ decide (cutPullback f.unop.1 f.unop.2 y = barShiftEquiv a.unop.size d.down))).flatMap
            (fun y ↦ (List.finRange (c.unop.size + 1)).filter
              (fun x ↦ decide (cutPullback g.unop.1 g.unop.2 x = y)))).map
            (fun x ↦ ULift.up ((barShiftEquiv c.unop.size).symm x)) =
          ((List.finRange (b.unop.size + 1)).filter
              (fun y ↦ decide (cutPullback f.unop.1 f.unop.2 y = barShiftEquiv a.unop.size d.down))).flatMap
            (fun y ↦ ((List.finRange (c.unop.size + 1)).filter
              (fun x ↦ decide (cutPullback g.unop.1 g.unop.2 x = y))).map
              (fun x ↦ ULift.up ((barShiftEquiv c.unop.size).symm x))) :=
        List.map_flatMap
      rw [← hfm, filter_finRange_flatMap_monotone (cutPullback g.unop.1 g.unop.2)
          (cutPullback f.unop.1 f.unop.2) (cutPullback_monotone g.unop.1 g.unop.2)]
      congr 1
      apply List.filter_congr
      intro x _
      rw [cutPullback_comp]

/-- Component of `barNegInfCollapse` at `k : Δ_{-∞}ᵒᵖ`. -/
def barNegInfCollapseApp (k : NegInfSimplexCategoryᵒᵖ) :
    barNegInfObj.{u} k ⟶ objM.{u} :=
  ⟨⟨(⟨Option.map (fun _ ↦ ULift.up (0 : Fin 1)), rfl⟩,
     fun _ ↦ (List.finRange (k.unop.size + 1)).map
       (fun c ↦ ULift.up ((barShiftEquiv k.unop.size).symm c))),
    ⟨fun _ ↦ (List.nodup_finRange _).map (fun c₁ c₂ h ↦
        (barShiftEquiv k.unop.size).symm.injective (congrArg ULift.down h)),
     fun j p ↦ by
      have hj : j = ULift.up (0 : Fin 1) := ULift.ext (Subsingleton.elim (α := Fin 1) _ _)
      subst hj
      simp only [List.mem_map, List.mem_finRange, true_and, Option.map_some, iff_true]
      exact ⟨barShiftEquiv k.unop.size p.down, ULift.ext (Equiv.symm_apply_apply _ _)⟩⟩⟩,
   ⟨fun _ _ _ _ ↦ rfl, fun j _ ↦ by
    have hne : List.finRange (k.unop.size + 1) ≠ [] := by
      simp [List.finRange_succ]
    have hlast : (List.finRange (k.unop.size + 1)).getLast hne = Fin.last k.unop.size := by
      rw [List.getLast_eq_getElem hne]
      simp [Fin.last]
    refine ⟨(List.finRange (k.unop.size + 1)).dropLast.map
        (fun c ↦ ULift.up ((barShiftEquiv k.unop.size).symm c)),
      ULift.up ((barShiftEquiv k.unop.size).symm (Fin.last k.unop.size)), ?_, ?_, ?_⟩
    · change (List.finRange (k.unop.size + 1)).map
        (fun c ↦ ULift.up ((barShiftEquiv k.unop.size).symm c)) = _
      conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
      rw [List.map_append, List.map_singleton]
    · intro i hi
      rw [List.mem_map] at hi
      obtain ⟨c, hc, rfl⟩ := hi
      have hne' : c ≠ Fin.last k.unop.size := by
        intro heq
        have hnd : (List.finRange (k.unop.size + 1)).Nodup := List.nodup_finRange _
        rw [← List.dropLast_append_getLast hne, hlast, List.nodup_append] at hnd
        exact hnd.2.2 c hc (Fin.last k.unop.size) (List.mem_singleton_self _) heq
      change decide (((barShiftEquiv k.unop.size).symm c).val = 0) = false
      exact decide_eq_false (barShiftEquiv_symm_ne_zero _ _ hne')
    · change decide (((barShiftEquiv k.unop.size).symm (Fin.last k.unop.size)).val = 0) = true
      exact decide_eq_true (barShiftEquiv_symm_last _)⟩⟩

/-- The strict collapse natural transformation `barNegInfFunctor ⟶ const objM`. -/
def barNegInfCollapse : barNegInfFunctor.{u} ⟶ (Functor.const _).obj objM.{u} where
  app := barNegInfCollapseApp
  naturality {b a} f := by
    rw [Functor.const_obj_map]
    erw [Category.comp_id]
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x; cases x <;> rfl
    · funext j
      change (((List.finRange (a.unop.size + 1)).map
            (fun d ↦ ULift.up ((barShiftEquiv a.unop.size).symm d))).flatMap
          (fun d ↦ ((List.finRange (b.unop.size + 1)).filter
            (fun c ↦ decide (cutPullback f.unop.1 f.unop.2 c =
              barShiftEquiv a.unop.size d.down))).map
            (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c)))) =
        (List.finRange (b.unop.size + 1)).map (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c))
      rw [List.flatMap_map]
      simp only [Equiv.apply_symm_apply]
      have hfm :
          ((List.finRange (a.unop.size + 1)).flatMap
            (fun d ↦ (List.finRange (b.unop.size + 1)).filter
              (fun c ↦ decide (cutPullback f.unop.1 f.unop.2 c = d)))).map
            (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c)) =
          (List.finRange (a.unop.size + 1)).flatMap
            (fun d ↦ ((List.finRange (b.unop.size + 1)).filter
              (fun c ↦ decide (cutPullback f.unop.1 f.unop.2 c = d))).map
              (fun c ↦ ULift.up ((barShiftEquiv b.unop.size).symm c))) :=
        List.map_flatMap
      rw [← hfm]
      have hflat := filter_finRange_flatMap_monotone (n := 0) (cutPullback f.unop.1 f.unop.2)
        (fun _ ↦ (0 : Fin 1)) (cutPullback_monotone f.unop.1 f.unop.2) 0
      simp only [decide_true, List.filter_true] at hflat
      rw [hflat]

/-! ### The general bar operator `barOp : (AsSmall Δ_+)ᵒᵖ × LM⊗ ⥤ LM⊗` -/

/-- The list of module-colored indices of an object `X ∈ LM⊗`. -/
def mSlots (X : LMObj.{u}) : List (Fin X.base.arity) :=
  (List.finRange X.base.arity).filter fun i ↦ X.isModule ⟨i⟩

theorem mSlots_nodup (X : LMObj.{u}) : (mSlots X).Nodup :=
  (List.nodup_finRange _).filter _

theorem mem_mSlots_iff (X : LMObj.{u}) (i : Fin X.base.arity) :
    i ∈ mSlots X ↔ X.isModule ⟨i⟩ = true := by
  simp [mSlots]

/-- The number of module-colored indices of `X`. -/
def mCount (X : LMObj.{u}) : ℕ := (mSlots X).length

/-- The arity of `barOp.obj (I, X)` when `k = size I`: original slots first, then `k` extra
algebra slots per module slot. Note `barArity 0 X = X.base.arity` definitionally! -/
def barArity (k : ℕ) (X : LMObj.{u}) : ℕ := X.base.arity + mCount X * k

/-- Conceptual index type of `barOp.obj (I, X)`. -/
abbrev BarIdx (k : ℕ) (X : LMObj.{u}) : Type :=
  { p : Fin X.base.arity × Fin (k + 1) // X.isModule ⟨p.1⟩ = false → p.2 = Fin.last k }

/-- Explicit bijection `Fin (barArity k X) ≃ BarIdx k X` preserving original indices `0 .. n-1`
at `(i, Fin.last k)`. -/
def barDecode (k : ℕ) (X : LMObj.{u}) : Fin (barArity k X) ≃ BarIdx k X where
  toFun p :=
    if h : p.val < X.base.arity then
      ⟨(⟨p.val, h⟩, Fin.last k), fun _ ↦ rfl⟩
    else
      have hlt : p.val - X.base.arity < mCount X * k := by
        have := p.isLt; dsimp only [barArity] at this; omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hlt
        · exact hk
      have hr : (p.val - X.base.arity) / k < (mSlots X).length :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      let i : Fin X.base.arity := (mSlots X)[(p.val - X.base.arity) / k]'hr
      have hi : X.isModule ⟨i⟩ = true := (mem_mSlots_iff X i).1 (List.getElem_mem hr)
      ⟨(i, ⟨(p.val - X.base.arity) % k, Nat.lt_succ_of_lt (Nat.mod_lt _ hk)⟩),
        fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩
  invFun q :=
    if h : q.1.2 = Fin.last k then
      ⟨q.1.1.val, Nat.lt_of_lt_of_le q.1.1.isLt (Nat.le_add_right _ _)⟩
    else
      have hm : X.isModule ⟨q.1.1⟩ = true := by
        cases hx : X.isModule ⟨q.1.1⟩ with
        | true => rfl
        | false => exact absurd (q.2 hx) h
      have hmem : q.1.1 ∈ mSlots X := (mem_mSlots_iff X q.1.1).2 hm
      let r := (mSlots X).idxOf q.1.1
      have hr : r < mCount X := List.idxOf_lt_length_of_mem hmem
      have hq : q.1.2.val < k := by
        have := q.1.2.isLt
        have hne : q.1.2.val ≠ k := fun he ↦ h (Fin.ext he)
        omega
      ⟨X.base.arity + r * k + q.1.2.val, by
        dsimp only [barArity]
        have h1 : (r + 1) * k ≤ mCount X * k := Nat.mul_le_mul_right k hr
        have h2 : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
        omega⟩
  left_inv p := by
    by_cases h : p.val < X.base.arity
    · simp [h]
    · have hlt : p.val - X.base.arity < mCount X * k := by
        have := p.isLt; dsimp only [barArity] at this; omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hlt
        · exact hk
      have hr : (p.val - X.base.arity) / k < (mSlots X).length :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hmod : (p.val - X.base.arity) % k < k := Nat.mod_lt _ hk
      have hne : (⟨(p.val - X.base.arity) % k, Nat.lt_succ_of_lt hmod⟩ : Fin (k + 1)) ≠
          Fin.last k := by
        intro he; have := congrArg Fin.val he; dsimp at this; omega
      simp only [h, ↓reduceDIte, hne, Fin.ext_iff]
      rw [List.Nodup.idxOf_getElem (mSlots_nodup X) _ hr]
      have hdm := Nat.div_add_mod (p.val - X.base.arity) k
      rw [Nat.mul_comm] at hdm
      omega
  right_inv q := by
    rcases q with ⟨⟨i, c⟩, hc⟩
    by_cases h : c = Fin.last k
    · subst h
      simp [i.isLt]
    · have hm : X.isModule ⟨i⟩ = true := by
        cases hx : X.isModule ⟨i⟩ with
        | true => rfl
        | false => exact absurd (hc hx) h
      have hmem : i ∈ mSlots X := (mem_mSlots_iff X i).2 hm
      have hq : c.val < k := by
        have := c.isLt
        have hne : c.val ≠ k := fun he ↦ h (Fin.ext he)
        omega
      have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
      have hnot : ¬ (X.base.arity + (mSlots X).idxOf i * k + c.val < X.base.arity) := by omega
      simp only [h, ↓reduceDIte, hnot]
      apply Subtype.ext; apply Prod.ext
      · have hsub : X.base.arity + (mSlots X).idxOf i * k + c.val - X.base.arity =
            (mSlots X).idxOf i * k + c.val := by omega
        have hdiv : ((mSlots X).idxOf i * k + c.val) / k = (mSlots X).idxOf i := by
          rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hq, Nat.add_zero]
        simp only [hsub, hdiv, List.getElem_idxOf]
      · apply Fin.ext
        have hsub : X.base.arity + (mSlots X).idxOf i * k + c.val - X.base.arity =
            (mSlots X).idxOf i * k + c.val := by omega
        simp only [hsub]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]

theorem barDecode_lt (k : ℕ) (X : LMObj.{u}) (p : Fin (barArity k X))
    (hp : p.val < X.base.arity) :
    barDecode k X p = ⟨(⟨p.val, hp⟩, Fin.last k), fun _ ↦ rfl⟩ := by
  unfold barDecode; simp [hp]

theorem barDecode_ge (k : ℕ) (X : LMObj.{u}) (p : Fin (barArity k X))
    (hnot : ¬ p.val < X.base.arity) :
    (barDecode k X p).1.2.val = (p.val - X.base.arity) % k := by
  unfold barDecode; simp [hnot]

theorem barDecode_symm_last (k : ℕ) (X : LMObj.{u}) (q : BarIdx k X)
    (hq : q.1.2 = Fin.last k) :
    ((barDecode k X).symm q).val = q.1.1.val := by
  unfold barDecode; simp [hq]

theorem barDecode_symm_ne_last (k : ℕ) (X : LMObj.{u}) (q : BarIdx k X)
    (hq : q.1.2 ≠ Fin.last k) :
    ((barDecode k X).symm q).val = X.base.arity + (mSlots X).idxOf q.1.1 * k + q.1.2.val := by
  unfold barDecode; simp [hq]

theorem barDecode_zero (X : LMObj.{u}) (p : Fin (barArity 0 X)) :
    barDecode 0 X p = ⟨(p, 0), fun _ ↦ rfl⟩ := by
  rw [barDecode_lt 0 X p p.isLt]
  exact Subtype.ext (Prod.ext (Fin.ext rfl) rfl)

theorem barDecode_symm_zero (X : LMObj.{u}) (q : BarIdx 0 X) :
    (barDecode 0 X).symm q = q.1.1 := by
  have hq : q.1.2 = Fin.last 0 := Subsingleton.elim (α := Fin 1) q.1.2 (Fin.last 0)
  exact Fin.ext (barDecode_symm_last 0 X q hq)

/-- Pointed map on `BarIdx` for `barOp`. -/
def barIdxToFun {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    {X Y : LMObj.{u}} (φ : X ⟶ Y) :
    Option (BarIdx (augToNegInf.obj b).size X) → Option (BarIdx (augToNegInf.obj a).size Y) :=
  fun x ↦
    match x with
    | none => none
    | some ⟨(i, c), _⟩ =>
      match φ.1.1.1.toFun (some ⟨i⟩) with
      | none => none
      | some j =>
        if hj : Y.isModule j = true then
          if X.isModule ⟨i⟩ = true then
            some ⟨(j.down, cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c),
              fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩
          else
            some ⟨(j.down, 0), fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩
        else
          some ⟨(j.down, Fin.last (augToNegInf.obj a).size), fun _ ↦ rfl⟩

/-- Fiber list on `BarIdx` for `barOp`. -/
def barIdxFiber {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    {X Y : LMObj.{u}} (φ : X ⟶ Y)
    (q : BarIdx (augToNegInf.obj a).size Y) :
    List (BarIdx (augToNegInf.obj b).size X) :=
  if Y.isModule ⟨q.1.1⟩ = true then
    (φ.1.1.2 ⟨q.1.1⟩).flatMap fun i ↦
      if hi : X.isModule i = true then
        ((List.finRange ((augToNegInf.obj b).size + 1)).filter
          (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = q.1.2))).map
          fun c ↦ ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩
      else if q.1.2 = 0 then
        [⟨(i.down, Fin.last (augToNegInf.obj b).size), fun _ ↦ rfl⟩]
      else
        []
  else
    (φ.1.1.2 ⟨q.1.1⟩).map fun i ↦ ⟨(i.down, Fin.last (augToNegInf.obj b).size), fun _ ↦ rfl⟩

private theorem flatMap_barIdx_false {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    {X : LMObj.{u}} (es : List (ULift.{u} (Fin X.base.arity)))
    (hes : ∀ i ∈ es, X.isModule i = false) (d : Fin ((augToNegInf.obj a).size + 1)) :
    es.flatMap (fun i ↦
        if hi : X.isModule i = true then
          ((List.finRange ((augToNegInf.obj b).size + 1)).filter
            (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = d))).map
            fun c ↦ ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩
        else if d = 0 then
          [⟨(i.down, Fin.last (augToNegInf.obj b).size), fun _ ↦ rfl⟩]
        else []) =
      if d = 0 then
        es.map fun i ↦ (⟨(i.down, Fin.last (augToNegInf.obj b).size), fun _ ↦ rfl⟩ :
          BarIdx (augToNegInf.obj b).size X)
      else [] := by
  induction es with
  | nil => split_ifs <;> rfl
  | cons u t ih =>
    have hu : X.isModule u = false := hes u List.mem_cons_self
    have ht : ∀ i ∈ t, X.isModule i = false := fun i hi ↦ hes i (List.mem_cons_of_mem _ hi)
    rw [List.flatMap_cons, dite_eq_right (by rw [hu]; decide), ih ht]
    by_cases hd : d = 0
    · simp [hd]
    · simp [hd]

theorem barIdxFiber_nodup {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    {X Y : LMObj.{u}} (φ : X ⟶ Y) (q : BarIdx (augToNegInf.obj a).size Y) :
    (barIdxFiber f φ q).Nodup := by
  dsimp only [barIdxFiber]
  by_cases hj : Y.isModule ⟨q.1.1⟩ = true
  · rw [ite_eq_left hj, List.nodup_flatMap]
    refine ⟨fun i _ ↦ ?_, (φ.1.2.1 ⟨q.1.1⟩).imp fun {i₁ i₂} hne x hx₁ hx₂ ↦ ?_⟩
    · by_cases hi : X.isModule i = true
      · rw [dite_eq_left hi]
        exact ((List.nodup_finRange _).filter _).map fun c₁ c₂ h ↦
          congrArg (fun z : BarIdx _ _ ↦ z.1.2) h
      · rw [dite_eq_right hi]
        by_cases h0 : q.1.2 = 0
        · rw [ite_eq_left h0]; exact List.nodup_singleton _
        · rw [ite_eq_right h0]; exact List.nodup_nil
    · have hget (i : ULift.{u} (Fin X.base.arity))
          (hx : x ∈ (if hi : X.isModule i = true then
            ((List.finRange ((augToNegInf.obj b).size + 1)).filter
              (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = q.1.2))).map
              fun c ↦ ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩
            else if q.1.2 = 0 then
              [⟨(i.down, Fin.last (augToNegInf.obj b).size), fun _ ↦ rfl⟩]
            else [])) : x.1.1 = i.down := by
        by_cases hi : X.isModule i = true
        · rw [dite_eq_left hi, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
        · rw [dite_eq_right hi] at hx
          by_cases h0 : q.1.2 = 0
          · rw [ite_eq_left h0, List.mem_singleton] at hx; subst hx; rfl
          · rw [ite_eq_right h0] at hx; cases hx
      exact hne (ULift.ext ((hget i₁ hx₁).symm.trans (hget i₂ hx₂)))
  · rw [ite_eq_right hj]
    exact (φ.1.2.1 ⟨q.1.1⟩).map fun i₁ i₂ h ↦ ULift.ext (congrArg (fun z : BarIdx _ _ ↦ z.1.1) h)

theorem mem_barIdxFiber_iff {a b : AugmentedSimplexCategory} (f : a ⟶ b)
    {X Y : LMObj.{u}} (φ : X ⟶ Y) (q : BarIdx (augToNegInf.obj a).size Y)
    (p : BarIdx (augToNegInf.obj b).size X) :
    p ∈ barIdxFiber f φ q ↔ barIdxToFun f φ (some p) = some q := by
  rcases p with ⟨⟨i, c⟩, hc⟩
  rcases q with ⟨⟨j, d⟩, hd⟩
  dsimp only [barIdxFiber, barIdxToFun]
  by_cases hj : Y.isModule ⟨j⟩ = true
  · rw [ite_eq_left hj, List.mem_flatMap]
    constructor
    · rintro ⟨i', hi', hmem⟩
      have hφ : φ.1.1.1.toFun (some i') = some ⟨j⟩ := (φ.1.2.2 ⟨j⟩ i').1 hi'
      by_cases hi0 : X.isModule i' = true
      · rw [dite_eq_left hi0, List.mem_map] at hmem
        obtain ⟨c', hc', hEq⟩ := hmem
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc'
        have hiEq : i'.down = i := congrArg (fun z : BarIdx _ _ ↦ z.1.1) hEq
        have hcEq : c' = c := congrArg (fun z : BarIdx _ _ ↦ z.1.2) hEq
        subst hcEq
        have hi'Eq : i' = ⟨i⟩ := ULift.ext hiEq
        subst hi'Eq
        simp [hφ, hj, hi0, hc']
      · rw [dite_eq_right hi0] at hmem
        by_cases hd0 : d = 0
        · rw [ite_eq_left hd0, List.mem_singleton] at hmem
          have hiEq : i = i'.down := congrArg (fun z : BarIdx _ _ ↦ z.1.1) hmem
          have hi'Eq : i' = ⟨i⟩ := ULift.ext hiEq.symm
          subst hi'Eq
          simp [hφ, hj, hi0, hd0]
        · rw [ite_eq_right hd0] at hmem; cases hmem
    · intro hEq
      cases hφ : φ.1.1.1.toFun (some ⟨i⟩) with
      | none => simp [hφ] at hEq
      | some j' =>
        simp only [hφ] at hEq
        by_cases hj' : Y.isModule j' = true
        · rw [dite_eq_left hj'] at hEq
          by_cases hi : X.isModule ⟨i⟩ = true
          · rw [ite_eq_left hi] at hEq
            simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hEq
            obtain ⟨hjEq, hcd⟩ := hEq
            have hj'Eq : j' = ⟨j⟩ := ULift.ext hjEq
            subst hj'Eq
            refine ⟨⟨i⟩, (φ.1.2.2 ⟨j⟩ ⟨i⟩).2 hφ, ?_⟩
            rw [dite_eq_left hi, List.mem_map]
            exact ⟨c, List.mem_filter.2 ⟨List.mem_finRange c, decide_eq_true hcd⟩, rfl⟩
          · rw [ite_eq_right hi] at hEq
            simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hEq
            obtain ⟨hjEq, hd0⟩ := hEq
            have hj'Eq : j' = ⟨j⟩ := ULift.ext hjEq
            subst hj'Eq
            have hc' : c = Fin.last _ := hc (Bool.eq_false_iff.2 hi)
            refine ⟨⟨i⟩, (φ.1.2.2 ⟨j⟩ ⟨i⟩).2 hφ, ?_⟩
            rw [dite_eq_right hi, ite_eq_left hd0.symm, List.mem_singleton]
            exact Subtype.ext (Prod.ext rfl hc')
        · rw [dite_eq_right hj'] at hEq
          simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hEq
          have hj'Eq : j' = ⟨j⟩ := ULift.ext hEq.1
          subst hj'Eq
          exact absurd hj hj'
  · rw [ite_eq_right hj, List.mem_map]
    have hYfalse : Y.isModule ⟨j⟩ = false := Bool.eq_false_iff.2 hj
    have hdlast : d = Fin.last _ := hd hYfalse
    constructor
    · rintro ⟨i', hi', hEq⟩
      have hiEq : i'.down = i := congrArg (fun z : BarIdx _ _ ↦ z.1.1) hEq
      have hi'Eq : i' = ⟨i⟩ := ULift.ext hiEq
      subst hi'Eq
      have hφ : φ.1.1.1.toFun (some ⟨i⟩) = some ⟨j⟩ := (φ.1.2.2 ⟨j⟩ ⟨i⟩).1 hi'
      simp [hφ, hj, hdlast]
    · intro hEq
      cases hφ : φ.1.1.1.toFun (some ⟨i⟩) with
      | none => simp [hφ] at hEq
      | some j' =>
        simp only [hφ] at hEq
        by_cases hj' : Y.isModule j' = true
        · rw [dite_eq_left hj'] at hEq
          by_cases hi : X.isModule ⟨i⟩ = true
          · rw [ite_eq_left hi] at hEq
            simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hEq
            have hj'Eq : j' = ⟨j⟩ := ULift.ext hEq.1
            subst hj'Eq; exact absurd hj' hj
          · rw [ite_eq_right hi] at hEq
            simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hEq
            have hj'Eq : j' = ⟨j⟩ := ULift.ext hEq.1
            subst hj'Eq; exact absurd hj' hj
        · rw [dite_eq_right hj'] at hEq
          simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hEq
          have hj'Eq : j' = ⟨j⟩ := ULift.ext hEq.1
          subst hj'Eq
          have hXfalse : X.isModule ⟨i⟩ = false := by
            cases hx : X.isModule ⟨i⟩ with
            | false => rfl
            | true => exact absurd (φ.2.1 ⟨i⟩ ⟨j⟩ hx hφ) hj
          exact ⟨⟨i⟩, (φ.1.2.2 ⟨j⟩ ⟨i⟩).2 hφ, Subtype.ext (Prod.ext rfl (hc hXfalse).symm)⟩

private theorem barIdxFiber_comp {a b c : AugmentedSimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    {X Y Z : LMObj.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (q : BarIdx (augToNegInf.obj a).size Z) :
    (barIdxFiber f ψ q).flatMap (barIdxFiber g φ) = barIdxFiber (f ≫ g) (φ ≫ ψ) q := by
  rcases q with ⟨⟨z, e⟩, he⟩
  dsimp only [barIdxFiber]
  by_cases hz : Z.isModule ⟨z⟩ = true
  · rw [ite_eq_left hz, ite_eq_left hz]
    obtain ⟨es₂, y₀, hψ, hes₂, hy₀⟩ := ψ.2.2 ⟨z⟩ hz
    obtain ⟨es₁, x₀, hφ, hes₁, hx₀⟩ := φ.2.2 y₀ hy₀
    have hcomp_fib : (φ ≫ ψ).1.1.2 ⟨z⟩ = (es₂.flatMap φ.1.1.2 ++ es₁) ++ [x₀] := by
      change (ψ.1.1.2 ⟨z⟩).flatMap φ.1.1.2 = _
      rw [hψ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hφ,
        List.append_assoc]
    have hes_all : ∀ i ∈ es₂.flatMap φ.1.1.2 ++ es₁, X.isModule i = false := by
      intro i hi
      rcases List.mem_append.1 hi with hi2 | hi1
      · rw [List.mem_flatMap] at hi2
        obtain ⟨y, hy, hiy⟩ := hi2
        cases hx : X.isModule i with
        | false => rfl
        | true =>
          exact absurd ((φ.2.1 i y hx ((φ.1.2.2 y i).1 hiy)).symm.trans (hes₂ y hy)) (by decide)
      · exact hes₁ i hi1
    have hL_y0 (d : Fin ((augToNegInf.obj b).size + 1)) :
        barIdxFiber g φ ⟨(y₀.down, d), fun hf ↦ absurd (hy₀.symm.trans hf) (by decide)⟩ =
          (if d = 0 then es₁.map (fun i ↦ (⟨(i.down, Fin.last _), fun _ ↦ rfl⟩ : BarIdx _ X))
            else []) ++
          ((List.finRange ((augToNegInf.obj c).size + 1)).filter
            (fun t ↦ decide (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2 t = d))).map
            (fun t ↦ ⟨(x₀.down, t), fun hf ↦ absurd (hx₀.symm.trans hf) (by decide)⟩) := by
      dsimp only [barIdxFiber]
      rw [ite_eq_left hy₀, hφ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, dite_eq_left hx₀, flatMap_barIdx_false g es₁ hes₁ d]
    rw [hcomp_fib, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      dite_eq_left hx₀, flatMap_barIdx_false (f ≫ g) _ hes_all e]
    rw [hψ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      dite_eq_left hy₀, flatMap_barIdx_false f es₂ hes₂ e, List.flatMap_append]
    have hflat_es2 :
        (es₂.map (fun y ↦ (⟨(y.down, Fin.last _), fun _ ↦ rfl⟩ : BarIdx _ Y))).flatMap
          (barIdxFiber g φ) =
        (es₂.flatMap φ.1.1.2).map (fun i ↦ (⟨(i.down, Fin.last _), fun _ ↦ rfl⟩ : BarIdx _ X)) := by
      rw [List.flatMap_map, List.map_flatMap]
      apply List.flatMap_congr
      intro y hy
      dsimp only [barIdxFiber]
      rw [ite_eq_right (by rw [hes₂ y hy]; decide)]
    have hcut0 : cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 0 = 0 :=
      cutPullback_zero_of_pos _ _ (augToNegInf_succ_ne_zero f)
    have hcut_comp : ∀ t,
        cutPullback (augToNegInf.map (f ≫ g)).1 (augToNegInf.map (f ≫ g)).2 t =
        cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2
          (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2 t) := by
      intro t
      have hm : augToNegInf.map (f ≫ g) = augToNegInf.map f ≫ augToNegInf.map g :=
        augToNegInf.map_comp f g
      have h1 : cutPullback (augToNegInf.map (f ≫ g)).1 (augToNegInf.map (f ≫ g)).2 t =
          cutPullback (augToNegInf.map f ≫ augToNegInf.map g).1
            (augToNegInf.map f ≫ augToNegInf.map g).2 t :=
        congrArg (fun h : augToNegInf.obj a ⟶ augToNegInf.obj c ↦ cutPullback h.1 h.2 t) hm
      exact h1.trans (cutPullback_comp (augToNegInf.map f).1 (augToNegInf.map f).2
        (augToNegInf.map g).1 (augToNegInf.map g).2 t)
    have hflat_cs :
        (((List.finRange ((augToNegInf.obj b).size + 1)).filter
            (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e))).flatMap
          (fun d ↦ (List.finRange ((augToNegInf.obj c).size + 1)).filter
            (fun t ↦ decide (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2 t = d)))) =
        (List.finRange ((augToNegInf.obj c).size + 1)).filter
          (fun t ↦ decide (cutPullback (augToNegInf.map (f ≫ g)).1
            (augToNegInf.map (f ≫ g)).2 t = e)) := by
      rw [filter_finRange_flatMap_monotone
        (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2)
        (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2)
        (cutPullback_monotone _ _) e]
      apply List.filter_congr
      intro t _; rw [hcut_comp t]
    by_cases he0 : e = 0
    · rw [ite_eq_left he0, ite_eq_left he0, hflat_es2, List.map_append, List.append_assoc]
      congr 1
      rw [List.flatMap_map]
      have hfr : List.finRange ((augToNegInf.obj b).size + 1) =
          0 :: (List.finRange (augToNegInf.obj b).size).map Fin.succ := List.finRange_succ
      have hdec0 : decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 0 = e) = true :=
        decide_eq_true (hcut0.trans he0.symm)
      rw [hfr, List.filter_cons, ite_eq_left hdec0, List.flatMap_cons]
      have hrest : ∀ d ∈ ((List.finRange (augToNegInf.obj b).size).map Fin.succ).filter
          (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e)),
          d ≠ 0 := by
        intro d hd
        have hd' := (List.mem_filter.1 hd).1
        rw [List.mem_map] at hd'
        obtain ⟨d', _, rfl⟩ := hd'
        exact Fin.succ_ne_zero d'
      have htail :
          (((List.finRange (augToNegInf.obj b).size).map Fin.succ).filter
              (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e))).flatMap
            (fun d ↦ barIdxFiber g φ ⟨(y₀.down, d), fun hf ↦ absurd (hy₀.symm.trans hf) (by decide)⟩) =
          ((((List.finRange (augToNegInf.obj b).size).map Fin.succ).filter
              (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e))).flatMap
            (fun d ↦ (List.finRange ((augToNegInf.obj c).size + 1)).filter
              (fun t ↦ decide (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2 t = d)))).map
            (fun t ↦ ⟨(x₀.down, t), fun hf ↦ absurd (hx₀.symm.trans hf) (by decide)⟩) := by
        rw [List.map_flatMap]
        apply List.flatMap_congr
        intro d hd
        rw [hL_y0 d, ite_eq_right (hrest d hd), List.nil_append]
      have hstep2 :
          (List.finRange ((augToNegInf.obj b).size + 1)).filter
              (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e)) =
          0 :: ((List.finRange (augToNegInf.obj b).size).map Fin.succ).filter
              (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e)) := by
        rw [hfr, List.filter_cons, ite_eq_left hdec0]
      have hcs0 :
          ((List.finRange ((augToNegInf.obj c).size + 1)).filter
              (fun t ↦ decide (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2 t = 0))) ++
            (((List.finRange (augToNegInf.obj b).size).map Fin.succ).filter
                (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e))).flatMap
              (fun d ↦ (List.finRange ((augToNegInf.obj c).size + 1)).filter
                (fun t ↦ decide (cutPullback (augToNegInf.map g).1 (augToNegInf.map g).2 t = d))) =
          (List.finRange ((augToNegInf.obj c).size + 1)).filter
            (fun t ↦ decide (cutPullback (augToNegInf.map (f ≫ g)).1
              (augToNegInf.map (f ≫ g)).2 t = e)) := by
        rw [← hflat_cs, hstep2, List.flatMap_cons]
      rw [hL_y0 0, ite_eq_left rfl, htail, List.append_assoc, ← List.map_append, hcs0]
    · rw [ite_eq_right he0, ite_eq_right he0, List.flatMap_nil, List.nil_append,
        List.nil_append, List.flatMap_map]
      have hne0 : ∀ d ∈ (List.finRange ((augToNegInf.obj b).size + 1)).filter
          (fun d ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 d = e)),
          d ≠ 0 := by
        intro d hd h0
        subst h0
        have := (List.mem_filter.1 hd).2
        simp [hcut0] at this
        exact he0 this.symm
      rw [← hflat_cs, List.map_flatMap]
      apply List.flatMap_congr
      intro d hd
      rw [hL_y0 d, ite_eq_right (hne0 d hd), List.nil_append]
  · rw [ite_eq_right hz, ite_eq_right hz, List.flatMap_map]
    change (ψ.1.1.2 ⟨z⟩).flatMap (fun y ↦ barIdxFiber g φ ⟨(y.down, Fin.last _), fun _ ↦ rfl⟩) =
      ((ψ.1.1.2 ⟨z⟩).flatMap φ.1.1.2).map (fun i ↦ ⟨(i.down, Fin.last _), fun _ ↦ rfl⟩)
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro y hy
    have hYfalse : Y.isModule y = false := by
      cases h : Y.isModule y with
      | false => rfl
      | true => exact absurd (ψ.2.1 y ⟨z⟩ h ((ψ.1.2.2 ⟨z⟩ y).1 hy)) hz
    dsimp only [barIdxFiber]
    rw [ite_eq_right (by rw [hYfalse]; decide)]

/-- Object map of `barOp`. -/
abbrev barOpObj (p : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ × LMObj.{u}) : LMObj.{u} :=
  let k := (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size
  ⟨FinitePointed.obj (barArity k p.2),
    fun i ↦ p.2.isModule ⟨(barDecode k p.2 i.down).1.1⟩ &&
      decide ((barDecode k p.2 i.down).1.2 = Fin.last k)⟩

/-- Morphism map of `barOp`. -/
def barOpMap {p₁ p₂ : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ × LMObj.{u}} (α : p₁ ⟶ p₂) :
    barOpObj.{u} p₁ ⟶ barOpObj.{u} p₂ :=
  let f : AsSmall.down.obj p₂.1.unop ⟶ AsSmall.down.obj p₁.1.unop := AsSmall.down.map α.1.unop
  let φ : p₁.2 ⟶ p₂.2 := α.2
  let k := (augToNegInf.obj (AsSmall.down.obj p₁.1.unop)).size
  let l := (augToNegInf.obj (AsSmall.down.obj p₂.1.unop)).size
  let toF : Option (ULift.{u} (Fin (barArity k p₁.2))) →
      Option (ULift.{u} (Fin (barArity l p₂.2))) := fun x ↦
    (barIdxToFun f φ (x.map fun u ↦ barDecode k p₁.2 u.down)).map
      fun q ↦ ULift.up ((barDecode l p₂.2).symm q)
  let fib (j : ULift.{u} (Fin (barArity l p₂.2))) :
      List (ULift.{u} (Fin (barArity k p₁.2))) :=
    (barIdxFiber f φ (barDecode l p₂.2 j.down)).map fun q ↦ ULift.up ((barDecode k p₁.2).symm q)
  ⟨⟨(⟨toF, rfl⟩, fib),
    ⟨fun j ↦ (barIdxFiber_nodup f φ _).map fun q₁ q₂ h ↦
        (barDecode k p₁.2).symm.injective (congrArg ULift.down h),
     fun j i ↦ by
      simp only [fib, List.mem_map, toF, Option.map_some]
      constructor
      · rintro ⟨q, hq, hiq⟩
        have hq' : q = barDecode k p₁.2 i.down := by
          have := congrArg (fun u ↦ barDecode k p₁.2 u.down) hiq
          simpa using this
        subst hq'
        rw [(mem_barIdxFiber_iff f φ _ _).1 hq]
        simp only [Option.map_some, Option.some.injEq, Equiv.symm_apply_apply]
        exact ULift.ext rfl
      · intro h
        cases hb : barIdxToFun f φ (some (barDecode k p₁.2 i.down)) with
        | none => simp [hb] at h
        | some q =>
          simp only [hb, Option.map_some, Option.some.injEq] at h
          have hq : q = barDecode l p₂.2 j.down := by
            have := congrArg (fun u ↦ barDecode l p₂.2 u.down) h
            simpa using this
          subst hq
          exact ⟨barDecode k p₁.2 i.down, (mem_barIdxFiber_iff f φ _ _).2 hb,
            by simp only [Equiv.symm_apply_apply]; exact ULift.ext rfl⟩⟩⟩,
   ⟨fun i j hi hij ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      simp only [toF] at hij
      cases hb : barIdxToFun f φ (some (barDecode k p₁.2 i.down)) with
      | none => simp [hb] at hij
      | some q =>
        simp only [hb, Option.map_some, Option.some.injEq] at hij
        have hqj : barDecode l p₂.2 j.down = q := by
          have := congrArg (fun u ↦ barDecode l p₂.2 u.down) hij
          simpa using this.symm
        rw [hqj]
        rcases hdi : barDecode k p₁.2 i.down with ⟨⟨i₀, c⟩, hc⟩
        rw [hdi] at hi hb
        dsimp only [barIdxToFun] at hb
        cases hφ : φ.1.1.1.toFun (some ⟨i₀⟩) with
        | none => simp [hφ] at hb
        | some j₀ =>
          have hj₀ : p₂.2.isModule j₀ = true := φ.2.1 ⟨i₀⟩ j₀ hi.1 hφ
          simp only [hφ, hj₀, ↓reduceDIte, hi.1, ↓reduceIte, Option.some.injEq] at hb
          subst hb
          have hc_last : c = Fin.last k := hi.2
          exact ⟨hj₀, by
            change cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = Fin.last l
            rw [hc_last]; exact cutPullback_last _ _⟩,
    fun j hj ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      rcases hdj : barDecode l p₂.2 j.down with ⟨⟨j₀, d⟩, hd⟩
      rw [hdj] at hj
      rcases hj with ⟨hj₀, hdlast⟩
      subst hdlast
      obtain ⟨es, m0, hφ, hes, hm0⟩ := φ.2.2 ⟨j₀⟩ hj₀
      let P : Fin (k + 1) → Bool :=
        fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = Fin.last l)
      obtain ⟨hcs_ne, hcs_getLast⟩ := filter_finRange_getLast_eq_last P
        (decide_eq_true (cutPullback_last _ _))
      have hfib_eq : barIdxFiber f φ ⟨(j₀, Fin.last l), hd⟩ =
          (if Fin.last l = 0 then
            es.map (fun i ↦ (⟨(i.down, Fin.last k), fun _ ↦ rfl⟩ : BarIdx k p₁.2))
          else []) ++
          (((List.finRange (k + 1)).filter P).dropLast.map fun c ↦
            (⟨(m0.down, c), fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩ : BarIdx k p₁.2)) ++
          [⟨(m0.down, Fin.last k), fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩] := by
        dsimp only [barIdxFiber]
        rw [ite_eq_left hj₀, hφ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, dite_eq_left hm0, flatMap_barIdx_false f es hes (Fin.last l),
          List.append_assoc]
        congr 1
        change ((List.finRange (k + 1)).filter P).map
          (fun c ↦ (⟨(m0.down, c), fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩ :
            BarIdx k p₁.2)) = _
        conv_lhs => rw [← List.dropLast_append_getLast hcs_ne, hcs_getLast]
        rw [List.map_append, List.map_singleton]
      let pre := ((if Fin.last l = 0 then
            es.map (fun i ↦ (⟨(i.down, Fin.last k), fun _ ↦ rfl⟩ : BarIdx k p₁.2))
          else []) ++
          (((List.finRange (k + 1)).filter P).dropLast.map fun c ↦
            (⟨(m0.down, c), fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩ :
            BarIdx k p₁.2))).map
          fun q ↦ ULift.up ((barDecode k p₁.2).symm q)
      let mIdx : ULift.{u} (Fin (barArity k p₁.2)) :=
        ULift.up ((barDecode k p₁.2).symm ⟨(m0.down, Fin.last k),
          fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩)
      refine ⟨pre, mIdx, ?_, ?_, ?_⟩
      · dsimp only [fib, pre, mIdx]
        rw [hdj, hfib_eq, List.map_append, List.map_singleton]
      · intro u hu
        rw [List.mem_map] at hu
        obtain ⟨q, hq, rfl⟩ := hu
        change (p₁.2.isModule ⟨(barDecode k p₁.2 ((barDecode k p₁.2).symm q)).1.1⟩ &&
          decide ((barDecode k p₁.2 ((barDecode k p₁.2).symm q)).1.2 = Fin.last k)) = false
        rw [Equiv.apply_symm_apply, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rcases List.mem_append.1 hq with hqe | hqc
        · by_cases hl0 : Fin.last l = 0
          · rw [ite_eq_left hl0, List.mem_map] at hqe
            obtain ⟨i, hi, rfl⟩ := hqe
            exact .inl (hes i hi)
          · rw [ite_eq_right hl0] at hqe; cases hqe
        · rw [List.mem_map] at hqc
          obtain ⟨c, hc, rfl⟩ := hqc
          refine .inr fun heq ↦ ?_
          have hnd : ((List.finRange (k + 1)).filter P).Nodup := (List.nodup_finRange _).filter _
          rw [← List.dropLast_append_getLast hcs_ne, hcs_getLast, List.nodup_append] at hnd
          exact hnd.2.2 c hc (Fin.last k) (List.mem_singleton_self _) heq
      · change (p₁.2.isModule ⟨(barDecode k p₁.2 mIdx.down).1.1⟩ &&
          decide ((barDecode k p₁.2 mIdx.down).1.2 = Fin.last k)) = true
        dsimp only [mIdx]
        rw [Equiv.apply_symm_apply]
        simp [hm0]⟩⟩

/-- The strict bar operator functor `barOp : (AsSmall Δ_+)ᵒᵖ × LM⊗ ⥤ LM⊗`. -/
def barOp : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ × LMObj.{u} ⥤ LMObj.{u} where
  obj := barOpObj
  map := barOpMap
  map_id p := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none => rfl
      | some u =>
        change (barIdxToFun (𝟙 (AsSmall.down.obj p.1.unop)) (𝟙 p.2)
          (some (barDecode _ p.2 u.down))).map
          (fun q ↦ ULift.up ((barDecode _ p.2).symm q)) = some u
        rcases hdu : barDecode _ p.2 u.down with ⟨⟨i, c⟩, hc⟩
        have hcut : cutPullback (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).1
            (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).2 c = c := by
          have hm : augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop)) =
              𝟙 (augToNegInf.obj (AsSmall.down.obj p.1.unop)) := augToNegInf.map_id _
          rw [hm]; exact cutPullback_id c
        dsimp only [barIdxToFun]
        have hid : (𝟙 p.2 : p.2 ⟶ p.2).1.1.1.toFun (some ⟨i⟩) = some ⟨i⟩ := rfl
        rw [hid]
        dsimp only
        by_cases hi : p.2.isModule ⟨i⟩ = true
        · rw [dite_eq_left hi, ite_eq_left hi]
          have hq : (⟨(i, cutPullback (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).1
              (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).2 c),
              fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩ : BarIdx _ p.2) = ⟨(i, c), hc⟩ :=
            Subtype.ext (Prod.ext rfl hcut)
          rw [hq, ← hdu]; simp
        · rw [dite_eq_right hi]
          have hcl : c = Fin.last _ := hc (Bool.eq_false_iff.2 hi)
          have hq : (⟨(i, Fin.last _), fun _ ↦ rfl⟩ : BarIdx _ p.2) = ⟨(i, c), hc⟩ :=
            Subtype.ext (Prod.ext rfl hcl.symm)
          rw [hq, ← hdu]; simp
    · funext j
      change (barIdxFiber (𝟙 (AsSmall.down.obj p.1.unop)) (𝟙 p.2) (barDecode _ p.2 j.down)).map
        (fun q ↦ ULift.up ((barDecode _ p.2).symm q)) = [j]
      rcases hdj : barDecode _ p.2 j.down with ⟨⟨i, c⟩, hc⟩
      have hcut : ∀ t, cutPullback (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).1
          (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).2 t = t := by
        intro t
        have hm : augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop)) =
            𝟙 (augToNegInf.obj (AsSmall.down.obj p.1.unop)) := augToNegInf.map_id _
        rw [hm]; exact cutPullback_id t
      have hfib : barIdxFiber (𝟙 (AsSmall.down.obj p.1.unop)) (𝟙 p.2) ⟨(i, c), hc⟩ =
          [⟨(i, c), hc⟩] := by
        dsimp only [barIdxFiber]
        have hid : (𝟙 p.2 : p.2 ⟶ p.2).1.1.2 ⟨i⟩ = [⟨i⟩] := rfl
        rw [hid]
        by_cases hi : p.2.isModule ⟨i⟩ = true
        · rw [ite_eq_left hi, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            dite_eq_left hi]
          have hnd : ((List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1)).filter
              (fun t ↦ decide (cutPullback (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).1
                (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).2 t = c))).Nodup :=
            (List.nodup_finRange _).filter _
          have hfilt : (List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1)).filter
              (fun t ↦ decide (cutPullback (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).1
                (augToNegInf.map (𝟙 (AsSmall.down.obj p.1.unop))).2 t = c)) = [c] :=
            List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hnd
              (List.nodup_singleton _)).2 fun t ↦ by
                simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
                  List.mem_singleton]
                rw [hcut t])
          rw [hfilt]; rfl
        · rw [ite_eq_right hi]
          have hcl : c = Fin.last _ := hc (Bool.eq_false_iff.2 hi)
          simp [hcl]
      rw [hfib, ← hdj]; simp
  map_comp {p₁ p₂ p₃} α β := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none => rfl
      | some u =>
        let f := AsSmall.down.map β.1.unop
        let g := AsSmall.down.map α.1.unop
        let φ := α.2
        let ψ := β.2
        have hcomp_fib : ∀ q,
            barIdxFiber (f ≫ g) (φ ≫ ψ) q = (barIdxFiber f ψ q).flatMap (barIdxFiber g φ) :=
          fun q ↦ (barIdxFiber_comp f g φ ψ q).symm
        change (barIdxToFun (f ≫ g) (φ ≫ ψ) (some (barDecode _ p₁.2 u.down))).map
            (fun q ↦ ULift.up ((barDecode _ p₃.2).symm q)) =
          (barIdxToFun f ψ (((barIdxToFun g φ (some (barDecode _ p₁.2 u.down))).map
            (fun q ↦ ULift.up ((barDecode _ p₂.2).symm q))).map
            (fun v ↦ barDecode _ p₂.2 v.down))).map
            (fun q ↦ ULift.up ((barDecode _ p₃.2).symm q))
        rw [Option.map_map]
        let m := (augToNegInf.obj (AsSmall.down.obj p₂.1.unop)).size
        have hcomp_id : ((fun v : ULift.{u} (Fin (barArity m p₂.2)) ↦ barDecode m p₂.2 v.down) ∘
            (fun q : BarIdx m p₂.2 ↦ ULift.up ((barDecode m p₂.2).symm q))) = _root_.id := by
          funext q; exact Equiv.apply_symm_apply _ _
        rw [hcomp_id, Option.map_id]
        dsimp only [_root_.id]
        congr 1
        cases h1 : barIdxToFun g φ (some (barDecode _ p₁.2 u.down)) with
        | none =>
          cases h12 : barIdxToFun (f ≫ g) (φ ≫ ψ) (some (barDecode _ p₁.2 u.down)) with
          | none => rfl
          | some q =>
            have hmem := (mem_barIdxFiber_iff (f ≫ g) (φ ≫ ψ) q _).2 h12
            rw [hcomp_fib, List.mem_flatMap] at hmem
            obtain ⟨r, _, hr⟩ := hmem
            have h1' := (mem_barIdxFiber_iff g φ r _).1 hr
            rw [h1] at h1'; cases h1'
        | some r =>
          cases h2 : barIdxToFun f ψ (some r) with
          | none =>
            cases h12 : barIdxToFun (f ≫ g) (φ ≫ ψ) (some (barDecode _ p₁.2 u.down)) with
            | none => rfl
            | some q =>
              have hmem := (mem_barIdxFiber_iff (f ≫ g) (φ ≫ ψ) q _).2 h12
              rw [hcomp_fib, List.mem_flatMap] at hmem
              obtain ⟨r', hr'1, hr'2⟩ := hmem
              have heq := (mem_barIdxFiber_iff g φ r' _).1 hr'2
              rw [h1] at heq
              obtain rfl := Option.some.inj heq
              have h2' := (mem_barIdxFiber_iff f ψ q r).1 hr'1
              rw [h2] at h2'; cases h2'
          | some q =>
            have hr1 := (mem_barIdxFiber_iff g φ r _).2 h1
            have hq2 := (mem_barIdxFiber_iff f ψ q r).2 h2
            have hmem : barDecode _ p₁.2 u.down ∈ barIdxFiber (f ≫ g) (φ ≫ ψ) q := by
              rw [hcomp_fib, List.mem_flatMap]; exact ⟨r, hq2, hr1⟩
            exact (mem_barIdxFiber_iff (f ≫ g) (φ ≫ ψ) q _).1 hmem
    · funext j
      let f := AsSmall.down.map β.1.unop
      let g := AsSmall.down.map α.1.unop
      change (barIdxFiber (f ≫ g) (α.2 ≫ β.2) (barDecode _ p₃.2 j.down)).map
          (fun q ↦ ULift.up ((barDecode _ p₁.2).symm q)) =
        ((barIdxFiber f β.2 (barDecode _ p₃.2 j.down)).map
          (fun r ↦ ULift.up ((barDecode _ p₂.2).symm r))).flatMap
          (fun r ↦ (barIdxFiber g α.2 (barDecode _ p₂.2 r.down)).map
            (fun q ↦ ULift.up ((barDecode _ p₁.2).symm q)))
      rw [List.flatMap_map]
      simp only [Equiv.apply_symm_apply]
      have hfm :
          ((barIdxFiber f β.2 (barDecode _ p₃.2 j.down)).flatMap (barIdxFiber g α.2)).map
            (fun q ↦ ULift.up ((barDecode _ p₁.2).symm q)) =
          (barIdxFiber f β.2 (barDecode _ p₃.2 j.down)).flatMap
            (fun r ↦ (barIdxFiber g α.2 r).map
              (fun q ↦ ULift.up ((barDecode _ p₁.2).symm q))) :=
        List.map_flatMap
      rw [← hfm, barIdxFiber_comp]

private theorem flatMap_barCollapse_false {k : ℕ} {X : LMObj.{u}}
    (es : List (ULift.{u} (Fin X.base.arity))) (hes : ∀ i ∈ es, X.isModule i = false) :
    es.flatMap (fun i ↦
        if hi : X.isModule i = true then
          (List.finRange (k + 1)).map fun c ↦
            (⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩ : BarIdx k X)
        else
          [⟨(i.down, Fin.last k), fun _ ↦ rfl⟩]) =
      es.map fun i ↦ (⟨(i.down, Fin.last k), fun _ ↦ rfl⟩ : BarIdx k X) := by
  induction es with
  | nil => rfl
  | cons u t ih =>
    have hu := hes u List.mem_cons_self
    have ht : ∀ i ∈ t, X.isModule i = false := fun i hi ↦ hes i (List.mem_cons_of_mem _ hi)
    rw [List.flatMap_cons, dite_eq_right (by rw [hu]; decide), List.singleton_append,
      List.map_cons, ih ht]

/-- Component of `barCollapse` at `p = (I, X)`. -/
def barCollapseApp (p : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ × LMObj.{u}) :
    barOpObj.{u} p ⟶ p.2 :=
  let toF : Option (ULift.{u} (Fin (barArity (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2))) →
      Option (ULift.{u} (Fin p.2.base.arity)) :=
    Option.map fun u ↦ ULift.up (barDecode (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2 u.down).1.1
  let fib (i : ULift.{u} (Fin p.2.base.arity)) :
      List (ULift.{u} (Fin (barArity (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2))) :=
    if hi : p.2.isModule i = true then
      (List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1)).map fun c ↦
        ULift.up ((barDecode (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2).symm
          ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩)
    else
      [ULift.up ((barDecode (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2).symm
        ⟨(i.down, Fin.last (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size), fun _ ↦ rfl⟩)]
  ⟨⟨(⟨toF, rfl⟩, fib),
    ⟨fun i ↦ by
      dsimp only [fib]
      by_cases hi : p.2.isModule i = true
      · rw [dite_eq_left hi]
        exact (List.nodup_finRange _).map fun c₁ c₂ h ↦ by
          have := (barDecode _ p.2).symm.injective (congrArg ULift.down h)
          exact congrArg (fun z : BarIdx _ p.2 ↦ z.1.2) this
      · rw [dite_eq_right hi]; exact List.nodup_singleton _,
     fun i u ↦ by
      dsimp only [fib, toF]
      simp only [Option.map_some, Option.some.injEq]
      by_cases hi : p.2.isModule i = true
      · rw [dite_eq_left hi]
        simp only [List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨c, rfl⟩; simp
        · intro hu
          have hi' : (barDecode _ p.2 u.down).1.1 = i.down := congrArg ULift.down hu
          refine ⟨(barDecode _ p.2 u.down).1.2, ?_⟩
          apply ULift.ext
          apply (barDecode _ p.2).injective
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext (Prod.ext hi'.symm rfl)
      · rw [dite_eq_right hi]
        simp only [List.mem_singleton]
        constructor
        · rintro rfl; simp
        · intro hu
          have hi' : (barDecode _ p.2 u.down).1.1 = i.down := congrArg ULift.down hu
          have hfalse : p.2.isModule ⟨(barDecode _ p.2 u.down).1.1⟩ = false := by
            rw [hi']; exact Bool.eq_false_iff.2 hi
          have hc' : (barDecode _ p.2 u.down).1.2 = Fin.last _ := (barDecode _ p.2 u.down).2 hfalse
          apply ULift.ext
          apply (barDecode _ p.2).injective
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext (Prod.ext hi' hc')⟩⟩,
   ⟨fun u i hu hui ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
      simp only [toF, Option.map_some, Option.some.injEq] at hui
      subst hui; exact hu.1,
    fun i hi ↦ by
      have hne : List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1) ≠ [] := by
        simp [List.finRange_succ]
      have hlast : (List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1)).getLast hne =
          Fin.last (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size := by
        rw [List.getLast_eq_getElem hne]; simp [Fin.last]
      refine ⟨(List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1)).dropLast.map
          (fun c ↦ ULift.up ((barDecode (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2).symm
            ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩)),
        ULift.up ((barDecode (augToNegInf.obj (AsSmall.down.obj p.1.unop)).size p.2).symm
          ⟨(i.down, Fin.last _), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩),
        ?_, ?_, ?_⟩
      · dsimp only [fib]
        rw [dite_eq_left hi]
        conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
        rw [List.map_append, List.map_singleton]
      · intro u hu
        rw [List.mem_map] at hu
        obtain ⟨c, hc, rfl⟩ := hu
        simp only [Equiv.apply_symm_apply, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        refine .inr fun heq ↦ ?_
        have hnd : (List.finRange ((augToNegInf.obj (AsSmall.down.obj p.1.unop)).size + 1)).Nodup :=
          List.nodup_finRange _
        rw [← List.dropLast_append_getLast hne, hlast, List.nodup_append] at hnd
        exact hnd.2.2 c hc (Fin.last _) (List.mem_singleton_self _) heq
      · simp [hi]⟩⟩

/-- The strict collapse natural transformation `barCollapse : barOp ⟶ Prod.snd`. -/
def barCollapse : barOp.{u} ⟶ CategoryTheory.Prod.snd _ _ where
  app := barCollapseApp
  naturality {p₁ p₂} α := by
    let f : AsSmall.down.obj p₂.1.unop ⟶ AsSmall.down.obj p₁.1.unop := AsSmall.down.map α.1.unop
    let φ : p₁.2 ⟶ p₂.2 := α.2
    let k := (augToNegInf.obj (AsSmall.down.obj p₁.1.unop)).size
    let l := (augToNegInf.obj (AsSmall.down.obj p₂.1.unop)).size
    have hfib_eq (j : ULift.{u} (Fin p₂.2.base.arity)) :
        ((if hj : p₂.2.isModule j = true then
            (List.finRange (l + 1)).map fun d ↦
              (⟨(j.down, d), fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩ : BarIdx l p₂.2)
          else
            [⟨(j.down, Fin.last l), fun _ ↦ rfl⟩]).flatMap (barIdxFiber f φ)) =
        (φ.1.1.2 j).flatMap fun i ↦
          if hi : p₁.2.isModule i = true then
            (List.finRange (k + 1)).map fun c ↦
              (⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩ : BarIdx k p₁.2)
          else
            [⟨(i.down, Fin.last k), fun _ ↦ rfl⟩] := by
      by_cases hj : p₂.2.isModule j = true
      · rw [dite_eq_left hj]
        obtain ⟨es, m0, hφ, hes, hm0⟩ := φ.2.2 j hj
        rw [hφ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          dite_eq_left hm0, flatMap_barCollapse_false es hes, List.flatMap_map]
        have hstep (d : Fin (l + 1)) :
            barIdxFiber f φ ⟨(j.down, d), fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩ =
            (if d = 0 then es.map (fun i ↦ (⟨(i.down, Fin.last k), fun _ ↦ rfl⟩ : BarIdx k p₁.2))
              else []) ++
            ((List.finRange (k + 1)).filter
              (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = d))).map
              fun c ↦ ⟨(m0.down, c), fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩ := by
          dsimp only [barIdxFiber]
          rw [ite_eq_left hj, hφ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, dite_eq_left hm0, flatMap_barIdx_false f es hes d]
        have hfr : List.finRange (l + 1) = 0 :: (List.finRange l).map Fin.succ := List.finRange_succ
        rw [hfr, List.flatMap_cons, hstep 0, ite_eq_left rfl, List.append_assoc]
        congr 1
        have htail :
            ((List.finRange l).map Fin.succ).flatMap
              (fun d ↦ barIdxFiber f φ ⟨(j.down, d), fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩) =
            (((List.finRange l).map Fin.succ).flatMap
              (fun d ↦ (List.finRange (k + 1)).filter
                (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = d)))).map
              (fun c ↦ ⟨(m0.down, c), fun hf ↦ absurd (hm0.symm.trans hf) (by decide)⟩) := by
          rw [List.map_flatMap]
          apply List.flatMap_congr
          intro d hd
          rw [List.mem_map] at hd
          obtain ⟨d', _, rfl⟩ := hd
          rw [hstep d'.succ, ite_eq_right (Fin.succ_ne_zero d'), List.nil_append]
        rw [htail, ← List.map_append]
        congr 1
        have hflat := filter_finRange_flatMap_monotone (n := 0)
          (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2)
          (fun _ ↦ (0 : Fin 1)) (cutPullback_monotone _ _) 0
        simp only [decide_true, List.filter_true] at hflat
        have hstep2 :
            (List.finRange (l + 1)).flatMap
              (fun d ↦ (List.finRange (k + 1)).filter
                (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = d))) =
            ((List.finRange (k + 1)).filter
                (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = 0))) ++
              ((List.finRange l).map Fin.succ).flatMap
                (fun d ↦ (List.finRange (k + 1)).filter
                  (fun c ↦ decide (cutPullback (augToNegInf.map f).1 (augToNegInf.map f).2 c = d))) := by
          rw [hfr, List.flatMap_cons]
        rw [← hstep2]
        exact hflat
      · rw [dite_eq_right hj, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        dsimp only [barIdxFiber]
        rw [ite_eq_right hj]
        have hall : ∀ i ∈ φ.1.1.2 j, p₁.2.isModule i = false := by
          intro i hi
          cases hx : p₁.2.isModule i with
          | false => rfl
          | true => exact absurd (φ.2.1 i j hx ((φ.1.2.2 j i).1 hi)) hj
        exact (flatMap_barCollapse_false (φ.1.1.2 j) hall).symm
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none =>
        exact ((barOp.map α ≫ barCollapseApp p₂).1.1.1.map_point).trans
          ((barCollapseApp p₁ ≫
            (CategoryTheory.Prod.snd (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ LMObj.{u}).map α).1.1.1.map_point).symm
      | some u =>
        rcases hdu : barDecode k p₁.2 u.down with ⟨⟨i, c⟩, hc⟩
        change ((barIdxToFun f φ (some (barDecode k p₁.2 u.down))).map
            (fun q ↦ ULift.up ((barDecode l p₂.2).symm q))).map
            (fun v ↦ ULift.up (barDecode l p₂.2 v.down).1.1) =
          φ.1.1.1.toFun (some ⟨(barDecode k p₁.2 u.down).1.1⟩)
        rw [hdu]
        dsimp only [barIdxToFun]
        cases hφ : φ.1.1.1.toFun (some ⟨i⟩) with
        | none => rfl
        | some j =>
          dsimp only
          by_cases hj : p₂.2.isModule j = true
          · rw [dite_eq_left hj]
            by_cases hi : p₁.2.isModule ⟨i⟩ = true
            · rw [ite_eq_left hi]; simp
            · rw [ite_eq_right hi]; simp
          · rw [dite_eq_right hj]; simp
    · funext j
      change ((if hj : p₂.2.isModule j = true then
            (List.finRange (l + 1)).map fun d ↦
              ULift.up ((barDecode l p₂.2).symm ⟨(j.down, d),
                fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩)
          else
            [ULift.up ((barDecode l p₂.2).symm ⟨(j.down, Fin.last l), fun _ ↦ rfl⟩)]).flatMap
          fun v ↦ (barIdxFiber f φ (barDecode l p₂.2 v.down)).map
            fun q ↦ ULift.up ((barDecode k p₁.2).symm q)) =
        (φ.1.1.2 j).flatMap fun i ↦
          if hi : p₁.2.isModule i = true then
            (List.finRange (k + 1)).map fun c ↦
              ULift.up ((barDecode k p₁.2).symm ⟨(i.down, c),
                fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩)
          else
            [ULift.up ((barDecode k p₁.2).symm ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩)]
      have hL :
          ((if hj : p₂.2.isModule j = true then
              (List.finRange (l + 1)).map fun d ↦
                ULift.up ((barDecode l p₂.2).symm ⟨(j.down, d),
                  fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩)
            else
              [ULift.up ((barDecode l p₂.2).symm ⟨(j.down, Fin.last l), fun _ ↦ rfl⟩)]).flatMap
            fun v ↦ (barIdxFiber f φ (barDecode l p₂.2 v.down)).map
              fun q ↦ ULift.up ((barDecode k p₁.2).symm q)) =
          ((if hj : p₂.2.isModule j = true then
              (List.finRange (l + 1)).map fun d ↦
                (⟨(j.down, d), fun hf ↦ absurd (hj.symm.trans hf) (by decide)⟩ : BarIdx l p₂.2)
            else
              [⟨(j.down, Fin.last l), fun _ ↦ rfl⟩]).flatMap (barIdxFiber f φ)).map
            fun q ↦ ULift.up ((barDecode k p₁.2).symm q) := by
        by_cases hj : p₂.2.isModule j = true
        · rw [dite_eq_left hj, dite_eq_left hj, List.flatMap_map, List.flatMap_map,
            List.map_flatMap]
          simp only [Equiv.apply_symm_apply]
        · rw [dite_eq_right hj, dite_eq_right hj]; simp
      have hR :
          ((φ.1.1.2 j).flatMap fun i ↦
            if hi : p₁.2.isModule i = true then
              (List.finRange (k + 1)).map fun c ↦
                ULift.up ((barDecode k p₁.2).symm ⟨(i.down, c),
                  fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩)
            else
              [ULift.up ((barDecode k p₁.2).symm ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩)]) =
          ((φ.1.1.2 j).flatMap fun i ↦
            if hi : p₁.2.isModule i = true then
              (List.finRange (k + 1)).map fun c ↦
                (⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩ : BarIdx k p₁.2)
            else
              [⟨(i.down, Fin.last k), fun _ ↦ rfl⟩]).map
            fun q ↦ ULift.up ((barDecode k p₁.2).symm q) := by
        rw [List.map_flatMap]
        apply List.flatMap_congr
        intro i _
        by_cases hi : p₁.2.isModule i = true
        · rw [dite_eq_left hi, dite_eq_left hi, List.map_map]; rfl
        · rw [dite_eq_right hi, dite_eq_right hi]; rfl
      rw [hL, hR, hfib_eq j]

/-! ### Exact boundary identities for `barOp` and `barCollapse` -/

/-- The empty ordinal vertex `[-1]` in `(AsSmall Δ_+)ᵒᵖ`. -/
abbrev augStar : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  op (AsSmall.up.obj WithInitial.star)

theorem barOp_star_obj (X : LMObj.{u}) : barOp.obj (augStar, X) = X := by
  rcases X with ⟨⟨n⟩, isM⟩
  change (⟨FinitePointed.obj (barArity 0 ⟨FinitePointed.obj n, isM⟩), _⟩ : LMObj.{u}) =
    ⟨FinitePointed.obj n, isM⟩
  congr 1
  funext i
  change (isM ⟨(barDecode 0 ⟨FinitePointed.obj n, isM⟩ i.down).1.1⟩ &&
      decide ((barDecode 0 ⟨FinitePointed.obj n, isM⟩ i.down).1.2 = Fin.last 0)) = isM i
  erw [barDecode_zero]
  change (isM ⟨i.down⟩ && decide ((0 : Fin 1) = Fin.last 0)) = isM i
  rw [show decide ((0 : Fin 1) = Fin.last 0) = true from rfl, Bool.and_true]
  rfl

theorem barCollapse_star (X : LMObj.{u}) :
    barCollapse.app (augStar, X) = eqToHom (barOp_star_obj X) := by
  have heq_hom : ∀ {A B : LMObj.{u}} (hAB : A = B) (u : ULift.{u} (Fin A.base.arity))
      (hu : u.down.val < B.base.arity),
      (eqToHom hAB).1.1.1.toFun (some u) = some ⟨⟨u.down.val, hu⟩⟩ := by
    rintro A _ rfl u _; rfl
  have heq_fib : ∀ {A B : LMObj.{u}} (hAB : A = B) (j : ULift.{u} (Fin B.base.arity))
      (hj : j.down.val < A.base.arity),
      (eqToHom hAB).1.1.2 j = [⟨⟨j.down.val, hj⟩⟩] := by
    rintro A _ rfl j _; rfl
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · apply Pointed.Hom.ext; funext x
    cases x with
    | none =>
      exact (barCollapse.app (augStar, X)).1.1.1.map_point.trans
        (eqToHom (barOp_star_obj X)).1.1.1.map_point.symm
    | some u =>
      have h1 : (barCollapse.app (augStar, X)).1.1.1.toFun (some u) =
          some ⟨(barDecode 0 X u.down).1.1⟩ := rfl
      rw [h1, heq_hom (barOp_star_obj X) u u.down.isLt]
      have hdec := barDecode_zero X u.down
      rw [hdec]; rfl
  · funext i
    rw [heq_fib (barOp_star_obj X) i i.down.isLt]
    change (if hi : X.isModule i = true then
        (List.finRange 1).map fun c ↦
          ULift.up ((barDecode 0 X).symm ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩)
      else
        [ULift.up ((barDecode 0 X).symm ⟨(i.down, Fin.last 0), fun _ ↦ rfl⟩)]) = [i]
    by_cases hi : X.isModule i = true
    · rw [dite_eq_left hi]; simp [barDecode_symm_zero]; rfl
    · rw [dite_eq_right hi]; simp [barDecode_symm_zero]; rfl

theorem mCount_assocToLM (A : AssocObj.{u}) : mCount (assocToLM.obj A) = 0 := by
  dsimp only [mCount, mSlots, assocToLM]
  simp

theorem barArity_assocToLM (k : ℕ) (A : AssocObj.{u}) :
    barArity k (assocToLM.obj A) = A.base.arity := by
  dsimp only [barArity]
  rw [mCount_assocToLM, Nat.zero_mul, Nat.add_zero]

theorem barOp_assocToLM_obj (I : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) (A : AssocObj.{u}) :
    barOp.obj (I, assocToLM.obj A) = assocToLM.obj A := by
  have ha : barArity (augToNegInf.obj (AsSmall.down.obj I.unop)).size (assocToLM.obj A) =
      A.base.arity := barArity_assocToLM _ A
  have hmk : ∀ {n m : ℕ}, n = m →
      (⟨FinitePointed.obj n, fun _ ↦ false⟩ : LMObj.{u}) = ⟨FinitePointed.obj m, fun _ ↦ false⟩ := by
    rintro n _ rfl; rfl
  exact hmk ha

/-- Exact equality of functors `((𝟭 _) × assocToLM) ⋙ barOp = Prod.snd ⋙ assocToLM`. -/
theorem barOp_comp_assocToLM :
    Functor.prod (𝟭 (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) assocToLM.{u} ⋙ barOp.{u} =
      CategoryTheory.Prod.snd _ _ ⋙ assocToLM.{u} := by
  refine CategoryTheory.Functor.ext (fun p ↦ barOp_assocToLM_obj p.1 p.2) fun p₁ p₂ α ↦ ?_
  have h2 := barOp_assocToLM_obj p₂.1 p₂.2
  have hcol (I : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) (A : AssocObj.{u}) :
      barCollapse.app (I, assocToLM.obj A) = eqToHom (barOp_assocToLM_obj I A) := by
    let k := (augToNegInf.obj (AsSmall.down.obj I.unop)).size
    have ha : barArity k (assocToLM.obj A) = A.base.arity := barArity_assocToLM k A
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x
      cases x with
      | none =>
        exact (barCollapse.app (I, assocToLM.obj A)).1.1.1.map_point.trans
          (eqToHom (barOp_assocToLM_obj I A)).1.1.1.map_point.symm
      | some u =>
        have hlt : u.down.val < A.base.arity := by rw [← ha]; exact u.down.isLt
        have hL : (barCollapse.app (I, assocToLM.obj A)).1.1.1.toFun (some u) =
            some (ULift.up ⟨u.down.val, hlt⟩) := by
          change some (ULift.up (barDecode k (assocToLM.obj A) u.down).1.1) = _
          rw [barDecode_lt k (assocToLM.obj A) u.down hlt]
        rw [hL]
        have hR : ∀ {X Y : LMObj.{u}} (hXY : X = Y) (u : ULift.{u} (Fin X.base.arity))
            (hu : u.down.val < Y.base.arity),
            (eqToHom hXY).1.1.1.toFun (some u) = some ⟨⟨u.down.val, hu⟩⟩ := by
          rintro X _ rfl u hu; rfl
        exact (hR (barOp_assocToLM_obj I A) u hlt).symm
    · funext i
      have hR : ∀ {X Y : LMObj.{u}} (hXY : X = Y) (j : ULift.{u} (Fin Y.base.arity))
          (hj : j.down.val < X.base.arity),
          (eqToHom hXY).1.1.2 j = [⟨⟨j.down.val, hj⟩⟩] := by
        rintro X _ rfl j hj; rfl
      have hi_lt : i.down.val < (barOp.obj (I, assocToLM.obj A)).base.arity := by
        change i.down.val < barArity k (assocToLM.obj A)
        rw [ha]; exact i.down.isLt
      rw [hR (barOp_assocToLM_obj I A) i hi_lt]
      change [ULift.up ((barDecode k (assocToLM.obj A)).symm ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩)] = _
      congr 1; apply ULift.ext; apply Fin.ext
      exact barDecode_symm_last k (assocToLM.obj A) ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩ rfl
  have hnat := barCollapse.naturality
    (show (p₁.1, assocToLM.obj p₁.2) ⟶ (p₂.1, assocToLM.obj p₂.2) from (α.1, assocToLM.map α.2))
  rw [hcol p₁.1 p₁.2, hcol p₂.1 p₂.2] at hnat
  have hnat' := congrArg (· ≫ eqToHom h2.symm) hnat
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hnat'
  exact hnat'

/-- Exact equality of `barOp.obj (I, objM)` and `barNegInfFunctor.obj (op (augToNegInf.obj I))`. -/
theorem barOp_objM_eq_barNegInf_obj (I : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
    barOp.obj (I, objM.{u}) =
      barNegInfFunctor.obj (op (augToNegInf.obj (AsSmall.down.obj I.unop))) := by
  let k := (augToNegInf.obj (AsSmall.down.obj I.unop)).size
  have hm : mCount objM.{u} = 1 := rfl
  have ha : barArity k objM.{u} = 1 + k := by
    dsimp only [barArity]; rw [hm, Nat.one_mul]
  have hdec (p : Fin (barArity k objM.{u})) :
      (barDecode k objM.{u} p).1.2 = Fin.last k ↔ p.val = 0 := by
    by_cases h0 : p.val = 0
    · have hlt : p.val < 1 := by omega
      rw [barDecode_lt k objM.{u} p hlt]
      simp [h0]
    · have hnot : ¬ (p.val < 1) := by omega
      have hp_lt : p.val < 1 + k := by simpa [ha] using p.isLt
      have hlt : p.val - 1 < k := by omega
      have hk : 0 < k := by omega
      have hval : (barDecode k objM.{u} p).1.2.val = (p.val - 1) % k :=
        barDecode_ge k objM.{u} p hnot
      have hmod : (p.val - 1) % k < k := Nat.mod_lt _ hk
      constructor
      · intro heq
        have := congrArg Fin.val heq
        rw [hval, Fin.val_last] at this
        omega
      · intro hp0; exact absurd hp0 h0
  change (⟨FinitePointed.obj (barArity k objM.{u}),
      fun p ↦ true && decide ((barDecode k objM.{u} p.down).1.2 = Fin.last k)⟩ : LMObj.{u}) =
    ⟨FinitePointed.obj (1 + k), fun p ↦ decide (p.down.val = 0)⟩
  have hfn : (fun p : ULift.{u} (Fin (barArity k objM.{u})) ↦
      true && decide ((barDecode k objM.{u} p.down).1.2 = Fin.last k)) =
      fun p ↦ decide (p.down.val = 0) := by
    funext p; rw [Bool.true_and, decide_eq_decide]; exact hdec p.down
  rw [hfn]
  have hmk : ∀ {n m : ℕ}, n = m →
      (⟨FinitePointed.obj n, fun p ↦ decide (p.down.val = 0)⟩ : LMObj.{u}) =
        ⟨FinitePointed.obj m, fun p ↦ decide (p.down.val = 0)⟩ := by
    rintro n _ rfl; rfl
  exact hmk ha

/-- Exact equality of functors `barOp (-, objM) = (AsSmall.down ⋙ augToNegInf).op ⋙ barNegInfFunctor`. -/
theorem barOp_objM_eq_barNegInf :
    Functor.diag (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ⋙
      Functor.prod (𝟭 (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ)
        ((Functor.const (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ).obj objM.{u}) ⋙
      barOp.{u} =
    (AsSmall.down ⋙ augToNegInf).op ⋙ barNegInfFunctor.{u} := by
  have hdec (k : ℕ) (p : Fin (1 + k)) :
      (barDecode k objM.{u} ⟨p.val, by
        dsimp only [barArity]; rw [show mCount objM.{u} = 1 from rfl, Nat.one_mul]; exact p.isLt⟩).1.2 =
        barShiftEquiv k p := by
    by_cases h0 : p.val = 0
    · have hlt : p.val < 1 := by omega
      rw [barDecode_lt k objM.{u} _ hlt, barShiftEquiv_zero k p h0]
    · have hnot : ¬ (p.val < 1) := by omega
      have hlt : p.val - 1 < k := by have := p.isLt; omega
      apply Fin.ext
      rw [barDecode_ge k objM.{u} _ hnot, Nat.mod_eq_of_lt hlt]
      change p.val - 1 = (if h : p.val = 0 then Fin.last k else ⟨p.val - 1, _⟩).val
      rw [dite_eq_right h0]
  have hsymm (k : ℕ) (c : Fin (k + 1)) :
      ((barDecode k objM.{u}).symm ⟨(0, c), fun hf ↦ by cases hf⟩).val =
        ((barShiftEquiv k).symm c).val := by
    by_cases hc : c = Fin.last k
    · subst hc
      rw [barDecode_symm_last k objM.{u} _ rfl, barShiftEquiv_symm_last k]; rfl
    · rw [barDecode_symm_ne_last k objM.{u} _ hc]
      change 1 + (mSlots objM.{u}).idxOf 0 * k + c.val =
        (if h : c = Fin.last k then (⟨0, by omega⟩ : Fin (1 + k))
          else ⟨c.val + 1, by have := c.isLt; have : c.val ≠ k := fun he ↦ h (Fin.ext he); omega⟩).val
      rw [dite_eq_right hc]
      have hidx : (mSlots objM.{u}).idxOf 0 = 0 := rfl
      rw [hidx, Nat.zero_mul, Nat.add_zero, Nat.add_comm]
  refine CategoryTheory.Functor.ext (fun I ↦ barOp_objM_eq_barNegInf_obj I) fun I₁ I₂ f ↦ ?_
  suffices hsq :
      barOp.map (show (I₁, objM.{u}) ⟶ (I₂, objM.{u}) from (f, 𝟙 objM.{u})) ≫
        eqToHom (barOp_objM_eq_barNegInf_obj I₂) =
      eqToHom (barOp_objM_eq_barNegInf_obj I₁) ≫
        barNegInfFunctor.map (augToNegInf.map (AsSmall.down.map f.unop)).op by
    have hsq' := congrArg (· ≫ eqToHom (barOp_objM_eq_barNegInf_obj I₂).symm) hsq
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hsq'
    exact hsq'
  let k := (augToNegInf.obj (AsSmall.down.obj I₁.unop)).size
  let l := (augToNegInf.obj (AsSmall.down.obj I₂.unop)).size
  have ha₁ : barArity k objM.{u} = 1 + k := by
    dsimp only [barArity]; rw [show mCount objM.{u} = 1 from rfl, Nat.one_mul]
  have ha₂ : barArity l objM.{u} = 1 + l := by
    dsimp only [barArity]; rw [show mCount objM.{u} = 1 from rfl, Nat.one_mul]
  have heq_hom {A B : LMObj.{u}} (hA : A = B) (u : ULift.{u} (Fin A.base.arity)) :
      (eqToHom hA).1.1.1.toFun (some u) =
        some ⟨⟨u.down.val, by rw [← hA]; exact u.down.isLt⟩⟩ := by
    subst hA; rfl
  have heq_fib {A B : LMObj.{u}} (hA : A = B) (j : ULift.{u} (Fin B.base.arity)) :
      (eqToHom hA).1.1.2 j = [⟨⟨j.down.val, by rw [hA]; exact j.down.isLt⟩⟩] := by
    subst hA; rfl
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · apply Pointed.Hom.ext; funext x
    cases x with
    | none =>
      exact ((barOp.map (show (I₁, objM.{u}) ⟶ (I₂, objM.{u}) from (f, 𝟙 objM.{u})) ≫
          eqToHom (barOp_objM_eq_barNegInf_obj I₂)).1.1.1.map_point).trans
        ((eqToHom (barOp_objM_eq_barNegInf_obj I₁) ≫
          barNegInfFunctor.map (augToNegInf.map (AsSmall.down.map f.unop)).op).1.1.1.map_point).symm
    | some u =>
      change (eqToHom (barOp_objM_eq_barNegInf_obj I₂)).1.1.1.toFun
          ((barOp.map (show (I₁, objM.{u}) ⟶ (I₂, objM.{u}) from (f, 𝟙 objM.{u}))).1.1.1.toFun (some u)) =
        (barNegInfFunctor.map (augToNegInf.map (AsSmall.down.map f.unop)).op).1.1.1.toFun
          ((eqToHom (barOp_objM_eq_barNegInf_obj I₁)).1.1.1.toFun (some u))
      rw [heq_hom (barOp_objM_eq_barNegInf_obj I₁) u]
      have hL : (barOp.map (show (I₁, objM.{u}) ⟶ (I₂, objM.{u}) from (f, 𝟙 objM.{u}))).1.1.1.toFun
            (some u) =
          some (ULift.up ((barDecode l objM.{u}).symm
            ⟨(0, cutPullback (augToNegInf.map (AsSmall.down.map f.unop)).1
              (augToNegInf.map (AsSmall.down.map f.unop)).2
              (barDecode k objM.{u} u.down).1.2), fun hf ↦ by cases hf⟩)) := by
        rcases hdu : barDecode k objM.{u} u.down with ⟨⟨i, c⟩, hc⟩
        have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        subst hi
        change (barIdxToFun (AsSmall.down.map f.unop) (𝟙 objM.{u})
          (some (barDecode k objM.{u} u.down))).map
          (fun q ↦ ULift.up ((barDecode l objM.{u}).symm q)) = _
        rw [hdu]
        rfl
      rw [hL]
      erw [heq_hom (barOp_objM_eq_barNegInf_obj I₂)]
      apply congrArg some; apply ULift.ext; apply Fin.ext
      change ((barDecode l objM.{u}).symm _).val = ((barShiftEquiv l).symm _).val
      rw [hsymm l]
      congr 2
      apply congrArg (cutPullback (augToNegInf.map (AsSmall.down.map f.unop)).1
        (augToNegInf.map (AsSmall.down.map f.unop)).2)
      exact hdec k ⟨u.down.val, by rw [← ha₁]; exact u.down.isLt⟩
  · funext d
    change ((eqToHom (barOp_objM_eq_barNegInf_obj I₂)).1.1.2 d).flatMap
        (barOp.map (show (I₁, objM.{u}) ⟶ (I₂, objM.{u}) from (f, 𝟙 objM.{u}))).1.1.2 =
      ((barNegInfFunctor.map (augToNegInf.map (AsSmall.down.map f.unop)).op).1.1.2 d).flatMap
        (eqToHom (barOp_objM_eq_barNegInf_obj I₁)).1.1.2
    rw [heq_fib (barOp_objM_eq_barNegInf_obj I₂) d, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hR : ((barNegInfFunctor.map (augToNegInf.map (AsSmall.down.map f.unop)).op).1.1.2 d).flatMap
        (eqToHom (barOp_objM_eq_barNegInf_obj I₁)).1.1.2 =
        ((List.finRange (k + 1)).filter
          (fun c ↦ decide (cutPullback (augToNegInf.map (AsSmall.down.map f.unop)).1
            (augToNegInf.map (AsSmall.down.map f.unop)).2 c = barShiftEquiv l d.down))).map
          (fun c ↦ ULift.up ⟨((barShiftEquiv k).symm c).val,
            by change ((barShiftEquiv k).symm c).val < barArity k objM.{u}
               rw [ha₁]; exact ((barShiftEquiv k).symm c).isLt⟩) := by
      have hfm : ∀ L : List (Fin (k + 1)),
          (L.map (fun c ↦ ULift.up ((barShiftEquiv k).symm c))).flatMap
            (eqToHom (barOp_objM_eq_barNegInf_obj I₁)).1.1.2 =
          L.map (fun c ↦ ULift.up ⟨((barShiftEquiv k).symm c).val,
            by change ((barShiftEquiv k).symm c).val < barArity k objM.{u}
               rw [ha₁]; exact ((barShiftEquiv k).symm c).isLt⟩) := by
        intro L
        induction L with
        | nil => rfl
        | cons c t ih =>
          rw [List.map_cons, List.map_cons]
          erw [List.flatMap_cons, heq_fib (barOp_objM_eq_barNegInf_obj I₁)]
          rw [List.singleton_append, ih]
      exact hfm _
    rw [hR]
    change (barIdxFiber (AsSmall.down.map f.unop) (𝟙 objM.{u}) (barDecode l objM.{u} _)).map
        (fun q ↦ ULift.up ((barDecode k objM.{u}).symm q)) = _
    have hdec_d : (barDecode l objM.{u} ⟨d.down.val, by rw [ha₂]; exact d.down.isLt⟩).1.2 =
        barShiftEquiv l d.down := hdec l d.down
    rcases hdd : barDecode l objM.{u} ⟨d.down.val, by rw [ha₂]; exact d.down.isLt⟩ with ⟨⟨j, c0⟩, hj⟩
    rw [hdd] at hdec_d
    have hj0 : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst hj0
    dsimp only at hdec_d
    subst hdec_d
    dsimp only [barIdxFiber]
    have h1 : (𝟙 objM.{u} : objM.{u} ⟶ objM.{u}).1.1.2 ⟨0⟩ = [⟨0⟩] := rfl
    erw [hdd]
    rw [ite_eq_left rfl, h1, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      dite_eq_left rfl, List.map_map]
    apply List.map_congr_left
    intro c _
    apply ULift.ext; apply Fin.ext
    exact hsymm k c

/-! ### Part 3: Bar action on `LModObjOfMonad C T`, `barFamily`, `barSplit`, and `barSimplicial` -/

private theorem isHomLift_lmForget_iff {X Y : LMObj.{u}} {f : X.base ⟶ Y.base} (φ : X ⟶ Y) :
    lmForget.{u}.IsHomLift f φ ↔ φ.1.1.1 = f :=
  ⟨fun h ↦ (@IsHomLift.eq_of_isHomLift _ _ _ _ lmForget X Y f φ h).symm,
    fun h ↦ h ▸ IsHomLift.map (p := lmForget) φ⟩

/-- Every morphism in `LMObj` whose underlying `FinitePointed` morphism is inert is
strongly cocartesian for `lmForget : LMObj ⥤ FinitePointed`. -/
theorem isStronglyCocartesian_lmForget_of_inert {X Y : LMObj.{u}} (ψ : X ⟶ Y)
    (hψ : HASpec.BarrBeck.inert ψ.1.1.1) :
    lmForget.{u}.IsStronglyCocartesian (lmForget.{u}.map ψ) ψ where
  universal_property' {Z} g α hα := by
    have hg : ψ.1.1.1 ≫ g = α.1.1.1 := ((isHomLift_lmForget_iff α).1 hα).symm
    have hfib_len : ∀ j : ULift.{u} (Fin Y.base.arity),
        ∃ i : ULift.{u} (Fin X.base.arity), ψ.1.1.2 j = [i] := by
      intro j
      obtain ⟨x, hx, huniq⟩ := hψ j
      cases x with
      | none => rw [ψ.1.1.1.map_point] at hx; cases hx
      | some i =>
        refine ⟨i, List.perm_singleton.1 ?_⟩
        rw [List.perm_ext_iff_of_nodup (ψ.1.2.1 j) (List.nodup_singleton i)]
        intro a
        rw [ψ.1.2.2 j a, List.mem_singleton]
        exact ⟨fun ha ↦ Option.some.inj (huniq (some a) ha), fun ha ↦ ha ▸ hx⟩
    have hisM : ∀ (i : ULift.{u} (Fin X.base.arity)) (j : ULift.{u} (Fin Y.base.arity)),
        ψ.1.1.1.toFun (some i) = some j → X.isModule i = Y.isModule j := by
      intro i j hij
      cases hY : Y.isModule j with
      | true =>
        obtain ⟨es, x₀, hψj, _, hx₀⟩ := ψ.2.2 j hY
        obtain ⟨i₀, hi₀⟩ := hfib_len j
        have heq : es ++ [x₀] = [i₀] := hψj.symm.trans hi₀
        have hmem : i ∈ ψ.1.1.2 j := (ψ.1.2.2 j i).2 hij
        rw [hi₀, List.mem_singleton] at hmem
        have hx₀_eq : x₀ = i₀ := by
          have hm : x₀ ∈ es ++ [x₀] := List.mem_append_right _ (List.mem_singleton_self _)
          rw [heq, List.mem_singleton] at hm
          exact hm
        rw [hmem, ← hx₀_eq, hx₀]
      | false =>
        cases hX : X.isModule i with
        | false => rfl
        | true => exact absurd ((ψ.2.1 i j hX hij).symm.trans hY) (by decide)
    let pre (j : ULift.{u} (Fin Y.base.arity)) : ULift.{u} (Fin X.base.arity) :=
      Classical.choose (hfib_len j)
    have hpre (j : ULift.{u} (Fin Y.base.arity)) : ψ.1.1.2 j = [pre j] :=
      Classical.choose_spec (hfib_len j)
    have hpre_fun (j : ULift.{u} (Fin Y.base.arity)) : ψ.1.1.1.toFun (some (pre j)) = some j :=
      (ψ.1.2.2 j (pre j)).1 (by rw [hpre j]; exact List.mem_singleton_self _)
    have hpre_eq : ∀ (i : ULift.{u} (Fin X.base.arity)) (j : ULift.{u} (Fin Y.base.arity)),
        ψ.1.1.1.toFun (some i) = some j → i = pre j := by
      intro i j hij
      have hm : i ∈ ψ.1.1.2 j := (ψ.1.2.2 j i).2 hij
      rw [hpre j, List.mem_singleton] at hm
      exact hm
    let fib (k : ULift.{u} (Fin Z.base.arity)) : List (ULift.{u} (Fin Y.base.arity)) :=
      (α.1.1.2 k).filterMap (fun i ↦ ψ.1.1.1.toFun (some i))
    have hfib_flat (k : ULift.{u} (Fin Z.base.arity)) :
        (fib k).flatMap ψ.1.1.2 = α.1.1.2 k := by
      have hstep : ∀ L : List (ULift.{u} (Fin X.base.arity)),
          (∀ i ∈ L, α.1.1.1.toFun (some i) = some k) →
          (L.filterMap (fun i ↦ ψ.1.1.1.toFun (some i))).flatMap ψ.1.1.2 = L := by
        intro L hL
        induction L with
        | nil => rfl
        | cons a t ih =>
          have ha : α.1.1.1.toFun (some a) = some k := hL a (List.mem_cons_self ..)
          have hga : g.toFun (ψ.1.1.1.toFun (some a)) = some k := by
            have := congrArg (fun h : X.base ⟶ Z.base ↦ h.toFun (some a)) hg
            exact this.trans ha
          cases hψa : ψ.1.1.1.toFun (some a) with
          | none =>
            rw [hψa] at hga
            exact (Option.some_ne_none k (show some k = none from hga.symm.trans g.map_point)).elim
          | some j =>
            rw [List.filterMap_cons, hψa, List.flatMap_cons, hpre j, ← hpre_eq a j hψa,
              List.singleton_append, ih (fun i hi ↦ hL i (List.mem_cons_of_mem _ hi))]
      exact hstep (α.1.1.2 k) (fun i hi ↦ (α.1.2.2 k i).1 hi)
    have hfib_mem (k : ULift.{u} (Fin Z.base.arity)) (j : ULift.{u} (Fin Y.base.arity)) :
        j ∈ fib k ↔ g.toFun (some j) = some k := by
      simp only [fib, List.mem_filterMap]
      constructor
      · rintro ⟨i, hi, hij⟩
        have ha : α.1.1.1.toFun (some i) = some k := (α.1.2.2 k i).1 hi
        have hga : g.toFun (ψ.1.1.1.toFun (some i)) = some k := by
          have := congrArg (fun h : X.base ⟶ Z.base ↦ h.toFun (some i)) hg
          exact this.trans ha
        rwa [hij] at hga
      · intro hgj
        refine ⟨pre j, (α.1.2.2 k (pre j)).2 ?_, hpre_fun j⟩
        have h1 := congrArg (fun h : X.base ⟶ Z.base ↦ h.toFun (some (pre j))) hg
        exact h1.symm.trans ((congrArg g.toFun (hpre_fun j)).trans hgj)
    have hfib_nodup (k : ULift.{u} (Fin Z.base.arity)) : (fib k).Nodup := by
      have hnd : ((fib k).flatMap ψ.1.1.2).Nodup := by rw [hfib_flat k]; exact α.1.2.1 k
      have hmap : (fib k).flatMap ψ.1.1.2 = (fib k).map pre := by
        induction (fib k) with
        | nil => rfl
        | cons j t ih => rw [List.flatMap_cons, hpre j, List.singleton_append, List.map_cons, ih]
      rw [hmap] at hnd
      exact List.Nodup.of_map pre hnd
    let β : Y ⟶ Z :=
      ⟨⟨(g, fib), ⟨hfib_nodup, hfib_mem⟩⟩,
       ⟨fun j k hj hjk ↦ by
          have hi : X.isModule (pre j) = true := (hisM (pre j) j (hpre_fun j)).trans hj
          have hα' : α.1.1.1.toFun (some (pre j)) = some k := by
            have h1 := congrArg (fun h : X.base ⟶ Z.base ↦ h.toFun (some (pre j))) hg
            exact h1.symm.trans ((congrArg g.toFun (hpre_fun j)).trans hjk)
          exact α.2.1 (pre j) k hi hα',
        fun k hk ↦ by
          obtain ⟨es, x₀, hαk, hes, hx₀⟩ := α.2.2 k hk
          have hx₀_ne : ψ.1.1.1.toFun (some x₀) ≠ none := by
            intro hnone
            have hαx : α.1.1.1.toFun (some x₀) = some k :=
              (α.1.2.2 k x₀).1 (by rw [hαk]; exact List.mem_append_right _ (List.mem_singleton_self _))
            have h1 := congrArg (fun h : X.base ⟶ Z.base ↦ h.toFun (some x₀)) hg
            change g.toFun (ψ.1.1.1.toFun (some x₀)) = α.1.1.1.toFun (some x₀) at h1
            rw [hnone, hαx] at h1
            exact Option.some_ne_none k (h1.symm.trans g.map_point)
          obtain ⟨y₀, hy₀⟩ := Option.ne_none_iff_exists'.1 hx₀_ne
          refine ⟨es.filterMap (fun i ↦ ψ.1.1.1.toFun (some i)), y₀, ?_, ?_, ?_⟩
          · dsimp only [fib]
            rw [hαk, List.filterMap_append, List.filterMap_cons, hy₀, List.filterMap_nil]
          · intro j hj
            rw [List.mem_filterMap] at hj
            obtain ⟨i, hi, hij⟩ := hj
            exact (hisM i j hij).symm.trans (hes i hi)
          · exact (hisM x₀ y₀ hy₀).symm.trans hx₀⟩⟩
    refine ⟨β, ⟨(isHomLift_lmForget_iff β).2 rfl, ?_⟩, ?_⟩
    · apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact hg
      · funext k; exact hfib_flat k
    · intro β' ⟨hβ'_lift, hcomp⟩
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact (isHomLift_lmForget_iff β').1 hβ'_lift
      · funext k
        have h1 : (β'.1.1.2 k).flatMap ψ.1.1.2 = (fib k).flatMap ψ.1.1.2 :=
          (congrArg (fun h : X ⟶ Z ↦ h.1.1.2 k) hcomp).trans (hfib_flat k).symm
        have hmap : ∀ L : List (ULift.{u} (Fin Y.base.arity)), L.flatMap ψ.1.1.2 = L.map pre := by
          intro L; induction L with
          | nil => rfl
          | cons j t ih => rw [List.flatMap_cons, hpre j, List.singleton_append, List.map_cons, ih]
        rw [hmap, hmap] at h1
        exact List.map_injective_iff.2 (fun j₁ j₂ h ↦
          Option.some.inj ((hpre_fun j₁).symm.trans
            ((congrArg (fun i ↦ ψ.1.1.1.toFun (some i)) h).trans (hpre_fun j₂)))) h1

/-- Any inert morphism in `LMObj` gives an inert edge in `LM`. -/
theorem inertEdge_lmMap_of_inert {X Y : LMObj.{u}} (ψ : X ⟶ Y)
    (hψ : HASpec.BarrBeck.inert ψ.1.1.1) :
    HASpec.BarrBeck.inertEdge lmMap.{u} (nerveEdge ψ) := by
  refine ⟨⟨X.base, Y.base, ψ.1.1.1, ?_, hψ⟩, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact nerveMap_app_mk₁ lmForget ψ
  · have := isStronglyCocartesian_lmForget_of_inert ψ hψ
    exact Quasicategory.isCocartesianEdge_nerveMap lmForget ψ

/-- An edge in `LM` is inert iff its underlying `LMObj` morphism is inert. -/
theorem inert_of_inertEdge_lmMap (e : (Δ[1] : SSet.{u}) ⟶ LM.{u})
    (he : HASpec.BarrBeck.inertEdge lmMap.{u} e) :
    HASpec.BarrBeck.inert (ComposableArrows.arrowEquiv (SSet.yonedaEquiv e)).hom.1.1.1 := by
  obtain ⟨⟨M, N, f, hf_eq, hf_in⟩, _⟩ := he
  let arr := ComposableArrows.arrowEquiv (SSet.yonedaEquiv e)
  have he_eq : e = nerveEdge arr.hom := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv e = ComposableArrows.arrowEquiv.symm arr
    exact (Equiv.symm_apply_apply _ _).symm
  have hedge : nerveEdge arr.hom.1.1.1 = nerveEdge f := by
    have h1 : nerveEdge arr.hom ≫ lmMap = nerveEdge arr.hom.1.1.1 := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact nerveMap_app_mk₁ lmForget arr.hom
    rw [← h1, ← he_eq]; exact hf_eq
  have hArr : Arrow.mk arr.hom.1.1.1 = Arrow.mk f :=
    ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective hedge)
  have hIn : ∀ {A B : FinitePointed.{u}} (g : A ⟶ B),
      Arrow.mk g = Arrow.mk f → HASpec.BarrBeck.inert g := by
    rintro A B g h; cases h; exact hf_in
  exact hIn _ hArr

/-- Every morphism `barOp.map (𝟙 I, φ)` for inert `φ` is inert. -/
theorem barOp_map_id_isInert (I : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ)
    {X Y : LMObj.{u}} (φ : X ⟶ Y) (hφ : HASpec.BarrBeck.inert φ.1.1.1) :
    HASpec.BarrBeck.inert
      (barOp.map (show (I, X) ⟶ (I, Y) from (𝟙 I, φ))).1.1.1 := by
  let k := (augToNegInf.obj (AsSmall.down.obj I.unop)).size
  intro j
  have hlen : ∀ y : ULift.{u} (Fin Y.base.arity),
      ∃ x : ULift.{u} (Fin X.base.arity), φ.1.1.2 y = [x] := by
    intro y
    obtain ⟨u, hu, huniq⟩ := hφ y
    cases u with
    | none => rw [φ.1.1.1.map_point] at hu; cases hu
    | some x =>
      refine ⟨x, List.perm_singleton.1 ?_⟩
      rw [List.perm_ext_iff_of_nodup (φ.1.2.1 y) (List.nodup_singleton x)]
      intro a
      rw [φ.1.2.2 y a, List.mem_singleton]
      exact ⟨fun ha ↦ Option.some.inj (huniq (some a) ha), fun ha ↦ ha ▸ hu⟩
  have hfib_singleton : ∃ i : ULift.{u} (Fin (barOpObj (I, X)).base.arity),
      (barOp.map (show (I, X) ⟶ (I, Y) from (𝟙 I, φ))).1.1.2 j = [i] := by
    change ∃ i, (barIdxFiber (AsSmall.down.map (𝟙 I).unop) φ
        (barDecode k Y j.down)).map (fun q ↦ ULift.up ((barDecode k X).symm q)) = [i]
    rcases hdj : barDecode k Y j.down with ⟨⟨y, c⟩, hc⟩
    obtain ⟨x, hx⟩ := hlen ⟨y⟩
    have hid : AsSmall.down.map (𝟙 I).unop = 𝟙 (AsSmall.down.obj I.unop) :=
      AsSmall.down.map_id _
    have hcut : ∀ d : Fin (k + 1),
        cutPullback (augToNegInf.map (AsSmall.down.map (𝟙 I).unop)).1
          (augToNegInf.map (AsSmall.down.map (𝟙 I).unop)).2 d = d := by
      intro d
      have hm : augToNegInf.map (AsSmall.down.map (𝟙 I).unop) =
          (⟨OrderHom.id, rfl⟩ : augToNegInf.obj (AsSmall.down.obj I.unop) ⟶
            augToNegInf.obj (AsSmall.down.obj I.unop)) := by
        rw [hid, augToNegInf.map_id]; rfl
      have h1 : cutPullback (augToNegInf.map (AsSmall.down.map (𝟙 I).unop)).1
          (augToNegInf.map (AsSmall.down.map (𝟙 I).unop)).2 d =
          cutPullback (OrderHom.id : Fin (k + 1) →o Fin (k + 1)) rfl d :=
        congrArg (fun h : augToNegInf.obj (AsSmall.down.obj I.unop) ⟶ _ ↦ cutPullback h.1 h.2 d) hm
      exact h1.trans (cutPullback_id d)
    have hfilt : (List.finRange (k + 1)).filter
        (fun d ↦ decide (cutPullback (augToNegInf.map (AsSmall.down.map (𝟙 I).unop)).1
          (augToNegInf.map (AsSmall.down.map (𝟙 I).unop)).2 d = c)) = [c] := by
      apply List.perm_singleton.1
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_singleton c)]
      intro d
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        List.mem_singleton]
      exact ⟨fun h ↦ (hcut d).symm.trans h, fun h ↦ (hcut d).trans h⟩
    dsimp only [barIdxFiber]
    by_cases hy : Y.isModule ⟨y⟩ = true
    · rw [ite_eq_left hy, hx, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hxM : X.isModule x = true := by
        obtain ⟨es, x₀, hφy, _, hx₀⟩ := φ.2.2 ⟨y⟩ hy
        have hm : x₀ ∈ φ.1.1.2 ⟨y⟩ := by rw [hφy]; exact List.mem_append_right _ (List.mem_singleton_self _)
        rw [hx, List.mem_singleton] at hm
        exact hm ▸ hx₀
      rw [dite_eq_left hxM, hfilt, List.map_singleton, List.map_singleton]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right hy, hx, List.map_singleton, List.map_singleton]
      exact ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := hfib_singleton
  refine ⟨some i, ((barOp.map (show (I, X) ⟶ (I, Y) from (𝟙 I, φ))).1.2.2 j i).1
    (by rw [hi]; exact List.mem_singleton_self _), ?_⟩
  intro u hu
  cases u with
  | none => rw [(barOp.map (show (I, X) ⟶ (I, Y) from (𝟙 I, φ))).1.1.1.map_point] at hu; cases hu
  | some a =>
    have ha := ((barOp.map (show (I, X) ⟶ (I, Y) from (𝟙 I, φ))).1.2.2 j a).2 hu
    erw [hi, List.mem_singleton] at ha
    exact congrArg some ha

private theorem δ_one_nerveEdge' {A : Type u} [SmallCategory A] {a b : A} (f : a ⟶ b) :
    stdSimplex.δ (1 : Fin 2) ≫ nerveEdge f = SSet.const (nerveEquiv.symm a) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  erw [SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

private theorem δ_zero_nerveEdge' {A : Type u} [SmallCategory A] {a b : A} (f : a ⟶ b) :
    stdSimplex.δ (0 : Fin 2) ≫ nerveEdge f = SSet.const (nerveEquiv.symm b) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  erw [SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

/-- General bar-action builder: given a functor `Φ : A × LMObj ⥤ LMObj` with a collapse
natural transformation `κ : Φ ⟶ Prod.snd` that preserves inert morphisms on each fiber and
restricts to `eqToHom` on `assocToLM`, induces a functor
`nerve A ⊗ LModObjOfMonad C T ⟶ LModObjOfMonad C T`. -/
@[no_expose] def mkBarAction {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    {A : Type u} [SmallCategory A]
    (Φ : A × LMObj.{u} ⥤ LMObj.{u})
    (κ : Φ ⟶ CategoryTheory.Prod.snd A LMObj.{u})
    (hInert : ∀ (a : A) {X Y : LMObj.{u}} (φ : X ⟶ Y),
      HASpec.BarrBeck.inert φ.1.1.1 →
      HASpec.BarrBeck.inert (Φ.map (show (a, X) ⟶ (a, Y) from (𝟙 a, φ))).1.1.1)
    (hAssoc : Functor.prod (𝟭 A) assocToLM.{u} ⋙ Φ =
      CategoryTheory.Prod.snd A AssocObj.{u} ⋙ assocToLM.{u})
    (hκAssoc : ∀ (a : A) (X : AssocObj.{u}),
      κ.app (a, assocToLM.obj X) =
        eqToHom (congrArg (fun F : A × AssocObj.{u} ⥤ LMObj.{u} ↦ F.obj (a, X)) hAssoc)) :
    nerve A ⊗ LModObjOfMonad C T ⟶ LModObjOfMonad C T := by
  let B := LModObjOfMonad C T
  let fstB : B ⟶ (LModObj C : SSet.{u}) :=
    pullback.fst (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
  let fam : LM.{u} ⊗ B ⟶ ActObj C :=
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).val
  have hfam_proj : fam ≫ ActObjProj C = fst LM.{u} B := by
    simpa [Category.comp_id] using
      (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).property
  let swap : LM.{u} ⊗ (nerve A ⊗ B) ⟶ (nerve A ⊗ LM.{u}) ⊗ B :=
    (α_ LM.{u} (nerve A) B).inv ≫ ((β_ LM.{u} (nerve A)).hom ▷ B)
  let baseNerve : LM.{u} ⊗ (nerve A ⊗ B) ⟶ nerve (A × LMObj.{u}) :=
    swap ≫ fst (nerve A ⊗ LM.{u}) B ≫ (barNerveProdIso A LMObj.{u}).hom
  let pullLift : LM.{u} ⊗ (nerve A ⊗ B) ⟶ relativeNerve (Φ ⋙ FObj C) :=
    (isPullback_relativeNerveReindex Φ (FObj C)).lift
      (swap ≫ (((barNerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam)
      baseNerve
      (by
        change (swap ≫ (((barNerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam) ≫ ActObjProj C =
          baseNerve ≫ nerveMap Φ
        rw [Category.assoc, Category.assoc, Category.assoc, hfam_proj, whiskerRight_fst]
        dsimp only [baseNerve, swap]; simp only [Category.assoc])
  let pushFam : LM.{u} ⊗ (nerve A ⊗ B) ⟶ ActObj C :=
    pullLift ≫ relativeNerveMap (Functor.whiskerRight κ (FObj C)) ≫
      relativeNerveReindex (CategoryTheory.Prod.snd A LMObj.{u}) (FObj C)
  have hpush_proj : pushFam ≫ ActObjProj C = fst LM.{u} (nerve A ⊗ B) := by
    dsimp only [pushFam]
    rw [Category.assoc, Category.assoc,
      (isPullback_relativeNerveReindex (CategoryTheory.Prod.snd A LMObj.{u}) (FObj C)).w,
      ← Category.assoc _ (relativeNerveProjection _), relativeNerveMap_projection,
      ← Category.assoc pullLift, (isPullback_relativeNerveReindex Φ (FObj C)).lift_snd]
    dsimp only [baseNerve, swap]
    rw [Category.assoc, Category.assoc, Category.assoc, barNerveProdIso_hom_comp_snd]
    simp
  let rawMap : nerve A ⊗ B ⟶ FunOver (𝟙 LM.{u}) (ActObjProj C) :=
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (nerve A ⊗ B)).symm
      ⟨pushFam, by rw [hpush_proj, Category.comp_id]⟩
  -- Check that every vertex `(a, M)` gives an operad map `LM ⟶ ActObj C`.
  have hAlg : Subcomplex.range rawMap ≤ LModObj C := by
    apply HigherToposTheory.range_le_fullSubcategory_of_vertices
    intro v
    change HASpec.BarrBeck.isOperadMap (𝟙 LM.{u} ≫ lmMap.{u}) (ActObjProj C ≫ lmMap.{u})
      (overMap (rawMap.app (op ⦋0⦌) v))
    rw [Category.id_comp]
    let a : A := ((fst (nerve A) B).app (op ⦋0⦌) v).obj 0
    let M : B _⦋0⦌ := (snd (nerve A) B).app (op ⦋0⦌) v
    let Φa : LMObj.{u} ⥤ LMObj.{u} :=
      (Functor.diag LMObj.{u}) ⋙ Functor.prod ((Functor.const LMObj.{u}).obj a) (𝟭 LMObj.{u}) ⋙ Φ
    let κa : Φa ⟶ 𝟭 LMObj.{u} :=
      { app := fun X ↦ κ.app (a, X)
        naturality := fun _ _ f ↦ κ.naturality (show (a, _) ⟶ (a, _) from (𝟙 a, f)) }
    let mMap : LM.{u} ⟶ ActObj C := overMap ((LModObj C).ι.app (op ⦋0⦌) (fstB.app (op ⦋0⦌) M))
    have hM_op : HASpec.BarrBeck.isOperadMap lmMap.{u} (ActObjProj C ≫ lmMap.{u}) mMap := by
      have h := (mem_fullSubcategory_obj_zero _ _).1 (fstB.app (op ⦋0⦌) M).2
      change HASpec.BarrBeck.isOperadMap (𝟙 LM.{u} ≫ lmMap.{u}) (ActObjProj C ≫ lmMap.{u}) mMap at h
      rwa [Category.id_comp] at h
    have hover : overMap (rawMap.app (op ⦋0⦌) v) =
        (isPullback_relativeNerveReindex Φa (FObj C)).lift (nerveMap Φa ≫ mMap) (𝟙 LM.{u})
          (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) ≫
          relativeNerveMap (Functor.whiskerRight κa (FObj C)) := by
      have hv : SSet.yonedaEquiv.symm (rawMap.app (op ⦋0⦌) v) =
          SSet.yonedaEquiv.symm v ≫ rawMap := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      unfold overMap
      rw [hv, sectionSpaceHomEquiv_comp_parameter]
      have happ : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (nerve A ⊗ B) rawMap).val =
          pushFam := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [happ]
      let sec0 : LM.{u} ⟶ LM.{u} ⊗ (nerve A ⊗ B) :=
        lift (𝟙 LM.{u}) (stdSimplex.isTerminalObj₀.from LM.{u}) ≫ (LM.{u} ◁ SSet.yonedaEquiv.symm v)
      have hsec_base : sec0 ≫ baseNerve =
          nerveMap ((Functor.diag LMObj.{u}) ⋙
            Functor.prod ((Functor.const LMObj.{u}).obj a) (𝟭 LMObj.{u})) := by
        apply (Iso.cancel_iso_inv_right _ _ (barNerveProdIso A LMObj.{u})).1
        apply CartesianMonoidalCategory.hom_ext
        · have hfst : SSet.yonedaEquiv.symm v ≫ fst (nerve A) B =
              SSet.const (nerveEquiv.symm a) := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            erw [SSet.yonedaEquiv_const]
            exact ComposableArrows.ext₀ rfl
          have hL : sec0 ≫ baseNerve ≫ (barNerveProdIso A LMObj.{u}).inv ≫ fst (nerve A) LM.{u} =
              stdSimplex.isTerminalObj₀.from LM.{u} ≫ SSet.yonedaEquiv.symm v ≫ fst (nerve A) B := by
            dsimp only [sec0, baseNerve, swap]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
            simp
          rw [Category.assoc, Category.assoc, hL, hfst, Category.assoc, barNerveProdIso_inv_comp_fst]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
          rfl
        · have hL : sec0 ≫ baseNerve ≫ (barNerveProdIso A LMObj.{u}).inv ≫ snd (nerve A) LM.{u} =
              𝟙 LM.{u} := by
            dsimp only [sec0, baseNerve, swap]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
            simp
          rw [Category.assoc, Category.assoc, hL, Category.assoc, barNerveProdIso_inv_comp_snd]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      have hsec_fam : sec0 ≫ swap ≫ (((barNerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam =
          nerveMap Φa ≫ mMap := by
        have hcomp : sec0 ≫ swap ≫ (((barNerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) =
            lift (nerveMap Φa) (stdSimplex.isTerminalObj₀.from LM.{u} ≫
              SSet.yonedaEquiv.symm v ≫ snd (nerve A) B) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, lift_fst, whiskerRight_fst]
            have h1 : sec0 ≫ swap ≫ fst (nerve A ⊗ LM.{u}) B ≫
                (barNerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ =
                (sec0 ≫ baseNerve) ≫ nerveMap Φ := by
              dsimp only [baseNerve]; simp only [Category.assoc]
            erw [h1, hsec_base]
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
          · dsimp only [sec0, swap]
            simp
        have hassoc : sec0 ≫ swap ≫ (((barNerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam =
            (sec0 ≫ swap ≫ (((barNerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B)) ≫ fam := by
          simp only [Category.assoc]
        rw [hassoc, hcomp]
        have hsnd : SSet.yonedaEquiv.symm v ≫ snd (nerve A) B = SSet.yonedaEquiv.symm M := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hsnd]
        have hlift : lift (nerveMap Φa) (stdSimplex.isTerminalObj₀.from LM.{u} ≫
            SSet.yonedaEquiv.symm M) =
            nerveMap Φa ≫ lift (𝟙 LM.{u}) (stdSimplex.isTerminalObj₀.from LM.{u}) ≫
              (LM.{u} ◁ SSet.yonedaEquiv.symm M) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp
        rw [hlift, Category.assoc, Category.assoc]
        congr 1
        dsimp only [fam]
        rw [← sectionSpaceHomEquiv_comp_parameter]
        have hM1 : SSet.yonedaEquiv.symm M ≫ fstB ≫ (LModObj C).ι =
            SSet.yonedaEquiv.symm ((LModObj C).ι.app (op ⦋0⦌) (fstB.app (op ⦋0⦌) M)) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
        rw [hM1]
        dsimp only [mMap]
        rw [← fst_comp_overMap, ← Category.assoc, lift_fst, Category.id_comp]
      change sec0 ≫ pushFam = _
      dsimp only [pushFam]
      rw [← Category.assoc, ← Category.assoc]
      have hpull : sec0 ≫ pullLift =
          (isPullback_relativeNerveReindex Φa (FObj C)).lift (nerveMap Φa ≫ mMap) (𝟙 LM.{u})
            (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) ≫
          relativeNerveReindex ((Functor.diag LMObj.{u}) ⋙
            Functor.prod ((Functor.const LMObj.{u}).obj a) (𝟭 LMObj.{u})) (Φ ⋙ FObj C) := by
        apply (isPullback_relativeNerveReindex Φ (FObj C)).hom_ext
        · have hre : relativeNerveReindex ((Functor.diag LMObj.{u}) ⋙
              Functor.prod ((Functor.const LMObj.{u}).obj a) (𝟭 LMObj.{u})) (Φ ⋙ FObj C) ≫
              relativeNerveReindex Φ (FObj C) =
              relativeNerveReindex Φa (FObj C) := by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
            exact RelativeNerve.Simplex.ext_value rfl fun _ ↦ HEq.rfl
          rw [Category.assoc sec0, Category.assoc (IsPullback.lift _ _ _ _)]
          erw [IsPullback.lift_fst, hre, IsPullback.lift_fst]
          exact hsec_fam
        · rw [Category.assoc sec0, Category.assoc (IsPullback.lift _ _ _ _),
            (isPullback_relativeNerveReindex ((Functor.diag LMObj.{u}) ⋙
              Functor.prod ((Functor.const LMObj.{u}).obj a) (𝟭 LMObj.{u})) (Φ ⋙ FObj C)).w,
            ← Category.assoc (IsPullback.lift _ _ _ _)]
          erw [IsPullback.lift_snd, IsPullback.lift_snd, Category.id_comp]
          exact hsec_base
      rw [hpull, Category.assoc, Category.assoc]
      congr 1
    rw [hover]
    have hover_proj : ((isPullback_relativeNerveReindex Φa (FObj C)).lift (nerveMap Φa ≫ mMap)
        (𝟙 LM.{u}) (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) ≫
        relativeNerveMap (Functor.whiskerRight κa (FObj C))) ≫ ActObjProj C = 𝟙 LM.{u} := by
      rw [Category.assoc]
      erw [relativeNerveMap_projection, IsPullback.lift_snd]
    refine ⟨by rw [← Category.assoc, hover_proj, Category.id_comp], fun e he ↦ ?_⟩
    let arr := ComposableArrows.arrowEquiv (SSet.yonedaEquiv e)
    have he_eq : e = nerveEdge arr.hom := by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv e = ComposableArrows.arrowEquiv.symm arr
      exact (Equiv.symm_apply_apply _ _).symm
    have hΦa_e : e ≫ nerveMap Φa = nerveEdge (Φa.map arr.hom) := by
      rw [he_eq]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact nerveMap_app_mk₁ Φa arr.hom
    have hInertΦ : HASpec.BarrBeck.inertEdge lmMap.{u} (e ≫ nerveMap Φa) := by
      rw [hΦa_e]
      exact inertEdge_lmMap_of_inert (Φa.map arr.hom)
        (hInert a arr.hom (inert_of_inertEdge_lmMap e he))
    have hMe : HASpec.BarrBeck.inertEdge (ActObjProj C ≫ lmMap.{u})
        ((e ≫ nerveMap Φa) ≫ mMap) := hM_op.2 _ hInertΦ
    have hInner : InnerFibration (ActObjProj C) :=
      RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fObj C)
    have hCocM : IsCocartesianEdge (ActObjProj C) ((e ≫ nerveMap Φa) ≫ mMap) :=
      (isCocartesianEdge_comp_iff_of_image (ActObjProj C) lmMap.{u} _
        (by rw [Category.assoc, overMap_over, Category.comp_id]; exact hInertΦ.2)).1 hMe.2
    have hCocLift : IsCocartesianEdge (relativeNerveProjection (Φa ⋙ FObj C))
        (e ≫ (isPullback_relativeNerveReindex Φa (FObj C)).lift (nerveMap Φa ≫ mMap) (𝟙 LM.{u})
          (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp])) := by
      rw [isCocartesianEdge_relativeNerveReindex Φa (quasicategory_fObj C), Category.assoc,
        IsPullback.lift_fst, ← Category.assoc]
      exact hCocM
    have hCocRes : IsCocartesianEdge (ActObjProj C)
        (e ≫ (isPullback_relativeNerveReindex Φa (FObj C)).lift (nerveMap Φa ≫ mMap) (𝟙 LM.{u})
          (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) ≫
          relativeNerveMap (Functor.whiskerRight κa (FObj C))) := by
      rw [← Category.assoc]
      exact isCocartesianEdge_relativeNerveMap (fun X ↦ quasicategory_fObj C (Φa.obj X))
        (quasicategory_fObj C) (Functor.whiskerRight κa (FObj C)) _ hCocLift
    have hImg : (e ≫ (isPullback_relativeNerveReindex Φa (FObj C)).lift (nerveMap Φa ≫ mMap)
        (𝟙 LM.{u}) (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]) ≫
        relativeNerveMap (Functor.whiskerRight κa (FObj C))) ≫ ActObjProj C = e := by
      rw [Category.assoc, hover_proj, Category.comp_id]
    refine ⟨?_, ?_⟩
    · obtain ⟨M, N, f, hf_eq, hf_in⟩ := he.1
      exact ⟨M, N, f, by rw [← Category.assoc, hImg]; exact hf_eq, hf_in⟩
    · exact (isCocartesianEdge_comp_iff_of_image (ActObjProj C) lmMap.{u} _
        (by rw [hImg]; exact he.2)).2 hCocRes
  let liftMod : nerve A ⊗ B ⟶ (LModObj C : SSet.{u}) := Subcomplex.lift rawMap hAlg
  -- Check that restriction to `Assoc` equals `T` strictly.
  have hRes : liftMod ≫ restrictObj C =
      stdSimplex.isTerminalObj₀.from (nerve A ⊗ B) ≫
        SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) := by
    have hB_res : fstB ≫ restrictObj C =
        stdSimplex.isTerminalObj₀.from B ≫ SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) := by
      have hcond := pullback.condition (f := restrictObj C)
        (g := (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _))
      dsimp only [fstB]
      rw [hcond]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hTarget : stdSimplex.isTerminalObj₀.from (nerve A ⊗ B) ≫
        SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) = snd (nerve A) B ≫ fstB ≫ restrictObj C := by
      rw [hB_res, ← Category.assoc]
      congr 1
    rw [hTarget]
    apply (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (nerve A ⊗ B)).injective
    apply Subtype.ext
    apply (isPullback_endOpToActObj C).hom_ext
    · rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_parameter,
        sectionSpaceHomEquiv_comp_parameter, Category.assoc, Category.assoc, Category.assoc,
        sectionSpaceHomEquiv_restrictObj_comp_endOpToActObj]
      simp only [← Category.assoc]
      rw [whisker_exchange, Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc _ (assocIncl ▷ _), whisker_exchange, Category.assoc]
      have hL1 : (LM.{u} ◁ liftMod) ≫
          (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val =
          pushFam := by
        rw [← sectionSpaceHomEquiv_comp_parameter]
        have : liftMod ≫ (LModObj C).ι = rawMap := Subcomplex.lift_ι _ _
        rw [this]
        exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hR1 : (LM.{u} ◁ fstB) ≫
          (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val =
          fam := by
        rw [← sectionSpaceHomEquiv_comp_parameter]
      rw [hL1, hR1]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
      let aArr : ComposableArrows A d.unop.len := (fst (nerve A) B).app d p.2
      let xArr : ComposableArrows AssocObj.{u} d.unop.len := p.1
      have hpair : ((assocIncl ▷ (nerve A ⊗ B)) ≫ baseNerve).app d p =
          (nerveMap (Functor.prod (𝟭 A) assocToLM.{u})).app d
            ((barNerveProdIso A AssocObj.{u}).hom.app d (aArr, xArr)) := by
        change (nerveProdComparison A LMObj.{u}).app d (aArr, xArr ⋙ assocToLM.{u}) =
          (nerveProdComparison A AssocObj.{u}).app d (aArr, xArr) ⋙
            Functor.prod (𝟭 A) assocToLM.{u}
        erw [HigherToposTheory.nerveProdComparison_app, HigherToposTheory.nerveProdComparison_app]
        rfl
      have hΦ_eq : ((assocIncl ▷ (nerve A ⊗ B)) ≫ baseNerve).app d p ⋙ Φ =
          xArr ⋙ assocToLM.{u} := by
        rw [hpair]
        change ((nerveProdComparison A AssocObj.{u}).app d (aArr, xArr)) ⋙
            (Functor.prod (𝟭 A) assocToLM.{u} ⋙ Φ) = xArr ⋙ assocToLM.{u}
        erw [hAssoc, HigherToposTheory.nerveProdComparison_app]
        rfl
      have hbase_eq : (((assocIncl ▷ (nerve A ⊗ B)) ≫ pushFam).app d p).base =
          (((assocIncl ▷ (nerve A ⊗ B)) ≫ (LM.{u} ◁ snd (nerve A) B) ≫ fam).app d p).base := by
        have h1 : ((assocIncl ▷ (nerve A ⊗ B)) ≫ pushFam) ≫ ActObjProj C =
            fst Assoc.{u} (nerve A ⊗ B) ≫ assocIncl.{u} := by
          rw [Category.assoc, hpush_proj, whiskerRight_fst]
        have h2 : ((assocIncl ▷ (nerve A ⊗ B)) ≫ (LM.{u} ◁ snd (nerve A) B) ≫ fam) ≫
            ActObjProj C = fst Assoc.{u} (nerve A ⊗ B) ≫ assocIncl.{u} := by
          rw [Category.assoc, Category.assoc, hfam_proj, whiskerLeft_fst, whiskerRight_fst]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app h1 d) p).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h2 d) p).symm
      refine RelativeNerve.Simplex.ext_value hbase_eq fun j ↦ ?_
      have hpull_fst : ((assocIncl ▷ (nerve A ⊗ B)) ≫ pullLift) ≫
          relativeNerveReindex Φ (FObj C) =
          (assocIncl ▷ (nerve A ⊗ B)) ≫ swap ≫
            (((barNerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam := by
        rw [Category.assoc, IsPullback.lift_fst]
      have harg_eq : ((assocIncl ▷ (nerve A ⊗ B)) ≫ swap ≫
            (((barNerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B)).app d p =
          ((assocIncl ▷ (nerve A ⊗ B)) ≫ (LM.{u} ◁ snd (nerve A) B)).app d p := by
        apply Prod.ext
        · exact hΦ_eq
        · rfl
      have hfam_val : ((assocIncl ▷ (nerve A ⊗ B)) ≫ pullLift ≫
            relativeNerveReindex Φ (FObj C)).app d p =
          ((assocIncl ▷ (nerve A ⊗ B)) ≫ (LM.{u} ◁ snd (nerve A) B) ≫ fam).app d p := by
        rw [← Category.assoc, hpull_fst]
        exact congrArg (fun z ↦ fam.app d z) harg_eq
      let z := (((assocIncl ▷ (nerve A ⊗ B)) ≫ pullLift).app d p)
      have hz : z.base = ((assocIncl ▷ (nerve A ⊗ B)) ≫ baseNerve).app d p := by
        have h : ((assocIncl ▷ (nerve A ⊗ B)) ≫ pullLift) ≫ relativeNerveProjection (Φ ⋙ FObj C) =
            (assocIncl ▷ (nerve A ⊗ B)) ≫ baseNerve := by rw [Category.assoc, IsPullback.lift_snd]
        exact congrArg (fun f : (Assoc.{u} ⊗ (nerve A ⊗ B)).obj d ⟶ (nerve (A × LMObj.{u})).obj d ↦
          f p) (NatTrans.congr_app h d)
      have hκ_eq : ∃ he : Φ.obj (z.base.obj j) = (z.base.obj j).2,
          κ.app (z.base.obj j) = eqToHom he := by
        rw [hz, hpair]
        change ∃ he : Φ.obj ((Functor.prod (𝟭 A) assocToLM.{u}).obj
          (((nerveProdComparison A AssocObj.{u}).app d (aArr, xArr)).obj j)) = _,
          κ.app _ = eqToHom he
        erw [HigherToposTheory.nerveProdComparison_app]
        exact ⟨_, hκAssoc (aArr.obj j) (xArr.obj j)⟩
      obtain ⟨he, hκ⟩ := hκ_eq
      have hval := congr_arg_heq (fun x : RelativeNerve.Simplex (FObj C) d.unop.len ↦ x.value j) hfam_val
      have hheq_map : ∀ {X₁ X₂ : LMObj.{u}} (hX : X₁ = X₂) (g : Δ[j.val] ⟶ (FObj C).obj X₁),
          HEq (g ≫ (FObj C).map (eqToHom hX)) g := by
        rintro X₁ _ rfl g; rw [eqToHom_refl, (FObj C).map_id, Category.comp_id]
      change HEq (z.value j ≫ (FObj C).map (κ.app (z.base.obj j))) _
      rw [hκ]
      exact (hheq_map _ _).trans hval
    · exact ((sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (nerve A ⊗ B) _).property).trans
        ((sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (nerve A ⊗ B) _).property).symm
  exact pullback.lift liftMod (stdSimplex.isTerminalObj₀.from (nerve A ⊗ B)) hRes

/-- Formula for the underlying `ActObj C`-valued family of `mkBarAction`. -/
theorem mkBarAction_fam {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    {A : Type u} [SmallCategory A]
    (Φ : A × LMObj.{u} ⥤ LMObj.{u})
    (κ : Φ ⟶ CategoryTheory.Prod.snd A LMObj.{u})
    (hInert : ∀ (a : A) {X Y : LMObj.{u}} (φ : X ⟶ Y),
      HASpec.BarrBeck.inert φ.1.1.1 →
      HASpec.BarrBeck.inert (Φ.map (show (a, X) ⟶ (a, Y) from (𝟙 a, φ))).1.1.1)
    (hAssoc : Functor.prod (𝟭 A) assocToLM.{u} ⋙ Φ =
      CategoryTheory.Prod.snd A AssocObj.{u} ⋙ assocToLM.{u})
    (hκAssoc : ∀ (a : A) (X : AssocObj.{u}),
      κ.app (a, assocToLM.obj X) =
        eqToHom (congrArg (fun F : A × AssocObj.{u} ⥤ LMObj.{u} ↦ F.obj (a, X)) hAssoc)) :
    let B := LModObjOfMonad C T
    let fstB : B ⟶ (LModObj C : SSet.{u}) :=
      pullback.fst (restrictObj C)
        (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
    let fam : LM.{u} ⊗ B ⟶ ActObj C :=
      (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).val
    let swap : LM.{u} ⊗ (nerve A ⊗ B) ⟶ (nerve A ⊗ LM.{u}) ⊗ B :=
      (α_ LM.{u} (nerve A) B).inv ≫ ((β_ LM.{u} (nerve A)).hom ▷ B)
    let baseNerve : LM.{u} ⊗ (nerve A ⊗ B) ⟶ nerve (A × LMObj.{u}) :=
      swap ≫ fst (nerve A ⊗ LM.{u}) B ≫ (barNerveProdIso A LMObj.{u}).hom
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (nerve A ⊗ B)
        (mkBarAction T Φ κ hInert hAssoc hκAssoc ≫ fstB ≫ (LModObj C).ι)).val =
      (isPullback_relativeNerveReindex Φ (FObj C)).lift
        (swap ≫ (((barNerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam)
        baseNerve
        (by
          have hfam_proj : fam ≫ ActObjProj C = fst LM.{u} B := by
            simpa [Category.comp_id] using
              (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).property
          change (swap ≫ (((barNerveProdIso A LMObj.{u}).hom ≫ nerveMap Φ) ▷ B) ≫ fam) ≫
            ActObjProj C = baseNerve ≫ nerveMap Φ
          rw [Category.assoc, Category.assoc, Category.assoc, hfam_proj, whiskerRight_fst]
          dsimp only [baseNerve, swap]; simp only [Category.assoc]) ≫
      relativeNerveMap (Functor.whiskerRight κ (FObj C)) ≫
      relativeNerveReindex (CategoryTheory.Prod.snd A LMObj.{u}) (FObj C) := by
  dsimp only [mkBarAction]
  erw [← Category.assoc _ (pullback.fst _ _), pullback.lift_fst, Subcomplex.lift_ι,
    Equiv.apply_symm_apply]

/-- The strict bar resolution family
`barFamily C T : augmentedSimplicialObjectIndex ⊗ LModObjOfMonad C T ⟶ LModObjOfMonad C T`. -/
def barFamily (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    augmentedSimplicialObjectIndex.{u} ⊗ LModObjOfMonad C T ⟶ LModObjOfMonad C T :=
  mkBarAction T barOp.{u} barCollapse.{u} barOp_map_id_isInert barOp_comp_assocToLM
    (fun I A ↦ by
      let k := (augToNegInf.obj (AsSmall.down.obj I.unop)).size
      have ha : barArity k (assocToLM.obj A) = A.base.arity := barArity_assocToLM k A
      have hobj : barOp.obj (I, assocToLM.obj A) = assocToLM.obj A := barOp_assocToLM_obj I A
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · apply Pointed.Hom.ext; funext x
        cases x with
        | none =>
          exact (barCollapse.app (I, assocToLM.obj A)).1.1.1.map_point.trans
            (eqToHom hobj).1.1.1.map_point.symm
        | some u =>
          have hlt : u.down.val < A.base.arity := by rw [← ha]; exact u.down.isLt
          have hL : (barCollapse.app (I, assocToLM.obj A)).1.1.1.toFun (some u) =
              some (ULift.up ⟨u.down.val, hlt⟩) := by
            change some (ULift.up (barDecode k (assocToLM.obj A) u.down).1.1) = _
            rw [barDecode_lt k (assocToLM.obj A) u.down hlt]
          rw [hL]
          have hR : ∀ {X Y : LMObj.{u}} (hXY : X = Y) (u : ULift.{u} (Fin X.base.arity))
              (hu : u.down.val < Y.base.arity),
              (eqToHom hXY).1.1.1.toFun (some u) = some ⟨⟨u.down.val, hu⟩⟩ := by
            rintro X _ rfl u hu; rfl
          exact (hR hobj u hlt).symm
      · funext i
        have hR : ∀ {X Y : LMObj.{u}} (hXY : X = Y) (j : ULift.{u} (Fin Y.base.arity))
            (hj : j.down.val < X.base.arity),
            (eqToHom hXY).1.1.2 j = [⟨⟨j.down.val, hj⟩⟩] := by
          rintro X _ rfl j hj; rfl
        have hi_lt : i.down.val < (barOp.obj (I, assocToLM.obj A)).base.arity := by
          change i.down.val < barArity k (assocToLM.obj A)
          rw [ha]; exact i.down.isLt
        rw [hR hobj i hi_lt]
        change [ULift.up ((barDecode k (assocToLM.obj A)).symm
          ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩)] = _
        congr 1; apply ULift.ext; apply Fin.ext
        exact barDecode_symm_last k (assocToLM.obj A) ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩ rfl)

/-- A simplex of the bar family is obtained by applying the collapse to the
reindexed module section. Both projections of the pullback lift are recorded
explicitly, since the chosen lift does not reduce on simplices. -/
private theorem barFamily_simplex (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (d : SimplexCategoryᵒᵖ)
    (x : ComposableArrows LMObj.{u} d.unop.len)
    (a : ComposableArrows (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ d.unop.len)
    (m : (LModObjOfMonad C T).obj d) :
    let B := LModObjOfMonad C T
    let fstB : B ⟶ (LModObj C : SSet.{u}) :=
      pullback.fst (restrictObj C)
        (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
    let fam := (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).val
    let t := (nerveProdComparison _ LMObj.{u}).app d (a, x)
    let action := (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u})
      (augmentedSimplicialObjectIndex.{u} ⊗ B) (barFamily C T ≫ fstB ≫ (LModObj C).ι)).val
    ∃ z : RelativeNerve.Simplex (barOp.{u} ⋙ FObj C) d.unop.len,
      z.base = t ∧ (relativeNerveReindex barOp (FObj C)).app d z = fam.app d (t ⋙ barOp, m) ∧
      action.app d (x, a, m) =
        ((relativeNerveMap (Functor.whiskerRight barCollapse (FObj C)) ≫
          relativeNerveReindex (CategoryTheory.Prod.snd _ LMObj.{u}) (FObj C)).app d z) := by
  intro B fstB fam t action
  dsimp only [action, barFamily]
  erw [mkBarAction_fam]
  set liftBar := (isPullback_relativeNerveReindex barOp (FObj C)).lift _ _ _ with hlift
  refine ⟨liftBar.app d (x, a, m), ?_, ?_, rfl⟩
  · have h := congrArg (fun f ↦ f ≫ relativeNerveProjection (barOp ⋙ FObj C)) hlift
    conv at h => rhs; rw [IsPullback.lift_snd]
    exact congrArg (fun f : _ ⟶ (nerve _).obj d ↦ f (x, a, m)) (NatTrans.congr_app h d)
  · have h := congrArg (fun f ↦ f ≫ relativeNerveReindex barOp (FObj C)) hlift
    conv at h => rhs; rw [IsPullback.lift_fst]
    exact congrArg (fun f : _ ⟶ (ActObj C).obj d ↦ f (x, a, m)) (NatTrans.congr_app h d)
/-- Helper: vertex in `augmentedSimplicialObjectIndex` corresponding to an object `I`. -/
abbrev augOpVertex (I : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
    augmentedSimplicialObjectIndex.{u} _⦋0⦌ :=
  nerveEquiv.symm I

/-- The `[n]` object in `(AsSmall Δ_+)ᵒᵖ`. -/
abbrev augObj (n : ℕ) : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  op (AsSmall.up.obj (WithInitial.of ⦋n⦌))

/-- Evaluation of `barFamily C T` at `I = [-1]` is strictly the identity on `LModObjOfMonad C T`. -/
theorem barFamily_star (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    lift (SSet.const (augOpVertex augStar)) (𝟙 (LModObjOfMonad C T)) ≫ barFamily C T =
      𝟙 (LModObjOfMonad C T) := by
  let B := LModObjOfMonad C T
  let fstB : B ⟶ (LModObj C : SSet.{u}) :=
    pullback.fst (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
  change lift (SSet.const (augOpVertex augStar)) (𝟙 _) ≫ barFamily C T =
    𝟙 (pullback (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _))
  apply pullback.hom_ext
  · apply (cancel_mono (LModObj C).ι).1
    apply (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B).injective
    apply Subtype.ext
    rw [Category.assoc, Category.assoc, Category.id_comp, sectionSpaceHomEquiv_comp_parameter]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
    let a := (Functor.const (Fin (d.unop.len + 1))).obj augStar.{u}
    have hconst : (SSet.const (augOpVertex augStar) : B ⟶ _).app d p.2 = a := by
      rfl
    obtain ⟨z, hz, hval, ha⟩ := barFamily_simplex C T d p.1 a p.2
    have hp : (LM.{u} ◁ lift (SSet.const (augOpVertex augStar)) (𝟙 B)).app d p =
        (p.1, a, p.2) := Prod.ext rfl (Prod.ext hconst rfl)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hp]
    erw [ha]
    let fam : LM.{u} ⊗ B ⟶ ActObj C :=
      (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).val
    have hbarStar : ∀ (x : ComposableArrows LMObj.{u} d.unop.len),
        ((nerveProdComparison (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ LMObj.{u}).app d
          (a, x)) ⋙ barOp.{u} = x := by
      intro x
      erw [HigherToposTheory.nerveProdComparison_app]
      refine CategoryTheory.Functor.ext (fun j ↦ barOp_star_obj (x.obj j)) fun i j h ↦ ?_
      have hnat := barCollapse.naturality
        (show (augStar, x.obj i) ⟶ (augStar, x.obj j) from (𝟙 augStar, x.map h))
      rw [barCollapse_star, barCollapse_star] at hnat
      have hnat' := congrArg (· ≫ eqToHom (barOp_star_obj (x.obj j)).symm) hnat
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hnat'
      exact hnat'
    have hproj : (fam.app d p).base = p.1 := by
      have h : fam ≫ ActObjProj C = fst _ _ := by
        simpa using (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).property
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) p
    refine RelativeNerve.Simplex.ext_value ?_ fun j ↦ ?_
    · change z.base ⋙ CategoryTheory.Prod.snd _ LMObj.{u} = (fam.app d p).base
      rw [hz, hproj]; rfl
    have hκ : ∃ he : barOp.obj (z.base.obj j) = (z.base.obj j).2,
        barCollapse.app (z.base.obj j) = eqToHom he := by
      rw [hz]
      exact ⟨_, barCollapse_star (p.1.obj j)⟩
    obtain ⟨he, hκ⟩ := hκ
    have hheq_map : ∀ {X₁ X₂ : LMObj.{u}} (hX : X₁ = X₂) (g : Δ[j.val] ⟶ (FObj C).obj X₁),
        HEq (g ≫ (FObj C).map (eqToHom hX)) g := by
      rintro X₁ _ rfl g; rw [eqToHom_refl, (FObj C).map_id, Category.comp_id]
    erw [hbarStar p.1] at hval
    change HEq (z.value j ≫ (FObj C).map (barCollapse.app (z.base.obj j))) _
    rw [hκ]
    exact (hheq_map _ _).trans
      (congr_arg_heq (fun x : RelativeNerve.Simplex (FObj C) d.unop.len ↦ x.value j) hval)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The endofunctor `barZero C T : LModObjOfMonad C T ⟶ LModObjOfMonad C T`
obtained by evaluating `barFamily C T` at `[0]`. -/
def barZero (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    LModObjOfMonad C T ⟶ LModObjOfMonad C T :=
  lift (SSet.const (augOpVertex (augObj 0))) (𝟙 (LModObjOfMonad C T)) ≫ barFamily C T

/-- The canonical augmentation morphism `[0] ⟶ [-1]` in `(AsSmall Δ_+)ᵒᵖ`. -/
def augZeroToStar : augObj.{u} 0 ⟶ augStar.{u} :=
  Quiver.Hom.op (AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)))

/-- The augmentation homotopy `barAug C T : SSet.Homotopy (barZero C T) (𝟙 (LModObjOfMonad C T))`. -/
def barAug (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    SSet.Homotopy (barZero C T) (𝟙 (LModObjOfMonad C T)) :=
  let edgeOp : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} :=
    nerveEdge augZeroToStar.{u}
  simplicialHomotopyOfCylinder
    ((β_ (LModObjOfMonad C T) (Δ[1] : SSet.{u})).hom ≫ (edgeOp ▷ LModObjOfMonad C T) ≫
      barFamily C T)
    (by
      dsimp only [barZero]
      rw [← Category.assoc, ← Category.assoc]
      rfl)
    (by
      rw [← barFamily_star C T, ← Category.assoc, ← Category.assoc]
      rfl)

/-- Augmented bar resolution diagram `N(Δ_+)ᵒᵖ ⟶ LModObjOfMonad C T` of a `T`-module `M`. -/
def barAugDiagram (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    augmentedSimplicialObjectIndex.{u} ⟶ LModObjOfMonad C T :=
  lift (𝟙 _) (SSet.const M) ≫ barFamily C T

/-- Simplicial bar resolution `N(Δ)ᵒᵖ ⟶ LModObjOfMonad C T` of a `T`-module `M`. -/
def barSimplicial (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    (simplexCategoryNerve.{u}).op ⟶ LModObjOfMonad C T :=
  simplicialObjectAugmentationInclusion.{u} ≫ barAugDiagram C T M

/-- Split extension `barSplit C T M : N(Δ_{-∞})ᵒᵖ ⟶ C` of the underlying simplicial object
`barSimplicial C T M ≫ forgetModObj C T`. -/
def barSplit (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    negInfIndex.{u} ⟶ C :=
  let fstB : LModObjOfMonad C T ⟶ (LModObj C : SSet.{u}) :=
    pullback.fst (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
  let mMap : LM.{u} ⟶ ActObj C :=
    overMap ((LModObj C).ι.app (op ⦋0⦌) (fstB.app (op ⦋0⦌) M))
  let FNeg : (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ ⥤ LMObj.{u} :=
    AsSmall.down.op ⋙ barNegInfFunctor.{u}
  let κNeg : FNeg ⟶ (Functor.const _).obj objM.{u} :=
    Functor.whiskerLeft AsSmall.down.op barNegInfCollapse.{u}
  let reindLift : nerve (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ ⟶
      relativeNerve (FNeg ⋙ FObj C) :=
    (isPullback_relativeNerveReindex FNeg (FObj C)).lift
      (nerveMap FNeg ≫ mMap) (𝟙 _)
      (by rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp])
  let pushed : nerve (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ ⟶
      relativeNerve ((Functor.const (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ).obj objM ⋙ FObj C) :=
    reindLift ≫ relativeNerveMap (Functor.whiskerRight κNeg (FObj C))
  let toFiber : nerve (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ ⟶ (FObj C).obj objM :=
    (isPullback_relativeNerveFiber (FObj C) objM).lift
      (pushed ≫ relativeNerveReindex ((Functor.const _).obj objM) (FObj C))
      (stdSimplex.isTerminalObj₀.from _)
      (by
        rw [Category.assoc,
          (isPullback_relativeNerveReindex ((Functor.const _).obj objM) (FObj C)).w]
        dsimp only [pushed, reindLift]
        rw [Category.assoc, ← Category.assoc _ (relativeNerveProjection _),
          relativeNerveMap_projection, ← Category.assoc, IsPullback.lift_snd, Category.id_comp]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by simp; rfl))
  (nerveOpIso (AsSmall.{u} NegInfSimplexCategory)).inv ≫ toFiber ≫
    projM (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C)

/-- Restriction of `barSplit C T M` along `augToNegInf` agrees strictly with
`barAugDiagram C T M ≫ forgetModObj C T`. -/
theorem barSplit_restrict_aug (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    nerveMap (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op ≫
      (nerveOpIso (AsSmall.{u} NegInfSimplexCategory)).hom ≫ barSplit C T M =
      barAugDiagram C T M ≫ forgetModObj C T := by
  let B := LModObjOfMonad C T
  let fstB : B ⟶ (LModObj C : SSet.{u}) :=
    pullback.fst (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
  let mMap : LM.{u} ⟶ ActObj C :=
    overMap ((LModObj C).ι.app (op ⦋0⦌) (fstB.app (op ⦋0⦌) M))
  let ev : (LModObj C : SSet.{u}) ⟶ ActObj C :=
    lift (SSet.const (nerveEquiv.symm objM)) (𝟙 _) ≫
      (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val
  have hev : ev ≫ relativeNerveProjection (FObj C) =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (nerveEquiv.symm objM) := by
    have h : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u})
        (LModObj C : SSet.{u}) (LModObj C).ι).val ≫ ActObjProj C = fst LM _ := by
      simpa using (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u})
        (LModObj C : SSet.{u}) (LModObj C).ι).property
    dsimp only [ev]
    erw [Category.assoc, h, lift_fst]
  let evLift := (isPullback_relativeNerveFiber (FObj C) objM).lift ev
    (stdSimplex.isTerminalObj₀.from _) hev
  have hforget : forgetObj C = evLift ≫
      projM (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C) := by
    dsimp only [forgetObj, HASpec.BarrBeck.forgetModule, evLift]
    congr 1
  dsimp only [barSplit, barAugDiagram, forgetModObj]
  rw [hforget]
  erw [← Category.assoc _ (nerveOpIso _).inv, Iso.hom_inv_id, Category.id_comp]
  simp only [← Category.assoc]
  congr 1
  apply (isPullback_relativeNerveFiber (FObj C) objM).hom_ext
  · simp only [Category.assoc, evLift, IsPullback.lift_fst]
    conv_rhs =>
      erw [Category.assoc, Category.assoc, Category.assoc, IsPullback.lift_fst]
    dsimp only [ev]
    set negLift := (isPullback_relativeNerveReindex (AsSmall.down.op ⋙ barNegInfFunctor)
      (FObj C)).lift _ _ _ with hneg
    have h₁ := congrArg (fun f ↦ f ≫ relativeNerveReindex (AsSmall.down.op ⋙ barNegInfFunctor)
      (FObj C)) hneg
    have h₂ := congrArg (fun f ↦ f ≫ relativeNerveProjection
      ((AsSmall.down.op ⋙ barNegInfFunctor) ⋙ FObj C)) hneg
    conv at h₁ => rhs; rw [IsPullback.lift_fst]
    conv at h₂ => rhs; rw [IsPullback.lift_snd]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    have hbase : ∀ (I : ComposableArrows (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ d.unop.len),
        (I ⋙ (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op) ⋙
          (AsSmall.down.op ⋙ barNegInfFunctor) =
        ((nerveProdComparison _ LMObj.{u}).app d (I, (Functor.const _).obj objM)) ⋙ barOp.{u} := by
      intro I
      erw [HigherToposTheory.nerveProdComparison_app]
      have h := congrArg (fun F ↦ I ⋙ F) barOp_objM_eq_barNegInf.{u}
      exact h.symm
    let x := (Functor.const (Fin (d.unop.len + 1))).obj objM.{u}
    let m := (SSet.const M : augmentedSimplicialObjectIndex.{u} ⟶ B).app d s
    obtain ⟨z, hz, hval, ha⟩ := barFamily_simplex C T d x s m
    erw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_parameter] at ha
    let b := s ⋙ (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op
    let v := negLift.app d b
    have hvbase : v.base = b :=
      congrArg (fun f : _ ⟶ (nerve (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ).obj d ↦ f b)
        (NatTrans.congr_app h₂ d)
    change _ = ((LM.{u} ◁ barFamily C T) ≫ (LM.{u} ◁ fstB) ≫
      (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) (LModObj C : SSet.{u}) (LModObj C).ι).val).app d
        (x, s, m)
    erw [ha]
    refine RelativeNerve.Simplex.ext_value ?_ fun j ↦ ?_
    · change v.base ⋙ (Functor.const _).obj objM = z.base ⋙ CategoryTheory.Prod.snd _ LMObj.{u}
      rw [hz]
      erw [HigherToposTheory.nerveProdComparison_app]; rfl
    have hobj := barOp_objM_eq_barNegInf_obj (s.obj j)
    have hcol : barCollapse.app (s.obj j, objM.{u}) =
        eqToHom hobj ≫ barNegInfCollapse.app (op (augToNegInf.obj (AsSmall.down.obj (s.obj j).unop))) := by
      let k := (augToNegInf.obj (AsSmall.down.obj (s.obj j).unop)).size
      have ha : barArity k objM.{u} = 1 + k := by
        dsimp only [barArity]; rw [show mCount objM.{u} = 1 from rfl, Nat.one_mul]
      have heq_hom {A₁ A₂ : LMObj.{u}} (hA : A₁ = A₂) (u : ULift.{u} (Fin A₁.base.arity)) :
          (eqToHom hA).1.1.1.toFun (some u) =
            some ⟨⟨u.down.val, by rw [← hA]; exact u.down.isLt⟩⟩ := by
        subst hA; rfl
      have heq_fib {A₁ A₂ : LMObj.{u}} (hA : A₁ = A₂) (i : ULift.{u} (Fin A₂.base.arity)) :
          (eqToHom hA).1.1.2 i = [⟨⟨i.down.val, by rw [hA]; exact i.down.isLt⟩⟩] := by
        subst hA; rfl
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · apply Pointed.Hom.ext; funext x
        cases x with
        | none =>
          exact (barCollapse.app (s.obj j, objM.{u})).1.1.1.map_point.trans
            (eqToHom hobj ≫ barNegInfCollapse.app _).1.1.1.map_point.symm
        | some u =>
          change some (ULift.up (barDecode k objM.{u} u.down).1.1) =
            (barNegInfCollapse.app _).1.1.1.toFun ((eqToHom hobj).1.1.1.toFun (some u))
          rw [heq_hom hobj u]
          apply congrArg some; apply ULift.ext; exact Subsingleton.elim (α := Fin 1) _ _
      · funext i
        change (if hi : objM.{u}.isModule i = true then
            (List.finRange (k + 1)).map fun c ↦
              ULift.up ((barDecode k objM.{u}).symm ⟨(i.down, c), fun hf ↦ absurd (hi.symm.trans hf) (by decide)⟩)
          else [ULift.up ((barDecode k objM.{u}).symm ⟨(i.down, Fin.last k), fun _ ↦ rfl⟩)]) =
          ((barNegInfCollapse.app _).1.1.2 i).flatMap (eqToHom hobj).1.1.2
        rw [dite_eq_left rfl]
        have hfm : ∀ L : List (Fin (k + 1)),
            (L.map (fun c ↦ ULift.up ((barShiftEquiv k).symm c))).flatMap (eqToHom hobj).1.1.2 =
            L.map (fun c ↦ ULift.up ⟨((barShiftEquiv k).symm c).val,
              by change ((barShiftEquiv k).symm c).val < barArity k objM.{u}
                 rw [ha]; exact ((barShiftEquiv k).symm c).isLt⟩) := by
          intro L; induction L with
          | nil => rfl
          | cons c t ih =>
            rw [List.map_cons, List.map_cons]
            erw [List.flatMap_cons, heq_fib hobj]
            rw [List.singleton_append, ih]
        change _ = (((List.finRange (k + 1)).map (fun c ↦ ULift.up ((barShiftEquiv k).symm c))).flatMap
          (eqToHom hobj).1.1.2)
        rw [hfm]
        apply List.map_congr_left
        intro c _
        apply ULift.ext; apply Fin.ext
        have hi0 : i.down = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        by_cases hc : c = Fin.last k
        · subst hc
          rw [barDecode_symm_last k objM.{u} _ rfl, barShiftEquiv_symm_last k, hi0]; rfl
        · rw [barDecode_symm_ne_last k objM.{u} _ hc]
          change 1 + (mSlots objM.{u}).idxOf i.down * k + c.val =
            (if h : c = Fin.last k then (⟨0, by omega⟩ : Fin (1 + k))
              else ⟨c.val + 1, by have := c.isLt; have : c.val ≠ k := fun he ↦ h (Fin.ext he); omega⟩).val
          rw [dite_eq_right hc, hi0]
          have hidx : (mSlots objM.{u}).idxOf (0 : Fin 1) = 0 := rfl
          rw [hidx, Nat.zero_mul, Nat.add_zero, Nat.add_comm]
    have hEqVal : ∀ {X₁ X₂ : LMObj.{u}} (hX : X₁ = X₂)
        (g₁ : Δ[j.val] ⟶ (FObj C).obj X₁) (g₂ : Δ[j.val] ⟶ (FObj C).obj X₂)
        (hg : HEq g₁ g₂) (f : X₂ ⟶ objM.{u}),
        g₂ ≫ (FObj C).map f = g₁ ≫ (FObj C).map (eqToHom hX ≫ f) := by
      rintro X₁ _ rfl g₁ g₂ hg f
      cases eq_of_heq hg
      rw [eqToHom_refl, Category.id_comp]
    have hm_eq : HEq ((mMap.app d (((nerveProdComparison _ LMObj.{u}).app d
          (s, (Functor.const _).obj objM)) ⋙ barOp.{u})).value j)
        ((mMap.app d ((s ⋙ (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op) ⋙
          (AsSmall.down.op ⋙ barNegInfFunctor))).value j) := by
      exact congr_arg_heq (fun x : RelativeNerve.Simplex (FObj C) d.unop.len ↦ x.value j)
        (congrArg (mMap.app d) (hbase s).symm)
    have hfam : (relativeNerveReindex barOp (FObj C)).app d z =
        mMap.app d (((nerveProdComparison _ LMObj.{u}).app d (s, x)) ⋙ barOp.{u}) := by
      rw [hval]
      have hfam_M : ∀ (x : ComposableArrows LMObj.{u} d.unop.len),
          ((sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).val).app d
            (x, (SSet.const M : augmentedSimplicialObjectIndex.{u} ⟶ B).app d s) =
          mMap.app d x := by
        intro x
        have hcomp : (LM.{u} ◁ SSet.yonedaEquiv.symm M) ≫
            (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (fstB ≫ (LModObj C).ι)).val =
            fst LM.{u} Δ[0] ≫ mMap := by
          rw [← sectionSpaceHomEquiv_comp_parameter]
          have h1 : SSet.yonedaEquiv.symm M ≫ fstB ≫ (LModObj C).ι =
              SSet.yonedaEquiv.symm ((LModObj C).ι.app (op ⦋0⦌) (fstB.app (op ⦋0⦌) M)) := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
          rw [h1, ← fst_comp_overMap]
        rw [SSet.yonedaEquiv_symm_zero] at hcomp
        exact congrArg (fun f : (LM.{u} ⊗ (Δ[0] : SSet.{u})).obj d ⟶ (ActObj C).obj d ↦
          f (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)))
          (NatTrans.congr_app hcomp d)
      exact hfam_M _
    have hleft : (relativeNerveReindex (AsSmall.down.op ⋙ barNegInfFunctor) (FObj C)).app d v =
        mMap.app d (b ⋙ (AsSmall.down.op ⋙ barNegInfFunctor)) :=
      congrArg (fun f : _ ⟶ (ActObj C).obj d ↦ f b) (NatTrans.congr_app h₁ d)
    have hv : HEq (z.value j) (v.value j) :=
      (congr_arg_heq (fun r : RelativeNerve.Simplex (FObj C) d.unop.len ↦ r.value j) hfam).trans
        (hm_eq.trans (congr_arg_heq
          (fun r : RelativeNerve.Simplex (FObj C) d.unop.len ↦ r.value j) hleft).symm)
    have hcomp : ∀ (U : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ × LMObj.{u})
        (V : NegInfSimplexCategoryᵒᵖ), U = (s.obj j, objM.{u}) →
        V = op (augToNegInf.obj (AsSmall.down.obj (s.obj j).unop)) →
        ∀ (g₁ : Δ[j.val] ⟶ (FObj C).obj (barOp.obj U))
          (g₂ : Δ[j.val] ⟶ (FObj C).obj (barNegInfFunctor.obj V)),
          HEq g₁ g₂ → HEq (g₂ ≫ (FObj C).map (barNegInfCollapse.app V))
                            (g₁ ≫ (FObj C).map (barCollapse.app U)) := by
      rintro _ _ rfl rfl g₁ g₂ hg
      rw [hcol]
      exact heq_of_eq (hEqVal hobj _ _ hg _)
    exact hcomp (z.base.obj j) (AsSmall.down.op.obj (v.base.obj j))
      (by rw [hz]; erw [HigherToposTheory.nerveProdComparison_app]; rfl)
      (by rw [hvbase]; rfl) _ _ hv
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Restriction of `barSplit C T M` along `negInfOrdinaryIncl` equals
`barSimplicial C T M ≫ forgetModObj C T`. -/
theorem barSplit_restrict_ord (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    negInfOrdinaryIncl.{u} ≫ barSplit C T M = barSimplicial C T M ≫ forgetModObj C T := by
  dsimp only [barSimplicial]
  rw [Category.assoc, ← barSplit_restrict_aug C T M]
  dsimp only [negInfOrdinaryIncl]
  change _ = simplicialObjectAugmentationInclusion.{u} ≫
    nerveMap (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op ≫
    (nerveOpIso (AsSmall.{u} NegInfSimplexCategory)).hom ≫ barSplit C T M
  erw [simplicialObjectAugmentationInclusion_eq, Category.assoc]
  have h1 : nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op ≫
      nerveMap (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op =
      nerveMap (AsSmall.down ⋙ NegInfSimplexCategory.inclusion ⋙ AsSmall.up).op := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  erw [← Category.assoc (nerveMap _), h1, nerveMap_op_comp_nerveOpIso_hom_assoc, Iso.inv_hom_id_assoc]
  rfl
end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory Opposite SSet HigherToposTheory HASpec.BarrBeck
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

/-- For the module resolution only the two underlying triangles need to be
tested. Conservativity detects the triangle on free modules, and the other
triangle is already a statement in the base. -/
theorem freeModUnit_isUnit_of_barTriangles (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (β : SSet.Homotopy (forgetModObj C T ≫ freeModObj C T) (barZero C T))
    (h₁ : ∀ x : C _⦋0⦌, IsIso ((mapHomotopyCategory (forgetModObj C T)).map
      (homMk (((freeModUnit C T).component x).map (freeModObj C T)) ≫
        homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy
          ((freeModObj C T).app (op ⦋0⦌) x)) ≫
        homMk (Edge.ofSimplicialObjectHomotopy (barAug C T).toSimplicialObjectHomotopy
          ((freeModObj C T).app (op ⦋0⦌) x)))))
    (h₂ : ∀ y : (LModObjOfMonad C T) _⦋0⦌,
      IsIso (homMk ((freeModUnit C T).component ((forgetModObj C T).app (op ⦋0⦌) y)) ≫
        (mapHomotopyCategory (forgetModObj C T)).map
          (homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y) ≫
            homMk (Edge.ofSimplicialObjectHomotopy (barAug C T).toSimplicialObjectHomotopy y)))) :
    (freeModUnit C T).IsUnit := by
  have := quasicategory_lModObjOfMonad C T
  exact isUnit_of_conservative_triangles (freeModUnit C T)
    (isEquivalenceEdge_of_forgetModObj C T) β (barAug C T) h₁ h₂

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

/-! ### Inert coordinates of the degree-zero bar operator -/

/-- Replace each module slot by an algebra slot followed by a module slot. -/
private abbrev expandZero : LMObj.{u} ⥤ LMObj.{u} :=
  (Functor.diag LMObj.{u}) ⋙ Functor.prod ((Functor.const _).obj (augObj 0)) (𝟭 _) ⋙ barOp

private abbrev Slot (X : LMObj.{u}) := ULift.{u} (Fin X.base.arity)

private def algebraIdx (X : LMObj.{u}) (i : Slot X) : BarIdx 1 X :=
  ⟨(i.down, if X.isModule i then 0 else Fin.last 1), by
    intro hi
    simp [hi]⟩

private def algebraSlot (X : LMObj.{u}) (i : Slot X) : Slot (expandZero.obj X) :=
  ⟨(barDecode 1 X).symm (algebraIdx X i)⟩

private def originalSlot (X : LMObj.{u}) (i : Slot X) : Slot (expandZero.obj X) :=
  ⟨(barDecode 1 X).symm ⟨(i.down, Fin.last 1), fun _ ↦ rfl⟩⟩

private theorem algebraSlot_color (X : LMObj.{u}) (i : Slot X) :
    (expandZero.obj X).isModule (algebraSlot X i) = false := by
  change (X.isModule ⟨(barDecode 1 X ((barDecode 1 X).symm (algebraIdx X i))).1.1⟩ &&
      decide ((barDecode 1 X ((barDecode 1 X).symm (algebraIdx X i))).1.2 = Fin.last 1)) = false
  rw [Equiv.apply_symm_apply]
  dsimp only [algebraIdx]
  by_cases hi : X.isModule i = true
  · simp [hi]
  · simp [Bool.eq_false_iff.2 hi]

private theorem originalSlot_color (X : LMObj.{u}) (i : Slot X) :
    (expandZero.obj X).isModule (originalSlot X i) = X.isModule i := by
  let q : BarIdx 1 X := ⟨(i.down, Fin.last 1), fun _ ↦ rfl⟩
  change (X.isModule ⟨(barDecode 1 X ((barDecode 1 X).symm q)).1.1⟩ &&
      decide ((barDecode 1 X ((barDecode 1 X).symm q)).1.2 = Fin.last 1)) = _
  rw [Equiv.apply_symm_apply]
  simp [q]

private theorem lmHom_ext_fibers {X Y : LMObj.{u}} {f g : X ⟶ Y}
    (h : ∀ j, f.1.1.2 j = g.1.1.2 j) : f = g := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (funext h)))
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact f.1.1.1.map_point.trans g.1.1.1.map_point.symm
  | some i =>
    have he (j : Slot Y) : f.1.1.1.toFun (some i) = some j ↔ g.1.1.1.toFun (some i) = some j := by
      rw [← f.1.2.2, ← g.1.2.2, h]
    cases hf : f.1.1.1.toFun (some i) with
    | some j => exact ((he j).1 hf).symm
    | none =>
      cases hg : g.1.1.1.toFun (some i) with
      | none => rfl
      | some j => exact hf.symm.trans ((he j).2 hg)

/-- A color-preserving choice of one input for each output gives an inert operator. -/
private def slotProjection {X Y : LMObj.{u}} (s : Slot Y → Slot X)
    (hinj : Function.Injective s) (hc : ∀ j, X.isModule (s j) = Y.isModule j) :
    X ⟶ Y := by
  classical
  let f : X.base ⟶ Y.base :=
    ⟨fun x ↦ if h : ∃ j, x = some (s j) then some h.choose else none, by simp⟩
  have hf (j : Slot Y) (i : Slot X) : i ∈ [s j] ↔ f.toFun (some i) = some j := by
    simp only [List.mem_singleton, f]
    split
    next h =>
      have hs := Option.some.inj h.choose_spec
      rw [Option.some.injEq]
      exact ⟨fun e ↦ hinj (hs.symm.trans e), fun e ↦ hs.trans (congrArg s e)⟩
    next h =>
      simp only [reduceCtorEq, iff_false]
      exact fun e ↦ h ⟨j, congrArg some e⟩
  refine ⟨⟨(f, fun j ↦ [s j]), fun _ ↦ List.nodup_singleton _, hf⟩, ?_, ?_⟩
  · intro i j hi hij
    obtain rfl := List.mem_singleton.mp ((hf j i).2 hij)
    exact (hc j).symm.trans hi
  · intro j hj
    exact ⟨[], s j, rfl, (fun _ h ↦ by cases h), (hc j).trans hj⟩

private theorem slotProjection_inert {X Y : LMObj.{u}} (s : Slot Y → Slot X)
    (hinj : Function.Injective s) (hc : ∀ j, X.isModule (s j) = Y.isModule j) :
    HASpec.BarrBeck.inert (slotProjection s hinj hc).1.1.1 := by
  let f := slotProjection s hinj hc
  intro j
  refine ⟨some (s j), (f.1.2.2 j (s j)).1 (List.mem_singleton_self _), ?_⟩
  rintro (_ | i) h
  · change f.1.1.1.toFun none = some j at h
    rw [f.1.1.1.map_point] at h
    contradiction
  · exact congrArg some (List.mem_singleton.mp ((f.1.2.2 j i).2 h))

private theorem algebraSlot_inj (X : LMObj.{u}) : Function.Injective (algebraSlot X) := by
  intro i j h
  have h' := (barDecode 1 X).symm.injective (congrArg ULift.down h)
  exact ULift.ext (congrArg (fun q : BarIdx 1 X ↦ q.1.1) h')

private def algebraLeg (X : LMObj.{u}) :
    expandZero.obj X ⟶ (lmToAssoc ⋙ assocToLM).obj X :=
  slotProjection (algebraSlot X) (algebraSlot_inj X) (algebraSlot_color X)

private theorem algebraLeg_inert (X : LMObj.{u}) :
    HASpec.BarrBeck.inert (algebraLeg X).1.1.1 :=
  slotProjection_inert (X := expandZero.obj X) (Y := (lmToAssoc ⋙ assocToLM).obj X)
    (algebraSlot X) (algebraSlot_inj X) (algebraSlot_color X)

private theorem barZero_fiber {X Y : LMObj.{u}} (f : X ⟶ Y) (q : BarIdx 1 Y) :
    (expandZero.map f).1.1.2 ⟨(barDecode 1 Y).symm q⟩ =
      (barIdxFiber (𝟙 (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory)) f q).map
        (fun p ↦ ULift.up ((barDecode 1 X).symm p)) := by
  change (barIdxFiber (𝟙 (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory)) f
    (barDecode 1 Y ((barDecode 1 Y).symm q))).map
      (fun p ↦ ULift.up ((barDecode 1 X).symm p)) = _
  rw [Equiv.apply_symm_apply]

private theorem barZero_filter (a : AugmentedSimplexCategory)
    (c : Fin ((augToNegInf.obj a).size + 1)) :
    (List.finRange ((augToNegInf.obj a).size + 1)).filter
      (fun t ↦ decide (cutPullback (augToNegInf.map (𝟙 a)).1 (augToNegInf.map (𝟙 a)).2 t = c)) =
      [c] := by
  rw [augToNegInf.map_id]
  apply List.perm_singleton.1
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_singleton c)]
  intro d
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_singleton]
  exact (cutPullback_id d).congr_left

private theorem barZero_algebra_fiber {X Y : LMObj.{u}} (f : X ⟶ Y) (j : Slot Y) :
    (expandZero.map f).1.1.2 (algebraSlot Y j) = (f.1.1.2 j).map (algebraSlot X) := by
  refine (barZero_fiber f (algebraIdx Y j)).trans ?_
  suffices h : barIdxFiber (𝟙 (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory)) f (algebraIdx Y j) =
      (f.1.1.2 j).map (algebraIdx X) by
    rw [h, List.map_map]
    rfl
  by_cases hj : Y.isModule j = true
  · have hj' : algebraIdx Y j = ⟨(j.down, 0), fun e ↦ absurd (hj.symm.trans e) (by decide)⟩ :=
      Subtype.ext (Prod.ext rfl (ite_eq_left hj))
    erw [hj']
    dsimp only [barIdxFiber]
    rw [ite_eq_left hj]
    rcases j with ⟨j⟩
    generalize f.1.1.2 ⟨j⟩ = l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, ih, List.map_cons]
      by_cases hi : X.isModule i = true
      · erw [dite_eq_left hi, barZero_filter, List.map_singleton, List.singleton_append]
        exact congrArg (fun a ↦ a :: l.map (algebraIdx X)) (Subtype.ext (Prod.ext rfl (ite_eq_left hi).symm))
      · erw [dite_eq_right hi, ite_eq_left rfl, List.singleton_append]
        exact congrArg (fun a ↦ a :: l.map (algebraIdx X)) (Subtype.ext (Prod.ext rfl (ite_eq_right hi).symm))
  · dsimp only [barIdxFiber, algebraIdx]
    rw [ite_eq_right hj]
    apply List.map_congr_left
    intro i hi
    have hn : ¬ X.isModule i = true :=
      fun him ↦ hj (f.2.1 i j him ((f.1.2.2 j i).1 hi))
    exact Subtype.ext (Prod.ext rfl (ite_eq_right hn).symm)

/-- The algebra projection is natural even for operations with a module output.
On each ordered fiber it selects exactly one algebra slot for each input. -/
private def barAlgebraProjection : expandZero.{u} ⟶ lmToAssoc ⋙ assocToLM where
  app := algebraLeg
  naturality {X Y} f := by
    apply lmHom_ext_fibers
    intro j
    change [algebraSlot Y j].flatMap (expandZero.map f).1.1.2 =
      (f.1.1.2 j).flatMap (fun i ↦ [algebraSlot X i])
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine (barZero_algebra_fiber f j).trans ?_
    induction f.1.1.2 j with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, List.flatMap_cons, ih, List.cons_append, List.nil_append]

private abbrev ModuleSlot (X : LMObj.{u}) := {i : Slot X // X.isModule i = true}

private def moduleLeg (X : LMObj.{u}) (i : ModuleSlot X) : expandZero.obj X ⟶ objM :=
  slotProjection (fun _ ↦ originalSlot X i.1) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ (originalSlot_color X i.1).trans i.2)

private theorem moduleLeg_inert (X : LMObj.{u}) (i : ModuleSlot X) :
    HASpec.BarrBeck.inert (moduleLeg X i).1.1.1 :=
  slotProjection_inert (X := expandZero.obj X) (Y := objM)
    (fun _ ↦ originalSlot X i.1) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ (originalSlot_color X i.1).trans i.2)

private theorem exists_modulePreimage {X Y : LMObj.{u}} (f : X ⟶ Y) (j : ModuleSlot Y) :
    ∃! i : ModuleSlot X, f.1.1.1.toFun (some i.1) = some j.1 := by
  obtain ⟨l, k, hf, hl, hk⟩ := f.2.2 j.1 j.2
  refine ⟨⟨k, hk⟩, (f.1.2.2 j.1 k).1 (by rw [hf]; simp), ?_⟩
  intro i hi
  have hm := (f.1.2.2 j.1 i.1).2 hi
  rw [hf, List.mem_append, List.mem_singleton] at hm
  exact Subtype.ext (hm.resolve_left (fun h ↦ absurd (i.2.symm.trans (hl i.1 h)) (by decide)))

private def modulePreimage {X Y : LMObj.{u}} (f : X ⟶ Y) (j : ModuleSlot Y) : ModuleSlot X :=
  (exists_modulePreimage f j).choose

private theorem modulePreimage_eq {X Y : LMObj.{u}} (f : X ⟶ Y) (j : ModuleSlot Y) :
    f.1.1.1.toFun (some (modulePreimage f j).1) = some j.1 :=
  (exists_modulePreimage f j).choose_spec.1

private theorem modulePreimage_comp {X Y Z : LMObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (j : ModuleSlot Z) : modulePreimage (f ≫ g) j = modulePreimage f (modulePreimage g j) := by
  apply (exists_modulePreimage (f ≫ g) j).unique (modulePreimage_eq _ _)
  change g.1.1.1.toFun (f.1.1.1.toFun (some _)) = _
  rw [modulePreimage_eq, modulePreimage_eq]

private theorem modulePreimage_id (X : LMObj.{u}) (j : ModuleSlot X) :
    modulePreimage (𝟙 X) j = j :=
  (exists_modulePreimage (𝟙 X) j).unique (modulePreimage_eq _ _) rfl

private theorem barZero_module_fiber {X Y : LMObj.{u}} (f : X ⟶ Y) (j : ModuleSlot Y) :
    (expandZero.map f).1.1.2 (originalSlot Y j.1) =
      [originalSlot X (modulePreimage f j).1] := by
  let q : BarIdx 1 Y := ⟨(j.1.down, Fin.last 1), fun _ ↦ rfl⟩
  refine (barZero_fiber f q).trans ?_
  obtain ⟨l, k, hf, hl, hk⟩ := f.2.2 j.1 j.2
  have hsrc : modulePreimage f j = ⟨k, hk⟩ :=
    (exists_modulePreimage f j).unique (modulePreimage_eq _ _)
      ((f.1.2.2 j.1 k).1 (by rw [hf]; simp))
  rw [hsrc]
  dsimp only [barIdxFiber, q]
  erw [ite_eq_left j.2, hf, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, dite_eq_left hk, barZero_filter, List.map_singleton]
  clear hf
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hn : ¬ X.isModule i = true := Bool.eq_false_iff.1 (hl i (List.mem_cons_self ..))
    rw [List.flatMap_cons, dite_eq_right hn]
    exact ih (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht))

/-- Tracking a surviving module slot commutes strictly with its inert projection. -/
private theorem moduleLeg_naturality {X Y : LMObj.{u}} (f : X ⟶ Y) (j : ModuleSlot Y) :
    expandZero.map f ≫ moduleLeg Y j = moduleLeg X (modulePreimage f j) := by
  apply lmHom_ext_fibers
  intro i
  change [originalSlot Y j.1].flatMap (expandZero.map f).1.1.2 =
    [originalSlot X (modulePreimage f j).1]
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact barZero_module_fiber f j

private theorem barZero_collapse_fiber (X : LMObj.{u}) (i : Slot X) :
    (barCollapse.app (augObj 0, X)).1.1.2 i =
      if X.isModule i then [algebraSlot X i, originalSlot X i] else [algebraSlot X i] := by
  have hzero : List.finRange (1 + 1) = [0, Fin.last 1] := by decide
  change (if hi : X.isModule i = true then
      (List.finRange (1 + 1)).map fun c ↦ ULift.up ((barDecode 1 X).symm
        ⟨(i.down, c), fun h ↦ absurd (hi.symm.trans h) (by decide)⟩)
    else [originalSlot X i]) = _
  by_cases hi : X.isModule i = true
  · have ha : algebraIdx X i =
        ⟨(i.down, 0), fun h ↦ absurd (hi.symm.trans h) (by decide)⟩ :=
      Subtype.ext (Prod.ext rfl (ite_eq_left hi))
    rw [dite_eq_left hi, hzero, ite_eq_left hi, algebraSlot, ha]
    rfl
  · have ha : algebraIdx X i = ⟨(i.down, Fin.last 1), fun _ ↦ rfl⟩ :=
      Subtype.ext (Prod.ext rfl (ite_eq_right hi))
    rw [dite_eq_right hi, ite_eq_right hi, algebraSlot, ha]
    rfl

private theorem algebraLeg_assoc (A : AssocObj.{u}) :
    algebraLeg (assocToLM.obj A) = barCollapse.app (augObj 0, assocToLM.obj A) := by
  apply lmHom_ext_fibers
  intro i
  exact (barZero_collapse_fiber _ i).symm

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherToposTheory.RelativeNerve

/-! ### Parametrized sections in slice coordinates -/

section
variable {A : Type u} [SmallCategory A] (B : SSet.{u})

private abbrev indexedBase (A : Type u) [SmallCategory A] (B : SSet.{u}) :
    Over (nerve A) := Over.mk (fst (nerve A) B)

private abbrev sliceInputs (A : Type u) [SmallCategory A] (B : SSet.{u}) :
    A ⥤ SSet.{u} :=
  overNerveDiagram A ⋙ tensorRight B

private def sliceProjection (X : A) :
    (leftAdjointObj (indexedBase A B)).obj X ⟶ nerve (Over X) ⊗ B :=
  lift (leftAdjointValueToOverNerve _ X)
    (leftAdjointValueToInput _ X ≫ snd _ B)

private def sliceInclusion (X : A) :
    nerve (Over X) ⊗ B ⟶ (leftAdjointObj (indexedBase A B)).obj X :=
  (isPullback_leftAdjointValue (indexedBase A B) X).lift
    (nerveMap (Over.forget X) ▷ B) (fst _ _) (whiskerRight_fst _ _)

private def sliceInputIso (A : Type u) [SmallCategory A] (B : SSet.{u}) :
    leftAdjointObj (indexedBase A B) ≅ sliceInputs A B :=
  NatIso.ofComponents (fun X ↦
    { hom := sliceProjection B X
      inv := sliceInclusion B X
      hom_inv_id := by
        let h := isPullback_leftAdjointValue (indexedBase A B) X
        apply h.hom_ext
        · dsimp only [sliceInclusion, sliceProjection]
          erw [Category.assoc, h.lift_fst, Category.id_comp]
          apply CartesianMonoidalCategory.hom_ext
          · erw [Category.assoc, whiskerRight_fst, lift_fst_assoc]
            exact h.w.symm
          · erw [Category.assoc, whiskerRight_snd, lift_snd]
        · dsimp only [sliceInclusion, sliceProjection]
          erw [Category.assoc, h.lift_snd, lift_fst]
      inv_hom_id := by
        let h := isPullback_leftAdjointValue (indexedBase A B) X
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [sliceInclusion, sliceProjection]
          erw [Category.assoc, lift_fst, h.lift_snd, Category.id_comp]
          rfl
        · dsimp only [sliceInclusion, sliceProjection]
          erw [Category.assoc, lift_snd, h.lift_fst_assoc, whiskerRight_snd] })
    (by
      intro X Y f
      change (leftAdjointObj _).map f ≫ sliceProjection B Y =
        sliceProjection B X ≫ ((overNerveDiagram A).map f ▷ B)
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [sliceProjection]
        erw [Category.assoc, lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc]
        exact leftAdjointValueToOverNerve_naturality _ f
      · dsimp only [sliceProjection]
        erw [Category.assoc, lift_snd])

private def sliceSectionEquiv (F : A ⥤ SSet.{u}) :
    (indexedBase A B ⟶ relativeNerveFunctor.obj F) ≃ (sliceInputs A B ⟶ F) :=
  ((adjunction (C := A)).homEquiv _ _).symm.trans ((sliceInputIso A B).homCongr (Iso.refl F))

end

section
variable {A : Type u} [SmallCategory A] {B : SSet.{u}} {F : A ⥤ SSet.{u}}

private theorem sliceSectionEquiv_apply (s : indexedBase A B ⟶ relativeNerveFunctor.obj F)
    (X : A) (d : SimplexCategoryᵒᵖ) (x : ComposableArrows (Over X) d.unop.len) (b : B.obj d) :
    ((sliceSectionEquiv B F s).app X).app d (x, b) =
      (((adjunction.homEquiv (indexedBase A B) F).symm s).app X).app d
        (⟨(x ⋙ Over.forget X, b), x ⋙ Over.forget X, rfl, (x.obj (Fin.last _)).hom⟩ :
          LeftAdjointSimplex (indexedBase A B) X d) := by
  let a : LeftAdjointSimplex (indexedBase A B) X d :=
    ⟨(x ⋙ Over.forget X, b), x ⋙ Over.forget X, rfl, (x.obj (Fin.last _)).hom⟩
  have h : (sliceInclusion B X).app d (x, b) = a := by
    have h' : (sliceProjection B X).app d a = (x, b) := by
      exact Prod.ext (overChain_eta x) rfl
    erw [← h']
    have e : sliceProjection B X ≫ sliceInclusion B X = 𝟙 _ :=
      ((sliceInputIso A B).app X).hom_inv_id
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e d) a
  exact congrArg (fun a ↦ (((adjunction.homEquiv (indexedBase A B) F).symm s).app X).app d a) h

end

private def moduleOver {X : LMObj.{u}} (j : ModuleSlot X) : Over X ⥤ Over objM.{u} :=
  Over.post expandZero ⋙ Over.map (moduleLeg X j)

private def moduleProject {X : LMObj.{u}} (j : ModuleSlot X) :
    moduleOver j ⟶ (Functor.const _).obj (Over.mk (𝟙 objM.{u})) where
  app x := Over.homMk ((moduleOver j).obj x).hom (Category.comp_id _)
  naturality x y f := by
    apply Over.OverMorphism.ext
    change ((moduleOver j).map f).left ≫ ((moduleOver j).obj y).hom =
      ((moduleOver j).obj x).hom ≫ 𝟙 _
    rw [Category.comp_id, Over.w]

private def algebraProject (X : LMObj.{u}) :
    Over.post (X := X) expandZero ⋙ Over.map (algebraLeg X) ⟶
      Over.post (lmToAssoc ⋙ assocToLM) :=
  Over.postMap barAlgebraProjection

private def moduleCylinder {X : LMObj.{u}} (j : ModuleSlot X) :
    nerve (Over X) ⊗ (Δ[1] : SSet.{u}) ⟶ nerve (Over objM.{u}) :=
  nerveNatTransCylinder (moduleProject j)

private def algebraCylinder (X : LMObj.{u}) :
    nerve (Over X) ⊗ (Δ[1] : SSet.{u}) ⟶ nerve (Over ((lmToAssoc ⋙ assocToLM).obj X)) :=
  nerveNatTransCylinder (algebraProject X)

private theorem moduleCylinder_natural {X Y : LMObj.{u}} (f : X ⟶ Y) (j : ModuleSlot Y) :
    (nerveMap (Over.map f) ▷ Δ[1]) ≫ moduleCylinder j =
      moduleCylinder (modulePreimage f j) := by
  let a := moduleProject j
  let b := moduleProject (modulePreimage f j)
  let P := (Over.map f).prod (𝟭 (ULift.{u} (Fin 2)))
  have he : P ⋙ natTransCylinderFunctor a = natTransCylinderFunctor b := by
    have ho : ∀ x, (P ⋙ natTransCylinderFunctor a).obj x = (natTransCylinderFunctor b).obj x := by
      rintro ⟨x, ⟨i⟩⟩
      fin_cases i
      · change Over.mk (expandZero.map (x.hom ≫ f) ≫ moduleLeg Y j) =
          Over.mk (expandZero.map x.hom ≫ moduleLeg X (modulePreimage f j))
        rw [Functor.map_comp, Category.assoc, moduleLeg_naturality]
      · rfl
    refine Functor.ext_of_iso (NatIso.ofComponents (fun x ↦ eqToIso (ho x)) ?_) ho
    rintro ⟨x, ⟨i⟩⟩ ⟨y, ⟨k⟩⟩ g
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, eqToIso.hom, Over.eqToHom_left]
    fin_cases i <;> fin_cases k
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · change (_ ≫ expandZero.map (y.hom ≫ f) ≫ moduleLeg Y j) ≫ 𝟙 _ =
        𝟙 _ ≫ _ ≫ expandZero.map y.hom ≫ moduleLeg X (modulePreimage f j)
      rw [Category.comp_id, Category.id_comp, Functor.map_comp, Category.assoc, moduleLeg_naturality]
      rfl
    · have h := leOfHom g.2; exact absurd (show (1 : Fin 2) ≤ 0 from h) (by decide)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  let m := (nerve (Over X) ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫ nerveProdComparison (Over X) _
  refine Eq.trans (b := m ≫ nerveMap (P ⋙ natTransCylinderFunctor a)) ?_ ?_
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  · rw [he]
    rfl

private theorem algebraCylinder_natural {X Y : LMObj.{u}} (f : X ⟶ Y) :
    (nerveMap (Over.map f) ▷ Δ[1]) ≫ algebraCylinder Y =
      algebraCylinder X ≫ nerveMap (Over.map ((lmToAssoc ⋙ assocToLM).map f)) := by
  let P := (Over.map f).prod (𝟭 (ULift.{u} (Fin 2)))
  let Q := Over.map ((lmToAssoc ⋙ assocToLM).map f)
  have he : P ⋙ natTransCylinderFunctor (algebraProject Y) =
      natTransCylinderFunctor (algebraProject X) ⋙ Q := by
    have ho : ∀ x, (P ⋙ natTransCylinderFunctor (algebraProject Y)).obj x =
        (natTransCylinderFunctor (algebraProject X) ⋙ Q).obj x := by
      rintro ⟨x, ⟨i⟩⟩
      fin_cases i
      · change Over.mk (expandZero.map (x.hom ≫ f) ≫ barAlgebraProjection.app Y) =
          Over.mk ((expandZero.map x.hom ≫ barAlgebraProjection.app X) ≫
            (lmToAssoc ⋙ assocToLM).map f)
        rw [Functor.map_comp, Category.assoc, Category.assoc, barAlgebraProjection.naturality]
      · change Over.mk ((lmToAssoc ⋙ assocToLM).map (x.hom ≫ f)) =
          Over.mk ((lmToAssoc ⋙ assocToLM).map x.hom ≫ (lmToAssoc ⋙ assocToLM).map f)
        rw [Functor.map_comp]
    refine Functor.ext_of_iso (NatIso.ofComponents (fun x ↦ eqToIso (ho x)) ?_) ho
    rintro ⟨x, ⟨i⟩⟩ ⟨y, ⟨k⟩⟩ g
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, eqToIso.hom, Over.eqToHom_left]
    fin_cases i <;> fin_cases k
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · have h := leOfHom g.2; exact absurd (show (1 : Fin 2) ≤ 0 from h) (by decide)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  let m := (nerve (Over X) ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫ nerveProdComparison (Over X) _
  refine Eq.trans (b := m ≫ nerveMap (P ⋙ natTransCylinderFunctor (algebraProject Y))) ?_ ?_
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  · rw [he]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl

private abbrev algebraPart : LMObj.{u} ⥤ LMObj.{u} := lmToAssoc ⋙ assocToLM

private def algebraProjectionNat {B : SSet.{u}} :
    sliceInputs LMObj.{u} ((Δ[1] : SSet.{u}) ⊗ B) ⟶ algebraPart ⋙ sliceInputs LMObj.{u} B where
  app X := (α_ (nerve (Over X)) _ B).inv ≫ (algebraCylinder X ▷ B)
  naturality X Y f := by
    change (nerveMap (Over.map f) ▷ _) ≫ _ ≫ _ =
      (_ ≫ _) ≫ (nerveMap (Over.map (algebraPart.map f)) ▷ _)
    rw [← Category.assoc, associator_inv_naturality_left, Category.assoc, Category.assoc,
      ← comp_whiskerRight, ← comp_whiskerRight, algebraCylinder_natural]

private def moduleProjectionNat {B : SSet.{u}} {X : LMObj.{u}} (i : ModuleSlot X) :
    nerve (Over X) ⊗ ((Δ[1] : SSet.{u}) ⊗ B) ⟶ nerve (Over objM.{u}) ⊗ B :=
  (α_ _ _ B).inv ≫ (moduleCylinder i ▷ B)

private theorem moduleProjectionNat_naturality {B : SSet.{u}} {X Y : LMObj.{u}}
    (f : X ⟶ Y) (j : ModuleSlot Y) :
    (nerveMap (Over.map f) ▷ _) ≫ moduleProjectionNat (B := B) j =
      moduleProjectionNat (B := B) (modulePreimage f j) := by
  dsimp only [moduleProjectionNat]
  rw [← Category.assoc, associator_inv_naturality_left, Category.assoc,
    ← comp_whiskerRight, moduleCylinder_natural]

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

/-! ### Assembly of the two inert projections -/

private def assembledSlot (X : LMObj.{u}) : Slot X ⊕ ModuleSlot X → Slot (expandZero.obj X) :=
  Sum.elim (algebraSlot X) (fun j ↦ originalSlot X j.1)

private theorem assembledSlot_bijective (X : LMObj.{u}) :
    Function.Bijective (assembledSlot X) := by
  have hd (i : Slot X) (j : ModuleSlot X) : algebraSlot X i ≠ originalSlot X j.1 := by
    intro e
    have h := algebraSlot_color X i
    rw [e, originalSlot_color, j.2] at h
    contradiction
  constructor
  · rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (algebraSlot_inj X h)
    · exact absurd h (hd i j)
    · exact absurd h.symm (hd j i)
    · have e : (⟨(i.1.down, Fin.last 1), fun _ ↦ rfl⟩ : BarIdx 1 X) = ⟨(j.1.down, Fin.last 1), fun _ ↦ rfl⟩ := (barDecode 1 X).symm.injective (congrArg ULift.down h)
      exact congrArg Sum.inr (Subtype.ext (ULift.ext (congrArg (fun q : BarIdx 1 X ↦ q.1.1) e)))
  · rintro ⟨p⟩
    obtain ⟨⟨⟨i,c⟩,hc⟩,rfl⟩ := (barDecode 1 X).symm.surjective p
    change X.isModule ⟨i⟩ = false → c = Fin.last 1 at hc
    by_cases hi : X.isModule ⟨i⟩ = true
    · by_cases he : c = Fin.last 1
      · subst c
        exact ⟨.inr ⟨⟨i⟩, hi⟩, rfl⟩
      · have hz : c = 0 := by fin_cases c <;> first | rfl | exact absurd rfl he
        refine ⟨.inl ⟨i⟩, ULift.ext (congrArg (barDecode 1 X).symm ?_)⟩
        exact Subtype.ext (Prod.ext rfl ((ite_eq_left hi).trans hz.symm))
    · refine ⟨.inl ⟨i⟩, ULift.ext (congrArg (barDecode 1 X).symm ?_)⟩
      exact Subtype.ext (Prod.ext rfl ((ite_eq_right hi).trans (hc (Bool.eq_false_iff.2 hi)).symm))

private def assembledSlotEquiv (X : LMObj.{u}) :
    Slot X ⊕ ModuleSlot X ≃ Slot (expandZero.obj X) :=
  Equiv.ofBijective _ (assembledSlot_bijective X)

private def assembledValue {C : SSet.{u}} (X : LMObj.{u}) {d : SimplexCategoryᵒᵖ}
    (a : ((FObj C).obj (algebraPart.obj X)).obj d)
    (m : ModuleSlot X → ((FObj C).obj objM).obj d) :
    ((FObj C).obj (expandZero.obj X)).obj d :=
  ⟨fun q ↦ Sum.elim a.1 (fun j ↦ (m j).1 ⟨0⟩) ((assembledSlotEquiv X).symm q), by
    intro q
    obtain ⟨(i | j), rfl⟩ := (assembledSlotEquiv X).surjective q
    · dsimp only; erw [Equiv.symm_apply_apply]
      exact (a.2 i).trans (algebraSlot_color X i).symm
    · dsimp only; erw [Equiv.symm_apply_apply]
      exact ((m j).2 ⟨0⟩).trans ((originalSlot_color X j.1).trans j.2).symm⟩

private theorem algebraLeg_app {C : SSet.{u}} (X : LMObj.{u}) {d : SimplexCategoryᵒᵖ}
    (x : ((FObj C).obj (expandZero.obj X)).obj d) (i : Slot X) :
    (((FObj C).map (algebraLeg X)).app d x).1 i = x.1 (algebraSlot X i) := by
  change actionCombine (@actOnObj C) (x.1 (algebraSlot X i)) (Sum.inl (eOne d)) = _
  cases x.1 (algebraSlot X i) with
  | inl f => exact congrArg Sum.inl (eMul_one f)
  | inr _ => rfl

private theorem moduleLeg_app {C : SSet.{u}} (X : LMObj.{u}) {d : SimplexCategoryᵒᵖ}
    (x : ((FObj C).obj (expandZero.obj X)).obj d) (j : ModuleSlot X) (k : Slot objM.{u}) :
    (((FObj C).map (moduleLeg X j)).app d x).1 k = x.1 (originalSlot X j.1) := by
  change actionCombine (@actOnObj C) (x.1 (originalSlot X j.1)) (Sum.inl (eOne d)) = _
  cases x.1 (originalSlot X j.1) with
  | inl f => exact congrArg Sum.inl (eMul_one f)
  | inr _ => rfl

section
variable {C : SSet.{u}} {X : LMObj.{u}} {d : SimplexCategoryᵒᵖ}

private theorem assembledValue_algebra
    (a : ((FObj C).obj (algebraPart.obj X)).obj d)
    (m : ModuleSlot X → ((FObj C).obj objM).obj d) :
    ((FObj C).map (algebraLeg X)).app d (assembledValue X a m) = a := by
  apply Subtype.ext
  funext i
  refine (algebraLeg_app X (assembledValue X a m) i).trans ?_
  change Sum.elim a.1 (fun j ↦ (m j).1 ⟨0⟩)
    ((assembledSlotEquiv X).symm ((assembledSlotEquiv X) (.inl i))) = _
  erw [Equiv.symm_apply_apply]
  rfl

private theorem assembledValue_module
    (a : ((FObj C).obj (algebraPart.obj X)).obj d)
    (m : ModuleSlot X → ((FObj C).obj objM).obj d) (j : ModuleSlot X) :
    ((FObj C).map (moduleLeg X j)).app d (assembledValue X a m) = m j := by
  apply Subtype.ext
  funext k
  refine (moduleLeg_app X (assembledValue X a m) j k).trans ?_
  change Sum.elim a.1 (fun j ↦ (m j).1 ⟨0⟩)
    ((assembledSlotEquiv X).symm ((assembledSlotEquiv X) (.inr j))) = _
  erw [Equiv.symm_apply_apply]
  exact congrArg (m j).1 (Subsingleton.elim _ _)

private theorem assembledValue_ext {x y : ((FObj C).obj (expandZero.obj X)).obj d}
    (ha : ((FObj C).map (algebraLeg X)).app d x = ((FObj C).map (algebraLeg X)).app d y)
    (hm : ∀ j, ((FObj C).map (moduleLeg X j)).app d x = ((FObj C).map (moduleLeg X j)).app d y) :
    x = y := by
  apply Subtype.ext
  funext q
  obtain ⟨(i | j), rfl⟩ := (assembledSlotEquiv X).surjective q
  · exact (algebraLeg_app X x i).symm.trans
      ((congrArg (fun a ↦ a.1 i) ha).trans (algebraLeg_app X y i))
  · exact (moduleLeg_app X x j ⟨0⟩).symm.trans
      ((congrArg (fun m ↦ m.1 ⟨0⟩) (hm j)).trans (moduleLeg_app X y j ⟨0⟩))
end

section
variable {C D : SSet.{u}} {X : LMObj.{u}}

private def assembledMap (a : D ⟶ (FObj C).obj (algebraPart.obj X))
    (m : ModuleSlot X → (D ⟶ (FObj C).obj objM)) :
    D ⟶ (FObj C).obj (expandZero.obj X) where
  app d := ↾fun z ↦ assembledValue X (a.app d z) (fun j ↦ (m j).app d z)
  naturality d e g := by
    apply ConcreteCategory.hom_ext
    intro z
    apply assembledValue_ext (X := X) (C := C)
    · change ((FObj C).map (algebraLeg X)).app e (assembledValue X _ _) =
        ((FObj C).map (algebraLeg X)).app e (((FObj C).obj (expandZero.obj X)).map g (assembledValue X _ _))
      erw [assembledValue_algebra, ((FObj C).map (algebraLeg X)).naturality_apply, assembledValue_algebra]
      exact a.naturality_apply g z
    · intro j
      change ((FObj C).map (moduleLeg X j)).app e (assembledValue X _ _) =
        ((FObj C).map (moduleLeg X j)).app e (((FObj C).obj (expandZero.obj X)).map g (assembledValue X _ _))
      erw [assembledValue_module, ((FObj C).map (moduleLeg X j)).naturality_apply, assembledValue_module]
      exact (m j).naturality_apply g z

private theorem assembledMap_algebra (a : D ⟶ (FObj C).obj (algebraPart.obj X))
    (m : ModuleSlot X → (D ⟶ (FObj C).obj objM)) :
    assembledMap a m ≫ (FObj C).map (algebraLeg X) = a := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
  exact assembledValue_algebra (X := X) (a.app d z) (fun j ↦ (m j).app d z)

private theorem assembledMap_module (a : D ⟶ (FObj C).obj (algebraPart.obj X))
    (m : ModuleSlot X → (D ⟶ (FObj C).obj objM)) (j : ModuleSlot X) :
    assembledMap a m ≫ (FObj C).map (moduleLeg X j) = m j := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
  exact assembledValue_module (X := X) (a.app d z) (fun j ↦ (m j).app d z) j

private theorem assembledMap_ext {u v : D ⟶ (FObj C).obj (expandZero.obj X)}
    (ha : u ≫ (FObj C).map (algebraLeg X) = v ≫ (FObj C).map (algebraLeg X))
    (hm : ∀ j, u ≫ (FObj C).map (moduleLeg X j) = v ≫ (FObj C).map (moduleLeg X j)) :
    u = v := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
  exact assembledValue_ext (X := X) (C := C)
    (ConcreteCategory.congr_hom (NatTrans.congr_app ha d) z)
    (fun j ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (hm j) d) z)
end

/-- Transport the two projections simultaneously. This remains a natural
transformation across the entire interval because each module slot has
exactly one module input. -/
private def expandComparison {C B : SSet.{u}} (s : sliceInputs LMObj.{u} B ⟶ FObj C) :
    sliceInputs LMObj.{u} ((Δ[1] : SSet.{u}) ⊗ B) ⟶ expandZero ⋙ FObj C where
  app X := assembledMap (X := X) (algebraProjectionNat.app X ≫ s.app (algebraPart.obj X))
    (fun i ↦ moduleProjectionNat i ≫ s.app objM)
  naturality X Y f := by
    apply assembledMap_ext (X := Y) (C := C)
    · have hn : expandZero.map f ≫ algebraLeg Y = algebraLeg X ≫ algebraPart.map f :=
        barAlgebraProjection.naturality f
      erw [Category.assoc, assembledMap_algebra, Category.assoc _ ((expandZero ⋙ FObj C).map f), Functor.comp_map, ← (FObj C).map_comp, hn,
        Functor.map_comp, ← Category.assoc _ ((FObj C).map (algebraLeg X)), assembledMap_algebra,
        Category.assoc _ (s.app _), ← s.naturality (algebraPart.map f)]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.app (algebraPart.obj Y))
        (algebraProjectionNat.naturality f)).trans (Category.assoc _ _ _))
    · intro j
      erw [Category.assoc, assembledMap_module, Category.assoc _ ((expandZero ⋙ FObj C).map f), Functor.comp_map, ← (FObj C).map_comp,
        moduleLeg_naturality, assembledMap_module, ← Category.assoc, moduleProjectionNat_naturality]

private def collapseZero : expandZero.{u} ⟶ 𝟭 LMObj.{u} where
  app X := barCollapse.app (augObj 0, X)
  naturality X Y f := barCollapse.naturality
    (show (augObj 0, X) ⟶ (augObj 0, Y) from (𝟙 _, f))

private def sliceComparison {C B : SSet.{u}} (s : sliceInputs LMObj.{u} B ⟶ FObj C) :
    sliceInputs LMObj.{u} ((Δ[1] : SSet.{u}) ⊗ B) ⟶ FObj C :=
  expandComparison s ≫ Functor.whiskerRight collapseZero (FObj C)

section
variable {C B : SSet.{u}} (s : sliceInputs LMObj.{u} B ⟶ FObj C) (X : LMObj.{u})

private theorem expandComparison_zero :
    ((ι₀ ▷ B) ≫ (α_ (nerve (Over X)) _ B).hom) ≫ (expandComparison s).app X =
      (nerveMap (Over.post (X := X) expandZero) ▷ B) ≫ s.app (expandZero.obj X) := by
  apply assembledMap_ext (X := X) (C := C)
  · erw [Category.assoc _ ((expandComparison s).app X),
      Category.assoc _ (s.app _), ← s.naturality, assembledMap_algebra]
    change ((ι₀ ▷ B) ≫ (α_ _ _ B).hom) ≫
        ((α_ _ _ B).inv ≫ (nerveNatTransCylinder (algebraProject X) ▷ B)) ≫ _ =
      _ ≫ (nerveMap (Over.map (algebraLeg X)) ▷ B) ≫ _
    erw [Category.assoc, Category.assoc (α_ _ _ _).inv, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, ι₀_nerveNatTransCylinder, ← comp_whiskerRight_assoc]
    rfl
  · intro j
    erw [Category.assoc _ ((expandComparison s).app X),
      Category.assoc _ (s.app _), ← s.naturality, assembledMap_module]
    change ((ι₀ ▷ B) ≫ (α_ _ _ B).hom) ≫
        ((α_ _ _ B).inv ≫ (nerveNatTransCylinder (moduleProject j) ▷ B)) ≫ _ =
      _ ≫ (nerveMap (Over.map (moduleLeg X j)) ▷ B) ≫ _
    erw [Category.assoc, Category.assoc (α_ _ _ _).inv, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, ι₀_nerveNatTransCylinder, ← comp_whiskerRight_assoc]
    rfl

end

section
variable {C B : SSet.{u}} (s : sliceInputs LMObj.{u} B ⟶ FObj C) (X : LMObj.{u})

private theorem expandComparison_one :
    ((ι₁ ▷ B) ≫ (α_ (nerve (Over X)) _ B).hom) ≫ (expandComparison s).app X =
      assembledMap (X := X)
        ((nerveMap (Over.post (X := X) algebraPart) ▷ B) ≫ s.app (algebraPart.obj X))
        (fun _ ↦ (nerveMap ((Functor.const (Over X)).obj (Over.mk (𝟙 objM.{u}))) ▷ B) ≫
          s.app objM) := by
  apply assembledMap_ext (X := X) (C := C)
  · erw [Category.assoc _ ((expandComparison s).app X), assembledMap_algebra, assembledMap_algebra]
    change ((ι₁ ▷ B) ≫ (α_ _ _ B).hom) ≫
        ((α_ _ _ B).inv ≫ (nerveNatTransCylinder (algebraProject X) ▷ B)) ≫ _ = _
    erw [Category.assoc, Category.assoc (α_ _ _ _).inv, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, ι₁_nerveNatTransCylinder]
  · intro j
    erw [Category.assoc _ ((expandComparison s).app X), assembledMap_module, assembledMap_module]
    change ((ι₁ ▷ B) ≫ (α_ _ _ B).hom) ≫
        ((α_ _ _ B).inv ≫ (nerveNatTransCylinder (moduleProject j) ▷ B)) ≫ _ = _
    erw [Category.assoc, Category.assoc (α_ _ _ _).inv, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, ι₁_nerveNatTransCylinder]
end

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)

/-! ### Slice coordinates of the augmented module section -/

section
variable {A : Type u} [SmallCategory A] {F : A ⥤ SSet.{u}} {B D : SSet.{u}}

private abbrev SectionFamily (F : A ⥤ SSet.{u}) (B : SSet.{u}) :=
  indexedBase A B ⟶ relativeNerveFunctor.obj F

private theorem baseOfSection (s : SectionFamily F B) (d : SimplexCategoryᵒᵖ)
    (x : ComposableArrows A d.unop.len) (b : B.obj d) :
    (s.left.app d (x, b)).base = x :=
  congrArg (fun g : nerve A ⊗ B ⟶ nerve A ↦ g.app d (x, b)) (Over.w s)

private def sectionPre (s : SectionFamily F B) (g : D ⟶ B) : SectionFamily F D :=
  Over.homMk ((nerve A ◁ g) ≫ s.left)
    (by rw [Category.assoc, Over.w]; exact whiskerLeft_fst _ _)

private def lastEvaluation {n : ℕ} {X : A} {x : ComposableArrows A n}
    (z : RelativeNerve.Simplex F n) (hz : z.base = x) (g : x.obj (Fin.last _) ⟶ X) :
    (F.obj X) _⦋n⦌ :=
  counitValue (F := F) (c := X) (d := ⦋n⦌) ⟨z, x, hz, g⟩

private theorem sliceSection_value (s : SectionFamily F B) (X : A)
    (d : SimplexCategoryᵒᵖ) (x : ComposableArrows (Over X) d.unop.len) (b : B.obj d) :
    ((sliceSectionEquiv B F s).app X).app d (x, b) =
      lastEvaluation (F := F) (s.left.app d (x ⋙ Over.forget X, b))
        (baseOfSection s d _ b) (x.obj (Fin.last _)).hom := by
  refine (sliceSectionEquiv_apply s X d x b).trans ?_
  rfl

private theorem sliceSection_pre (s : SectionFamily F B) (g : D ⟶ B) (X : A) :
    (sliceSectionEquiv D F (sectionPre s g)).app X =
      (nerve (Over X) ◁ g) ≫ (sliceSectionEquiv B F s).app X := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x,b⟩
  exact (sliceSection_value (sectionPre s g) X d x b).trans
    (sliceSection_value s X d x (g.app d b)).symm

end

section
variable {C : SSet.{u}} {B D : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌}

private abbrev moduleRaw (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    LModObjOfMonad C T ⟶ FunOver (𝟙 LM.{u}) (ActObjProj C) :=
  pullback.fst (restrictObj C)
    (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _) ≫ (LModObj C).ι

private def moduleSection (f : B ⟶ LModObjOfMonad C T) : SectionFamily (FObj C) B :=
  let s := sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (f ≫ moduleRaw C T)
  Over.homMk s.val (s.property.trans (Category.comp_id _))

private theorem moduleSection_pre (f : B ⟶ LModObjOfMonad C T) (g : D ⟶ B) :
    moduleSection (g ≫ f) = sectionPre (moduleSection f) g := by
  apply Over.OverMorphism.ext
  change (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) D ((g ≫ f) ≫ moduleRaw C T)).val =
    (LM.{u} ◁ g) ≫ (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B (f ≫ moduleRaw C T)).val
  rw [Category.assoc, sectionSpaceHomEquiv_comp_parameter]

private abbrev tautologicalSection (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    SectionFamily (FObj C) (LModObjOfMonad C T) :=
  moduleSection (𝟙 (LModObjOfMonad C T))
end

section
variable {A I : Type u} [SmallCategory A] [SmallCategory I] {F : A ⥤ SSet.{u}}
    {P Q : I ⥤ A} (η : P ⟶ Q) {d : SimplexCategoryᵒᵖ}
    {X : I} {x : ComposableArrows I d.unop.len}

private theorem lastEvaluation_transport
    {z : RelativeNerve.Simplex (P ⋙ F) d.unop.len} (hz : z.base = x)
    (u : RelativeNerve.Simplex F d.unop.len) (hu : u.base = x ⋙ P)
    (v : RelativeNerve.Simplex F d.unop.len) (hv : v.base = x ⋙ Q)
    (g : x.obj (Fin.last _) ⟶ X)
    (hu' : (relativeNerveReindex P F).app d z = u)
    (hv' : (relativeNerveMap (Functor.whiskerRight η F) ≫ relativeNerveReindex Q F).app d z = v) :
    lastEvaluation v hv (Q.map g) =
      (F.map (η.app X)).app d (lastEvaluation u hu (P.map g)) := by
  subst u
  subst v
  subst x
  dsimp only [lastEvaluation]
  erw [counitValue_mk, counitValue_mk]
  change (F.map (Q.map g)).app d (SSet.yonedaEquiv (z.value (Fin.last _) ≫
    F.map (η.app (z.base.obj (Fin.last _))))) = _
  rw [SSet.yonedaEquiv_comp, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← F.map_comp, ← η.naturality, F.map_comp]
  rfl
end

section
variable (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)

private abbrev moduleSlice :=
  sliceSectionEquiv (LModObjOfMonad C T) (FObj C) (tautologicalSection C T)

private abbrev expandLevel (n : ℕ) : LMObj.{u} ⥤ LMObj.{u} :=
  (Functor.diag LMObj.{u}) ⋙ Functor.prod ((Functor.const _).obj (augObj n)) (𝟭 _) ⋙ barOp

private def collapseLevel (n : ℕ) : expandLevel.{u} n ⟶ 𝟭 LMObj.{u} where
  app X := barCollapse.app (augObj n, X)
  naturality X Y f := barCollapse.naturality
    (show (augObj n, X) ⟶ (augObj n, Y) from (𝟙 _, f))

private def barLevel (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (n : ℕ) : LModObjOfMonad C T ⟶ LModObjOfMonad C T :=
  lift (SSet.const (augOpVertex (augObj n))) (𝟙 (LModObjOfMonad C T)) ≫ barFamily C T

private theorem moduleSlice_barLevel (n : ℕ) (X : LMObj.{u}) :
    (sliceSectionEquiv (LModObjOfMonad C T) (FObj C) (moduleSection (barLevel C T n))).app X =
      (nerveMap (Over.post (X := X) (expandLevel n)) ▷ LModObjOfMonad C T) ≫
        (moduleSlice C T).app ((expandLevel n).obj X) ≫ (FObj C).map ((collapseLevel n).app X) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x,b⟩
  let a := (Functor.const (Fin (d.unop.len + 1))).obj (augObj.{u} n)
  let y := x ⋙ Over.forget X
  let z := x ⋙ Over.post (expandLevel n)
  let h := (x.obj (Fin.last _)).hom
  obtain ⟨w, hw, hv, ha⟩ := barFamily_simplex C T d y a b
  refine (sliceSection_value (moduleSection (barLevel C T n)) X d x b).trans ?_
  refine Eq.trans ?_ (congrArg (((FObj C).map ((collapseLevel n).app X)).app d)
    (sliceSection_value (tautologicalSection C T) ((expandLevel n).obj X) d z b).symm)
  apply lastEvaluation_transport (F := FObj C) (d := d) barCollapse hw _ _ _ _
    (show (a.obj (Fin.last _), y.obj (Fin.last _)) ⟶ (augObj n, X) from (𝟙 _, h))
  · dsimp only [tautologicalSection, moduleSection]
    change _ = ((sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _
      (𝟙 _ ≫ moduleRaw C T)).val.app d _)
    rw [Category.id_comp]
    exact hv
  · change _ = ((sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _
      (barLevel C T n ≫ moduleRaw C T)).val.app d _)
    rw [barLevel, Category.assoc, sectionSpaceHomEquiv_comp_parameter]
    exact ha.symm

private theorem moduleSlice_barZero (X : LMObj.{u}) :
    (sliceSectionEquiv (LModObjOfMonad C T) (FObj C) (moduleSection (barZero C T))).app X =
      (nerveMap (Over.post (X := X) expandZero) ▷ LModObjOfMonad C T) ≫
        (moduleSlice C T).app (expandZero.obj X) ≫ (FObj C).map (collapseZero.app X) :=
  moduleSlice_barLevel C T 0 X

private def comparisonSection : SectionFamily (FObj C) (Δ[1] ⊗ LModObjOfMonad C T) :=
  (sliceSectionEquiv _ _).symm (sliceComparison (moduleSlice C T))

private theorem comparisonSection_zero :
    sectionPre (comparisonSection C T)
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (LModObjOfMonad C T))) =
      moduleSection (barZero C T) := by
  apply (sliceSectionEquiv _ _).injective
  apply NatTrans.ext; funext X
  rw [sliceSection_pre, comparisonSection, Equiv.apply_symm_apply, moduleSlice_barZero]
  change ((ι₀ ▷ _) ≫ (α_ _ _ _).hom) ≫
    (expandComparison (moduleSlice C T)).app X ≫ (FObj C).map (collapseZero.app X) = _
  erw [← Category.assoc, expandComparison_zero, Category.assoc]
end

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)

/-! ### Evaluation on the algebra and module colors -/

section
variable (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌)

private abbrev fixedEndSection : Assoc.{u} ⟶ EndOp C :=
  overMap ((AlgEnd C).ι.app (op ⦋0⦌) T)

private theorem tautologicalSection_assoc :
    (assocIncl ▷ LModObjOfMonad C T) ≫ (tautologicalSection C T).left =
      fst _ _ ≫ fixedEndSection C T ≫ endOpToActObj C := by
  let B := LModObjOfMonad C T
  let t := (AlgEnd C).ι.app (op ⦋0⦌) T
  let π : B ⟶ (LModObj C : SSet.{u}) :=
    pullback.fst (restrictObj C) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ _)
  let p : B ⟶ (Δ[0] : SSet.{u}) := pullback.snd (restrictObj C) (SSet.const t)
  have hπ : π ≫ restrictObj C = p ≫ SSet.yonedaEquiv.symm t := by
    rw [SSet.yonedaEquiv_symm_zero]
    exact pullback.condition
  change (assocIncl ▷ B) ≫ (sectionSpaceHomEquiv _ _ B (𝟙 B ≫ π ≫ _)).val = _
  erw [Category.id_comp, sectionSpaceHomEquiv_comp_parameter, ← Category.assoc,
    ← MonoidalCategory.whisker_exchange, Category.assoc,
    ← sectionSpaceHomEquiv_restrictObj_comp_endOpToActObj, ← Category.assoc,
    ← sectionSpaceHomEquiv_comp_parameter, hπ, sectionSpaceHomEquiv_comp_parameter,
    ← fst_comp_overMap]
  rfl

private theorem freeModSection [C.Quasicategory] :
    (moduleSection (freeModObj C T)).left =
      (β_ LM.{u} C).hom ≫ (C ◁ freeModLift T) ≫ evalActFun C C := by
  have h : freeModObj C T ≫ moduleRaw C T = inducedRaw (freeModFunRaw T) := by
    have h' := isInducedModFunctor_inducedModFunctor (freeModFunVertex T)
    unfold IsInducedModFunctor at h'
    rw [fst_freeModFunVertex] at h'
    exact h'
  change (sectionSpaceHomEquiv _ _ _ (freeModObj C T ≫ moduleRaw C T)).val = _
  rw [h, ← overMap_freeModFunRaw]
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private abbrev projModule : (FObj C).obj objM ⟶ C :=
  projM (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C)

private theorem moduleValue_at_identity (d : SimplexCategoryᵒᵖ)
    (b : (LModObjOfMonad C T).obj d) :
    let x := (Functor.const (Fin (d.unop.len + 1))).obj (Over.mk (𝟙 objM.{u}))
    (projModule C).app d (((moduleSlice C T).app objM).app d (x,b)) =
      (forgetModObj C T).app d b := by
  intro x
  let B := LModObjOfMonad C T
  let π : B ⟶ (LModObj C : SSet.{u}) :=
    pullback.fst (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
  let D := (LModObj C : SSet.{u})
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  let pt : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  let fam := (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) D (LModObj C).ι).val
  let v : D ⟶ (FObj C).obj objM := (isPullback_relativeNerveFiber (FObj C) objM).lift
    ((λ_ D).inv ≫ (e0.inv ▷ _) ≫ (pt ▷ _) ≫ fam) (stdSimplex.isTerminalObj₀.from _)
    (by
      have hf : fam ≫ ActObjProj C = fst LM _ := by
        simpa using (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) D (LModObj C).ι).property
      rw [Category.assoc, Category.assoc, Category.assoc, hf]
      simp only [← Category.assoc, whiskerRight_fst]
      apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro _; rfl)
  have he : (tautologicalSection C T).left.app d (x ⋙ Over.forget objM, b) =
      constantBaseSimplex (FObj C) objM d.unop (v.app d (π.app d b)) := by
    have hf : v ≫ relativeNerveFiberInclusion (FObj C) objM =
        (λ_ D).inv ≫ (e0.inv ▷ _) ≫ (pt ▷ _) ≫ fam := IsPullback.lift_fst _ _ _ _
    change ((sectionSpaceHomEquiv _ _ B (𝟙 B ≫ π ≫ (LModObj C).ι)).val.app d _) = _
    erw [Category.id_comp, sectionSpaceHomEquiv_comp_parameter]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hf d) (π.app d b)).symm
  rw [moduleSlice, sliceSection_value]
  generalize_proofs h
  revert h
  rw [he]
  intro h
  dsimp only [lastEvaluation]
  erw [counitValue_mk]
  change (projModule C).app d (((FObj C).map (𝟙 objM)).app d
    (SSet.yonedaEquiv ((constantBaseSimplex (FObj C) objM d.unop _).value (Fin.last _)))) = _
  erw [(FObj C).map_id, lastValue_constantBaseSimplex, Equiv.apply_symm_apply]
  rfl
end

section
variable {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}

private theorem collapseZero_evaluation (X : LMObj.{u})
    (a : ((FEnd C).obj (lmToAssoc.obj X)).obj d)
    (m : ((FObj C).obj objM).obj d) :
    ((FObj C).map (collapseZero.app X)).app d
      (assembledValue X (((fEndIsoAssocFObj C).hom.app _).app d a) (fun _ ↦ m)) =
      (evalActionObj C C X).app d ((projModule C).app d m, ((endToFunHom C).app X).app d a) := by
  let e := ((fEndIsoAssocFObj C).hom.app _).app d a
  let z := assembledValue X e (fun _ ↦ m)
  have hA (i : Slot X) : z.1 (algebraSlot X i) = Sum.inl (getLeft (a.1 i) (a.2 i)) :=
    (algebraLeg_app X z i).symm.trans
      (congrArg (fun s ↦ s.1 i) (assembledValue_algebra (X := X) e (fun _ ↦ m)))
  have hM (i : ModuleSlot X) : z.1 (originalSlot X i.1) = Sum.inr ((projModule C).app d m) := by
    have h : z.1 (originalSlot X i.1) = m.1 ⟨0⟩ :=
      (moduleLeg_app X z i ⟨0⟩).symm.trans
        (congrArg (fun s ↦ s.1 ⟨0⟩) (assembledValue_module (X := X) e (fun _ ↦ m) i))
    rw [h]
    have ht : ∀ (v : ((ihom C).obj C).obj d ⊕ C.obj d) (h : v.isRight = true),
        v = Sum.inr (getRight v h) := by
      rintro (x | y) h
      · cases h
      · rfl
    exact ht _ (m.2 _)
  apply Subtype.ext
  funext i
  let v := getLeft (a.1 i) (a.2 i)
  change (((barCollapse.app (augObj 0, X)).1.1.2 i).map z.1).foldr
      (actionCombine (@actOnObj C)) (Sum.inl (eOne d)) =
    Sum.map id (evalFunObj ((projModule C).app d m)) (if X.isModule i then Sum.inr v else Sum.inl v)
  erw [barZero_collapse_fiber]
  by_cases hi : X.isModule i = true
  · erw [ite_eq_left hi, ite_eq_left hi, List.map_cons, List.map_singleton, hA, hM ⟨i,hi⟩]
    rfl
  · erw [ite_eq_right hi, ite_eq_right hi, List.map_singleton, hA]
    exact congrArg Sum.inl (eMul_one v)

end

section
variable {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    {X : LMObj.{u}} {x : ComposableArrows LMObj.{u} d.unop.len}

private theorem lastEvaluation_end {z : RelativeNerve.Simplex (FEnd C) d.unop.len}
    (hz : z.base = x ⋙ lmToAssoc) (g : x.obj (Fin.last _) ⟶ X)
    (hu : ((endOpToActObj C).app d z).base = x ⋙ algebraPart) :
    lastEvaluation (F := FObj C) ((endOpToActObj C).app d z) hu (algebraPart.map g) =
      ((fEndIsoAssocFObj C).hom.app (lmToAssoc.obj X)).app d
        (lastEvaluation z hz (lmToAssoc.map g)) := by
  have H {Y : AssocObj.{u}} {y : ComposableArrows AssocObj.{u} d.unop.len}
      (h : z.base = y) (f : y.obj (Fin.last _) ⟶ Y)
      (h' : ((endOpToActObj C).app d z).base = y ⋙ assocToLM) :
      lastEvaluation (F := FObj C) ((endOpToActObj C).app d z) h' (assocToLM.map f) =
        ((fEndIsoAssocFObj C).hom.app Y).app d (lastEvaluation z h f) := by
    subst y
    dsimp only [lastEvaluation]
    erw [counitValue_mk, counitValue_mk]
    change ((FObj C).map (assocToLM.map f)).app d
      (SSet.yonedaEquiv (z.value (Fin.last _) ≫ (fEndIsoAssocFObj C).hom.app _)) = _
    erw [SSet.yonedaEquiv_comp]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((fEndIsoAssocFObj C).hom.naturality f) d) _).symm
  exact H hz (lmToAssoc.map g) hu

private theorem lastEvaluation_eval {D : SSet.{u}} {z : RelativeNerve.Simplex (FFun C D) d.unop.len}
    (hz : z.base = x) (g : x.obj (Fin.last _) ⟶ X) (b : D.obj d)
    (hv : (evalActFunSimplex C D b z).base = x) :
    lastEvaluation (F := FObj C) (evalActFunSimplex C D b z) hv g =
      (evalActionObj C D X).app d (b, lastEvaluation z hz g) := by
  subst x
  dsimp only [lastEvaluation]
  erw [counitValue_mk, counitValue_mk]
  change ((FObj C).map g).app d (SSet.yonedaEquiv
    (lift (stdSimplex.map (prefixInclusion (le_refl d.unop.len)) ≫ SSet.yonedaEquiv.symm b)
      (z.value (Fin.last _)) ≫ evalActionObj C D _)) = _
  erw [prefixInclusion_id, SSet.stdSimplex.map_id, Category.id_comp,
    SSet.yonedaEquiv_comp, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← evalActionObj_naturality]
  have h : SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm b) (z.value (Fin.last _))) =
      (b, SSet.yonedaEquiv (z.value (Fin.last _))) := by
    apply Prod.ext
    · exact Equiv.apply_symm_apply SSet.yonedaEquiv b
    · rfl
  erw [h]
  rfl

private theorem lastEvaluation_free {z : RelativeNerve.Simplex (lmToAssoc ⋙ FEnd C) d.unop.len}
    (hz : z.base = x) (g : x.obj (Fin.last _) ⟶ X)
    (hu : ((relativeNerveReindex lmToAssoc (FEnd C)).app d z).base = x ⋙ lmToAssoc)
    (hv : ((relativeNerveMap (endToFunHom C)).app d z).base = x) :
    lastEvaluation (F := FFun C C) ((relativeNerveMap (endToFunHom C)).app d z) hv g =
      ((endToFunHom C).app X).app d
        (lastEvaluation (F := FEnd C) ((relativeNerveReindex lmToAssoc (FEnd C)).app d z)
          hu (lmToAssoc.map g)) := by
  subst x
  dsimp only [lastEvaluation]
  erw [counitValue_mk, counitValue_mk]
  change ((FFun C C).map g).app d (SSet.yonedaEquiv
    (z.value (Fin.last _) ≫ (endToFunHom C).app _)) = _
  erw [SSet.yonedaEquiv_comp]
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((endToFunHom C).naturality g) d) _).symm
end

section

variable (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)

omit [C.Quasicategory] in
private theorem freeModLift_witness (d : SimplexCategoryᵒᵖ)
    (x : ComposableArrows LMObj.{u} d.unop.len) :
    ∃ z : RelativeNerve.Simplex (lmToAssoc ⋙ FEnd C) d.unop.len, z.base = x ∧
      (relativeNerveReindex lmToAssoc (FEnd C)).app d z =
        (fixedEndSection C T).app d (x ⋙ lmToAssoc) ∧
      (relativeNerveMap (endToFunHom C)).app d z = (freeModLift T).app d x := by
  let p := isPullback_relativeNerveReindex lmToAssoc (FEnd C)
  let f := nerveMap lmToAssoc ≫ fixedEndSection C T
  have hw : f ≫ EndProj C = 𝟙 LM.{u} ≫ nerveMap lmToAssoc := by
    dsimp only [f, fixedEndSection]
    rw [Category.assoc, overMap_over, Category.comp_id, Category.id_comp]
  refine ⟨(p.lift f (𝟙 _) hw).app d x, ?_, ?_, rfl⟩
  · exact congrArg (fun g : LM.{u} ⟶ LM.{u} ↦ g.app d x) (p.lift_snd f _ hw)
  · exact congrArg (fun g : LM.{u} ⟶ EndOp C ↦ g.app d x) (p.lift_fst f _ hw)

private theorem sliceEnd_free (X : LMObj.{u}) (d : SimplexCategoryᵒᵖ)
    (x : ComposableArrows (Over X) d.unop.len) (b : (LModObjOfMonad C T).obj d) :
    let xA := x ⋙ Over.post algebraPart
    let xM := (Functor.const (Fin (d.unop.len + 1))).obj (Over.mk (𝟙 objM.{u}))
    let a := ((moduleSlice C T).app (algebraPart.obj X)).app d (xA,b)
    let m := ((moduleSlice C T).app objM).app d (xM,b)
    ((FObj C).map (collapseZero.app X)).app d (assembledValue X a (fun _ ↦ m)) =
      ((sliceSectionEquiv C (FObj C) (moduleSection (freeModObj C T))).app X).app d
        (x, (forgetModObj C T).app d b) := by
  intro xA xM a m
  let y := x ⋙ Over.forget X
  let g := (x.obj (Fin.last _)).hom
  obtain ⟨z, hz, hu, hv⟩ := freeModLift_witness C T d y
  let t := (relativeNerveReindex lmToAssoc (FEnd C)).app d z
  have ht : t.base = y ⋙ lmToAssoc := congrArg (· ⋙ lmToAssoc) hz
  let e := lastEvaluation (F := FEnd C) t ht (lmToAssoc.map g)
  have ha : a = ((fEndIsoAssocFObj C).hom.app (lmToAssoc.obj X)).app d e := by
    have h :
        (tautologicalSection C T).left.app d (xA ⋙ Over.forget _, b) = (endOpToActObj C).app d t := by
      dsimp only [t]
      erw [hu]
      exact congrArg (fun f : Assoc.{u} ⊗ LModObjOfMonad C T ⟶ ActObj C ↦
        f.app d (y ⋙ lmToAssoc, b)) (tautologicalSection_assoc C T)
    refine (sliceSection_value (tautologicalSection C T) _ d xA b).trans ?_
    generalize_proofs hw
    revert hw
    erw [h]
    intro hw
    exact lastEvaluation_end (x := y) (d := d) ht g hw
  rw [ha, collapseZero_evaluation, sliceSection_value]
  have hm : (projModule C).app d m = (forgetModObj C T).app d b :=
    moduleValue_at_identity C T d b
  rw [hm]
  let v := (relativeNerveMap (endToFunHom C)).app d z
  have hv' : v.base = y := hz
  have h : (moduleSection (freeModObj C T)).left.app d (y, (forgetModObj C T).app d b) =
      evalActFunSimplex C C ((forgetModObj C T).app d b) v := by
    dsimp only [v]
    erw [hv, freeModSection]
    rfl
  generalize_proofs hw
  revert hw
  erw [h]
  intro hw
  exact (congrArg (fun a ↦ (evalActionObj C C X).app d ((forgetModObj C T).app d b, a))
      (lastEvaluation_free (d := d) hz g ht hv').symm).trans
    (lastEvaluation_eval (d := d) hv' g _ hw).symm

end

private theorem comparisonSection_one (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    sectionPre (comparisonSection C T)
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (LModObjOfMonad C T))) =
      moduleSection (forgetModObj C T ≫ freeModObj C T) := by
  apply (sliceSectionEquiv _ _).injective
  apply NatTrans.ext; funext X
  rw [sliceSection_pre, comparisonSection, Equiv.apply_symm_apply,
    moduleSection_pre, sliceSection_pre]
  change ((ι₁ ▷ _) ≫ (α_ _ _ _).hom) ≫
    (expandComparison (moduleSlice C T)).app X ≫ (FObj C).map (collapseZero.app X) = _
  erw [← Category.assoc, expandComparison_one]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x,b⟩
  exact sliceEnd_free C T X d x b

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter
  simplicialHomotopyOfCylinder)

/-! ### Restriction to the fixed algebra -/

private theorem algebraLeg_assoc_eq (X : AssocObj.{u}) :
    algebraLeg (assocToLM.obj X) = eqToHom (barOp_assocToLM_obj (augObj 0) X) := by
  apply lmHom_ext_fibers
  intro i
  have hr : ∀ {A B : LMObj.{u}} (h : A = B) (j : Slot B) (hj : j.down.val < A.base.arity),
      (eqToHom h).1.1.2 j = [⟨⟨j.down.val, hj⟩⟩] := by
    rintro A _ rfl j hj
    rfl
  have hi : i.down.val < (expandZero.obj (assocToLM.obj X)).base.arity := by
    change i.down.val < barArity 1 (assocToLM.obj X)
    rw [barArity_assocToLM]
    exact i.down.isLt
  refine Eq.trans ?_ (hr (barOp_assocToLM_obj (augObj 0) X) i hi).symm
  change [algebraSlot (assocToLM.obj X) i] = _
  congr 1

private theorem overEqToHom {A : Type u} [SmallCategory A] {X : A}
    {x y : Over X} (p : x ⟶ y) (h : x.left = y.left)
    (hp : p.left = eqToHom h) : ∃ e : x = y, p = eqToHom e := by
  have he : x = y := by
    obtain ⟨U, f, rfl⟩ := Over.mk_surjective x
    obtain ⟨V, g, rfl⟩ := Over.mk_surjective y
    change U = V at h
    subst V
    have hw := Over.w p
    rw [hp, eqToHom_refl, Category.id_comp] at hw
    exact congrArg Over.mk hw.symm
  refine ⟨he, Over.OverMorphism.ext ?_⟩
  rw [hp, Over.eqToHom_left]

private theorem cylinder_of_eqToHom {A D : Type u} [SmallCategory A] [SmallCategory D]
    {F G : A ⥤ D} (η : F ⟶ G) (h : ∀ a, ∃ e : F.obj a = G.obj a, η.app a = eqToHom e) :
    nerveNatTransCylinder η = fst _ _ ≫ nerveMap G := by
  have he : F = G := by
    refine CategoryTheory.Functor.ext (fun a ↦ (h a).choose) fun x y f ↦ ?_
    have he := η.naturality f
    rw [(h x).choose_spec, (h y).choose_spec] at he
    rw [← Category.assoc, ← he]
    simp
  subst F
  obtain rfl : η = 𝟙 G := by
    apply NatTrans.ext; funext a
    exact (h a).choose_spec
  have hc : natTransCylinderFunctor (𝟙 G) = CategoryTheory.Prod.fst _ _ ⋙ G := by
    refine CategoryTheory.Functor.ext (fun ⟨x, ⟨i⟩⟩ ↦ by fin_cases i <;> rfl) ?_
    rintro ⟨x, ⟨i⟩⟩ ⟨y, ⟨k⟩⟩ f
    fin_cases i <;> fin_cases k
    · change _ = 𝟙 _ ≫ G.map f.1 ≫ 𝟙 _
      exact (Category.comp_id _).trans (by simp)
    · change _ = 𝟙 _ ≫ G.map f.1 ≫ 𝟙 _
      exact (Category.comp_id _).trans (by simp)
    · have h' := leOfHom f.2; exact absurd (show (1 : Fin 2) ≤ 0 from h') (by decide)
    · change _ = 𝟙 _ ≫ G.map f.1 ≫ 𝟙 _
      exact (Category.comp_id _).trans (by simp)
  rw [nerveNatTransCylinder, hc]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl

private theorem algebraCylinder_assoc (X : AssocObj.{u}) :
    (nerveMap (Over.post (X := X) assocToLM) ▷ Δ[1]) ≫ algebraCylinder (assocToLM.obj X) =
      fst _ _ ≫ nerveMap (Over.post (X := X) assocToLM) := by
  let α := Functor.whiskerLeft (Over.post (X := X) assocToLM) (algebraProject (assocToLM.obj X))
  have h : ∀ x, ∃ e, α.app x = eqToHom e :=
    fun x ↦ overEqToHom (α.app x) (barOp_assocToLM_obj (augObj 0) x.left)
      (algebraLeg_assoc_eq x.left)
  refine Eq.trans (b := nerveNatTransCylinder α) ?_ (cylinder_of_eqToHom α h)
  let P := (Over.post (X := X) assocToLM).prod (𝟭 (ULift.{u} (Fin 2)))
  have hP : P ⋙ natTransCylinderFunctor (algebraProject (assocToLM.obj X)) =
      natTransCylinderFunctor α := by
    have ho : ∀ x, (P ⋙ natTransCylinderFunctor (algebraProject (assocToLM.obj X))).obj x =
        (natTransCylinderFunctor α).obj x := by
      rintro ⟨x, ⟨i⟩⟩
      fin_cases i <;> rfl
    refine Functor.ext_of_iso (NatIso.ofComponents (fun x ↦ eqToIso (ho x)) ?_) ho
    rintro ⟨x, ⟨i⟩⟩ ⟨y, ⟨k⟩⟩ g
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, eqToIso.hom, Over.eqToHom_left]
    fin_cases i <;> fin_cases k
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · have h' := leOfHom g.2; exact absurd (show (1 : Fin 2) ≤ 0 from h') (by decide)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  rw [nerveNatTransCylinder, ← hP]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl

section
variable {A I : Type u} [SmallCategory A] [SmallCategory I] {F : A ⥤ SSet.{u}}
    {B : SSet.{u}} (P : I ⥤ A)

private def reindexSection (s : SectionFamily F B) : SectionFamily (P ⋙ F) B :=
  let p := isPullback_relativeNerveReindex P F
  let h : ((nerveMap P ▷ B) ≫ s.left) ≫ relativeNerveProjection F = fst _ _ ≫ nerveMap P := by
    have h : s.left ≫ relativeNerveProjection F = fst _ _ := Over.w s
    erw [Category.assoc, h, whiskerRight_fst]
  Over.homMk (p.lift _ _ h) (p.lift_snd _ _ _)

private theorem reindexSection_comp (s : SectionFamily F B) :
    (reindexSection P s).left ≫ relativeNerveReindex P F = (nerveMap P ▷ B) ≫ s.left :=
  IsPullback.lift_fst _ _ _ _

private theorem reindexSection_slice (s : SectionFamily F B) (X : I) :
    (sliceSectionEquiv B (P ⋙ F) (reindexSection P s)).app X =
      (nerveMap (Over.post (X := X) P) ▷ B) ≫ (sliceSectionEquiv B F s).app (P.obj X) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x,b⟩
  refine (sliceSection_value (reindexSection P s) X d x b).trans ?_
  refine Eq.trans ?_ (sliceSection_value s _ d (x ⋙ Over.post P) b).symm
  let y := x ⋙ Over.forget X
  have h : (relativeNerveReindex P F).app d ((reindexSection P s).left.app d (y,b)) =
      s.left.app d ((x ⋙ Over.post P) ⋙ Over.forget (P.obj X), b) :=
    congrArg (fun f : nerve I ⊗ B ⟶ relativeNerve F ↦ f.app d (y,b))
      (reindexSection_comp P s)
  generalize_proofs h₁ h₂
  revert h₂
  erw [← h]
  intro h₂
  have H (z : RelativeNerve.Simplex (P ⋙ F) d.unop.len) (v : ComposableArrows I d.unop.len)
      (hz : z.base = v) (g : v.obj (Fin.last _) ⟶ X)
      (hw : ((relativeNerveReindex P F).app d z).base = v ⋙ P) :
      lastEvaluation z hz g =
        lastEvaluation (F := F) ((relativeNerveReindex P F).app d z) hw (P.map g) := by
    subst v
    dsimp only [lastEvaluation]
    erw [counitValue_mk, counitValue_mk]
    rfl
  exact H _ y h₁ (x.obj (Fin.last _)).hom h₂

end

section
variable {C B : SSet.{u}} (s : sliceInputs LMObj.{u} B ⟶ FObj C)

private theorem sliceComparison_assoc (X : AssocObj.{u}) :
    (nerveMap (Over.post (X := X) assocToLM) ▷ _) ≫ (sliceComparison s).app (assocToLM.obj X) =
      (nerve (Over X) ◁ snd Δ[1] B) ≫
        (nerveMap (Over.post (X := X) assocToLM) ▷ _) ≫ s.app (assocToLM.obj X) := by
  let Y := assocToLM.obj X
  have ha : (expandComparison s).app Y ≫ (FObj C).map (collapseZero.app Y) =
      algebraProjectionNat.app Y ≫ s.app (algebraPart.obj Y) := by
    change _ ≫ (FObj C).map (barCollapse.app (augObj 0, assocToLM.obj X)) = _
    erw [← algebraLeg_assoc]
    exact assembledMap_algebra (X := Y) (algebraProjectionNat.app Y ≫ s.app (algebraPart.obj Y))
      (fun i ↦ moduleProjectionNat i ≫ s.app objM)
  change _ ≫ (expandComparison s).app Y ≫ (FObj C).map (collapseZero.app Y) = _
  erw [ha]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x,t,b⟩
  exact congrArg (fun u : nerve (Over X) ⊗ Δ[1] ⟶ nerve (Over Y) ↦
    (s.app Y).app d (u.app d (x,t),b)) (algebraCylinder_assoc X)
end

section
variable (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)

omit [C.Quasicategory] in
private theorem comparisonSection_assoc :
    (assocIncl ▷ _) ≫ (comparisonSection C T).left =
      (Assoc.{u} ◁ snd Δ[1] (LModObjOfMonad C T)) ≫
        (assocIncl ▷ _) ≫ (tautologicalSection C T).left := by
  let B := LModObjOfMonad C T
  have h : reindexSection assocToLM (comparisonSection C T) =
      sectionPre (reindexSection assocToLM (tautologicalSection C T)) (snd Δ[1] B) := by
    apply (sliceSectionEquiv _ _).injective
    apply NatTrans.ext; funext X
    rw [reindexSection_slice, sliceSection_pre, reindexSection_slice, comparisonSection,
      Equiv.apply_symm_apply]
    exact sliceComparison_assoc (moduleSlice C T) X
  refine (reindexSection_comp assocToLM (comparisonSection C T)).symm.trans ?_
  erw [h]
  have hh := reindexSection_comp assocToLM (tautologicalSection C T)
  change ((Assoc.{u} ◁ snd Δ[1] B) ≫ _) ≫ _ = _
  erw [Category.assoc, hh]
  rfl
end

section
variable {C : SSet.{u}} [C.Quasicategory] {T : (AlgEnd C : SSet.{u}) _⦋0⦌}

private def rawSection {B : SSet.{u}} (s : SectionFamily (FObj C) B) :
    B ⟶ FunOver (𝟙 LM.{u}) (ActObjProj C) :=
  (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) B).symm
    ⟨s.left, (Over.w s).trans (Category.comp_id _).symm⟩

omit [C.Quasicategory] in
private theorem rawSection_endpoint {B D : SSet.{u}} (s : SectionFamily (FObj C) B)
    (g : D ⟶ B) (f : D ⟶ LModObjOfMonad C T) (h : sectionPre s g = moduleSection f) :
    g ≫ rawSection s = f ≫ moduleRaw C T := by
  apply (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) D).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter, rawSection, Equiv.apply_symm_apply]
  exact congrArg Over.Hom.left h

private abbrev timeIn (B : SSet.{u}) (i : Fin 2) : B ⟶ (Δ[1] : SSet.{u}) ⊗ B :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 B)

private theorem comparisonSection_factors :
    ∃ k : (Δ[1] : SSet.{u}) ⊗ LModObjOfMonad C T ⟶ LModObjOfMonad C T,
      k ≫ moduleRaw C T = rawSection (comparisonSection C T) := by
  let B := LModObjOfMonad C T
  let A := (Δ[1] : SSet.{u}) ⊗ B
  let p := rawSection (comparisonSection C T)
  let π : B ⟶ (LModObj C : SSet.{u}) :=
    pullback.fst (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
  have hr : Subcomplex.range p ≤ LModObj C := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨t,b⟩
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have h (i : Fin 2) : ∃ k : B ⟶ B, timeIn B i ≫ p = k ≫ moduleRaw C T := by
      fin_cases i
      · exact ⟨_, rawSection_endpoint _ _ _ (comparisonSection_zero C T)⟩
      · exact ⟨_, rawSection_endpoint _ _ _ (comparisonSection_one C T)⟩
    obtain ⟨k,hk⟩ := h i
    have hb : p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i,b) =
        (π.app (op ⦋0⦌) (k.app (op ⦋0⦌) b)).1 := by
      have hh := congrArg (fun g : B ⟶ FunOver (𝟙 LM.{u}) (ActObjProj C) ↦ g.app (op ⦋0⦌) b) hk
      have he : (timeIn B i).app (op ⦋0⦌) b = (stdSimplex.obj₀Equiv.symm i,b) := by
        apply Prod.ext
        · apply stdSimplex.ext; intro j; fin_cases j; rfl
        · rfl
      erw [NatTrans.comp_app, ConcreteCategory.comp_apply, he] at hh
      exact hh
    rw [hb]
    exact (mem_fullSubcategory_obj_zero _ _).1 (π.app (op ⦋0⦌) (k.app (op ⦋0⦌) b)).2
  let q : A ⟶ (LModObj C : SSet.{u}) := Subcomplex.lift p hr
  have hq : q ≫ (LModObj C).ι = p := Subcomplex.lift_ι _ _
  have hres : q ≫ restrictObj C = (snd Δ[1] B ≫ π) ≫ restrictObj C := by
    apply (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A).injective
    apply Subtype.ext
    apply (isPullback_endOpToActObj C).hom_ext
    · rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_parameter,
        Category.assoc, Category.assoc, sectionSpaceHomEquiv_restrictObj_comp_endOpToActObj,
        ← Category.assoc, ← Category.assoc, whisker_exchange, whisker_exchange, Category.assoc,
        Category.assoc, ← sectionSpaceHomEquiv_comp_parameter, ← sectionSpaceHomEquiv_comp_parameter,
        hq]
      dsimp only [p, rawSection]
      rw [Equiv.apply_symm_apply]
      have h := comparisonSection_assoc C T
      change _ = _ ≫ _ ≫ (sectionSpaceHomEquiv _ _ _ (𝟙 B ≫ π ≫ _)).val at h
      rw [Category.id_comp, ← Category.assoc, whisker_exchange, Category.assoc] at h
      rw [Category.assoc (snd Δ[1] B), sectionSpaceHomEquiv_comp_parameter]
      exact h
    · exact ((sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A _).property).trans
        ((sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) A _).property).symm
  refine ⟨pullback.lift q (snd Δ[1] B ≫ pullback.snd _ _)
    (hres.trans (by rw [Category.assoc, Category.assoc, pullback.condition])), ?_⟩
  rw [moduleRaw, pullback.lift_fst_assoc]
  exact hq
end

section
variable (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)

omit [C.Quasicategory] in
private theorem moduleRaw_ext {D : SSet.{u}} {f g : D ⟶ LModObjOfMonad C T}
    (h : f ≫ moduleRaw C T = g ≫ moduleRaw C T) : f = g := by
  apply pullback.hom_ext
  · apply (cancel_mono (LModObj C).ι).1
    rw [Category.assoc, Category.assoc]
    exact h
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The inert comparison from degree zero of the bar construction to the
free module on the underlying object, in the strict fiber over the monad. -/
private def barToFree : SSet.Homotopy (barZero C T) (forgetModObj C T ≫ freeModObj C T) :=
  let e := comparisonSection_factors (C := C) (T := T)
  simplicialHomotopyOfCylinder ((β_ (LModObjOfMonad C T) (Δ[1] : SSet.{u})).hom ≫ e.choose)
    (by
      apply moduleRaw_ext C T
      rw [Category.assoc, Category.assoc, e.choose_spec, ← Category.assoc]
      exact rawSection_endpoint _ _ _ (comparisonSection_zero C T))
    (by
      apply moduleRaw_ext C T
      rw [Category.assoc, Category.assoc, e.choose_spec, ← Category.assoc]
      exact rawSection_endpoint _ _ _ (comparisonSection_one C T))

end

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter
  simplicialHomotopyOfCylinder nonempty_invStruct_iff_exists_coherentIso_extension)

/-! ### The underlying comparison edge -/

private abbrev overId {A : Type u} [SmallCategory A] (X : A) :=
  nerveEquiv.symm (Over.mk (𝟙 X))

private abbrev pointAt (A : SSet.{u}) (a : A _⦋0⦌) (B : SSet.{u}) :
    B ⟶ A ⊗ B := lift (SSet.const a) (𝟙 B)

section
variable {C : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌} {B : SSet.{u}}

private theorem moduleValue_map (f : B ⟶ LModObjOfMonad C T) :
    pointAt _ (overId objM) B ≫
      (sliceSectionEquiv B (FObj C) (moduleSection f)).app objM ≫ projModule C =
      f ≫ forgetModObj C T := by
  have hf : moduleSection f = sectionPre (tautologicalSection C T) f := by
    rw [tautologicalSection, ← moduleSection_pre, Category.comp_id]
  erw [hf, sliceSection_pre]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro b
  exact moduleValue_at_identity C T d (f.app d b)

private abbrev atModule (s : sliceInputs LMObj.{u} B ⟶ FObj C) :=
  pointAt _ (overId objM) B ≫ s.app objM ≫ projModule C

private theorem sectionSlice_constant (y : (LModObjOfMonad C T) _⦋0⦌) :
    let w := ((LModObj C).ι.app (op ⦋0⦌)
      ((pullback.fst (restrictObj C)
        (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋0⦌) y))
    lift (𝟙 LM.{u}) (SSet.const y) ≫ (tautologicalSection C T).left = overMap w := by
  intro w
  have h : SSet.yonedaEquiv.symm w =
      SSet.yonedaEquiv.symm y ≫ moduleRaw C T := by
    rw [SSet.yonedaEquiv_symm_comp]; rfl
  change lift (𝟙 LM.{u}) (SSet.const y) ≫
    (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (𝟙 _ ≫ moduleRaw C T)).val = _
  unfold overMap
  rw [h, Category.id_comp, sectionSpaceHomEquiv_comp_parameter (ActObjProj C) (𝟙 LM.{u}) (moduleRaw C T) (SSet.yonedaEquiv.symm y), ← Category.assoc,
    SSet.yonedaEquiv_symm_zero]
  congr 1
end

private theorem lastEvaluation_equiv {A : Type u} [SmallCategory A] {F : A ⥤ SSet.{u}}
    {X : A} {v : ComposableArrows A 1} (z : RelativeNerve.Simplex F 1)
    (h : z.base = v) (g : v.obj 1 ⟶ X)
    (he : Nonempty (Edge.mk' (SSet.yonedaEquiv (z.value 1))).InvStruct) :
    Nonempty (Edge.mk' (lastEvaluation z h g)).InvStruct := by
  subst v
  obtain ⟨w⟩ := he
  dsimp only [lastEvaluation]
  erw [counitValue_mk]
  exact ⟨(w.map (F.map g)).ofEq rfl⟩

section
variable {C : SSet.{u}} [C.Quasicategory] {T : (AlgEnd C : SSet.{u}) _⦋0⦌}

private abbrev moduleEvaluated (y : (LModObjOfMonad C T) _⦋0⦌) (X : LMObj.{u}) :
    nerve (Over X) ⟶ (FObj C).obj X :=
  lift (𝟙 _) (SSet.const y) ≫ (moduleSlice C T).app X

private theorem moduleEvaluated_inert (y : (LModObjOfMonad C T) _⦋0⦌)
    {X : LMObj.{u}} {a b : Over X} (f : a ⟶ b) (hf : HASpec.BarrBeck.inert f.left.1.1.1) :
    IsEquivalenceEdge (nerveEdge f ≫ moduleEvaluated y X) := by
  let π := pullback.fst (restrictObj C)
    (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)
  let w := (LModObj C).ι.app (op ⦋0⦌) (π.app (op ⦋0⦌) y)
  have hW : HASpec.BarrBeck.isOperadMap (𝟙 LM.{u} ≫ lmMap) (ActObjProj C ≫ lmMap) (overMap w) :=
    (mem_fullSubcategory_obj_zero _ _).1 (π.app (op ⦋0⦌) y).2
  rw [Category.id_comp] at hW
  have hi := inertEdge_lmMap_of_inert f.left hf
  have : InnerFibration (ActObjProj C) :=
    RelativeNerve.innerFibration_relativeNerveProjection (quasicategory_fObj C)
  let e := nerveEdge f.left ≫ overMap w
  have he : IsCocartesianEdge (ActObjProj C) e :=
    (isCocartesianEdge_comp_iff_of_image (ActObjProj C) lmMap e
      (by dsimp only [e]; rw [Category.assoc, overMap_over, Category.comp_id]; exact hi.2)).1
      (hW.2 _ hi).2
  have hv := (isCocartesianEdge_iff_isEquivalenceInTarget (quasicategory_fObj C) e).1 he
  have : ((FObj C).obj X).Quasicategory := quasicategory_fObj C X
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  let t := ComposableArrows.mk₁ f
  let m := (SSet.const y : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))
  have he' : SSet.yonedaEquiv e = (tautologicalSection C T).left.app (op ⦋1⦌)
      (t ⋙ Over.forget X, m) := by
    have h : overMap w = lift (𝟙 LM.{u}) (SSet.const y) ≫ (tautologicalSection C T).left :=
      (sectionSlice_constant y).symm
    dsimp only [e]
    erw [h, SSet.yonedaEquiv_comp, barNerveEdge_value]
    have ht : t ⋙ Over.forget X = ComposableArrows.mk₁ f.left := nerveMap_app_mk₁ _ _
    rw [ht]
    rfl
  have he'' : SSet.yonedaEquiv (nerveEdge f ≫ moduleEvaluated y X) =
      ((moduleSlice C T).app X).app (op ⦋1⦌) (t,m) := by
    rw [moduleEvaluated, SSet.yonedaEquiv_comp]
    erw [barNerveEdge_value]
    rfl
  rw [he'']
  erw [moduleSlice, sliceSection_value]
  apply lastEvaluation_equiv
  rw [← he']
  exact hv
end

section
variable {C : SSet.{u}} [C.Quasicategory] {T : (AlgEnd C : SSet.{u}) _⦋0⦌}

private def expandedComparisonEdge (y : (LModObjOfMonad C T) _⦋0⦌) (X : LMObj.{u}) :
    (Δ[1] : SSet.{u}) ⟶ (FObj C).obj (expandZero.obj X) :=
  lift (SSet.const (overId X)) (lift (𝟙 _) (SSet.const y)) ≫
    (expandComparison (moduleSlice C T)).app X

omit [C.Quasicategory] in
private theorem expandedComparisonEdge_algebra (y : (LModObjOfMonad C T) _⦋0⦌) (X : LMObj.{u}) :
    expandedComparisonEdge y X ≫ (FObj C).map (algebraLeg X) =
      nerveEdge ((algebraProject X).app (Over.mk (𝟙 X))) ≫ moduleEvaluated y (algebraPart.obj X) := by
  dsimp only [expandedComparisonEdge]
  erw [Category.assoc, assembledMap_algebra]
  have he : lift (SSet.const (overId X)) (𝟙 (Δ[1] : SSet.{u})) ≫ algebraCylinder X =
      nerveEdge ((algebraProject X).app (Over.mk (𝟙 X))) := by
    apply SSet.yonedaEquiv.injective
    erw [barNerveEdge_value]
    exact WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder (algebraProject X) (overId X)
  erw [← he]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t; rfl

omit [C.Quasicategory] in
private theorem expandedComparisonEdge_module (y : (LModObjOfMonad C T) _⦋0⦌) (X : LMObj.{u})
    (j : ModuleSlot X) :
    expandedComparisonEdge y X ≫ (FObj C).map (moduleLeg X j) =
      nerveEdge ((moduleProject j).app (Over.mk (𝟙 X))) ≫ moduleEvaluated y objM := by
  dsimp only [expandedComparisonEdge]
  erw [Category.assoc, assembledMap_module]
  have he : lift (SSet.const (overId X)) (𝟙 (Δ[1] : SSet.{u})) ≫ moduleCylinder j =
      nerveEdge ((moduleProject j).app (Over.mk (𝟙 X))) := by
    apply SSet.yonedaEquiv.injective
    erw [barNerveEdge_value]
    exact WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder (moduleProject j) (overId X)
  erw [← he]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t; rfl
end

private abbrev isoEdge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem extendsIso_iff {D : SSet.{u}} [D.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ D) :
    IsEquivalenceEdge e ↔ ∃ h : coherentIso.{u} ⟶ D, isoEdge ≫ h = e :=
  (isIso_homMk_iff_nonempty_invStruct _).trans (nonempty_invStruct_iff_exists_coherentIso_extension e)

section
variable {C : SSet.{u}} [C.Quasicategory] {T : (AlgEnd C : SSet.{u}) _⦋0⦌}

private theorem expandedComparisonEdge_extends (y : (LModObjOfMonad C T) _⦋0⦌) (X : LMObj.{u}) :
    ∃ h : coherentIso.{u} ⟶ (FObj C).obj (expandZero.obj X),
      isoEdge ≫ h = expandedComparisonEdge y X := by
  let e := expandedComparisonEdge y X
  have ha : IsEquivalenceEdge (e ≫ (FObj C).map (algebraLeg X)) := by
    rw [expandedComparisonEdge_algebra]
    exact moduleEvaluated_inert y _ (algebraLeg_inert X)
  have hm (j : ModuleSlot X) : IsEquivalenceEdge (e ≫ (FObj C).map (moduleLeg X j)) := by
    rw [expandedComparisonEdge_module]
    apply moduleEvaluated_inert
    change HASpec.BarrBeck.inert (expandZero.map (𝟙 X) ≫ moduleLeg X j).1.1.1
    rw [expandZero.map_id, Category.id_comp]
    exact moduleLeg_inert X j
  have : ((FObj C).obj (algebraPart.obj X)).Quasicategory := quasicategory_fObj C _
  have : ((FObj C).obj objM).Quasicategory := quasicategory_fObj C _
  obtain ⟨a,ha'⟩ := (extendsIso_iff _).1 ha
  choose m hm' using fun j ↦ (extendsIso_iff _).1 (hm j)
  refine ⟨assembledMap (X := X) a m, ?_⟩
  apply assembledMap_ext (X := X) (C := C)
  · erw [Category.assoc, assembledMap_algebra]
    exact ha'
  · intro j
    erw [Category.assoc, assembledMap_module]
    exact hm' j

private theorem comparisonSection_forget :
    (comparisonSection_factors (C := C) (T := T)).choose ≫ forgetModObj C T =
      atModule (sliceComparison (moduleSlice C T)) := by
  let k := (comparisonSection_factors (C := C) (T := T)).choose
  have h : moduleSection k = comparisonSection C T := by
    apply Over.OverMorphism.ext
    change (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _ (k ≫ moduleRaw C T)).val = _
    rw [show k ≫ moduleRaw C T = _ from (comparisonSection_factors (C := C) (T := T)).choose_spec,
      rawSection, Equiv.apply_symm_apply]
  rw [← moduleValue_map k, h, comparisonSection, Equiv.apply_symm_apply]

private theorem barToFree_component (y : (LModObjOfMonad C T) _⦋0⦌) :
    lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) ≫ (barToFree C T).h ≫ forgetModObj C T =
      expandedComparisonEdge y objM ≫ (FObj C).map (collapseZero.app objM) ≫ projModule C := by
  let k := (comparisonSection_factors (C := C) (T := T)).choose
  change _ ≫ ((β_ _ _).hom ≫ k) ≫ _ = _
  rw [Category.assoc (β_ _ _).hom, comparisonSection_forget]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t; rfl

private theorem barToFree_equivalence (y : (LModObjOfMonad C T) _⦋0⦌) :
    IsEquivalenceEdge (lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) ≫ (barToFree C T).h) := by
  apply isEquivalenceEdge_of_forgetModObj C T
  rw [Category.assoc, barToFree_component]
  obtain ⟨h, hh⟩ := expandedComparisonEdge_extends y objM
  refine (extendsIso_iff _).2 ⟨h ≫ (FObj C).map (collapseZero.app objM) ≫ projModule C, ?_⟩
  rw [← Category.assoc, hh]

end

open HigherAlgebra.Quasicategories
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (homMk)

private theorem exists_barInverse (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    ∃ β : SSet.Homotopy (forgetModObj C T ≫ freeModObj C T) (barZero C T),
      ∀ y : (LModObjOfMonad C T) _⦋0⦌,
        homMk (homEdge (barToFree C T) y) ≫
          homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y) = 𝟙 _ := by
  have := quasicategory_lModObjOfMonad C T
  have h : IsIso (natTransHom (barToFree C T)) := by
    apply (isIso_iff_isIso_natTransComponent _).2
    intro y
    rw [natTransComponent_natTransHom]
    refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) ≫ (barToFree C T).h))) _ ?_
      (barToFree_equivalence y)
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, homEdge_yoneda]
  obtain ⟨β,hβ⟩ := exists_natTransHom_eq (inv (natTransHom (barToFree C T)))
  refine ⟨β, fun y ↦ ?_⟩
  have hb : Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y = homEdge β y := rfl
  rw [hb, ← natTransComponent_natTransHom, ← natTransComponent_natTransHom,
    ← natTransComponent_comp, hβ, IsIso.hom_inv_id, natTransComponent_id]

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherAlgebra.Quasicategories
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.RelativeNerve

/-! ### Triangles of operators in the ordinary slices -/

section
variable {A D : Type u} [SmallCategory A] [SmallCategory D]

private def tailArrow {X Y : A} (f : X ⟶ Y) :
    Over.mk f ⟶ Over.mk (𝟙 Y) := Over.homMk f (Category.comp_id _)

private abbrev tailEdge {X Y : A} (f : X ⟶ Y) :
    (Δ[1] : SSet.{u}) ⟶ nerve (Over Y) :=
  nerveEdge (tailArrow f)

private theorem tailEdge_ext {Y : A} {p q : Over Y} (a : p ⟶ q) (hq : q = Over.mk (𝟙 Y))
    {X : A} (f : X ⟶ Y) (hx : p.left = X) (hf : HEq a.left f) :
    nerveEdge a = tailEdge f := by
  subst q
  subst X
  have hf' := eq_of_heq hf
  subst f
  obtain ⟨x,g,rfl⟩ := Over.mk_surjective p
  have hw : a.left = g := (Category.comp_id a.left).symm.trans (Over.w a)
  change nerveEdge a = tailEdge (Y := Y) (X := x) a.left
  have he : tailEdge (Y := Y) (X := x) a.left = tailEdge g := congrArg tailEdge hw
  rw [he]
  exact congrArg nerveEdge (Over.OverMorphism.ext hw)

private theorem tailEdge_post (P : A ⥤ D) {X Y : A} (f : X ⟶ Y) :
    tailEdge f ≫ nerveMap (Over.post P) = tailEdge (P.map f) := by
  have h : tailEdge f ≫ nerveMap (Over.post P) =
      nerveEdge ((Over.post P).map (tailArrow f)) := by
    apply SSet.yonedaEquiv.injective
    erw [SSet.yonedaEquiv_comp, tailEdge, barNerveEdge_value,
      nerveMap_app_mk₁, barNerveEdge_value]
  rw [h]
  exact tailEdge_ext _ (congrArg Over.mk (P.map_id _)) _ rfl HEq.rfl

private theorem tailEdge_id (X : A) : tailEdge (𝟙 X) = SSet.const (overId X) := by
  apply SSet.yonedaEquiv.injective
  erw [tailEdge, barNerveEdge_value]
  refine ComposableArrows.ext₁ rfl rfl ?_
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Over.OverMorphism.ext rfl

private theorem tailEdge_triangle {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsTriangle (tailEdge f ≫ nerveMap (Over.map g)) (tailEdge g) (tailEdge (f ≫ g)) := by
  let a : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
  have he : tailEdge f ≫ nerveMap (Over.map g) = nerveEdge a := by
    apply SSet.yonedaEquiv.injective
    erw [SSet.yonedaEquiv_comp, tailEdge, barNerveEdge_value,
      nerveMap_app_mk₁, barNerveEdge_value]
    have e : (Over.map g).obj (Over.mk (𝟙 Y)) = Over.mk g := congrArg Over.mk (Category.id_comp _)
    refine ComposableArrows.ext₁ rfl e ?_
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, Over.eqToHom_left]
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    simp
  rw [he]
  refine ⟨SSet.yonedaEquiv.symm (ComposableArrows.mk₂ a (tailArrow g)), ?_, ?_, ?_⟩ <;>
    apply SSet.yonedaEquiv.injective <;>
    erw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] <;>
    refine ComposableArrows.ext₁ rfl rfl ?_
  · change a = 𝟙 _ ≫ a ≫ 𝟙 _
    simp
  · change a ≫ tailArrow g = 𝟙 _ ≫ tailArrow (f ≫ g) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact Over.OverMorphism.ext rfl
end

section
variable {C : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (y : (LModObjOfMonad C T) _⦋0⦌)

private theorem moduleEvaluated_map {X Y : LMObj.{u}} (f : X ⟶ Y) :
    nerveMap (Over.map f) ≫ moduleEvaluated y Y =
      moduleEvaluated y X ≫ (FObj C).map f := by
  dsimp only [moduleEvaluated]
  erw [Category.assoc _ _ ((FObj C).map f), ← (moduleSlice C T).naturality]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t; rfl

private theorem expandedComparison_algebra_tail (X : LMObj.{u}) :
    expandedComparisonEdge y X ≫ (FObj C).map (algebraLeg X) =
      tailEdge (algebraLeg X) ≫ moduleEvaluated y (algebraPart.obj X) := by
  rw [expandedComparisonEdge_algebra]
  refine congrArg (· ≫ _) (tailEdge_ext _ ?_ _ rfl HEq.rfl)
  exact congrArg Over.mk (algebraPart.map_id X)

private theorem expandedComparison_module_tail (X : LMObj.{u}) (j : ModuleSlot X) :
    expandedComparisonEdge y X ≫ (FObj C).map (moduleLeg X j) =
      tailEdge (moduleLeg X j) ≫ moduleEvaluated y objM := by
  rw [expandedComparisonEdge_module]
  refine congrArg (· ≫ _) (tailEdge_ext _ rfl _ rfl ?_)
  apply heq_of_eq
  change expandZero.map (𝟙 X) ≫ moduleLeg X j = _
  rw [expandZero.map_id, Category.id_comp]
end

section
variable {C : SSet.{u}} {X : LMObj.{u}}

private theorem expandedTriangle {a b c : (Δ[1] : SSet.{u}) ⟶ (FObj C).obj (expandZero.obj X)}
    (ha : IsTriangle (a ≫ (FObj C).map (algebraLeg X)) (b ≫ (FObj C).map (algebraLeg X))
      (c ≫ (FObj C).map (algebraLeg X)))
    (hm : ∀ j, IsTriangle (a ≫ (FObj C).map (moduleLeg X j)) (b ≫ (FObj C).map (moduleLeg X j))
      (c ≫ (FObj C).map (moduleLeg X j))) : IsTriangle a b c := by
  obtain ⟨α,h₂,h₀,h₁⟩ := ha
  choose μ hμ₂ hμ₀ hμ₁ using hm
  refine ⟨assembledMap (X := X) α μ, ?_, ?_, ?_⟩
  · apply assembledMap_ext (X := X) (C := C)
    · rw [Category.assoc, assembledMap_algebra]; exact h₂
    · intro j; rw [Category.assoc, assembledMap_module]; exact hμ₂ j
  · apply assembledMap_ext (X := X) (C := C)
    · rw [Category.assoc, assembledMap_algebra]; exact h₀
    · intro j; rw [Category.assoc, assembledMap_module]; exact hμ₀ j
  · apply assembledMap_ext (X := X) (C := C)
    · rw [Category.assoc, assembledMap_algebra]; exact h₁
    · intro j; rw [Category.assoc, assembledMap_module]; exact hμ₁ j
end

section
variable {A I : Type u} [SmallCategory A] [SmallCategory I] {F : A ⥤ SSet.{u}}
    {P Q : I ⥤ A} (η : P ⟶ Q) {d : SimplexCategoryᵒᵖ}
    {x : ComposableArrows I d.unop.len}

private theorem lastEvaluation_post
    {z : RelativeNerve.Simplex (P ⋙ F) d.unop.len} (hz : z.base = x)
    (u : RelativeNerve.Simplex F d.unop.len) (hu : u.base = x ⋙ P)
    (v : RelativeNerve.Simplex F d.unop.len) (hv : v.base = x ⋙ Q)
    (hu' : (relativeNerveReindex P F).app d z = u)
    (hv' : (relativeNerveMap (Functor.whiskerRight η F) ≫ relativeNerveReindex Q F).app d z = v) :
    lastEvaluation v hv (𝟙 (Q.obj (x.obj (Fin.last _)))) =
      lastEvaluation u hu (η.app (x.obj (Fin.last _))) := by
  subst u
  subst v
  subst x
  dsimp only [lastEvaluation]
  erw [counitValue_mk, counitValue_mk, F.map_id]
  change SSet.yonedaEquiv (z.value (Fin.last _) ≫ F.map (η.app _)) = _
  exact SSet.yonedaEquiv_comp _ _
end

private def barSlice (X : LMObj.{u}) :
    (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ⥤ Over X where
  obj I := Over.mk (barCollapse.app (I, X))
  map {I J} f := Over.homMk (barOp.map (show (I,X) ⟶ (J,X) from (f, 𝟙 X)))
    ((barCollapse.naturality (show (I,X) ⟶ (J,X) from (f, 𝟙 X))).trans (Category.comp_id _))
  map_id I := Over.OverMorphism.ext (barOp.map_id (I,X))
  map_comp {I J K} f g := by
    apply Over.OverMorphism.ext
    have h := barOp.map_comp (show (I,X) ⟶ (J,X) from (f, 𝟙 X))
      (show (J,X) ⟶ (K,X) from (g, 𝟙 X))
    refine Eq.trans ?_ h
    exact congrArg barOp.map (Prod.ext rfl (Category.id_comp _).symm)

private theorem barSlice_aug (X : LMObj.{u}) :
    nerveEdge augZeroToStar ≫ nerveMap (barSlice X) = tailEdge (collapseZero.app X) := by
  have h : nerveEdge augZeroToStar ≫ nerveMap (barSlice X) =
      nerveEdge ((barSlice X).map augZeroToStar) := by
    apply SSet.yonedaEquiv.injective
    erw [SSet.yonedaEquiv_comp, barNerveEdge_value, nerveMap_app_mk₁,
      barNerveEdge_value]
  rw [h]
  have he : (barSlice X).obj augStar = Over.mk (𝟙 X) := by
    change Over.mk (barCollapse.app (augStar, X)) = _
    rw [barCollapse_star]
    generalize barOp_star_obj X = e
    exact (show ∀ {Y : LMObj.{u}} (h : Y = X), Over.mk (eqToHom h) = Over.mk (𝟙 X) from
      fun h ↦ by cases h; rfl) e
  have hl {Z : Over X} (e : Z = Over.mk (𝟙 X)) (g : Over.mk (collapseZero.app X) ⟶ Z) :
      HEq g.left (collapseZero.app X) := by
    subst Z
    exact heq_of_eq ((Category.comp_id g.left).symm.trans (Over.w g))
  exact tailEdge_ext _ he _ rfl (hl he _)

section
variable {C : SSet.{u}} [C.Quasicategory] {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (y : (LModObjOfMonad C T) _⦋0⦌)

private theorem barFamily_evaluation :
    barAugDiagram C T y ≫ forgetModObj C T =
      nerveMap (barSlice objM) ≫ moduleEvaluated y objM ≫ projModule C := by
  let B := LModObjOfMonad C T
  let I := augmentedSimplicialObjectIndex.{u}
  have h := moduleValue_map (barFamily C T)
  change (lift (𝟙 I) (SSet.const y) ≫ barFamily C T) ≫ _ = _
  rw [Category.assoc, ← h]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
  let x := (Functor.const (Fin (d.unop.len + 1))).obj (Over.mk (𝟙 objM.{u}))
  let b := (SSet.const y : I ⟶ B).app d a
  let v := x ⋙ Over.forget objM
  let u := a ⋙ barSlice objM
  obtain ⟨w,hw,hv,ha⟩ := barFamily_simplex C T d v a b
  refine congrArg ((projModule C).app d) ?_
  change ((sliceSectionEquiv _ _ (moduleSection (barFamily C T))).app _).app d (x,a,b) =
    ((moduleSlice C T).app _).app d (u,b)
  erw [sliceSection_value, moduleSlice, sliceSection_value]
  apply lastEvaluation_post (F := FObj C) (d := d) barCollapse hw
  · change _ = ((LeanFormalizations.Quasicategories.sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) _
      (𝟙 B ≫ moduleRaw C T)).val.app d _)
    rw [Category.id_comp]
    exact hv
  · exact ha.symm

private theorem barAug_component :
    SSet.yonedaEquiv.symm (homEdge (barAug C T) y).edge ≫ forgetModObj C T =
      tailEdge (collapseZero.app objM) ≫ moduleEvaluated y objM ≫ projModule C := by
  rw [homEdge_yoneda]
  have h : lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) ≫ (barAug C T).h =
      nerveEdge augZeroToStar ≫ barAugDiagram C T y := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
  erw [h, Category.assoc, barFamily_evaluation, ← Category.assoc, barSlice_aug]

end

/-- A family of evaluations on ordinary slices in which an extra
insertion is available. We use the original operator category on a
module and the associative category on a free module. -/
private structure SliceExtension {C : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (y : (LModObjOfMonad C T) _⦋0⦌) {I : Type u} [SmallCategory I] (U : LMObj.{u} ⥤ I) where
  value : ∀ X : LMObj.{u}, nerve (Over (U.obj X)) ⟶ (FObj C).obj X
  natural : ∀ {X Y : LMObj.{u}} (f : X ⟶ Y),
    nerveMap (Over.map (U.map f)) ≫ value Y = value X ≫ (FObj C).map f
  restrict : ∀ X : LMObj.{u}, nerveMap (Over.post (X := X) U) ≫ value X = moduleEvaluated y X

private abbrev E₀ := expandZero.obj objM.{u}

section
variable {C : SSet.{u}} [C.Quasicategory] {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    {y : (LModObjOfMonad C T) _⦋0⦌} {I : Type u} [SmallCategory I] {U : LMObj.{u} ⥤ I}
    (R : SliceExtension y U) (i : U.obj objM ⟶ U.obj E₀)

private abbrev insertionImage : (Δ[1] : SSet.{u}) ⟶ (FObj C).obj E₀ :=
  tailEdge i ≫ R.value E₀

omit [C.Quasicategory] in
private theorem insertionTriangle {X : LMObj.{u}} (f : E₀ ⟶ X) :
    IsTriangle (insertionImage R i ≫ (FObj C).map f)
      (tailEdge f ≫ moduleEvaluated y X)
      (tailEdge (i ≫ U.map f) ≫ R.value X) := by
  have h := (tailEdge_triangle i (U.map f)).map (R.value X)
  erw [Category.assoc, R.natural f, ← tailEdge_post U f, Category.assoc (tailEdge f),
    R.restrict X, ← Category.assoc (tailEdge i)] at h
  exact h

private abbrev insertionBase :=
  insertionImage R i ≫ (FObj C).map (collapseZero.app objM) ≫ projModule C

private theorem insertion_augmentation (hi : i ≫ U.map (collapseZero.app objM) = 𝟙 _) :
    ∃ x, IsTriangle (insertionBase R i)
      (SSet.yonedaEquiv.symm (homEdge (barAug C T) y).edge ≫ forgetModObj C T)
      (SSet.const x) := by
  have h := (insertionTriangle R i (collapseZero.app objM)).map (projModule C)
  erw [hi, tailEdge_id, SSet.const_comp, SSet.const_comp, Category.assoc, Category.assoc] at h
  rw [barAug_component]
  exact ⟨_, h⟩

private abbrev projectedUnit :=
  assembledMap (X := objM)
    (tailEdge (i ≫ U.map (algebraLeg objM)) ≫ R.value objA)
    (fun j ↦ tailEdge (i ≫ U.map (moduleLeg objM j)) ≫ R.value objM)

omit [C.Quasicategory] in
private theorem insertionComparison :
    IsTriangle (insertionImage R i) (expandedComparisonEdge y objM) (projectedUnit R i) := by
  apply expandedTriangle (X := objM)
  · erw [expandedComparison_algebra_tail, projectedUnit, assembledMap_algebra]
    exact insertionTriangle R i _
  · intro j
    erw [expandedComparison_module_tail, projectedUnit, assembledMap_module]
    exact insertionTriangle R i _
end

private theorem insertion_isIso {D : SSet.{u}} [D.Quasicategory] {x y z : D _⦋0⦌}
    {e : Edge x y} {a : Edge y x} {b : Edge y z} {c : Edge x z} {t : D _⦋0⦌}
    (ha : IsTriangle (SSet.yonedaEquiv.symm e.edge) (SSet.yonedaEquiv.symm a.edge)
      (SSet.const t))
    (hb : IsTriangle (SSet.yonedaEquiv.symm e.edge) (SSet.yonedaEquiv.symm b.edge)
      (SSet.yonedaEquiv.symm c.edge))
    (d : SSet.HomotopyCategory.mk z ⟶ SSet.HomotopyCategory.mk y)
    (hd : homMk b ≫ d = 𝟙 _) :
    IsIso (homMk c ≫ d ≫ homMk a) := by
  have htx := (isArrow_const t).1.symm.trans
    (ha.isArrow_comp (isArrow_edge e) (isArrow_edge a)).1
  subst t
  rw [← yonedaEquiv_symm_id_edge, isTriangle_iff_homMk, HomotopyCategory.homMk_id] at ha
  rw [isTriangle_iff_homMk] at hb
  rw [← hb, Category.assoc, ← Category.assoc (homMk b), hd, Category.id_comp, ha]
  infer_instance

section
variable {C : SSet.{u}} [C.Quasicategory] {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    {y : (LModObjOfMonad C T) _⦋0⦌} {I : Type u} [SmallCategory I] {U : LMObj.{u} ⥤ I}
    (R : SliceExtension y U) (i : U.obj objM ⟶ U.obj E₀)

private abbrev projectedUnitBase :=
  projectedUnit R i ≫ (FObj C).map (collapseZero.app objM) ≫ projModule C

private theorem insertion_test
    (hi : i ≫ U.map (collapseZero.app objM) = 𝟙 _)
    (c : Edge ((forgetModObj C T).app (op ⦋0⦌) y)
      ((forgetModObj C T ≫ freeModObj C T ≫ forgetModObj C T).app (op ⦋0⦌) y))
    (hc : ∃ v, IsTriangle (SSet.const v) (SSet.yonedaEquiv.symm c.edge) (projectedUnitBase R i))
    (β : SSet.Homotopy (forgetModObj C T ≫ freeModObj C T) (barZero C T))
    (hβ : homMk (homEdge (barToFree C T) y) ≫ homMk (homEdge β y) = 𝟙 _) :
    IsIso (homMk c ≫ (mapHomotopyCategory (forgetModObj C T)).map
      (homMk (homEdge β y) ≫ homMk (homEdge (barAug C T) y))) := by
  obtain ⟨t, ht⟩ := insertion_augmentation R i hi
  let b := (homEdge (barToFree C T) y).map (forgetModObj C T)
  let a := (homEdge (barAug C T) y).map (forgetModObj C T)
  obtain ⟨v, hv⟩ := hc
  have hb : IsTriangle (insertionBase R i) (SSet.yonedaEquiv.symm b.edge)
      (SSet.yonedaEquiv.symm c.edge) := by
    refine IsTriangle.of_const ?_ hv
    dsimp only [b]
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc,
      barToFree_component]
    exact (insertionComparison R i).map ((FObj C).map (collapseZero.app objM) ≫ projModule C)
  have ha : IsTriangle (insertionBase R i) (SSet.yonedaEquiv.symm a.edge) (SSet.const t) := by
    dsimp only [a]
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact ht
  obtain ⟨x',y',z',e',a',t',he',ha',ht',_⟩ := ha.exists_edges
  have he : IsArrow (insertionBase R i) ((forgetModObj C T).app (op ⦋0⦌) y)
      ((barZero C T ≫ forgetModObj C T).app (op ⦋0⦌) y) := by
    have haa := isArrow_edge a'
    rw [ha'] at haa
    have hae := isArrow_edge e'
    rw [he'] at hae
    have hte := isArrow_edge t'
    rw [ht'] at hte
    exact ⟨hae.1.trans (hte.1.symm.trans (((isArrow_const t).1.trans (isArrow_const t).2.symm).trans
      (hte.2.trans (haa.2.symm.trans (isArrow_edge a).2)))), hae.2.trans
        (haa.1.symm.trans (isArrow_edge a).1)⟩
  obtain ⟨e,he⟩ := he.exists_edge
  rw [← he] at ha hb
  rw [CategoryTheory.Functor.map_comp]
  apply insertion_isIso ha hb
  have hw := congrArg (mapHomotopyCategory (forgetModObj C T)).map hβ
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hw
  exact hw
end

private def moduleInsertion : objM.{u} ⟶ E₀.{u} :=
  ⟨⟨(⟨fun x ↦ x.map (fun _ ↦ ⟨(0 : Fin 2)⟩), rfl⟩,
    fun j ↦ if j.down.val = 0 then [⟨0⟩] else []), by
      constructor
      · intro j; dsimp only; split <;> simp
      · rintro ⟨j⟩ ⟨i⟩
        change Fin 2 at j
        change Fin 1 at i
        fin_cases j <;> fin_cases i <;> simp
        intro h; exact absurd (congrArg (fun i : ULift.{u} (Fin 2) ↦ i.down) h) (by decide)⟩, by
    constructor
    · rintro ⟨i⟩ ⟨j⟩
      change Fin 2 at j
      change Fin 1 at i
      fin_cases i; fin_cases j <;> decide
    · rintro ⟨j⟩
      change Fin 2 at j
      fin_cases j
      · intro _
        exact ⟨[], ⟨0⟩, rfl, (fun _ h ↦ by cases h), rfl⟩
      · intro h
        exact absurd h (by decide)⟩

private def freeInsertion : obj1.{u} ⟶ lmToAssoc.obj E₀.{u} :=
  ⟨(⟨fun x ↦ x.map (fun _ ↦ ⟨(1 : Fin 2)⟩), rfl⟩,
    fun j ↦ if j.down.val = 1 then [⟨0⟩] else []), by
      constructor
      · intro j; dsimp only; split <;> simp
      · rintro ⟨j⟩ ⟨i⟩
        change Fin 2 at j
        change Fin 1 at i
        fin_cases j <;> fin_cases i <;> simp
        intro h; exact absurd (congrArg (fun i : ULift.{u} (Fin 2) ↦ i.down) h) (by decide)⟩

private theorem moduleInsertion_collapse :
    moduleInsertion.{u} ≫ collapseZero.app objM = 𝟙 objM := by
  apply lmHom_ext_fibers
  rintro ⟨i⟩
  change Fin 1 at i
  fin_cases i
  rfl

private theorem freeInsertion_collapse :
    freeInsertion.{u} ≫ lmToAssoc.map (collapseZero.app objM) = 𝟙 obj1 := by
  change (assocToLM.map (freeInsertion ≫ lmToAssoc.map (collapseZero.app objM))).1 =
    (assocToLM.map (𝟙 obj1.{u})).1
  apply congrArg Subtype.val
  apply lmHom_ext_fibers
  rintro ⟨i⟩
  change Fin 1 at i
  fin_cases i
  rfl

private def dropMonadInput : obj1.{u} ⟶ obj0.{u} :=
  ⟨(⟨fun _ ↦ none, rfl⟩, fun _ ↦ []), (fun _ ↦ List.nodup_nil), fun j ↦ j.down.elim0⟩

private def dropModuleInput : objM.{u} ⟶ assocToLM.obj obj0.{u} :=
  ⟨dropMonadInput, (fun _ j ↦ j.down.elim0), fun j ↦ j.down.elim0⟩

private theorem moduleInsertion_algebra :
    moduleInsertion.{u} ≫ algebraLeg objM =
      dropModuleInput ≫ assocToLM.map assocUnitMor := by
  apply lmHom_ext_fibers; rintro ⟨i⟩; change Fin 1 at i; fin_cases i
  rfl

private theorem moduleInsertion_module (j : ModuleSlot objM.{u}) :
    moduleInsertion.{u} ≫ moduleLeg objM j = 𝟙 objM := by
  have hj : j = ⟨⟨0⟩, rfl⟩ := Subtype.ext (Subsingleton.elim _ _)
  subst j
  apply lmHom_ext_fibers; rintro ⟨i⟩; change Fin 1 at i; fin_cases i
  rfl

private theorem freeInsertion_algebra :
    freeInsertion.{u} ≫ lmToAssoc.map (algebraLeg objM) = 𝟙 obj1 := by
  change (assocToLM.map (freeInsertion ≫ lmToAssoc.map (algebraLeg objM))).1 =
    (assocToLM.map (𝟙 obj1.{u})).1
  apply congrArg Subtype.val
  apply lmHom_ext_fibers; rintro ⟨i⟩; change Fin 1 at i; fin_cases i
  rfl

private theorem freeInsertion_module (j : ModuleSlot objM.{u}) :
    freeInsertion.{u} ≫ lmToAssoc.map (moduleLeg objM j) =
      dropMonadInput ≫ assocUnitMor := by
  have hj : j = ⟨⟨0⟩, rfl⟩ := Subtype.ext (Subsingleton.elim _ _)
  subst j
  change (assocToLM.map (freeInsertion ≫ lmToAssoc.map (moduleLeg objM ⟨⟨0⟩, rfl⟩))).1 =
    (assocToLM.map (dropMonadInput.{u} ≫ assocUnitMor)).1
  apply congrArg Subtype.val
  apply lmHom_ext_fibers; intro j
  rfl

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherAlgebra.Quasicategories
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.RelativeNerve

/-! ### Evaluating the projected units -/

private abbrev projAlgebra (C : SSet.{u}) :
    (FObj C).obj objA ⟶ (ihom C).obj C :=
  (fEndIsoAssocFObj C).inv.app obj1 ≫ projEnd C

private abbrev collapsedPair {C D : SSet.{u}}
    (a : D ⟶ (FObj C).obj objA) (m : D ⟶ (FObj C).obj objM) :=
  assembledMap (X := objM) a (fun _ ↦ m) ≫ (FObj C).map (collapseZero.app objM) ≫ projModule C

private theorem collapsedPair_app {C D : SSet.{u}} (a : D ⟶ (FObj C).obj objA)
    (m : D ⟶ (FObj C).obj objM) (d : SimplexCategoryᵒᵖ) (x : D.obj d) :
    (collapsedPair a m).app d x =
      actOnObj ((a ≫ projAlgebra C).app d x) ((m ≫ projModule C).app d x) := by
  let t := ((fEndIsoAssocFObj C).inv.app obj1).app d (a.app d x)
  have he : ((fEndIsoAssocFObj C).hom.app obj1).app d t = a.app d x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app ((fEndIsoAssocFObj C).app obj1).inv_hom_id d)
      (a.app d x)
  have h := collapseZero_evaluation objM t (m.app d x)
  erw [he] at h
  exact congrArg ((projModule C).app d) h

private theorem collapsedPair_eq {C D : SSet.{u}} (a : D ⟶ (FObj C).obj objA)
    (m : D ⟶ (FObj C).obj objM) :
    collapsedPair a m = lift (m ≫ projModule C) (𝟙 D) ≫ uncurry (a ≫ projAlgebra C) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  rw [collapsedPair_app]
  dsimp only [actOnObj]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp,
    ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, ← Category.assoc]
  rw [← Category.assoc (SSet.yonedaEquiv.symm x) (lift _ _)]
  congr 1

private theorem collapsedPair_const_module {C D : SSet.{u}} (a : D ⟶ (FObj C).obj objA)
    (m : D ⟶ (FObj C).obj objM) (y : C _⦋0⦌) (hm : m ≫ projModule C = SSet.const y) :
    collapsedPair a m = (a ≫ projAlgebra C) ≫ evalAtVertex y C := by
  rw [collapsedPair_eq, hm, comp_evalAtVertex]

private theorem collapsedPair_const_algebra {C D : SSet.{u}} (a : D ⟶ (FObj C).obj objA)
    (m : D ⟶ (FObj C).obj objM) (t : ((ihom C).obj C) _⦋0⦌)
    (ha : a ≫ projAlgebra C = SSet.const t) :
    collapsedPair a m = (m ≫ projModule C) ≫ (SSet.functionSpaceVertexEquiv C C).symm t := by
  rw [collapsedPair_eq, ha, ← lift_uncurry_eq_functionSpaceVertexEquiv_symm,
    ← SSet.comp_const (stdSimplex.isTerminalObj₀.from D), ← SSet.yonedaEquiv_symm_zero,
    uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1
private def moduleExtension {C : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (y : (LModObjOfMonad C T) _⦋0⦌) : SliceExtension y (𝟭 LMObj.{u}) where
  value := moduleEvaluated y
  natural := moduleEvaluated_map y
  restrict X := by
    have he : Over.post (X := X) (𝟭 LMObj.{u}) = 𝟭 (Over X) := by
      refine CategoryTheory.Functor.ext (fun f ↦ ?_) ?_
      · obtain ⟨U,f,rfl⟩ := Over.mk_surjective f; rfl
      · intro x y g
        apply Over.OverMorphism.ext
        rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
        change g.left = 𝟙 _ ≫ g.left ≫ 𝟙 _
        simp
    rw [he]
    exact Category.id_comp _

section
variable (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌)

private def monadSection : SectionFamily (FEnd C) (Δ[0] : SSet.{u}) :=
  Over.homMk (fst _ _ ≫ fixedEndSection C T) (by
    change (fst _ _ ≫ fixedEndSection C T) ≫ EndProj C = fst _ _
    rw [Category.assoc, fixedEndSection, overMap_over, Category.comp_id])

private def monadEvaluated (X : AssocObj.{u}) :
    nerve (Over X) ⟶ (FEnd C).obj X :=
  lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
    (sliceSectionEquiv Δ[0] (FEnd C) (monadSection C T)).app X

private theorem monadEvaluated_map {X Y : AssocObj.{u}} (f : X ⟶ Y) :
    nerveMap (Over.map f) ≫ monadEvaluated C T Y =
      monadEvaluated C T X ≫ (FEnd C).map f := by
  dsimp only [monadEvaluated]
  erw [Category.assoc _ _ ((FEnd C).map f), ← (sliceSectionEquiv _ _ _).naturality,
    ← Category.assoc, ← Category.assoc]

private theorem fixedEndSection_base (d : SimplexCategoryᵒᵖ)
    (x : ComposableArrows AssocObj.{u} d.unop.len) : ((fixedEndSection C T).app d x).base = x :=
  congrArg (fun f : Assoc.{u} ⟶ Assoc.{u} ↦ f.app d x)
    (overMap_over ((AlgEnd C).ι.app (op ⦋0⦌) T))

private theorem monadEvaluated_value (X : AssocObj.{u}) (d : SimplexCategoryᵒᵖ)
    (x : ComposableArrows (Over X) d.unop.len) :
    (monadEvaluated C T X).app d x =
      lastEvaluation ((fixedEndSection C T).app d (x ⋙ Over.forget X))
        (fixedEndSection_base C T d _) (x.obj (Fin.last _)).hom :=
  sliceSection_value (monadSection C T) X d x ((stdSimplex.isTerminalObj₀.from (nerve (Over X))).app d x)

private theorem moduleEvaluated_assoc (y : (LModObjOfMonad C T) _⦋0⦌)
    (X : AssocObj.{u}) :
    nerveMap (Over.post (X := X) assocToLM) ≫ moduleEvaluated y (assocToLM.obj X) =
      monadEvaluated C T X ≫ (fEndIsoAssocFObj C).hom.app X := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  let b := (SSet.const y : nerve (Over X) ⟶ _).app d x
  let v := x ⋙ Over.forget X
  let z := (fixedEndSection C T).app d v
  let z' := x ⋙ Over.post assocToLM
  have h : (tautologicalSection C T).left.app d (z' ⋙ Over.forget _, b) =
      (endOpToActObj C).app d z :=
    congrArg (fun f : Assoc.{u} ⊗ LModObjOfMonad C T ⟶ ActObj C ↦
      f.app d (v,b)) (tautologicalSection_assoc C T)
  refine (sliceSection_value (tautologicalSection C T) _ d z' b).trans ?_
  refine Eq.trans ?_ (congrArg (((fEndIsoAssocFObj C).hom.app X).app d)
    (monadEvaluated_value C T X d x).symm)
  generalize_proofs h₁ h₂
  revert h₁
  erw [h]
  intro h₁
  exact lastEvaluation_end (X := assocToLM.obj X) (x := v ⋙ assocToLM)
    (d := d) (z := z) h₂ (assocToLM.map (x.obj (Fin.last _)).hom) h₁
end

section
variable (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌)

private theorem monadEvaluated_unit :
    tailEdge assocUnitMor ≫ monadEvaluated C T obj1 ≫ projEnd C = freeModUnitEdge C T := by
  let x := ComposableArrows.mk₁ (tailArrow assocUnitMor.{u})
  let e := nerveEdge assocUnitMor ≫ fixedEndSection C T
  let h1 : (SSet.yonedaEquiv e).base.obj 1 = obj1 :=
    congrArg (fun c : ComposableArrows AssocObj 1 ↦ c.obj 1) (freeModUnitBaseEq C T)
  have hz : (fixedEndSection C T).app (op ⦋1⦌) (x ⋙ Over.forget obj1) = SSet.yonedaEquiv e := by
    dsimp only [e]
    erw [SSet.yonedaEquiv_comp, barNerveEdge_value]
    exact congrArg ((fixedEndSection C T).app (op ⦋1⦌)) (nerveMap_app_mk₁ _ _)
  apply SSet.yonedaEquiv.injective
  erw [SSet.yonedaEquiv_comp, tailEdge, barNerveEdge_value,
    NatTrans.comp_app, ConcreteCategory.comp_apply, monadEvaluated_value]
  change (projEnd C).app _ _ = SSet.yonedaEquiv
    ((SSet.yonedaEquiv e).value 1 ≫ eqToHom (congrArg (FEnd C).obj h1) ≫ projEnd C)
  erw [← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg ((projEnd C).app _) ?_
  generalize_proofs h₂
  revert h₂
  erw [hz]
  intro h₂ _ _
  dsimp only [lastEvaluation, counitValue]
  change ((FEnd C).map (eqToHom h1 ≫ 𝟙 obj1)).app _ _ = _
  erw [Category.comp_id, eqToHom_map, SSet.yonedaEquiv_comp]

private theorem monadEvaluated_identity :
    (projEnd C).app (op ⦋0⦌) ((monadEvaluated C T obj1).app (op ⦋0⦌) (overId obj1)) =
      monadEndoVertex C T := by
  have h := freeModUnitEdge_one C T
  rw [← monadEvaluated_unit] at h
  have he : stdSimplex.δ 0 ≫ tailEdge assocUnitMor.{u} = SSet.const (overId obj1) :=
    δ_zero_nerveEdge' _
  erw [← Category.assoc, he, SSet.const_comp] at h
  exact SSet.yonedaEquiv_const _ |>.symm.trans
    ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _))

end

private theorem moduleEvaluated_unit {C : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (y : (LModObjOfMonad C T) _⦋0⦌) :
    tailEdge (assocToLM.map assocUnitMor) ≫ moduleEvaluated y objA ≫ projAlgebra C =
      freeModUnitEdge C T := by
  erw [← tailEdge_post, Category.assoc, ← Category.assoc _ (moduleEvaluated y _),
    moduleEvaluated_assoc, projAlgebra, Category.assoc,
    Iso.hom_inv_id_app_assoc, monadEvaluated_unit]

private theorem moduleEvaluated_identity {C : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (y : (LModObjOfMonad C T) _⦋0⦌) :
    (projModule C).app (op ⦋0⦌) ((moduleEvaluated y objM).app (op ⦋0⦌) (overId objM)) =
      (forgetModObj C T).app (op ⦋0⦌) y := by
  have h : (SSet.const y : nerve (Over objM) ⟶ _).app (op ⦋0⦌) (overId objM) = y := by simp
  change (projModule C).app _ (((moduleSlice C T).app objM).app (op ⦋0⦌)
    (overId objM, (SSet.const y : nerve (Over objM) ⟶ _).app (op ⦋0⦌) (overId objM))) = _
  rw [h]
  exact moduleValue_at_identity C T _ y

private theorem moduleInsertion_pair {C : SSet.{u}}
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (y : (LModObjOfMonad C T) _⦋0⦌) :
    projectedUnitBase (moduleExtension y) moduleInsertion =
      ((tailEdge (dropModuleInput ≫ assocToLM.map assocUnitMor) ≫ moduleEvaluated y objA) ≫
        projAlgebra C) ≫ evalAtVertex ((forgetModObj C T).app (op ⦋0⦌) y) C := by
  let u := (forgetModObj C T).app (op ⦋0⦌) y
  have hm : ∀ j, tailEdge (moduleInsertion ≫ moduleLeg objM j) ≫ moduleEvaluated y objM =
      tailEdge (𝟙 objM) ≫ moduleEvaluated y objM := by
    intro j
    rw [moduleInsertion_module]
  let m := tailEdge (𝟙 objM) ≫ moduleEvaluated y objM
  have hmc : m ≫ projModule C = SSet.const u := by
    dsimp only [m]
    erw [tailEdge_id, SSet.const_comp, SSet.const_comp, moduleEvaluated_identity]
  have hp : projectedUnitBase (moduleExtension y) moduleInsertion =
      collapsedPair (tailEdge (dropModuleInput ≫ assocToLM.map assocUnitMor) ≫ moduleEvaluated y objA) m := by
    change assembledMap (X := objM)
      (tailEdge (moduleInsertion ≫ algebraLeg objM) ≫ moduleEvaluated y objA)
      (fun j ↦ tailEdge (moduleInsertion ≫ moduleLeg objM j) ≫ moduleEvaluated y objM) ≫ _ = _
    erw [moduleInsertion_algebra, funext hm]
    rfl
  rw [hp, collapsedPair_const_module _ m u hmc]

private theorem moduleInsertion_triangle {C : SSet.{u}}
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (y : (LModObjOfMonad C T) _⦋0⦌) :
    ∃ v, IsTriangle (SSet.const v) (freeModUnitEdge C T)
      ((tailEdge (dropModuleInput ≫ assocToLM.map assocUnitMor) ≫ moduleEvaluated y objA) ≫
        projAlgebra C) := by
  let A := assocToLM.obj obj0.{u}
  let f := tailEdge dropModuleInput ≫ moduleEvaluated y A
  have hf : ∃ t, f = SSet.const t := by
    refine ⟨f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), ?_⟩
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext i; exact i.down.elim0
  obtain ⟨t,ht⟩ := hf
  have h := (tailEdge_triangle dropModuleInput (assocToLM.map assocUnitMor)).map
    (moduleEvaluated y objA)
  have hh : (tailEdge dropModuleInput ≫ nerveMap (Over.map (assocToLM.map assocUnitMor))) ≫
      moduleEvaluated y objA = f ≫ (FObj C).map (assocToLM.map assocUnitMor) :=
    (Category.assoc _ _ _).trans ((congrArg (tailEdge dropModuleInput ≫ ·)
      (moduleEvaluated_map y (assocToLM.map assocUnitMor))).trans (Category.assoc _ _ _).symm)
  have h₂ : ((tailEdge dropModuleInput ≫ nerveMap (Over.map (assocToLM.map assocUnitMor))) ≫
      moduleEvaluated y objA) ≫ projAlgebra C = SSet.const
      ((projAlgebra C).app _ (((FObj C).map (assocToLM.map assocUnitMor)).app _ t)) := by
    erw [hh, ht, SSet.const_comp, SSet.const_comp]
  have h₀ : (tailEdge (assocToLM.map assocUnitMor) ≫ moduleEvaluated y objA) ≫ projAlgebra C =
      freeModUnitEdge C T := (Category.assoc _ _ _).trans (moduleEvaluated_unit y)
  have htriangle := h.map (projAlgebra C)
  rw [h₂, h₀] at htriangle
  exact ⟨_,htriangle⟩

private theorem freeModUnit_yoneda (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (u : C _⦋0⦌) :
    SSet.yonedaEquiv.symm ((freeModUnit C T).component u).edge =
      freeModUnitEdge C T ≫ evalAtVertex u C := by
  rw [AdjunctionUnitTransformation.component_yoneda, comp_evalAtVertex]
  rfl

private theorem moduleInsertion_base {C : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (y : (LModObjOfMonad C T) _⦋0⦌) :
    ∃ v, IsTriangle (SSet.const v)
      (SSet.yonedaEquiv.symm ((freeModUnit C T).component
        ((forgetModObj C T).app (op ⦋0⦌) y)).edge)
      (projectedUnitBase (moduleExtension y) moduleInsertion) := by
  let u := (forgetModObj C T).app (op ⦋0⦌) y
  obtain ⟨v,h'⟩ := moduleInsertion_triangle y
  have h'' := h'.map (evalAtVertex u C)
  erw [SSet.const_comp] at h''
  rw [freeModUnit_yoneda, moduleInsertion_pair]
  exact ⟨_, h''⟩

section
variable {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (x : C _⦋0⦌)

private abbrev evalFreeNat : lmToAssoc ⋙ FEnd C ⟶ FObj C :=
  endToFunHom C ≫ evalActFunAtVertexNat C C x

private theorem moduleEvaluated_free (X : LMObj.{u}) :
    nerveMap (Over.post lmToAssoc) ≫ monadEvaluated C T (lmToAssoc.obj X) ≫ (evalFreeNat x).app X =
      moduleEvaluated ((freeModObj C T).app (op ⦋0⦌) x) X := by
  let F := freeModObj C T
  have h : moduleSection F = sectionPre (tautologicalSection C T) F := by
    rw [tautologicalSection, ← moduleSection_pre, Category.comp_id]
  have hu : moduleEvaluated (F.app (op ⦋0⦌) x) X =
      lift (𝟙 _) (SSet.const x) ≫ (sliceSectionEquiv C (FObj C) (moduleSection F)).app X := by
    rw [h, sliceSection_pre]
    dsimp only [moduleEvaluated, moduleSlice]
    have hpre : lift (𝟙 (nerve (Over X))) (SSet.const x) ≫ (nerve (Over X) ◁ F) =
        lift (𝟙 _) (SSet.const (F.app (op ⦋0⦌) x)) := by
      rw [lift_whiskerLeft, SSet.const_comp]
    exact (congrArg (· ≫ _) hpre.symm).trans (Category.assoc _ _ _)
  rw [hu]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
  let y := p ⋙ Over.forget X
  let g := (p.obj (Fin.last _)).hom
  let b := (SSet.const x : nerve (Over X) ⟶ C).app d p
  obtain ⟨z, hz, ht, hv⟩ := freeModLift_witness C T d y
  let t := (relativeNerveReindex lmToAssoc (FEnd C)).app d z
  have ht' : t.base = y ⋙ lmToAssoc := congrArg (· ⋙ lmToAssoc) hz
  let a := lastEvaluation (F := FEnd C) t ht' (lmToAssoc.map g)
  have ha : (monadEvaluated C T (lmToAssoc.obj X)).app d (p ⋙ Over.post lmToAssoc) = a := by
    refine (monadEvaluated_value C T _ d _).trans ?_
    dsimp only [a,t]
    generalize_proofs hw
    revert hw
    erw [← ht]
    intro _
    rfl
  refine (congrArg (((evalFreeNat x).app X).app d) ha).trans ?_
  refine Eq.trans ?_ (sliceSection_value (moduleSection F) X d p b).symm
  let v := (relativeNerveMap (endToFunHom C)).app d z
  have hv' : v.base = y := hz
  have hval : (moduleSection F).left.app d (y,b) = evalActFunSimplex C C b v := by
    dsimp only [v,F]
    erw [hv, freeModSection]
    rfl
  generalize_proofs hw
  revert hw
  erw [hval]
  intro hw
  exact (congrArg (fun a ↦ (evalActionObj C C X).app d (b,a))
      (lastEvaluation_free (d := d) hz g ht' hv').symm).trans
    (lastEvaluation_eval (d := d) hv' g _ hw).symm

private def freeExtension :
    SliceExtension ((freeModObj C T).app (op ⦋0⦌) x) lmToAssoc where
  value X := monadEvaluated C T (lmToAssoc.obj X) ≫ (evalFreeNat x).app X
  natural f := by
    rw [← Category.assoc, monadEvaluated_map, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((evalFreeNat x).naturality f)
  restrict X := moduleEvaluated_free T x X
end

section
variable {C : SSet.{u}} [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (x : C _⦋0⦌)

omit [C.Quasicategory] in
private theorem evalFreeNat_algebra : (evalFreeNat x).app objA ≫ projAlgebra C = projEnd C := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro v
  rfl

omit [C.Quasicategory] in
private theorem evalFreeNat_module :
    (evalFreeNat x).app objM ≫ projModule C = projEnd C ≫ evalAtVertex x C := by
  rw [comp_evalAtVertex]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
  change evalFunObj ((SSet.const x : (FEnd C).obj obj1 ⟶ C).app d a) ((projEnd C).app d a) = _
  apply SSet.yonedaEquiv.symm.injective
  dsimp only [evalFunObj]
  erw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
    ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, ← Category.assoc]

private theorem freeInsertion_pair :
    projectedUnitBase (freeExtension T x) freeInsertion =
      ((tailEdge (dropMonadInput ≫ assocUnitMor) ≫ monadEvaluated C T obj1) ≫
        projEnd C ≫ evalAtVertex x C) ≫ freeModObj C T ≫ forgetModObj C T := by
  let a := tailEdge (𝟙 obj1) ≫ (freeExtension T x).value objA
  let m := tailEdge (dropMonadInput ≫ assocUnitMor) ≫ (freeExtension T x).value objM
  have ha : a ≫ projAlgebra C = SSet.const (monadEndoVertex C T) := by
    change (tailEdge (𝟙 obj1) ≫ monadEvaluated C T obj1 ≫ (evalFreeNat x).app objA) ≫
      projAlgebra C = _
    erw [Category.assoc, Category.assoc, evalFreeNat_algebra, tailEdge_id, SSet.const_comp]
    exact congrArg SSet.const (monadEvaluated_identity C T)
  have hm : ∀ j, tailEdge (freeInsertion ≫ lmToAssoc.map (moduleLeg objM j)) ≫
      (freeExtension T x).value objM = m := by
    intro j
    rw [freeInsertion_module]
    rfl
  have hp : projectedUnitBase (freeExtension T x) freeInsertion = collapsedPair a m := by
    change assembledMap (X := objM)
      (tailEdge (freeInsertion ≫ lmToAssoc.map (algebraLeg objM)) ≫ (freeExtension T x).value objA)
      (fun j ↦ tailEdge (freeInsertion ≫ lmToAssoc.map (moduleLeg objM j)) ≫
        (freeExtension T x).value objM) ≫ _ = _
    erw [freeInsertion_algebra, funext hm]
    rfl
  rw [hp, collapsedPair_const_algebra _ _ _ ha, freeModObj_comp_forgetModObj]
  refine congrArg (· ≫ _) ?_
  change (tailEdge _ ≫ monadEvaluated C T obj1 ≫ (evalFreeNat x).app objM) ≫ projModule C = _
  erw [Category.assoc, Category.assoc, evalFreeNat_module, Category.assoc (tailEdge _)]

end

private theorem monadInsertion_triangle {C : SSet.{u}} (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    ∃ v, IsTriangle (SSet.const v) (freeModUnitEdge C T)
      ((tailEdge (dropMonadInput ≫ assocUnitMor) ≫ monadEvaluated C T obj1) ≫ projEnd C) := by
  let f := tailEdge dropMonadInput ≫ monadEvaluated C T obj0
  have hf : ∃ t, f = SSet.const t := by
    refine ⟨f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), ?_⟩
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext i; exact i.down.elim0
  obtain ⟨t,ht⟩ := hf
  have h := (tailEdge_triangle dropMonadInput assocUnitMor).map (monadEvaluated C T obj1)
  have hh : (tailEdge dropMonadInput ≫ nerveMap (Over.map assocUnitMor)) ≫
      monadEvaluated C T obj1 = f ≫ (FEnd C).map assocUnitMor :=
    (Category.assoc _ _ _).trans ((congrArg (tailEdge dropMonadInput ≫ ·)
      (monadEvaluated_map C T assocUnitMor)).trans (Category.assoc _ _ _).symm)
  have h₂ : ((tailEdge dropMonadInput ≫ nerveMap (Over.map assocUnitMor)) ≫
      monadEvaluated C T obj1) ≫ projEnd C = SSet.const
      ((projEnd C).app _ (((FEnd C).map assocUnitMor).app _ t)) := by
    erw [hh, ht, SSet.const_comp, SSet.const_comp]
  have h₀ : (tailEdge assocUnitMor ≫ monadEvaluated C T obj1) ≫ projEnd C =
      freeModUnitEdge C T := (Category.assoc _ _ _).trans (monadEvaluated_unit C T)
  have htriangle := h.map (projEnd C)
  rw [h₂, h₀] at htriangle
  exact ⟨_, htriangle⟩

private theorem freeInsertion_base {C : SSet.{u}} [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (x : C _⦋0⦌) :
    ∃ v, IsTriangle (SSet.const v)
      (SSet.yonedaEquiv.symm ((((freeModUnit C T).component x).map (freeModObj C T)).map
        (forgetModObj C T)).edge)
      (projectedUnitBase (freeExtension T x) freeInsertion) := by
  obtain ⟨v,h⟩ := monadInsertion_triangle T
  have h' := h.map (evalAtVertex x C ≫ freeModObj C T ≫ forgetModObj C T)
  rw [SSet.const_comp, Category.assoc _ (projEnd C)] at h'
  rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    ← SSet.yonedaEquiv_symm_comp, freeModUnit_yoneda, freeInsertion_pair]
  exact ⟨_, h'⟩

/-- The unit obtained from the empty operation exhibits the free-module
functor as a left adjoint to the forgetful functor. -/
private theorem freeModUnit_isUnit (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) : (freeModUnit C T).IsUnit := by
  obtain ⟨β,hβ⟩ := exists_barInverse C T
  apply freeModUnit_isUnit_of_barTriangles C T β
  · intro x
    rw [CategoryTheory.Functor.map_comp]
    exact insertion_test (freeExtension T x) freeInsertion freeInsertion_collapse
      ((((freeModUnit C T).component x).map (freeModObj C T)).map (forgetModObj C T))
      (freeInsertion_base T x) β (hβ _)
  · intro y
    exact insertion_test (moduleExtension y) moduleInsertion moduleInsertion_collapse
      ((freeModUnit C T).component ((forgetModObj C T).app (op ⦋0⦌) y))
      (moduleInsertion_base y) β (hβ y)

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open scoped CategoryTheory.Prod
open HigherAlgebra.Limits

private abbrev leastEndpoint :
    (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ := op ⟨⟨0⟩⟩

private def leastEndpointTerminal : IsTerminal leastEndpoint.{u} := by
  apply IsInitial.op
  refine IsInitial.ofUniqueHom (fun a ↦ ⟨⟨⟨fun _ ↦ 0, monotone_const⟩, rfl⟩⟩) ?_
  intro a f
  apply ULift.ext
  apply Subtype.ext
  apply OrderHom.ext
  funext i
  have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [hi]
  exact f.down.property

private def ordinaryCone : simplicialJoin (simplexCategoryNerve.{u}).op Δ[0] ⟶
    nerve (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ :=
  simplicialObjectAugmentationIso.hom ≫
    nerveMap (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op

private def reversedCone : simplicialJoin (simplexCategoryNerve.{u}).op Δ[0] ⟶
    nerve (AsSmall.{u} NegInfSimplexCategory)ᵒᵖ :=
  simplicialJoinBifunctor.map (reversal.{u} ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    simplicialObjectAugmentationIso.hom ≫ EndpointSimplexCategory.augmentationInclusion ≫
      endpointMap HABook.changeEndpoint ≫ (nerveOpIso _).inv

private theorem ordinaryCone_base :
    simplicialJoinInl _ Δ[0] ≫ ordinaryCone.{u} ≫ (nerveOpIso _).hom = negInfOrdinaryIncl := by
  erw [ordinaryCone, Category.assoc, simplicialObjectAugmentationIso_inl_assoc]
  erw [simplicialObjectAugmentationInclusion_eq, Category.assoc]
  have h1 : nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op ≫
      nerveMap (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op =
      nerveMap (AsSmall.down ⋙ NegInfSimplexCategory.inclusion ⋙ AsSmall.up).op := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  erw [← Category.assoc (nerveMap _), h1, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  rfl

private theorem reversedCone_base :
    simplicialJoinInl _ Δ[0] ≫ reversedCone.{u} ≫ (nerveOpIso _).hom = negInfOrdinaryIncl := by
  erw [reversedCone, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    simplicialObjectAugmentationIso_inl_assoc, endpointMap_base]
  exact congrArg (fun i : SimplexCategory ⥤ NegInfSimplexCategory ↦
    (opFunctor.map (nerveMap (AsSmall.down ⋙ i ⋙ AsSmall.up)) : (simplexCategoryNerve.{u}).op ⟶ negInfIndex.{u})) HABook.reversedInclusion

private theorem ordinaryCone_eq : ordinaryCone.{u} = reversedCone := by
  let p := nervePoint leastEndpoint.{u}
  let : IsIso (simplicialOvercategoryProjection p) :=
    isIso_simplicialOvercategoryProjection_nerve_of_isTerminal leastEndpointTerminal
  let e := simplicialOvercategoryHomEquiv p (simplexCategoryNerve.{u}).op
  have ho : simplicialJoinInr _ Δ[0] ≫ ordinaryCone.{u} = p := by
    erw [ordinaryCone, simplicialObjectAugmentationIso_inr_assoc]
    dsimp only [simplicialObjectAugmentationPoint]
    erw [SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    trans nerveVertex leastEndpoint.{u}
    · exact ComposableArrows.ext₀ rfl
    · exact (Equiv.apply_symm_apply _ _).symm
  have hr : simplicialJoinInr _ Δ[0] ≫ reversedCone.{u} = p := by
    erw [reversedCone, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      Category.id_comp, simplicialObjectAugmentationIso_inr_assoc,
      ← Category.assoc, EndpointSimplexCategory.augmentationInclusion_point,
      SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    trans nerveVertex leastEndpoint.{u}
    · exact ComposableArrows.ext₀ rfl
    · exact (Equiv.apply_symm_apply _ _).symm
  have h : e.symm ⟨ordinaryCone, ho⟩ = e.symm ⟨reversedCone, hr⟩ := by
    apply (cancel_mono (simplicialOvercategoryProjection p)).1
    rw [simplicialOvercategoryProjection_homEquiv, simplicialOvercategoryProjection_homEquiv]
    change _ ≫ (e (e.symm ⟨_, ho⟩)).val = _ ≫ (e (e.symm ⟨_, hr⟩)).val
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply (cancel_mono (nerveOpIso _).hom).1
    rw [Category.assoc, Category.assoc]
    exact ordinaryCone_base.trans reversedCone_base.symm
  exact congrArg Subtype.val (e.symm.injective h)

private theorem isColimitDiagram_ordinaryCone {D : SSet.{u}} [D.Quasicategory]
    (W : negInfIndex.{u} ⟶ D) :
    IsColimitDiagram (ordinaryCone ≫ (nerveOpIso _).hom ≫ W) := by
  erw [ordinaryCone_eq, reversedCone, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]
  apply (isColimitDiagram_restrict_iff cofinal_reversal _).1
  rw [← augmentedSimplicialObjectConeEquiv_apply]
  exact (AugmentedSimplicialObjectIn.isGeometricRealization_of_endpointExtension _
    (endpointMap HABook.changeEndpoint ≫ W) rfl).2

private def barCone (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    simplicialJoin (simplexCategoryNerve.{u}).op Δ[0] ⟶ LModObjOfMonad C T :=
  simplicialObjectAugmentationIso.hom ≫ barAugDiagram C T M

private theorem barCone_base (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    colimitConeDiagram (barCone C T M) = barSimplicial C T M :=
  simplicialObjectAugmentationIso_inl_assoc _

private theorem barCone_apex (C : SSet.{u}) [C.Quasicategory] (T : (AlgEnd C : SSet.{u}) _⦋0⦌)
    (M : (LModObjOfMonad C T) _⦋0⦌) :
    colimitConeApex (barCone C T M) = M := by
  change SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ _) = _
  erw [barCone, simplicialObjectAugmentationIso_inr_assoc, barAugDiagram, ← Category.assoc,
    comp_lift, Category.comp_id, SSet.comp_const]
  change SSet.yonedaEquiv (lift (SSet.const (augOpVertex augStar)) (SSet.const M) ≫ _) = _
  rw [show lift (SSet.const (augOpVertex augStar)) (SSet.const M) =
      SSet.const M ≫ lift (SSet.const (augOpVertex augStar)) (𝟙 _) by
        rw [comp_lift, SSet.comp_const, Category.comp_id],
    Category.assoc, barFamily_star, Category.comp_id, SSet.yonedaEquiv_const]

private theorem mono_negInfOrdinaryIncl : Mono negInfOrdinaryIncl.{u} := by
  let : NegInfSimplexCategory.inclusion.Faithful := by
    constructor
    intro X Y f g h
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact Fin.succ_injective _ (congrArg (fun k : NegInfSimplexCategory.inclusion.obj X ⟶
      NegInfSimplexCategory.inclusion.obj Y ↦ k.val i.succ) h)
  let i : AsSmall.{u} SimplexCategory ⥤ AsSmall.{u} NegInfSimplexCategory :=
    AsSmall.down ⋙ NegInfSimplexCategory.inclusion ⋙ AsSmall.up
  have hi : Function.Injective i.obj := by
    intro x y e
    apply ULift.ext
    apply SimplexCategory.ext
    exact Nat.succ.inj (congrArg (fun a : AsSmall.{u} NegInfSimplexCategory ↦ (AsSmall.down.obj a).size) e)
  have : i.Faithful := by
    change (AsSmall.equiv.inverse ⋙ NegInfSimplexCategory.inclusion ⋙ AsSmall.equiv.functor).Faithful
    infer_instance
  let : Mono (nerveMap i) := ReedyStage.mono_nerveMap_of_obj_injective i hi
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  exact (mono_iff_injective _).2 (fun x y h ↦
    (mono_iff_injective ((nerveMap i).app d)).1 inferInstance h)

private theorem isColimitDiagram_of_splitCone {C : SSet.{u}} [C.Quasicategory]
    {B : SSet.{u}} (P : B ⟶ C) (b : augmentedSimplicialObjectIndex.{u} ⟶ B)
    (W : negInfIndex.{u} ⟶ C)
    (h : nerveMap (AsSmall.down ⋙ augToNegInf ⋙ AsSmall.up).op ≫
      (nerveOpIso (AsSmall.{u} NegInfSimplexCategory)).hom ≫ W = b ≫ P) :
    IsColimitDiagram ((simplicialObjectAugmentationIso.hom ≫ b) ≫ P) ∧
    ∀ F : C ⟶ C, IsColimitDiagram (((simplicialObjectAugmentationIso.hom ≫ b) ≫ P) ≫ F) := by
  erw [Category.assoc, ← h, ← Category.assoc simplicialObjectAugmentationIso.hom]
  refine ⟨isColimitDiagram_ordinaryCone W, fun F ↦ ?_⟩
  erw [Category.assoc, Category.assoc]
  exact isColimitDiagram_ordinaryCone (W ≫ F)

private theorem isColimitDiagram_barCone (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (M : (LModObjOfMonad C T) _⦋0⦌) :
    IsColimitDiagram (barCone C T M) := by
  obtain ⟨h,hpres⟩ := isColimitDiagram_of_splitCone (forgetModObj C T)
    (barAugDiagram C T M) (barSplit C T M) (barSplit_restrict_aug C T M)
  exact (isColimitDiagram_lModObjOfMonad_iff_of_absolute C T (barCone C T M)
    (p₀ := barCone C T M ≫ forgetModObj C T) rfl h hpres).2 h

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open SSet.HomotopyCategory (homMk mk)

private def HasSplitRealizations {C D : SSet.{u}} (G : D ⟶ C) : Prop :=
  ∀ V : (simplexCategoryNerve.{u}).op ⟶ D,
    (∃ W : negInfIndex.{u} ⟶ C, negInfOrdinaryIncl.{u} ≫ W = V ≫ G) →
    (∃ q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ D,
      simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ q = V ∧
      IsColimitDiagram q) ∧
    (∀ q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ D,
      simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ q = V →
      IsColimitDiagram q → IsColimitDiagram (q ≫ G))

private theorem comparison_preserves_split {C D : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (U : D ⟶ LModObjOfMonad C T)
    (h : HasSplitRealizations (U ≫ forgetModObj C T))
    (V : (simplexCategoryNerve.{u}).op ⟶ D)
    (hV : ∃ W : negInfIndex.{u} ⟶ C, negInfOrdinaryIncl ≫ W = V ≫ U ≫ forgetModObj C T) :
    ∃ q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ D,
      colimitConeDiagram q = V ∧ IsColimitDiagram q ∧ IsColimitDiagram (q ≫ U) := by
  obtain ⟨⟨q,hq,hcol⟩,hpres⟩ := h V hV
  have hu := hpres q hq hcol
  refine ⟨q, hq, hcol, ?_⟩
  have hf : IsColimitDiagram ((q ≫ U) ≫ forgetModObj C T) := by
    erw [Category.assoc]
    exact hu
  refine (isColimitDiagram_lModObjOfMonad_iff_of_absolute C T (q ≫ U)
    (p₀ := (q ≫ U) ≫ forgetModObj C T) rfl hf ?_).2 hf
  intro A
  apply (HABook.splitSimplicialRealizations C C A _ hV).2.2 _ _ hf
  erw [Category.assoc, ← Category.assoc (simplicialJoinInl _ _), hq]

attribute [local instance] quasicategory_lModObjOfMonad

open HigherAlgebra.Quasicategories
open HigherToposTheory.SliceClassification (homEdge)

private theorem exists_free_comparison {B C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [B.Quasicategory] {L : C ⟶ B} {P : B ⟶ C}
    (U : D ⟶ B) {F : C ⟶ D}
    {η : AdjunctionUnitTransformation F (U ≫ P)}
    {ε : AdjunctionUnitTransformation L P} (hη : η.IsUnit) (hε : ε.IsUnit) (c : C _⦋0⦌) :
    ∃ α : Edge (L.app (op ⦋0⦌) c) (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) c)),
      homMk (ε.component c) ≫ homMk (α.map P) =
        homMk (η.component c) ∧ IsUniversalArrow U _ _ α := by
  obtain ⟨θ,hθ⟩ := exists_natTransHom_eq (𝟙 (functorHomotopyObj (U ≫ P)))
  have he (z) :
      homMk (Edge.ofSimplicialObjectHomotopy θ.toSimplicialObjectHomotopy z) = 𝟙 _ := by
    change homMk (homEdge θ z) = _
    rw [← natTransComponent_natTransHom, hθ, natTransComponent_id]
  obtain ⟨α,hα,hu⟩ := HigherAlgebra.Adjunction.exists_universalArrow_of_units
    (U := U) (G' := P) θ (fun z ↦ by rw [he]; infer_instance)
    hη hε c
  erw [he, Category.comp_id] at hα
  exact ⟨α,hα,hu⟩

private theorem isIso_free_comparison {C : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} {x y : (LModObjOfMonad C T) _⦋0⦌}
    (α : Edge x y) (hα : IsIso (homMk (α.map (forgetModObj C T)))) :
    IsIso (homMk α) := by
  let a := SSet.yonedaEquiv.symm α.edge
  have ha : IsEquivalenceEdge (a ≫ forgetModObj C T) := by
    refine isIso_homMk_of_edge_eq (α.map (forgetModObj C T)) _ ?_ hα
    rw [Edge.map_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp]
    exact (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).symm
  exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv a)) α
    (SSet.yonedaEquiv.apply_symm_apply _) (isEquivalenceEdge_of_forgetModObj C T a ha)

private abbrev moduleAction {C D : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (Gbar : (LModFunOfMonad C D T) _⦋0⦌) : (LModFun C D : SSet.{u}) _⦋0⦌ :=
  (pullback.fst (restrictFun C D)
    (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋0⦌) Gbar

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherAlgebra.Quasicategories
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open SSet.HomotopyCategory (mk homMk)
attribute [local instance] quasicategory_lModObjOfMonad

private theorem free_insertion_isIso {D : SSet.{u}} [D.Quasicategory]
    {w x y z : D _⦋0⦌} {a : Edge y x} {b : Edge y z} {c : Edge w z}
    {e d p : (Δ[1] : SSet.{u}) ⟶ D} {t : D _⦋0⦌}
    (ha : IsTriangle e (SSet.yonedaEquiv.symm a.edge) (SSet.const t))
    (hb : IsTriangle e (SSet.yonedaEquiv.symm b.edge) p)
    (hc : IsTriangle d (SSet.yonedaEquiv.symm c.edge) p)
    (hd : IsEquivalenceEdge d)
    (v : mk z ⟶ mk y) (hv : homMk b ≫ v = 𝟙 _) :
    IsIso (homMk c ≫ v ≫ homMk a) := by
  obtain ⟨x',y',z',e',a',t',he',ha',ht',_⟩ := ha.exists_edges
  have he : IsArrow e x y := by
    have haa := isArrow_edge a'
    rw [ha'] at haa
    have hae := isArrow_edge e'
    rw [he'] at hae
    have hte := isArrow_edge t'
    rw [ht'] at hte
    exact ⟨hae.1.trans (hte.1.symm.trans (((isArrow_const t).1.trans (isArrow_const t).2.symm).trans
      (hte.2.trans (haa.2.symm.trans (isArrow_edge a).2)))), hae.2.trans
        (haa.1.symm.trans (isArrow_edge a).1)⟩
  have hp := hb.isArrow_comp he (isArrow_edge b)
  have hd' : IsArrow d x w := by
    obtain ⟨_,_,_,d',c',p',hd',hc',hp',_⟩ := hc.exists_edges
    have h₁ := isArrow_edge d'
    have h₂ := isArrow_edge c'
    have h₃ := isArrow_edge p'
    rw [hd'] at h₁
    rw [hc'] at h₂
    rw [hp'] at h₃
    exact ⟨h₁.1.trans (h₃.1.symm.trans hp.1), h₁.2.trans (h₂.1.symm.trans (isArrow_edge c).1)⟩
  obtain ⟨d,rfl⟩ := hd'.exists_edge
  obtain ⟨e,rfl⟩ := he.exists_edge
  obtain ⟨p,rfl⟩ := hp.exists_edge
  rw [isEquivalenceEdge_edge_iff] at hd
  have h := insertion_isIso ha hb v hv
  rw [isTriangle_iff_homMk] at hc
  apply (isIso_comp_left_iff (homMk d) _).1
  rw [← Category.assoc, hc]
  exact h

private theorem pair_decomposition {C : SSet.{u}} (a : (Δ[1] : SSet.{u}) ⟶ (FObj C).obj objA)
    (m : (Δ[1] : SSet.{u}) ⟶ (FObj C).obj objM) :
    IsTriangle (collapsedPair a (SSet.const (m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
      (collapsedPair (SSet.const (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) m)
      (collapsedPair a m) := by
  let x := a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let y := m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have ha : IsTriangle a (SSet.const x) a := by
    obtain ⟨e, he⟩ := (show IsArrow a (a.app _ (stdSimplex.obj₀Equiv.symm 0)) x from
      ⟨rfl,rfl⟩).exists_edge
    rw [← he, ← yonedaEquiv_symm_id_edge]
    exact isTriangle_iff_nonempty_compStruct.2 ⟨Edge.CompStruct.compId e⟩
  have hm : IsTriangle (SSet.const y) m m := by
    obtain ⟨e, he⟩ := (show IsArrow m y (m.app _ (stdSimplex.obj₀Equiv.symm 1)) from
      ⟨rfl,rfl⟩).exists_edge
    rw [← he, ← yonedaEquiv_symm_id_edge]
    exact isTriangle_iff_nonempty_compStruct.2 ⟨Edge.CompStruct.idComp e⟩
  refine IsTriangle.map (F := (FObj C).map (collapseZero.app objM) ≫ projModule C)
    (f := assembledMap (X := objM) a (fun _ ↦ SSet.const y))
    (g := assembledMap (X := objM) (SSet.const x) (fun _ ↦ m))
    (h := assembledMap (X := objM) a (fun _ ↦ m)) ?_
  apply expandedTriangle
  · erw [assembledMap_algebra, assembledMap_algebra, assembledMap_algebra]
    exact ha
  · intro j
    erw [assembledMap_module, assembledMap_module, assembledMap_module]
    exact hm

private theorem moduleEvaluated_algebra_identity {C : SSet.{u}}
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (y : (LModObjOfMonad C T) _⦋0⦌) :
    (projAlgebra C).app (op ⦋0⦌) ((moduleEvaluated y objA).app (op ⦋0⦌) (overId objA)) =
      monadEndoVertex C T := by
  have h := freeModUnitEdge_one C T
  rw [← moduleEvaluated_unit y] at h
  have he : stdSimplex.δ 0 ≫ tailEdge (assocToLM.map assocUnitMor.{u}) = SSet.const (overId objA) :=
    δ_zero_nerveEdge' _
  erw [← Category.assoc, he, SSet.const_comp] at h
  exact SSet.yonedaEquiv_const _ |>.symm.trans
    ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _))

section
variable {C : SSet.{u}} [C.Quasicategory] {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    {y : (LModObjOfMonad C T) _⦋0⦌} {I : Type u} [SmallCategory I] {U : LMObj.{u} ⥤ I}
    (R : SliceExtension y U) (i : U.obj objM ⟶ U.obj E₀)

omit [C.Quasicategory] in
private theorem insertion_endpoint {X : LMObj.{u}} (f : E₀ ⟶ X) :
    (tailEdge (i ≫ U.map f) ≫ R.value X).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (moduleEvaluated y X).app (op ⦋0⦌) (overId X) := by
  rw [← R.restrict]
  refine congrArg ((R.value X).app (op ⦋0⦌)) ?_
  apply ComposableArrows.ext₀
  change Over.mk (𝟙 (U.obj X)) = Over.mk (U.map (𝟙 X))
  rw [U.map_id]

private abbrev insertionAlgebra :=
  tailEdge (i ≫ U.map (algebraLeg objM)) ≫ R.value objA

private theorem insertion_pair (ha : IsEquivalenceEdge (insertionAlgebra R i)) :
    ∃ (x : C _⦋0⦌) (g : Edge x ((forgetModObj C T).app (op ⦋0⦌) y))
        (d : (Δ[1] : SSet.{u}) ⟶ C), IsEquivalenceEdge d ∧
      IsTriangle d (SSet.yonedaEquiv.symm ((g.map (freeModObj C T)).map (forgetModObj C T)).edge)
        (projectedUnitBase R i) := by
  let j : ModuleSlot objM.{u} := ⟨⟨0⟩, rfl⟩
  let a := insertionAlgebra R i
  let m := tailEdge (i ≫ U.map (moduleLeg objM j)) ≫ R.value objM
  let w := m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let x := (projModule C).app (op ⦋0⦌) w
  have hm : IsArrow (m ≫ projModule C) x ((forgetModObj C T).app (op ⦋0⦌) y) :=
    ⟨rfl,(congrArg ((projModule C).app (op ⦋0⦌)) (insertion_endpoint R i (moduleLeg objM j))).trans
      (moduleEvaluated_identity y)⟩
  obtain ⟨g,hg⟩ := hm.exists_edge
  have hp : projectedUnitBase R i = collapsedPair a m := by
    have he : (fun j ↦ tailEdge (i ≫ U.map (moduleLeg objM j)) ≫ R.value objM) =
        (fun _ ↦ m) := by
      funext k
      rw [show k = j from Subtype.ext (Subsingleton.elim _ _)]
    unfold projectedUnitBase projectedUnit
    erw [he]
    rfl
  refine ⟨x,g,collapsedPair a (SSet.const w),?_,?_⟩
  · rw [collapsedPair_const_module _ _ x (SSet.const_comp _ _), Category.assoc]
    have := quasicategory_fObj C objA
    obtain ⟨e,he⟩ := (extendsIso_iff _).1 ha
    refine (extendsIso_iff _).2 ⟨e ≫ projAlgebra C ≫ evalAtVertex x C, ?_⟩
    rw [← Category.assoc, he]
  · let z := a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    have hz : (SSet.const z : (Δ[1] : SSet.{u}) ⟶ _) ≫ projAlgebra C =
        SSet.const (monadEndoVertex C T) := by
      rw [SSet.const_comp]
      exact congrArg SSet.const ((congrArg ((projAlgebra C).app (op ⦋0⦌))
        (insertion_endpoint R i (algebraLeg objM))).trans (moduleEvaluated_algebra_identity y))
    have ht := pair_decomposition a m
    erw [collapsedPair_const_algebra _ _ _ hz] at ht
    rw [hp, Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      ← SSet.yonedaEquiv_symm_comp, hg, Category.assoc _ (freeModObj C T),
      freeModObj_comp_forgetModObj]
    exact ht

/-- If an insertion splits the augmentation and projects inertly onto the
algebra, its other projection presents the module as a free object. -/
private theorem free_of_insertion (hi : i ≫ U.map (collapseZero.app objM) = 𝟙 _)
    (ha : IsEquivalenceEdge (insertionAlgebra R i)) :
    essentialImageProperty (freeModObj C T) (mk y) := by
  obtain ⟨x,g,d,hd,ht⟩ := insertion_pair R i ha
  obtain ⟨β,hβ⟩ := exists_barInverse C T
  let b := homEdge (barToFree C T) y
  let a := homEdge (barAug C T) y
  let v := homMk (homEdge β y)
  let c := g.map (freeModObj C T)
  let P := forgetModObj C T
  obtain ⟨t,hs⟩ := insertion_augmentation R i hi
  have hb : IsTriangle (insertionBase R i) (SSet.yonedaEquiv.symm (b.map P).edge)
      (projectedUnitBase R i) := by
    dsimp only [b,P]
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc,
      barToFree_component]
    exact (insertionComparison R i).map ((FObj C).map (collapseZero.app objM) ≫ projModule C)
  have hsa : IsTriangle (insertionBase R i) (SSet.yonedaEquiv.symm (a.map P).edge)
      (SSet.const t) := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact hs
  have hv : homMk (b.map P) ≫ (mapHomotopyCategory P).map v = 𝟙 _ := by
    have h := congrArg (mapHomotopyCategory P).map (hβ y)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h
  have h := free_insertion_isIso (c := c.map P) hsa hb ht hd _ hv
  obtain ⟨e,he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (homMk c ≫ v ≫ homMk a)
  have hi : IsIso (homMk (e.map P)) := by
    change IsIso ((mapHomotopyCategory P).map (homMk e))
    erw [he, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact h
  have he' : IsIso (homMk e) := isIso_free_comparison (T := T) e hi
  let E := asIso (homMk e)
  exact ⟨mk x, ⟨E⟩⟩
end

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherAlgebra.Quasicategories
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (mk homMk)
attribute [local instance] quasicategory_lModObjOfMonad

/-- Select a section of an operator by choosing one input of matching color
over each output. If the choice covers an inert projection, the composite
with that projection is inert. -/
private theorem selectSlots {X Y Z : LMObj.{u}} (p : X ⟶ Y) (g : X ⟶ Z)
    (s : Slot Y → Slot X) (hs : ∀ j, p.1.1.1.toFun (some (s j)) = some j)
    (hc : ∀ j, X.isModule (s j) = Y.isModule j)
    (hm : ∀ i, X.isModule i = true → ∃ j, s j = i)
    (hg : HASpec.BarrBeck.inert g.1.1.1)
    (he : ∀ z, ∃ j, g.1.1.1.toFun (some (s j)) = some z) :
    ∃ i : Y ⟶ X, i ≫ p = 𝟙 _ ∧ HASpec.BarrBeck.inert (i ≫ g).1.1.1 := by
  classical
  have hinj : Function.Injective s := by
    intro j k h
    exact Option.some.inj ((hs j).symm.trans ((congrArg (fun x ↦ p.1.1.1.toFun (some x)) h).trans
      (hs k)))
  let f : Y.base ⟶ X.base := ⟨Option.map s, rfl⟩
  let b (i : Slot X) := if h : ∃ j, s j = i then [h.choose] else []
  have hb (i : Slot X) (j : Slot Y) : j ∈ b i ↔ f.toFun (some j) = some i := by
    change j ∈ b i ↔ some (s j) = some i
    rw [Option.some.injEq]
    dsimp only [b]
    split
    next h =>
      rw [List.mem_singleton]
      exact ⟨fun e ↦ (congrArg s e).trans h.choose_spec, fun e ↦ hinj (e.trans h.choose_spec.symm)⟩
    next h => simp [show s j ≠ i from fun e ↦ h ⟨j,e⟩]
  let i : Y ⟶ X := ⟨⟨(f,b),fun i ↦ by dsimp only [b]; split <;> simp,hb⟩,by
    intro j k hj h
    have hk : s j = k := Option.some.inj h
    exact hk ▸ (hc j).trans hj,by
    intro k hk
    obtain ⟨j,hj⟩ := hm k hk
    have h : ∃ j, s j = k := ⟨j,hj⟩
    refine ⟨[],h.choose,(by dsimp only [b]; rw [dite_eq_left h]; rfl),(fun _ e ↦ by cases e),?_⟩
    rw [← hc, h.choose_spec, hk]⟩
  refine ⟨i, ?_, ?_⟩
  · apply lmHom_ext_fibers
    intro j
    apply List.perm_singleton.1
    rw [List.perm_ext_iff_of_nodup ((i ≫ p).1.2.1 j) (List.nodup_singleton j)]
    intro k
    rw [(i ≫ p).1.2.2, List.mem_singleton]
    change p.1.1.1.toFun (some (s k)) = some j ↔ k = j
    rw [hs, Option.some.injEq]
  · intro z
    obtain ⟨j,hj⟩ := he z
    refine ⟨some j,hj,?_⟩
    rintro (_ | k) hk
    · change g.1.1.1.toFun none = some z at hk
      rw [g.1.1.1.map_point] at hk
      contradiction
    · exact congrArg some (hinj (Option.some.inj ((hg z).unique (show
        g.1.1.1.toFun (some (s k)) = some z from hk) hj)))

private def atLevel (n : ℕ) {X : LMObj.{u}} (q : BarIdx (n+1) X) :
    Slot ((expandLevel n).obj X) :=
  ⟨(barDecode (n+1) X).symm q⟩

private theorem atLevel_color (n : ℕ) {X : LMObj.{u}} (q : BarIdx (n+1) X) :
    ((expandLevel n).obj X).isModule (atLevel n q) =
      (X.isModule ⟨q.1.1⟩ && decide (q.1.2 = Fin.last (n+1))) := by
  let r := barDecode (n+1) X ((barDecode (n+1) X).symm q)
  change (X.isModule ⟨r.1.1⟩ && decide (r.1.2 = Fin.last (n+1))) = _
  rw [show r = q from Equiv.apply_symm_apply _ _]

private theorem atLevel_map (n : ℕ) {X Y : LMObj.{u}} (f : X ⟶ Y)
    (q : BarIdx (n+1) X) (r : BarIdx (n+1) Y)
    (h : barIdxToFun (𝟙 (WithInitial.of ⦋n⦌ : AugmentedSimplexCategory)) f (some q) = some r) :
    ((expandLevel n).map f).1.1.1.toFun (some (atLevel n q)) = some (atLevel n r) := by
  change (barIdxToFun (𝟙 (WithInitial.of ⦋n⦌ : AugmentedSimplexCategory)) f
    (some (barDecode (n+1) X ((barDecode (n+1) X).symm q)))).map
      (fun a ↦ ULift.up ((barDecode (n+1) Y).symm a)) = _
  erw [Equiv.apply_symm_apply, h]
  rfl

private def levelSource (n : ℕ) (c : Fin (n+1+1)) : BarIdx (n+1) objM.{u} :=
  ⟨(0,c), fun h ↦ Bool.noConfusion (show true = false from h)⟩

private def levelTarget (n : ℕ) (c : Fin (n+1+1)) : BarIdx (n+1) E₀.{u} :=
  if c = 0 then ⟨((1 : Fin 2),Fin.last _), fun _ ↦ rfl⟩
  else ⟨((0 : Fin 2),c), fun h ↦ Bool.noConfusion (show true = false from h)⟩

private theorem levelTarget_collapse (n : ℕ) (c : Fin (n+1+1)) :
    ((expandLevel n).map (collapseZero.app objM.{u})).1.1.1.toFun
      (some (atLevel.{u} n (levelTarget.{u} n c))) = some (atLevel.{u} n (levelSource.{u} n c)) := by
  apply atLevel_map
  by_cases hc : c = 0
  · subst c
    rw [levelTarget, ite_eq_left rfl]
    rfl
  · rw [levelTarget, ite_eq_right hc]
    apply congrArg some
    apply Subtype.ext
    refine Prod.ext rfl ?_
    let a := (WithInitial.of ⦋n⦌ : AugmentedSimplexCategory)
    change cutPullback (augToNegInf.map (𝟙 a)).1 (augToNegInf.map (𝟙 a)).2 c = c
    erw [augToNegInf.map_id, cutPullback_id]

private theorem atLevel_surjective (n : ℕ) (X : LMObj.{u}) :
    Function.Surjective (atLevel.{u} n (X := X)) := by
  intro i
  exact ⟨barDecode _ X i.down, ULift.ext (Equiv.symm_apply_apply _ _)⟩

private theorem levelSource_surjective (n : ℕ) :
    Function.Surjective (fun c ↦ atLevel.{u} n (levelSource.{u} n c)) := by
  intro j
  obtain ⟨q,rfl⟩ := atLevel_surjective n objM.{u} j
  exact ⟨q.1.2, congrArg (atLevel n) (Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl))⟩

private theorem levelTarget_color (n : ℕ) (c : Fin (n+1+1)) :
    ((expandLevel n).obj E₀.{u}).isModule (atLevel.{u} n (levelTarget.{u} n c)) =
      ((expandLevel n).obj objM.{u}).isModule (atLevel.{u} n (levelSource.{u} n c)) := by
  erw [atLevel_color, atLevel_color]
  by_cases hc : c = 0
  · subst c
    have h : (0 : Fin (n+1+1)) ≠ Fin.last (n+1) := by simp
    rw [levelTarget, ite_eq_left rfl]
    change (false && _) = (true && decide ((0 : Fin (n+1+1)) = Fin.last (n+1)))
    simp [h]
  · rw [levelTarget, ite_eq_right hc]
    rfl

private theorem levelTarget_covers_module (n : ℕ) (i : Slot ((expandLevel n).obj E₀.{u}))
    (hi : ((expandLevel n).obj E₀.{u}).isModule i = true) :
    ∃ c, atLevel.{u} n (levelTarget.{u} n c) = i := by
  obtain ⟨q,rfl⟩ := atLevel_surjective n E₀.{u} i
  erw [atLevel_color, Bool.and_eq_true] at hi
  refine ⟨Fin.last _, congrArg (atLevel n) ?_⟩
  rw [levelTarget, ite_eq_right (show Fin.last (n+1) ≠ 0 by simp)]
  apply Subtype.ext
  refine Prod.ext ?_ (of_decide_eq_true hi.2).symm
  have hm := hi.1
  generalize q.1.1 = k at hm ⊢
  change Fin 2 at k
  fin_cases k
  · rfl
  · exact absurd hm (by decide)

private theorem levelTarget_algebra (n : ℕ) (z : Slot ((expandLevel n).obj objA.{u})) :
    ((expandLevel n).map (algebraLeg objM.{u})).1.1.1.toFun
      (some (atLevel.{u} n (levelTarget.{u} n 0))) = some z := by
  obtain ⟨q,rfl⟩ := atLevel_surjective n objA z
  apply atLevel_map
  have ha : (algebraLeg objM.{u}).1.1.1.toFun (some ⟨(1 : Fin 2)⟩) = some ⟨(0 : Fin 1)⟩ :=
    ((algebraLeg objM.{u}).1.2.2 ⟨(0 : Fin 1)⟩ _).1 (List.mem_singleton_self _)
  rw [levelTarget, ite_eq_left rfl]
  dsimp only [barIdxToFun]
  erw [ha]
  apply congrArg some
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (q.2 rfl).symm

/-- Keep the first algebra input in the outer slot and insert the empty
operation in the first position of the remaining word. -/
private theorem bar_insertion (n : ℕ) :
    ∃ i : (expandLevel n).obj objM.{u} ⟶ (expandLevel n).obj E₀.{u},
      i ≫ (expandLevel n).map (collapseZero.app objM.{u}) = 𝟙 _ ∧
      HASpec.BarrBeck.inert (i ≫ (expandLevel n).map (algebraLeg objM.{u})).1.1.1 := by
  let c (j : Slot ((expandLevel n).obj objM.{u})) := (barDecode (n+1) objM.{u} j.down).1.2
  have hc (k) : c (atLevel.{u} n (levelSource.{u} n k)) = k := by
    change (barDecode (n+1) objM.{u} ((barDecode (n+1) objM.{u}).symm (levelSource.{u} n k))).1.2 = _
    rw [Equiv.apply_symm_apply]
    rfl
  apply selectSlots _ _ (fun j ↦ atLevel.{u} n (levelTarget.{u} n (c j)))
  · intro j
    obtain ⟨k,rfl⟩ := levelSource_surjective n j
    rw [hc]
    exact levelTarget_collapse n k
  · intro j
    obtain ⟨k,rfl⟩ := levelSource_surjective n j
    rw [hc]
    exact levelTarget_color n k
  · intro i hi
    obtain ⟨k,hk⟩ := levelTarget_covers_module n i hi
    exact ⟨atLevel.{u} n (levelSource.{u} n k),by rw [hc]; exact hk⟩
  · exact barOp_map_id_isInert (augObj n) (algebraLeg objM.{u}) (algebraLeg_inert objM.{u})
  · intro z
    refine ⟨atLevel.{u} n (levelSource.{u} n 0),?_⟩
    rw [hc]
    exact levelTarget_algebra n z

section
variable {C : SSet.{u}} [C.Quasicategory] {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (M : (LModObjOfMonad C T) _⦋0⦌) (n : ℕ)

private def barLevelExtension :
    SliceExtension ((barLevel C T n).app (op ⦋0⦌) M) (expandLevel n) where
  value X := moduleEvaluated M ((expandLevel n).obj X) ≫ (FObj C).map ((collapseLevel n).app X)
  natural {X Y} f := by
    rw [← Category.assoc, moduleEvaluated_map, Category.assoc, Category.assoc,
      ← (FObj C).map_comp, ← (FObj C).map_comp]
    exact congrArg (moduleEvaluated M ((expandLevel n).obj X) ≫ ·)
      (congrArg (FObj C).map ((collapseLevel n).naturality f))
  restrict X := by
    let F := barLevel C T n
    have h : moduleSection F = sectionPre (tautologicalSection C T) F := by
      rw [tautologicalSection, ← moduleSection_pre, Category.comp_id]
    have hu : moduleEvaluated (F.app (op ⦋0⦌) M) X = lift (𝟙 _) (SSet.const M) ≫
        (sliceSectionEquiv (LModObjOfMonad C T) (FObj C) (moduleSection F)).app X := by
      rw [h, sliceSection_pre]
      dsimp only [moduleEvaluated, moduleSlice]
      have hpre : lift (𝟙 (nerve (Over X))) (SSet.const M) ≫ (nerve (Over X) ◁ F) =
          lift (𝟙 _) (SSet.const (F.app (op ⦋0⦌) M)) := by
        rw [lift_whiskerLeft, SSet.const_comp]
      exact (congrArg (· ≫ _) hpre.symm).trans (Category.assoc _ _ _)
    rw [hu, moduleSlice_barLevel]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro v; rfl

private theorem barLevel_free :
    essentialImageProperty (freeModObj C T) (mk ((barLevel C T n).app (op ⦋0⦌) M)) := by
  obtain ⟨i,hi,ha⟩ := bar_insertion.{u} n
  apply free_of_insertion (barLevelExtension M n) i hi
  let f := i ≫ (expandLevel n).map (algebraLeg objM)
  have h : IsEquivalenceEdge (tailEdge f ≫ moduleEvaluated M ((expandLevel n).obj objA)) :=
    moduleEvaluated_inert M (tailArrow f) ha
  have := quasicategory_fObj C ((expandLevel n).obj objA)
  have := quasicategory_fObj C objA
  obtain ⟨e,he⟩ := (extendsIso_iff _).1 h
  refine (extendsIso_iff _).2 ⟨e ≫ (FObj C).map ((collapseLevel n).app objA),?_⟩
  rw [← Category.assoc, he]
  exact Category.assoc _ _ _
end

/-- Every term of the resolution is a free module up to equivalence. -/
private theorem barSimplicial_free (C : SSet.{u}) [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (M : (LModObjOfMonad C T) _⦋0⦌)
    (k : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    essentialImageProperty (freeModObj C T) (mk ((barSimplicial C T M).app (op ⦋0⦌) k)) := by
  let x := (nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) k
  let n := (AsSmall.down.obj (x.obj 0).unop).len
  have h : simplicialObjectAugmentationInclusion.app (op ⦋0⦌) k =
      augOpVertex (augObj n) := by
    rw [simplicialObjectAugmentationInclusion_eq]
    apply ComposableArrows.ext₀
    rfl
  have hM : (barSimplicial C T M).app (op ⦋0⦌) k = (barLevel C T n).app (op ⦋0⦌) M := by
    change (barFamily C T).app (op ⦋0⦌)
      (simplicialObjectAugmentationInclusion.app (op ⦋0⦌) k,
        (SSet.const M : augmentedSimplicialObjectIndex.{u} ⟶ _).app (op ⦋0⦌)
          (simplicialObjectAugmentationInclusion.app (op ⦋0⦌) k)) =
      (barFamily C T).app (op ⦋0⦌) ((SSet.const (augOpVertex (augObj n)) :
        LModObjOfMonad C T ⟶ _).app (op ⦋0⦌) M,M)
    simp [h]
  rw [hM]
  exact barLevel_free M n

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk homMk)
local notation "H" => functorHomotopyObj

private theorem actOnFun_functors {C D : SSet.{u}} (T : C ⟶ C) (g : D ⟶ C) :
    actOnFun (SSet.functionSpaceVertexEquiv C C T) (SSet.functionSpaceVertexEquiv D C g) =
      SSet.functionSpaceVertexEquiv D C (g ≫ T) := by
  rw [← pre_actOnFun_vertex, Equiv.symm_apply_apply, SSet.functionSpaceVertexEquiv_pre]

private abbrev actionClass {C D : SSet.{u}} {T : C ⟶ C} {g G : D ⟶ C}
    (e : Edge (actOnFun (SSet.functionSpaceVertexEquiv C C T)
      (SSet.functionSpaceVertexEquiv D C g)) (SSet.functionSpaceVertexEquiv D C G)) :
    H (g ≫ T) ⟶ H G :=
  eqToHom (congrArg mk (actOnFun_functors T g).symm) ≫ homMk e

set_option backward.isDefEq.respectTransparency false in
private theorem classifying_bijective {C D : SSet.{u}} [C.Quasicategory]
    {T : C ⟶ C} {g G : D ⟶ C}
    (e : Edge (actOnFun (SSet.functionSpaceVertexEquiv C C T)
      (SSet.functionSpaceVertexEquiv D C g)) (SSet.functionSpaceVertexEquiv D C G))
    (h : isClassifyingEndomorphism _ _ _ e) (U : C ⟶ C) :
    Function.Bijective (fun φ : H U ⟶ H T ↦ natTransWhiskerLeft g rfl rfl φ ≫ actionClass e) := by
  have hu := h U
  dsimp only at hu
  let g' := (SSet.functionSpaceVertexEquiv D C).symm (SSet.functionSpaceVertexEquiv D C g)
  have h₀ := bijective_whiskerLeft_comp_of_classifying g' U T G _
    (pre_actOnFun_vertex (SSet.functionSpaceVertexEquiv C C T)
      (SSet.functionSpaceVertexEquiv D C g)) e hu
  generalize_proofs ha hb hc at h₀
  have hg : g' = g := Equiv.symm_apply_apply _ _
  revert ha hb hc
  rw [hg]
  intro ha hb hc h₀
  exact h₀

section
variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} {η : AdjunctionUnitTransformation F G}
    (hη : η.IsUnit) {T : C ⟶ C}

private abbrev transposeAction (η : AdjunctionUnitTransformation F G)
    (A : H (G ≫ T) ⟶ H G) : H T ⟶ H (F ≫ G) :=
  natTransWhiskerRight T (Category.id_comp T) (Category.assoc F G T) (natTransHom η) ≫
    natTransWhiskerLeft F rfl rfl A

private abbrev counitAction (hη : η.IsUnit) : H (G ≫ F ≫ G) ⟶ H G :=
  natTransWhiskerRight G (Category.assoc G F G) (Category.id_comp G) hη.counit

include hη in
private theorem evaluate_transpose (A : H (G ≫ T) ⟶ H G) :
    natTransWhiskerLeft G rfl rfl (transposeAction η A) ≫ counitAction hη = A := by
  have he := natTransWhisker_exchange (a := G ≫ F) (a' := 𝟙 D)
    (k := G ≫ T) (k' := G) (Category.assoc G F (G ≫ T)) (Category.id_comp (G ≫ T))
    (Category.assoc G F G) (Category.id_comp G) hη.counit A
  rw [natTransWhiskerLeft_id_functor, natTransWhiskerLeft_comp_functor G F rfl rfl rfl rfl] at he
  rw [transposeAction, natTransWhiskerLeft_comp G rfl rfl rfl, Category.assoc, counitAction,
    ← he, ← Category.assoc]
  have ht := congrArg (natTransWhiskerRight T rfl rfl) hη.right_triangle
  rw [natTransWhiskerRight_id, natTransWhiskerRight_comp T rfl (Category.assoc _ _ _) rfl,
    natTransWhiskerRight_natTransWhiskerLeft G T _ _ (Category.id_comp T) (Category.assoc F G T)
      _ _ rfl (by simp),
    ← natTransWhiskerRight_comp_functor G T _ _ _ _ (Category.assoc G F (G ≫ T))
      (Category.id_comp _)] at ht
  rw [ht, Category.id_comp]

include hη in
private theorem transpose_evaluate (φ : H T ⟶ H (F ≫ G)) :
    transposeAction η (natTransWhiskerLeft G rfl rfl φ ≫ counitAction hη) = φ := by
  have he := natTransWhisker_exchange (a := 𝟙 C) (a' := F ≫ G)
    (k := T) (k' := F ≫ G) (Category.id_comp T) (Category.assoc F G T)
    (Category.id_comp _) (Category.assoc F G _) (natTransHom η) φ
  rw [natTransWhiskerLeft_id_functor, natTransWhiskerLeft_comp_functor F G rfl rfl rfl rfl] at he
  rw [transposeAction, natTransWhiskerLeft_comp F rfl rfl rfl, ← Category.assoc, he,
    Category.assoc, counitAction]
  have ht := congrArg (natTransWhiskerRight G rfl rfl) hη.left_triangle
  rw [natTransWhiskerRight_id, natTransWhiskerRight_comp G rfl (Category.assoc _ _ _) rfl,
    natTransWhiskerRight_natTransWhiskerLeft F G _ _ (Category.assoc _ _ _) (Category.id_comp G)
      _ _ rfl rfl,
    ← natTransWhiskerRight_comp_functor F G _ _ _ _ (Category.id_comp _) (Category.assoc F G _)] at ht
  rw [ht, Category.comp_id]
end

section
variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} {η : AdjunctionUnitTransformation F G}
    (hη : η.IsUnit) {T : C ⟶ C}

include hη in
private theorem isIso_transposeAction (A : H (G ≫ T) ⟶ H G)
    (hA : ∀ U : C ⟶ C, Function.Bijective (fun φ : H U ⟶ H T ↦
      natTransWhiskerLeft G rfl rfl φ ≫ A)) :
    IsIso (transposeAction η A) := by
  obtain ⟨ψ,hψ⟩ := (hA (F ≫ G)).2 (counitAction hη)
  let φ := transposeAction η A
  beta_reduce at hψ
  have hφ : natTransWhiskerLeft G rfl rfl φ ≫ counitAction hη = A := evaluate_transpose hη A
  refine ⟨ψ, ?_, ?_⟩
  · apply (hA T).1
    beta_reduce
    rw [natTransWhiskerLeft_comp G rfl rfl rfl, Category.assoc, hψ, hφ, natTransWhiskerLeft_id,
      Category.id_comp]
  · have hh : natTransWhiskerLeft G rfl rfl (ψ ≫ φ) ≫ counitAction hη = counitAction hη := by
      rw [natTransWhiskerLeft_comp G rfl rfl rfl, Category.assoc, hφ, hψ]
    calc
      ψ ≫ φ = transposeAction η (counitAction hη) := by
        rw [← transpose_evaluate hη (ψ ≫ φ), hh]
      _ = 𝟙 _ := by
        have h := transpose_evaluate hη (𝟙 (H (F ≫ G)))
        rw [natTransWhiskerLeft_id, Category.id_comp] at h
        exact h

include hη in
private theorem isIso_classifying_mate {g : D ⟶ C}
    (e : Edge (actOnFun (SSet.functionSpaceVertexEquiv C C T)
      (SSet.functionSpaceVertexEquiv D C g)) (SSet.functionSpaceVertexEquiv D C G))
    (h : isClassifyingEndomorphism _ _ _ e)
    (d : H G ⟶ H g) [IsIso d] :
    IsIso (transposeAction η (natTransWhiskerRight T rfl rfl d ≫ actionClass e)) := by
  apply isIso_transposeAction hη
  intro U
  let b := natTransWhiskerRight U rfl rfl d
  have : IsIso b := by
    apply (isIso_iff_isIso_natTransComponent _).2
    intro x
    unfold b
    rw [natTransComponent_whiskerRight]
    have : IsIso (natTransComponent d x) := (isIso_iff_isIso_natTransComponent d).1 (by infer_instance) x
    exact CategoryTheory.Functor.map_isIso _ _
  let u := fun φ : H (g ≫ U) ⟶ H G ↦ b ≫ φ
  have hu : Function.Bijective u := by
    have h₁ : u = (Iso.homCongr (asIso b).symm (Iso.refl (H G))) := by
      funext w
      change b ≫ w = b ≫ w ≫ 𝟙 _
      rw [Category.comp_id]
    rw [h₁]
    exact Equiv.bijective _
  have hb := hu.comp (classifying_bijective e h U)
  refine Eq.mp (congrArg Function.Bijective (funext ?_)) hb
  intro φ
  dsimp only [Function.comp_apply,u,b]
  rw [← Category.assoc, natTransWhisker_exchange rfl rfl rfl rfl d φ, Category.assoc]
end

set_option backward.isDefEq.respectTransparency false in
/-- The classifying action, transported along the comparison of underlying
functors, has invertible adjoint at each generator. -/
private theorem isIso_classifying_component {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G g : D ⟶ C} {η : AdjunctionUnitTransformation F G}
    (hη : η.IsUnit) {T : C ⟶ C}
    (e : Edge (actOnFun (SSet.functionSpaceVertexEquiv C C T)
      (SSet.functionSpaceVertexEquiv D C g)) (SSet.functionSpaceVertexEquiv D C G))
    (h : isClassifyingEndomorphism _ _ _ e)
    (d : H G ⟶ H g) [IsIso d] (c : C _⦋0⦌) :
    IsIso ((mapHomotopyCategory T).map (homMk (η.component c)) ≫
      (mapHomotopyCategory T).map (natTransComponent d (F.app (op ⦋0⦌) c)) ≫
      natTransComponent (actionClass e) (F.app (op ⦋0⦌) c)) := by
  have hi := (isIso_iff_isIso_natTransComponent _).1 (isIso_classifying_mate hη e h d) c
  rw [transposeAction, natTransComponent_comp, natTransComponent_whiskerLeft,
    natTransComponent_comp, natTransComponent_whiskerRight,
    natTransComponent_whiskerRight, natTransComponent_natTransHom] at hi
  have he : SliceClassification.homEdge η c = η.component c := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    exact (SliceClassification.homEdge_yoneda η c).trans (η.component_yoneda c).symm
  erw [he] at hi
  exact hi

open HigherToposTheory.SliceClassification (homEdge)
attribute [local instance] quasicategory_lModObjOfMonad
section
variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} {F : C ⟶ D} {U : D ⟶ LModObjOfMonad C T}
    {η : AdjunctionUnitTransformation F (U ≫ forgetModObj C T)}
    {c : C _⦋0⦌} {y : (LModObjOfMonad C T) _⦋0⦌}
    (β : SSet.Homotopy (forgetModObj C T ≫ freeModObj C T) (barZero C T))

private abbrev freeCounit (y : (LModObjOfMonad C T) _⦋0⦌) :=
  homMk (homEdge β y) ≫ homMk (homEdge (barAug C T) y)

omit [D.Quasicategory] in
private theorem freeCounit_naturality {y z : (LModObjOfMonad C T) _⦋0⦌} (e : Edge y z) :
    homMk ((e.map (forgetModObj C T)).map (freeModObj C T)) ≫ freeCounit β z =
      freeCounit β y ≫ homMk e := by
  have h := natTransComponent_naturality (natTransHom β ≫ natTransHom (barAug C T)) (homMk e)
  simp only [natTransComponent_comp, natTransComponent_natTransHom] at h
  exact h

omit [D.Quasicategory] in
/-- Identify the free comparison using naturality of the bar counit and
the triangle already checked on free modules. -/
private theorem free_comparison_of_counit
    (hβ : ∀ z, homMk (homEdge (barToFree C T) z) ≫ homMk (homEdge β z) = 𝟙 _)
    (α : Edge ((freeModObj C T).app (op ⦋0⦌) c) y)
    (v : Edge c ((forgetModObj C T).app (op ⦋0⦌) y))
    (hv : homMk ((freeModUnit C T).component c) ≫ homMk (α.map (forgetModObj C T)) = homMk v)
    (h : IsIso ((mapHomotopyCategory (forgetModObj C T)).map
      (homMk (v.map (freeModObj C T)) ≫ freeCounit β y))) :
    IsIso (homMk (α.map (forgetModObj C T))) := by
  let P := forgetModObj C T
  let L := freeModObj C T
  have e : homMk (v.map L) ≫ freeCounit β y =
      (homMk (((freeModUnit C T).component c).map L) ≫ freeCounit β (L.app (op ⦋0⦌) c)) ≫
        homMk α := by
    change (mapHomotopyCategory L).map (homMk v) ≫ _ = _
    erw [← hv, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
      mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, freeCounit_naturality]
    rfl
  have hi := insertion_test (freeExtension T c) freeInsertion freeInsertion_collapse
    ((((freeModUnit C T).component c).map L).map P) (freeInsertion_base T c) β (hβ _)
  erw [e, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  have aux {X Y Z : C.HomotopyCategory} {f : X ⟶ Y} {g : Y ⟶ Z}
      (hf : IsIso f) (hfg : IsIso (f ≫ g)) : IsIso g := IsIso.of_isIso_comp_left f g
  exact aux hi h
end

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherAlgebra.Quasicategories
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open SSet.HomotopyCategory (mk homMk)
attribute [local instance] quasicategory_lModObjOfMonad

/-- The binary word in the classifying action lists the algebra first.
The bar operator retains the original module slot first. -/
private def swapAction : objAM.{u} ⟶ E₀.{u} :=
  slotProjection (X := objAM.{u}) (Y := E₀)
    (fun i ↦ ⟨Fin.rev (i.down : Fin 2)⟩)
    (fun i j h ↦ ULift.ext (Fin.rev_injective (congrArg ULift.down h)))
    (by rintro ⟨i⟩; change Fin 2 at i; fin_cases i <;> rfl)

private theorem swapAction_algebra :
    swapAction.{u} ≫ algebraLeg objM = ρA := by
  apply lmHom_ext_fibers
  rintro ⟨i⟩
  change Fin 1 at i
  fin_cases i
  rfl

private theorem swapAction_module (j : ModuleSlot objM.{u}) :
    swapAction.{u} ≫ moduleLeg objM j = ρM := by
  have hj : j = ⟨⟨0⟩, rfl⟩ := Subtype.ext (Subsingleton.elim _ _)
  subst j
  apply lmHom_ext_fibers
  rintro ⟨i⟩
  change Fin 1 at i
  fin_cases i
  rfl

private theorem swapAction_collapse :
    swapAction.{u} ≫ collapseZero.app objM = actMor := by
  apply lmHom_ext_fibers
  rintro ⟨i⟩
  change Fin 1 at i
  fin_cases i
  rfl

section
variable {C : SSet.{u}} [C.Quasicategory] {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (y : (LModObjOfMonad C T) _⦋0⦌)

private abbrev algebraCoordinate := tailEdge ρA ≫ moduleEvaluated y objA
private abbrev moduleCoordinate := tailEdge ρM ≫ moduleEvaluated y objM
private abbrev actionCoordinate := tailEdge actMor ≫ moduleEvaluated y objM ≫ projModule C
private abbrev swappedCoordinate := tailEdge swapAction ≫ moduleEvaluated y E₀
private abbrev swappedBase :=
  swappedCoordinate y ≫ (FObj C).map (collapseZero.app objM) ≫ projModule C

omit [C.Quasicategory] in
private theorem swapAction_triangle {X : LMObj.{u}} (f : E₀ ⟶ X) :
    IsTriangle (swappedCoordinate y ≫ (FObj C).map f)
      (tailEdge f ≫ moduleEvaluated y X)
      (tailEdge (swapAction ≫ f) ≫ moduleEvaluated y X) := by
  have h := (tailEdge_triangle swapAction f).map (moduleEvaluated y X)
  have hw : (tailEdge swapAction ≫ nerveMap (Over.map f)) ≫ moduleEvaluated y X =
      swappedCoordinate y ≫ (FObj C).map f :=
    (Category.assoc _ _ _).trans ((congrArg (tailEdge swapAction ≫ ·)
      (moduleEvaluated_map y f)).trans (Category.assoc _ _ _).symm)
  rw [hw] at h
  exact h

private theorem swapAction_augmentation :
    IsTriangle (swappedBase y)
      (SSet.yonedaEquiv.symm ((homEdge (barAug C T) y).map (forgetModObj C T)).edge)
      (actionCoordinate y) := by
  have h := (swapAction_triangle y (collapseZero.app objM)).map (projModule C)
  erw [swapAction_collapse, Category.assoc, Category.assoc, Category.assoc] at h
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, barAug_component]
  exact h

private theorem swapAction_comparison :
    IsTriangle (swappedBase y)
      (SSet.yonedaEquiv.symm ((homEdge (barToFree C T) y).map (forgetModObj C T)).edge)
      (collapsedPair (algebraCoordinate y) (moduleCoordinate y)) := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc, barToFree_component]
  refine IsTriangle.map (F := (FObj C).map (collapseZero.app objM) ≫ projModule C)
    (f := swappedCoordinate y) (g := expandedComparisonEdge y objM)
    (h := assembledMap (X := objM) (algebraCoordinate y) (fun _ ↦ moduleCoordinate y)) ?_
  apply expandedTriangle
  · erw [expandedComparison_algebra_tail, assembledMap_algebra]
    have h := swapAction_triangle y (algebraLeg objM)
    erw [swapAction_algebra] at h
    exact h
  · intro j
    erw [expandedComparison_module_tail, assembledMap_module]
    have h := swapAction_triangle y (moduleLeg objM j)
    erw [swapAction_module] at h
    exact h
end

private theorem comparison_triangle_eq {D : SSet.{u}} [D.Quasicategory]
    {x y z w : D _⦋0⦌} {a : Edge y x} {b : Edge y z} {c : Edge w x}
    {q p : (Δ[1] : SSet.{u}) ⟶ D}
    (ha : IsTriangle q (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm c.edge))
    (hb : IsTriangle q (SSet.yonedaEquiv.symm b.edge) p)
    {v : D _⦋0⦌} {d : Edge w v} {e : Edge v z}
    (hp : IsTriangle (SSet.yonedaEquiv.symm d.edge) (SSet.yonedaEquiv.symm e.edge) p)
    (s : mk z ⟶ mk y) (hs : homMk b ≫ s = 𝟙 _) :
    homMk d ≫ homMk e ≫ s ≫ homMk a = homMk c := by
  have hq : IsArrow q w y := by
    obtain ⟨_,_,_,q',a',c',hq',ha',hc',_⟩ := ha.exists_edges
    have h₁ := isArrow_edge q'
    have h₂ := isArrow_edge a'
    have h₃ := isArrow_edge c'
    rw [hq'] at h₁
    rw [ha'] at h₂
    rw [hc'] at h₃
    exact ⟨h₁.1.trans (h₃.1.symm.trans (isArrow_edge c).1),
      h₁.2.trans (h₂.1.symm.trans (isArrow_edge a).1)⟩
  obtain ⟨q,rfl⟩ := hq.exists_edge
  obtain ⟨p,rfl⟩ := (hp.isArrow_comp (isArrow_edge d) (isArrow_edge e)).exists_edge
  rw [isTriangle_iff_homMk] at ha hb hp
  rw [← Category.assoc, hp, ← hb, Category.assoc, ← Category.assoc (homMk b), hs, Category.id_comp, ha]

private theorem comparison_cancel {C : SSet.{u}} [C.Quasicategory] {S T : C ⟶ C}
    (a : functorHomotopyObj S ⟶ functorHomotopyObj T) [IsIso a]
    {c x y : C _⦋0⦌} (m : mk x ⟶ mk y) (v : mk y ⟶ mk x) (hv : v ≫ m = 𝟙 _)
    (u : mk c ⟶ mk y) (e : mk (S.app (op ⦋0⦌) x) ⟶ mk y)
    (b : mk (T.app (op ⦋0⦌) y) ⟶ mk y)
    (he : natTransComponent a x ≫ (mapHomotopyCategory T).map m ≫ b = e)
    (h : IsIso ((mapHomotopyCategory S).map u ≫ (mapHomotopyCategory S).map v ≫ e)) :
    IsIso ((mapHomotopyCategory T).map u ≫ b) := by
  have := (isIso_iff_isIso_natTransComponent a).1 (by infer_instance) c
  erw [← he, ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    natTransComponent_naturality, Category.assoc, ← Category.assoc _ _ b,
    ← CategoryTheory.Functor.map_comp, Category.assoc u, hv, Category.comp_id] at h
  exact (isIso_comp_left_iff (natTransComponent a c) _).1 h

private theorem functorEdge_component {K C : SSet.{u}} {f g : K ⟶ C}
    (e : Edge (SSet.functionSpaceVertexEquiv K C f) (SSet.functionSpaceVertexEquiv K C g))
    (z : K _⦋0⦌) :
    ∃ a : Edge (f.app (op ⦋0⦌) z) (g.app (op ⦋0⦌) z),
      SSet.yonedaEquiv.symm e.edge ≫ evalAtVertex z C = SSet.yonedaEquiv.symm a.edge ∧
        natTransComponent (f := f) (g := g) (homMk e) z = homMk a := by
  have he := (isArrow_edge e).map (evalAtVertex z C)
  erw [evalAtVertex_functionSpaceVertexEquiv, evalAtVertex_functionSpaceVertexEquiv] at he
  obtain ⟨a,ha⟩ := he.exists_edge
  refine ⟨a,ha.symm,?_⟩
  have h := natTransComponent_of_edge (f := f) e rfl z a ha.symm
  rw [eqToHom_refl, Category.id_comp] at h
  exact h

section
variable {C : SSet.{u}} [C.Quasicategory] {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    {y : (LModObjOfMonad C T) _⦋0⦌} {x c : C _⦋0⦌}

private theorem pair_components {S : C ⟶ C}
    (a : Edge (SSet.functionSpaceVertexEquiv C C S)
      (SSet.functionSpaceVertexEquiv C C (freeModObj C T ≫ forgetModObj C T)))
    (m : Edge x ((forgetModObj C T).app (op ⦋0⦌) y))
    (ha : algebraCoordinate y ≫ projAlgebra C = SSet.yonedaEquiv.symm a.edge)
    (hm : moduleCoordinate y ≫ projModule C = SSet.yonedaEquiv.symm m.edge)
    (d : Edge (S.app (op ⦋0⦌) x) ((freeModObj C T ≫ forgetModObj C T).app (op ⦋0⦌) x))
    (hd : SSet.yonedaEquiv.symm a.edge ≫ evalAtVertex x C = SSet.yonedaEquiv.symm d.edge) :
    IsTriangle (SSet.yonedaEquiv.symm d.edge)
      (SSet.yonedaEquiv.symm (m.map (freeModObj C T ≫ forgetModObj C T)).edge)
      (collapsedPair (algebraCoordinate y) (moduleCoordinate y)) := by
  have hm₀ : (SSet.const ((moduleCoordinate y).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
      (Δ[1] : SSet.{u}) ⟶ _) ≫ projModule C = SSet.const x := by
    have hs := isArrow_edge m
    rw [← hm] at hs
    rw [SSet.const_comp]
    exact congrArg SSet.const hs.1
  have ha₁ : (SSet.const ((algebraCoordinate y).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :
      (Δ[1] : SSet.{u}) ⟶ _) ≫ projAlgebra C =
      SSet.const (SSet.functionSpaceVertexEquiv C C (freeModObj C T ≫ forgetModObj C T)) := by
    have hs := isArrow_edge a
    rw [← ha] at hs
    rw [SSet.const_comp]
    exact congrArg SSet.const hs.2
  have hp := pair_decomposition (algebraCoordinate y) (moduleCoordinate y)
  erw [collapsedPair_const_module _ _ _ hm₀, collapsedPair_const_algebra _ _ _ ha₁, ha, hd, hm,
    Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_comp] at hp
  exact hp

/-- Match the mate of the binary action with the underlying free comparison.
The two inert maps account for the chosen algebra and module coordinates. -/
private theorem free_of_action_coordinates {S : C ⟶ C}
    (a : Edge (SSet.functionSpaceVertexEquiv C C S)
      (SSet.functionSpaceVertexEquiv C C (freeModObj C T ≫ forgetModObj C T)))
    [IsIso (homMk a)] (m : Edge x ((forgetModObj C T).app (op ⦋0⦌) y))
    (e : Edge (S.app (op ⦋0⦌) x) ((forgetModObj C T).app (op ⦋0⦌) y))
    (ha : algebraCoordinate y ≫ projAlgebra C = SSet.yonedaEquiv.symm a.edge)
    (hm : moduleCoordinate y ≫ projModule C = SSet.yonedaEquiv.symm m.edge)
    (he : actionCoordinate y = SSet.yonedaEquiv.symm e.edge)
    (v : mk ((forgetModObj C T).app (op ⦋0⦌) y) ⟶ mk x)
    (hv : v ≫ homMk m = 𝟙 _)
    (α : Edge ((freeModObj C T).app (op ⦋0⦌) c) y)
    (u : Edge c ((forgetModObj C T).app (op ⦋0⦌) y))
    (hu : homMk ((freeModUnit C T).component c) ≫ homMk (α.map (forgetModObj C T)) = homMk u)
    (h : IsIso ((mapHomotopyCategory S).map (homMk u) ≫
      (mapHomotopyCategory S).map v ≫ homMk e)) :
    IsIso (homMk (α.map (forgetModObj C T))) := by
  obtain ⟨β,hβ⟩ := exists_barInverse C T
  apply free_comparison_of_counit β hβ α u hu
  let P := forgetModObj C T
  let L := freeModObj C T
  obtain ⟨d,hd,hd'⟩ := functorEdge_component a x
  have hp := pair_components a m ha hm d hd
  have h₁ := swapAction_augmentation y
  rw [he] at h₁
  have h₂ := swapAction_comparison y
  have hb := congrArg (mapHomotopyCategory P).map (hβ y)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hb
  have hy := comparison_triangle_eq h₁ h₂ hp _ hb
  rw [← hd'] at hy
  erw [CategoryTheory.Functor.map_comp]
  refine comparison_cancel (T := L ≫ P) (S := S) (homMk a) (homMk m)
    v hv (homMk u) (homMk e) ((mapHomotopyCategory P).map (freeCounit β y)) ?_ h
  rw [freeCounit, CategoryTheory.Functor.map_comp]
  exact hy
end

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk homMk)
open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv)
attribute [local instance] quasicategory_lModObjOfMonad

section
variable {C D : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (Gbar : (LModFunOfMonad C D T) _⦋0⦌)
    {U : D ⟶ LModObjOfMonad C T} (hU : IsInducedModFunctor Gbar U)

private abbrev funSection :=
  overMap ((LModFun C D).ι.app (op ⦋0⦌) (moduleAction Gbar))

include hU in
private theorem inducedSection :
    (moduleSection U).left =
      (β_ LM.{u} D).hom ≫ (D ◁ funSection Gbar) ≫ evalActFun C D := by
  have h : U ≫ moduleRaw C T = inducedRaw (moduleAction Gbar) := hU
  change (sectionSpaceHomEquiv _ _ _ (U ≫ moduleRaw C T)).val = _
  rw [h]
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

include hU in
private theorem inducedEvaluation (z : D _⦋0⦌) (X : LMObj.{u}) (d : SimplexCategoryᵒᵖ)
    (x : ComposableArrows (Over X) d.unop.len)
    (w : RelativeNerve.Simplex (FFun C D) d.unop.len)
    (hw : w.base = x ⋙ Over.forget X) (h : (funSection Gbar).app d (x ⋙ Over.forget X) = w) :
    (moduleEvaluated (U.app (op ⦋0⦌) z) X).app d x =
      (evalActionObj C D X).app d ((SSet.const z : nerve (Over X) ⟶ D).app d x,
        lastEvaluation w hw (x.obj (Fin.last _)).hom) := by
  let b := (SSet.const z : nerve (Over X) ⟶ D).app d x
  have h' : moduleSection U = sectionPre (tautologicalSection C T) U := by
    rw [tautologicalSection, ← moduleSection_pre, Category.comp_id]
  have hu : moduleEvaluated (U.app (op ⦋0⦌) z) X =
      lift (𝟙 _) (SSet.const z) ≫ (sliceSectionEquiv D (FObj C) (moduleSection U)).app X := by
    rw [h', sliceSection_pre]
    dsimp only [moduleEvaluated, moduleSlice]
    have hpre : lift (𝟙 (nerve (Over X))) (SSet.const z) ≫ (nerve (Over X) ◁ U) =
        lift (𝟙 _) (SSet.const (U.app (op ⦋0⦌) z)) := by
      rw [lift_whiskerLeft, SSet.const_comp]
    exact (congrArg (· ≫ _) hpre.symm).trans (Category.assoc _ _ _)
  rw [hu]
  refine (sliceSection_value (moduleSection U) X d x b).trans ?_
  have he : (moduleSection U).left.app d (x ⋙ Over.forget X,b) = evalActFunSimplex C D b w := by
    erw [inducedSection Gbar hU, ← h]
    rfl
  generalize_proofs h₁
  revert h₁
  erw [he]
  intro h₁
  exact lastEvaluation_eval (d := d) hw _ b h₁

end

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

end

section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

open HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk homMk)
open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv)
attribute [local instance] quasicategory_lModObjOfMonad

section
variable {C D : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (Gbar : (LModFunOfMonad C D T) _⦋0⦌)
    {U : D ⟶ LModObjOfMonad C T} (hU : IsInducedModFunctor Gbar U)

private abbrev funProjection (C D : SSet.{u}) :=
  projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)

private theorem funEdgeBase {X : LMObj.{u}} (f : objAM ⟶ X) :
    (SSet.yonedaEquiv (nerveEdge f ≫ funSection Gbar)).base = ComposableArrows.mk₁ f := by
  have hw : funSection Gbar ≫ ActFunProj C D = 𝟙 LM := overMap_over _
  change (ActFunProj C D).app (op ⦋1⦌) (SSet.yonedaEquiv (nerveEdge f ≫ funSection Gbar)) = _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hw, Category.comp_id]
  rfl

private def funEdgeValue {X : LMObj.{u}} (f : objAM ⟶ X) :
    (Δ[1] : SSet.{u}) ⟶ (FFun C D).obj X :=
  (SSet.yonedaEquiv (nerveEdge f ≫ funSection Gbar)).value 1 ≫
    (FFun C D).map (eqToHom (congrArg (fun w : ComposableArrows LMObj 1 ↦ w.obj 1)
      (funEdgeBase Gbar f)))

include hU in
private theorem inducedTail (z : D _⦋0⦌) {X : LMObj.{u}} (f : objAM ⟶ X) :
    tailEdge f ≫ moduleEvaluated (U.app (op ⦋0⦌) z) X =
      lift (SSet.const z) (funEdgeValue Gbar f) ≫ evalActionObj C D X := by
  let x := ComposableArrows.mk₁ (tailArrow f)
  let e := nerveEdge f ≫ funSection Gbar
  let v := SSet.yonedaEquiv e
  have h : (funSection Gbar).app (op ⦋1⦌) (x ⋙ Over.forget X) = v := by
    dsimp only [v,e]
    erw [SSet.yonedaEquiv_comp, barNerveEdge_value]
    exact congrArg ((funSection Gbar).app (op ⦋1⦌)) (nerveMap_app_mk₁ _ _)
  have hw : v.base = x ⋙ Over.forget X :=
    (funEdgeBase Gbar f).trans (nerveMap_app_mk₁ (Over.forget X) (tailArrow f)).symm
  apply SSet.yonedaEquiv.injective
  erw [SSet.yonedaEquiv_comp, tailEdge, barNerveEdge_value,
    inducedEvaluation Gbar hU z X (op ⦋1⦌) x v hw h, SSet.yonedaEquiv_comp]
  refine congrArg ((evalActionObj C D X).app _) ?_
  apply Prod.ext
  · rfl
  · change lastEvaluation v hw (x.obj (Fin.last _)).hom =
      SSet.yonedaEquiv (funEdgeValue Gbar f)
    dsimp only [lastEvaluation,counitValue]
    let h₁ := congrArg (fun w : ComposableArrows LMObj 1 ↦ w.obj 1) (funEdgeBase Gbar f)
    change ((FFun C D).map (eqToHom h₁ ≫ 𝟙 X)).app _ _ = _
    erw [Category.comp_id]
    exact (SSet.yonedaEquiv_comp (v.value 1) ((FFun C D).map (eqToHom h₁))).symm

private theorem moduleEval_projection (z : D _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ (FFun C D).obj objM) :
    lift (SSet.const z) e ≫ evalActionObj C D objM ≫ projModule C =
      (e ≫ funProjection C D) ≫ evalAtVertex z C := by
  apply SSet.yonedaEquiv.injective
  rw [comp_evalAtVertex]
  have hh : SSet.yonedaEquiv (lift (SSet.const z) e) =
      (SSet.yonedaEquiv (SSet.const z), SSet.yonedaEquiv e) := rfl
  erw [SSet.yonedaEquiv_comp, hh, NatTrans.comp_app, ConcreteCategory.comp_apply]
  let t := SSet.yonedaEquiv e
  have he : ((projModule C).app (op ⦋1⦌))
      ((evalActionObj C D objM).app (op ⦋1⦌) (SSet.yonedaEquiv (SSet.const z), t)) =
      evalFunObj (SSet.yonedaEquiv (SSet.const z)) ((funProjection C D).app _ t) := by
    let x := SSet.yonedaEquiv (n := ⦋1⦌) (SSet.const z)
    have aux (w : ((ihom C).obj C) _⦋1⦌ ⊕ ((ihom D).obj C) _⦋1⦌)
        (h : w.isRight = true) (h' : (Sum.map id (evalFunObj x) w).isRight = true) :
        getRight (Sum.map id (evalFunObj x) w) h' = evalFunObj x (getRight w h) := by
      cases w with
      | inl _ => contradiction
      | inr _ => rfl
    exact aux (t.1 ⟨0⟩) (t.2 ⟨0⟩) _
  erw [he]
  dsimp only [evalFunObj]
  erw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp,
    Equiv.symm_apply_apply]

include hU in
private theorem inducedAction (z : D _⦋0⦌) :
    actionCoordinate (U.app (op ⦋0⦌) z) =
      SSet.yonedaEquiv.symm (actionEdge (moduleAction Gbar)).edge ≫ evalAtVertex z C := by
  rw [actionCoordinate, ← Category.assoc, inducedTail Gbar hU, Category.assoc,
    moduleEval_projection]
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (_ ≫ _ ≫ _)) ≫ _
  erw [Equiv.symm_apply_apply, funEdgeValue, Category.assoc _ ((FFun C D).map _)]

include hU in
private theorem inducedModule (z : D _⦋0⦌) :
    moduleCoordinate (U.app (op ⦋0⦌) z) ≫ projModule C =
      SSet.yonedaEquiv.symm (inertEdgeM (moduleAction Gbar)).edge ≫ evalAtVertex z C := by
  rw [moduleCoordinate, inducedTail Gbar hU, Category.assoc, moduleEval_projection]
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (_ ≫ _ ≫ _)) ≫ _
  erw [Equiv.symm_apply_apply, funEdgeValue, Category.assoc _ ((FFun C D).map _)]

private theorem projection_algebra (w : ((FFun C D).obj objAM) _⦋0⦌) (z : D _⦋0⦌) :
    (projAlgebra C).app (op ⦋0⦌) ((evalActionObj C D objA).app (op ⦋0⦌)
      (z, ((FFun C D).map ρA).app (op ⦋0⦌) w)) = getLeft (w.1 ⟨0⟩) (w.2 ⟨0⟩) := by
  have h (v : ((ihom C).obj C) _⦋0⦌ ⊕ ((ihom D).obj C) _⦋0⦌)
      (hv : v.isRight = false)
      (h₁ : (Sum.map id (evalFunObj z)
        (actionCombine (@actOnFun C D) v (Sum.inl (eOne (op ⦋0⦌))))).isRight = false) :
      getLeft (Sum.map id (evalFunObj z)
        (actionCombine (@actOnFun C D) v (Sum.inl (eOne (op ⦋0⦌))))) h₁ = getLeft v hv := by
    cases v with
    | inl a => exact eMul_one a
    | inr _ => contradiction
  exact h (w.1 ⟨0⟩) (w.2 ⟨0⟩) _

include hU in
private theorem inducedAlgebra (z : D _⦋0⦌) :
    (algebraCoordinate (U.app (op ⦋0⦌) z) ≫ projAlgebra C).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = (actionPair (moduleAction Gbar)).1 := by
  let x := nerveVertex (Over.mk ρA.{u})
  let s := SSet.yonedaEquiv (nerveEdge actMor ≫ funSection Gbar)
  let w := s.restrict (SimplexCategory.δ (1 : Fin 2))
  have h₀ : s.base.obj 0 = objAM :=
    congrArg (fun a : ComposableArrows LMObj.{u} 1 ↦ a.obj 0) (funEdgeBase Gbar actMor)
  have hw : w.base = x ⋙ Over.forget objA := ComposableArrows.ext₀ h₀
  have h : (funSection Gbar).app (op ⦋0⦌) (x ⋙ Over.forget objA) = w := by
    change _ = (ActFun C D).δ 1 (SSet.yonedaEquiv (nerveEdge actMor ≫ funSection Gbar))
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
    apply congrArg ((funSection Gbar).app (op ⦋0⦌))
    erw [stdSimplex.yonedaEquiv_δ_comp, barNerveEdge_value]
    exact ComposableArrows.ext₀ rfl
  let a := SSet.yonedaEquiv (s.value 0 ≫ (FFun C D).map (eqToHom h₀))
  have hv : lastEvaluation w hw (x.obj (Fin.last _)).hom =
      ((FFun C D).map ρA).app (op ⦋0⦌) a := by
    have hs : w.value 0 = s.value 0 := by
      dsimp only [w, RelativeNerve.Simplex.restrict]
      have hp : prefixRestriction (SimplexCategory.δ 1) (0 : Fin 1) = 𝟙 ⦋0⦌ := by
        ext k : 3; fin_cases k; rfl
      rw [hp]; erw [SSet.stdSimplex.map_id, Category.id_comp]; rfl
    dsimp only [lastEvaluation, counitValue]
    change ((FFun C D).map (eqToHom h₀ ≫ ρA)).app _ (SSet.yonedaEquiv (w.value 0)) = _
    erw [(FFun C D).map_comp, hs]
    unfold a
    erw [SSet.yonedaEquiv_comp]
    rfl
  have hx : (tailEdge ρA.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x :=
    ComposableArrows.ext₀ rfl
  change (projAlgebra C).app _ ((moduleEvaluated (U.app _ z) objA).app _
    ((tailEdge ρA).app _ (stdSimplex.obj₀Equiv.symm 0))) = _
  erw [hx, inducedEvaluation Gbar hU z objA (op ⦋0⦌) x w hw h, hv]
  exact projection_algebra a _
end

private theorem inert_ρA : HASpec.BarrBeck.inert ρA.{u}.1.1.1 := by
  rintro ⟨j⟩
  change Fin 1 at j
  fin_cases j
  refine ⟨some ⟨0⟩,rfl,?_⟩
  rintro (_|k) h
  · contradiction
  · rcases k with ⟨k⟩
    change Fin 2 at k
    fin_cases k
    · rfl
    · contradiction

private theorem inert_ρM : HASpec.BarrBeck.inert ρM.{u}.1.1.1 := by
  rintro ⟨j⟩
  change Fin 1 at j
  fin_cases j
  refine ⟨some ⟨1⟩,rfl,?_⟩
  rintro (_|k) h
  · contradiction
  · rcases k with ⟨k⟩
    change Fin 2 at k
    fin_cases k
    · contradiction
    · rfl

private theorem inert_coordinate {C : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (y : (LModObjOfMonad C T) _⦋0⦌)
    {X : LMObj.{u}} (f : objAM ⟶ X) (hf : HASpec.BarrBeck.inert f.1.1.1)
    {B : SSet.{u}} [B.Quasicategory] (P : (FObj C).obj X ⟶ B) :
    IsEquivalenceEdge ((tailEdge f ≫ moduleEvaluated y X) ≫ P) := by
  have := quasicategory_fObj C X
  obtain ⟨v,hv⟩ := (extendsIso_iff _).1 (moduleEvaluated_inert y (tailArrow f) hf)
  exact (extendsIso_iff _).2 ⟨v ≫ P,(Category.assoc _ _ _).symm.trans (congrArg (· ≫ P) hv)⟩

private theorem algebra_target {C : SSet.{u}} [C.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (y : (LModObjOfMonad C T) _⦋0⦌) :
    (algebraCoordinate y ≫ projAlgebra C).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      SSet.functionSpaceVertexEquiv C C (freeModObj C T ≫ forgetModObj C T) := by
  rw [freeModObj_comp_forgetModObj, Equiv.apply_symm_apply]
  refine Eq.trans ?_ (moduleEvaluated_algebra_identity y)
  have he : (tailEdge ρA.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = overId objA :=
    ComposableArrows.ext₀ rfl
  exact congrArg ((moduleEvaluated y objA ≫ projAlgebra C).app (op ⦋0⦌)) he

open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
local notation "H" => functorHomotopyObj

private theorem actionEdge_component {C D : SSet.{u}} {S : C ⟶ C} {g G : D ⟶ C}
    (e : Edge (actOnFun (SSet.functionSpaceVertexEquiv C C S)
      (SSet.functionSpaceVertexEquiv D C g)) (SSet.functionSpaceVertexEquiv D C G))
    (z : D _⦋0⦌) :
    ∃ a : Edge (S.app (op ⦋0⦌) (g.app (op ⦋0⦌) z)) (G.app (op ⦋0⦌) z),
      SSet.yonedaEquiv.symm e.edge ≫ evalAtVertex z C = SSet.yonedaEquiv.symm a.edge ∧
        natTransComponent (actionClass e) z = homMk a := by
  have he := (isArrow_edge e).map (evalAtVertex z C)
  have hx := (congrArg ((evalAtVertex z C).app (op ⦋0⦌)) (actOnFun_functors S g)).trans
    (evalAtVertex_functionSpaceVertexEquiv (g ≫ S) z)
  erw [hx, evalAtVertex_functionSpaceVertexEquiv] at he
  obtain ⟨a,ha⟩ := he.exists_edge
  exact ⟨a,ha.symm,natTransComponent_of_edge e (actOnFun_functors S g).symm z a ha.symm⟩

section
variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (U : D ⟶ LModObjOfMonad C T)
    {F : C ⟶ D} {η : AdjunctionUnitTransformation F (U ≫ forgetModObj C T)}

omit [D.Quasicategory] in
private theorem isIso_inert_module {g : D ⟶ C}
    (m : Edge (SSet.functionSpaceVertexEquiv D C g)
      (SSet.functionSpaceVertexEquiv D C (U ≫ forgetModObj C T)))
    (hm : ∀ z, moduleCoordinate (U.app (op ⦋0⦌) z) ≫ projModule C =
      SSet.yonedaEquiv.symm m.edge ≫ evalAtVertex z C) : IsIso (homMk m) := by
  apply (isIso_iff_isIso_natTransComponent (f := g) (g := U ≫ forgetModObj C T) _).2
  intro z
  obtain ⟨a,ha,he⟩ := functorEdge_component m z
  rw [he, ← isEquivalenceEdge_edge_iff, ← ha, ← hm]
  exact inert_coordinate (U.app _ z) ρM inert_ρM _

private theorem comparison_of_action (hη : η.IsUnit)
    {S : C ⟶ C} {g : D ⟶ C}
    (m : Edge (SSet.functionSpaceVertexEquiv D C g)
      (SSet.functionSpaceVertexEquiv D C (U ≫ forgetModObj C T)))
    (e : Edge (actOnFun (SSet.functionSpaceVertexEquiv C C S) (SSet.functionSpaceVertexEquiv D C g))
      (SSet.functionSpaceVertexEquiv D C (U ≫ forgetModObj C T)))
    (h : isClassifyingEndomorphism _ _ _ e)
    (hm : ∀ z, moduleCoordinate (U.app (op ⦋0⦌) z) ≫ projModule C =
      SSet.yonedaEquiv.symm m.edge ≫ evalAtVertex z C)
    (he : ∀ z, actionCoordinate (U.app (op ⦋0⦌) z) =
      SSet.yonedaEquiv.symm e.edge ≫ evalAtVertex z C)
    (ha : ∀ z, (algebraCoordinate (U.app (op ⦋0⦌) z) ≫ projAlgebra C).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = SSet.functionSpaceVertexEquiv C C S)
    (c : C _⦋0⦌)
    (α : Edge ((freeModObj C T).app (op ⦋0⦌) c) (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) c)))
    (hα : homMk ((freeModUnit C T).component c) ≫ homMk (α.map (forgetModObj C T)) =
      homMk (η.component c)) :
    IsIso (homMk (α.map (forgetModObj C T))) := by
  let G := U ≫ forgetModObj C T
  let z := F.app (op ⦋0⦌) c
  let y := U.app (op ⦋0⦌) z
  have h₁ : IsArrow (algebraCoordinate y ≫ projAlgebra C)
      (SSet.functionSpaceVertexEquiv C C S)
      (SSet.functionSpaceVertexEquiv C C (freeModObj C T ≫ forgetModObj C T)) :=
    ⟨ha z,algebra_target y⟩
  obtain ⟨a,hₐ⟩ := h₁.exists_edge
  have hai : IsIso (homMk a) := by
    rw [← isEquivalenceEdge_edge_iff, hₐ]
    exact inert_coordinate y ρA inert_ρA _
  have hmi := isIso_inert_module U m hm
  obtain ⟨m₀,hm₀,hmm⟩ := functorEdge_component m z
  obtain ⟨e₀,he₀,hee⟩ := actionEdge_component e z
  let d : H G ⟶ H g := inv (homMk m)
  have hd : IsIso d := by unfold d; infer_instance
  have hv : natTransComponent d z ≫ homMk m₀ = 𝟙 _ := by
    erw [← hmm, ← natTransComponent_comp, show d ≫ homMk m = 𝟙 _ from IsIso.inv_hom_id _,
      natTransComponent_id]
  have hi := isIso_classifying_component hη e h d c
  erw [hee] at hi
  exact free_of_action_coordinates a m₀ e₀ hₐ.symm ((hm z).trans hm₀) ((he z).trans he₀)
    _ hv α (η.component c) hα hi
end

/-- For the comparison over the given monad the module map extending the
unit is invertible on underlying objects. The action classifies endomorphisms
and the two inert projections identify its source coordinates. -/
private theorem freeComparison_isIso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} (Gbar : (LModFunOfMonad C D T) _⦋0⦌)
    (U : D ⟶ LModObjOfMonad C T) (hU : IsInducedModFunctor Gbar U)
    (hG : IsEndomorphismMonad (U ≫ forgetModObj C T) (moduleAction Gbar))
    {F : C ⟶ D} {η : AdjunctionUnitTransformation F (U ≫ forgetModObj C T)} (hη : η.IsUnit)
    (c : C _⦋0⦌)
    (α : Edge ((freeModObj C T).app (op ⦋0⦌) c) (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) c)))
    (hα : homMk ((freeModUnit C T).component c) ≫ homMk (α.map (forgetModObj C T)) =
      homMk (η.component c)) :
    IsIso (homMk (α.map (forgetModObj C T))) := by
  have aux (A : ((ihom C).obj C) _⦋0⦌) (B V : ((ihom D).obj C) _⦋0⦌)
      (m : Edge B V) (e : Edge (actOnFun A B) V)
      (hv : V = SSet.functionSpaceVertexEquiv D C (U ≫ forgetModObj C T))
      (h : isClassifyingEndomorphism A B V e)
      (hm : ∀ z, moduleCoordinate (U.app (op ⦋0⦌) z) ≫ projModule C =
        SSet.yonedaEquiv.symm m.edge ≫ evalAtVertex z C)
      (he : ∀ z, actionCoordinate (U.app (op ⦋0⦌) z) =
        SSet.yonedaEquiv.symm e.edge ≫ evalAtVertex z C)
      (ha : ∀ z, (algebraCoordinate (U.app (op ⦋0⦌) z) ≫ projAlgebra C).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = A) :
      IsIso (homMk (α.map (forgetModObj C T))) := by
    subst V
    obtain ⟨S,rfl⟩ := (SSet.functionSpaceVertexEquiv C C).surjective A
    obtain ⟨g,rfl⟩ := (SSet.functionSpaceVertexEquiv D C).surjective B
    exact comparison_of_action U hη m e h hm he ha c α hα
  exact aux _ _ _ (inertEdgeM (moduleAction Gbar)) (actionEdge (moduleAction Gbar))
    hG.1 hG.2 (inducedModule Gbar hU) (inducedAction Gbar hU) (inducedAlgebra Gbar hU)

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

open HigherAlgebra.BarrBeck.ComparisonLeftAdjoint
open SSet.HomotopyCategory (mk homMk)
attribute [local instance] quasicategory_lModObjOfMonad

/-- HA 4.7.3.13. The comparison admits a fully faithful left adjoint. -/
public theorem HABook.monadicComparisonHasFullyFaithfulLeftAdjoint :
    HASpec.monadicComparisonHasFullyFaithfulLeftAdjoint.{u} := by
  intro C D _ _ G F hF T Gbar hGbar hsplit U hU
  have hg : U ≫ forgetModObj C T = G := by
    rw [inducedModFunctor_comp_forgetModObj Gbar hU, hGbar.1, Equiv.symm_apply_apply]
  subst G
  obtain ⟨η,hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hF
  -- Start with the universal arrows on free objects.
  have hu (c : C _⦋0⦌) : ∃ α : Edge ((freeModObj C T).app (op ⦋0⦌) c)
      (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) c)), IsUniversalArrow U _ _ α ∧ IsIso (homMk α) := by
    obtain ⟨α,hα,hu⟩ := exists_free_comparison U hη (freeModUnit_isUnit C T) c
    exact ⟨α,hu,isIso_free_comparison α (freeComparison_isIso Gbar U hU hGbar hη c α hα)⟩
  have := mono_negInfOrdinaryIncl.{u}
  apply HigherAlgebra.Adjunction.exists_fullyFaithfulLeftAdjoint_of_universalEquivalences
  intro M
  -- Lift the simplicial resolution together with its underlying splitting.
  obtain ⟨V,hfree,hbV,W,hW,_⟩ :=
    HigherAlgebra.Adjunction.exists_lift_of_free_diagram hu (AreHomotopic.refl _)
      negInfOrdinaryIncl (barSimplicial C T M) (barSimplicial_free C T M) (barSplit C T M)
      (barSplit_restrict_ord C T M)
  obtain ⟨q,hq,hcol,hU⟩ := comparison_preserves_split U hsplit V ⟨W,hW⟩
  -- The comparison preserves this realization, so universality passes to its apex.
  have huq := HigherAlgebra.Adjunction.exists_universalArrow_of_colimit hcol hU
    (fun k ↦ by
      rw [hq]
      obtain ⟨x,hx⟩ := hfree k
      rw [← hx]
      exact ⟨_, hu x⟩)
    (isColimitDiagram_barCone C T M) (by rw [hq, barCone_base]; exact hbV)
  rw [← barCone_apex C T M]
  exact ⟨_,huq⟩

end
