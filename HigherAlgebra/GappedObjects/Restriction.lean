module

public import HigherAlgebra.GappedObjects.Basic
public import HigherToposTheory.Chapter3.CartesianExponentials
public import LeanFormalizations.Quasicategories.StableQuasicategories
import HigherAlgebra.Limits.PosetKanExtensions
import HigherAlgebra.Pointed.CofiberSequences
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.ZeroObjects
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.PointwiseLeftKanRestriction
import HigherToposTheory.Chapter5.WellOrderedDiagrams
import HigherToposTheory.Chapter6.LocalicLeftRestrictionInputs
import HigherToposTheory.Chapter6.SaturatedPushoutSquares
import HigherToposTheory.Chapter7.DirectImageSheaves
import HigherToposTheory.Chapter7.PointwiseRightKanRestriction

/-!
# Gapped objects over a set with a least element

Let `I` be a partially ordered set with a least element `⊥`, and let `C` be a pointed quasicategory
with pushouts. The restriction of gapped objects to the pairs `(⊥, i)` with `i ≠ ⊥` is a trivial
Kan fibration to the quasicategory of all functors. So a gapped object is determined by the
functor `i ↦ F (⊥, i)`, and every functor occurs.

By the pasting law for pushouts, a functor that is zero on the pairs `(i, i)` is a gapped object as
soon as the squares through `⊥` are pushouts. This means that the functor is a left Kan extension
from the pairs `(⊥, i)` and `(i, i)` with `i ≠ ⊥`. On these pairs, the condition that the values
at `(i, i)` are zero means that the functor is a right Kan extension from the pairs `(⊥, i)`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite OrderDual HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsZero IsPointed IsInitial IsFinal IsColimitCocone)
open SSet (functionSpaceVertexEquiv)
open SSet.HomotopyCategory (mk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.GappedObjects

variable {I : Type u} [PartialOrder I] {C : SSet.{u}} [C.Quasicategory]

/-! ### Pasting -/

private def prism (m : Fin 3 × Fin 2 →o OrderedPairs I) :
    (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ nerve (OrderedPairs I) :=
  prismIsoNerve.hom ≫ nerveMap
    (Monotone.functor (f := fun p : PrismPoset.{u} => m p.down) fun _ _ h => m.monotone h)

/-- The prism with the rows `(l, i), (l, j), (l, k)` and `(i, i), (i, j), (i, k)`. -/
private def rows {l i j k : I} (hl : l ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
    Fin 3 × Fin 2 →o OrderedPairs I where
  toFun p := ⟨(if p.2 = 0 then l else i, if p.1 = 0 then i else if p.1 = 1 then j else k), by
    dsimp only; split_ifs <;> order⟩
  monotone' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
    dsimp only at ha hb
    refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs <;> first | order | (exfalso; omega)

/-- The prism with the rows `(l, j), (i, j), (j, j)` and `(l, k), (i, k), (j, k)`. -/
private def columns {l i j k : I} (hl : l ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
    Fin 3 × Fin 2 →o OrderedPairs I where
  toFun p := ⟨(if p.1 = 0 then l else if p.1 = 1 then i else j, if p.2 = 0 then j else k), by
    dsimp only; split_ifs <;> order⟩
  monotone' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
    dsimp only at ha hb
    refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs <;> first | order | (exfalso; omega)

/-- If the squares of `l ≤ i ≤ j`, `l ≤ i ≤ k` and `l ≤ j ≤ k` are pushouts, then the square of
`i ≤ j ≤ k` is a pushout. -/
theorem isPushoutSquare_cornerSquare_of_le (F : nerve (OrderedPairs I) ⟶ C) {l i j k : I}
    (hl : l ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (h₁ : IsPushoutSquare (cornerSquare F hl hij))
    (h₂ : IsPushoutSquare (cornerSquare F hl (hij.trans hjk)))
    (h₃ : IsPushoutSquare (cornerSquare F (hl.trans hij) hjk)) :
    IsPushoutSquare (cornerSquare F hij hjk) := by
  have e₁ : leftSquareInclusion ≫ prism (rows hl hij hjk) = OrderedPairs.square hl hij :=
    OrderedPairs.squareHom_ext fun a b => by fin_cases a <;> fin_cases b <;> rfl
  have e₂ : outerSquareInclusion ≫ prism (rows hl hij hjk) =
      OrderedPairs.square hl (hij.trans hjk) :=
    OrderedPairs.squareHom_ext fun a b => by fin_cases a <;> fin_cases b <;> rfl
  have e₃ : outerSquareInclusion ≫ prism (columns hl hij hjk) =
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ OrderedPairs.square (hl.trans hij) hjk :=
    OrderedPairs.squareHom_ext fun a b => by fin_cases a <;> fin_cases b <;> rfl
  have e₄ : rightSquareInclusion ≫ prism (columns hl hij hjk) =
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ OrderedPairs.square hij hjk :=
    OrderedPairs.squareHom_ext fun a b => by fin_cases a <;> fin_cases b <;> rfl
  have e₅ : leftSquareInclusion ≫ prism (columns hl hij hjk) =
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ rightSquareInclusion ≫ prism (rows hl hij hjk) :=
    OrderedPairs.squareHom_ext fun a b => by fin_cases a <;> fin_cases b <;> rfl
  rw [cornerSquare_eq] at h₁ h₂ h₃ ⊢
  have p₁ := (isPushoutSquare_right_iff_outer_of_left (prism (rows hl hij hjk) ≫ F)
    (by rwa [← Category.assoc, e₁])).2 (by rwa [← Category.assoc, e₂])
  have p₂ := (isPushoutSquare_right_iff_outer_of_left (prism (columns hl hij hjk) ≫ F)
    (by rwa [← Category.assoc, e₅, Category.assoc, Category.assoc,
      SaturatedPushoutSquares.isPushoutSquare_swap_iff])).2
    (by rwa [← Category.assoc, e₃, Category.assoc,
      SaturatedPushoutSquares.isPushoutSquare_swap_iff])
  rwa [← Category.assoc, e₄, Category.assoc,
    SaturatedPushoutSquares.isPushoutSquare_swap_iff] at p₂

variable [OrderBot I]

/-- If there is a least element, then only the squares of `⊥ < i < j` have to be considered. -/
theorem isGapped_iff_of_bot (F : nerve (OrderedPairs I) ⟶ C) :
    IsGapped F ↔ (∀ i : I, IsZero C (F.app _ (OrderedPairs.vertex (le_refl i)))) ∧
      ∀ (i j : I) (_ : ⊥ < i) (h : i < j), IsPushoutSquare (cornerSquare F bot_le h.le) := by
  refine and_congr_right fun h₀ => ⟨fun h i j _ _ => h _ _ _ _ _, fun h => ?_⟩
  have key (i j : I) (hij : i ≤ j) : IsPushoutSquare (cornerSquare F bot_le hij) := by
    rcases hij.eq_or_lt with rfl | h₁
    · exact isPushoutSquare_cornerSquare_refl_right F _
    rcases (bot_le : ⊥ ≤ i).eq_or_lt with rfl | h₂
    · exact isPushoutSquare_cornerSquare_refl_left F _
    · exact h i j h₂ h₁
  exact fun i j k hij hjk =>
    isPushoutSquare_cornerSquare_of_le F bot_le hij hjk (key _ _ _) (key _ _ _) (key _ _ _)

/-! ### The pairs with the reversed order -/

variable (I) in
/-- The pairs with the reversed order. The pointwise Kan extensions of the library
HigherToposTheory are stated for functors on the opposite of a partially ordered set. -/
private abbrev Rev : Type u := (OrderedPairs I)ᵒᵈ

private abbrev pair {i j : I} (h : i ≤ j) : Rev I := toDual ⟨(i, j), h⟩

variable (I) in
private def revIso : nerve (OrderedPairs I) ≅ nerve (Rev I)ᵒᵖ where
  hom := nerveMap
    { obj p := op (toDual p)
      map {p q} f := (homOfLE (X := Rev I) (x := toDual q) (y := toDual p) (leOfHom f)).op
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  inv := nerveMap
    { obj p := ofDual p.unop
      map {p q} f := homOfLE (X := OrderedPairs I) (x := ofDual p.unop) (y := ofDual q.unop)
        (leOfHom f.unop) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The pairs `(⊥, i)` and `(i, i)` with `i ≠ ⊥`. -/
private def Edge (x : Rev I) : Prop :=
  (ofDual x).1.2 ≠ ⊥ ∧ ((ofDual x).1.1 = ⊥ ∨ (ofDual x).1.1 = (ofDual x).1.2)

/-- The pairs `(⊥, i)` among the pairs in `Edge`. -/
private def Low (x : posetSub (Edge (I := I))) : Prop := (ofDual x.1).1.1 = ⊥

private abbrev diag (i : I) (hi : i ≠ ⊥) : posetSub (Edge (I := I)) :=
  ⟨pair (le_refl i), hi, .inr rfl⟩

private theorem lt_of_not_edge {i j : I} {h : i ≤ j} (h' : ¬ Edge (pair h)) (hj : j ≠ ⊥) :
    ⊥ < i ∧ i < j :=
  ⟨bot_lt_iff_ne_bot.2 fun h => h' ⟨hj, .inl h⟩, lt_of_le_of_ne h fun h => h' ⟨hj, .inr h⟩⟩

private instance isEmpty_above : IsEmpty (posetSubAbove Edge (pair (le_refl (⊥ : I)))) :=
  ⟨fun x => x.2.2.1 (le_bot_iff.1 (show (ofDual x.1).1.2 ≤ ⊥ from x.2.1.2))⟩

private theorem isEmpty_below {u : posetSub (Edge (I := I))} (hu : ¬ Low u) :
    IsEmpty (posetSubBelow Low u) :=
  ⟨fun x => hu (le_bot_iff.1
    ((show (ofDual u.1).1.1 ≤ (ofDual x.1.1).1.1 from x.2.1.1).trans_eq x.2.2))⟩

/-- The elements of `Edge` above a pair `(i, j)`. -/
private theorem edge_above {i j : I} (h : i ≤ j) (x : Rev I) (hx : pair h ≤ x) (hx' : Edge x) :
    pair (bot_le : ⊥ ≤ j) ≤ x ∨ pair (le_refl i) ≤ x := by
  obtain ⟨⟨a, b⟩, hab⟩ := x
  obtain ⟨h₁, h₂⟩ := hx
  rcases hx'.2 with h₃ | h₃
  · exact .inl ⟨h₃.le, h₂⟩
  · exact .inr ⟨h₁, h₃.ge.trans h₁⟩

/-- A functor is a left Kan extension from the pairs in `Edge` if and only if its value at
`(⊥, ⊥)` is zero and the squares of `⊥ < i < j` are pushouts. -/
private theorem isPointwiseLeftKan_iff (hC : IsPointed C) (F : nerve (Rev I)ᵒᵖ ⟶ C) :
    FullInclusionKanExtension.IsPointwiseLeftKan (posetObjProp Edge) F ↔
      IsZero C (F.app (op ⦋0⦌) (posetOpVertex (pair (le_refl (⊥ : I))))) ∧
        ∀ (i j : I) (_ : ⊥ < i) (h : i < j),
          IsPushoutSquare (cornerSquare ((revIso I).hom ≫ F) bot_le h.le) := by
  rw [isPointwiseLeftKan_posetObjProp_iff]
  have hs (i j : I) (h₀ : ⊥ < i) (h : i < j) :
      IsColimitDiagram (posetCocone Edge (pair h.le) ≫ F) ↔
        IsPushoutSquare (cornerSquare ((revIso I).hom ≫ F) bot_le h.le) := by
    rw [cornerSquare_eq, ← Category.assoc]
    have hv (a b : Fin 2) : (OrderedPairs.square bot_le h.le ≫ (revIso I).hom).app (op ⦋0⦌)
        (squareShapeVertex a b) = posetOpVertex (toDual (OrderedPairs.corners bot_le h.le
          ⟨(a, b)⟩)) :=
      (congrArg ((revIso I).hom.app (op ⦋0⦌)) (OrderedPairs.square_app _ _ a b)).trans
        (ComposableArrows.ext₀ rfl)
    exact Limits.isColimitDiagram_posetCocone_iff_isPushoutSquare F
      (t := pair (bot_le : ⊥ ≤ i)) (x := pair (bot_le : ⊥ ≤ j)) (y := pair (le_refl i))
      (hv 0 0) (hv 1 0) (hv 0 1) (hv 1 1) ⟨le_rfl, h.le⟩ ⟨bot_le, le_rfl⟩ ⟨bot_le, le_rfl⟩
      ⟨le_rfl, h.le⟩ ⟨(h₀.trans h).ne', .inl rfl⟩ ⟨h₀.ne', .inr rfl⟩ ⟨h₀.ne', .inl rfl⟩
      (edge_above h.le) fun _ _ h₁ h₂ => ⟨h₁.1, h₂.2⟩
  constructor
  · intro h
    refine ⟨Pointed.isZero_of_isInitial hC ((Limits.isColimitDiagram_posetCocone_iff_isInitial F).1
      (h _ fun h' => h'.1 rfl)), fun i j h₀ hij => (hs i j h₀ hij).1 (h _ ?_)⟩
    rintro ⟨h₁, h₂ | h₂⟩
    · exact h₀.ne' h₂
    · exact hij.ne h₂
  · rintro ⟨h₁, h₂⟩ ⟨⟨i, j⟩, hij⟩ hu
    by_cases hj : j = ⊥
    · subst hj
      obtain rfl : i = ⊥ := le_bot_iff.1 hij
      exact (Limits.isColimitDiagram_posetCocone_iff_isInitial
        (w := pair (le_refl (⊥ : I))) F).2 h₁.1
    · obtain ⟨h₃, h₄⟩ := lt_of_not_edge (h := hij) hu hj
      exact (hs i j h₃ h₄).2 (h₂ i j h₃ h₄)

/-- The gapped objects as functors on the opposite of `Rev I`. -/
private def revGapped (I : Type u) [PartialOrder I] (C : SSet.{u}) :
    ObjectProperty ((ihom (nerve (Rev I)ᵒᵖ)).obj C).HomotopyCategory := fun X =>
  IsGapped ((revIso I).hom ≫ (functionSpaceVertexEquiv _ C).symm
    (SSet.HomotopyCategory.objEquiv X))

/-- The functors on the pairs in `Edge` that are zero on the pairs `(i, i)`. -/
private def edgeGapped (I : Type u) [PartialOrder I] [OrderBot I] (C : SSet.{u}) :
    ObjectProperty ((ihom (nerve (posetSub (Edge (I := I)))ᵒᵖ)).obj C).HomotopyCategory :=
  fun X => ∀ (i : I) (hi : i ≠ ⊥), IsZero C (((functionSpaceVertexEquiv _ C).symm
    (SSet.HomotopyCategory.objEquiv X)).app (op ⦋0⦌) (posetOpVertex (diag i hi)))

omit [C.Quasicategory] [OrderBot I] in
private theorem revGapped_mk (F : nerve (Rev I)ᵒᵖ ⟶ C) :
    revGapped I C (mk (functionSpaceVertexEquiv _ C F)) ↔ IsGapped ((revIso I).hom ≫ F) := by
  change IsGapped ((revIso I).hom ≫ (functionSpaceVertexEquiv _ C).symm
    (functionSpaceVertexEquiv _ C F)) ↔ _
  rw [Equiv.symm_apply_apply]

omit [C.Quasicategory] in
private theorem edgeGapped_mk (F : nerve (posetSub (Edge (I := I)))ᵒᵖ ⟶ C) :
    edgeGapped I C (mk (functionSpaceVertexEquiv _ C F)) ↔
      ∀ (i : I) (hi : i ≠ ⊥), IsZero C (F.app (op ⦋0⦌) (posetOpVertex (diag i hi))) := by
  change (∀ (i : I) (hi : i ≠ ⊥), IsZero C (((functionSpaceVertexEquiv _ C).symm
    (functionSpaceVertexEquiv _ C F)).app (op ⦋0⦌) (posetOpVertex (diag i hi)))) ↔ _
  rw [Equiv.symm_apply_apply]

/-- Gapped objects are the left Kan extensions of their restrictions to the pairs in `Edge`. -/
private theorem revGapped_iff (hC : IsPointed C) (F : nerve (Rev I)ᵒᵖ ⟶ C) :
    revGapped I C (mk (functionSpaceVertexEquiv _ C F)) ↔
      FullInclusionKanExtension.IsPointwiseLeftKan (posetObjProp Edge) F ∧
        edgeGapped I C (mk (functionSpaceVertexEquiv _ C (nerveMap (posetSubIncl Edge) ≫ F))) := by
  rw [revGapped_mk, edgeGapped_mk, isGapped_iff_of_bot, isPointwiseLeftKan_iff hC]
  have e (i : I) : ((revIso I).hom ≫ F).app (op ⦋0⦌) (OrderedPairs.vertex (le_refl i)) =
      F.app (op ⦋0⦌) (posetOpVertex (pair (le_refl i))) :=
    congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have e' (i : I) (hi : i ≠ ⊥) :
      (nerveMap (posetSubIncl Edge) ≫ F).app (op ⦋0⦌) (posetOpVertex (diag i hi)) =
        F.app (op ⦋0⦌) (posetOpVertex (pair (le_refl i))) :=
    congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨e ⊥ ▸ h₁ ⊥, h₂⟩, fun i hi => (e' i hi).symm ▸ e i ▸ h₁ i⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨fun i => ?_, h₂⟩
    by_cases hi : i = ⊥
    · subst hi
      exact (e _).symm ▸ h₁
    · exact (e i).symm ▸ e' i hi ▸ h₃ i hi

/-- A functor is zero on the pairs `(i, i)` exactly when it is the right Kan extension of its
restriction to the pairs `(⊥, i)`. -/
private theorem edgeGapped_iff (hC : IsPointed C) (F : nerve (posetSub (Edge (I := I)))ᵒᵖ ⟶ C) :
    edgeGapped I C (mk (functionSpaceVertexEquiv _ C F)) ↔
      IsPointwiseRightKan (posetObjProp (Low (I := I))) F ∧ True := by
  rw [edgeGapped_mk, isPointwiseRightKan_posetObjProp_iff, and_true]
  constructor
  · intro h u hu
    have := isEmpty_below hu
    refine (isFinal_iff_isLimitDiagram_posetCone_empty _ F _).1 ?_
    obtain ⟨⟨⟨i, j⟩, hij⟩, h₁, h₂⟩ := u
    obtain rfl : i = j := h₂.resolve_left hu
    exact (h i h₁).2
  · intro h i hi
    have := isEmpty_below (u := diag i hi) hi
    obtain ⟨z, hz⟩ := hC
    exact Pointed.isZero_of_isFinal hz
      ((isFinal_iff_isLimitDiagram_posetCone_empty _ F _).2 (h _ hi))

private theorem hasColimitAbove (hC : IsPointed C)
    (hP : ∀ p : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsColimitCocone p c)
    (F : nerve (posetSub (Edge (I := I)))ᵒᵖ ⟶ C) (u : Rev I) : Limits.HasColimitAbove F u := by
  by_cases hu : Edge u
  · exact .of_mem F hu
  obtain ⟨⟨i, j⟩, hij⟩ := u
  by_cases hj : j = ⊥
  · subst hj
    obtain rfl : i = ⊥ := le_bot_iff.1 hij
    obtain ⟨z, hz⟩ := hC
    exact .of_isEmpty (w := pair (le_refl (⊥ : I))) F hz.1
  · obtain ⟨h₀, h⟩ := lt_of_not_edge (h := hij) hu hj
    exact .of_span F (t := pair (bot_le : ⊥ ≤ i)) (x := pair (bot_le : ⊥ ≤ j))
      (y := pair (le_refl i)) ⟨le_rfl, h.le⟩ ⟨bot_le, le_rfl⟩ ⟨bot_le, le_rfl⟩ ⟨le_rfl, h.le⟩
      ⟨hj, .inl rfl⟩ ⟨h₀.ne', .inr rfl⟩ ⟨h₀.ne', .inl rfl⟩ (edge_above h.le)
      (fun _ _ h₁ h₂ => ⟨h₁.1, h₂.2⟩) hP

private theorem hasLimitBelow (hC : IsPointed C)
    (F : nerve (posetSub (Low (I := I)))ᵒᵖ ⟶ C) (u) : Limits.HasLimitBelow F u := by
  by_cases hu : Low u
  · exact .of_mem F hu
  · obtain ⟨z, hz⟩ := hC
    have := isEmpty_below hu
    exact .of_isEmpty F hz.2

variable (I) in
/-- The elements `i ≠ ⊥` as the pairs `(⊥, i)`. -/
private def toLow : {i : I // i ≠ ⊥} ⥤ (posetSub (Low (I := I)))ᵒᵖ where
  obj i := op ⟨⟨pair (bot_le : ⊥ ≤ i.1), i.2, .inl rfl⟩, rfl⟩
  map {i j} f := (homOfLE (X := posetSub (Low (I := I)))
    (x := ⟨⟨pair (bot_le : ⊥ ≤ j.1), j.2, .inl rfl⟩, rfl⟩)
    (y := ⟨⟨pair (bot_le : ⊥ ≤ i.1), i.2, .inl rfl⟩, rfl⟩)
    (show (⊥ : I) ≤ ⊥ ∧ i.1 ≤ j.1 from ⟨le_rfl, leOfHom f⟩)).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

variable (I) in
private def ofLow : (posetSub (Low (I := I)))ᵒᵖ ⥤ {i : I // i ≠ ⊥} where
  obj x := ⟨(ofDual x.unop.1.1).1.2, x.unop.1.2.1⟩
  map {x y} f := homOfLE (X := {i : I // i ≠ ⊥}) (x := ⟨(ofDual x.unop.1.1).1.2, x.unop.1.2.1⟩)
    (y := ⟨(ofDual y.unop.1.1).1.2, y.unop.1.2.1⟩) (leOfHom f.unop).2

private theorem ofLow_comp_toLow : ofLow I ⋙ toLow I = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun x => by
    obtain ⟨⟨⟨⟨⟨i, j⟩, h⟩, h₁⟩, h₂⟩⟩ := x
    obtain rfl : i = ⊥ := h₂
    rfl) fun _ _ _ => Subsingleton.elim _ _

variable (I) in
private def lowIso : nerve {i : I // i ≠ ⊥} ≅ nerve (posetSub (Low (I := I)))ᵒᵖ where
  hom := nerveMap (toLow I)
  inv := nerveMap (ofLow I)
  hom_inv_id := rfl
  inv_hom_id := congrArg nerveMap ofLow_comp_toLow

omit [C.Quasicategory] in
/-- Restriction along an isomorphism is an isomorphism of full subcategories that correspond to
each other. -/
private theorem exists_iso_restriction {A B : SSet.{u}} (e : A ≅ B)
    {L : ObjectProperty ((ihom B).obj C).HomotopyCategory}
    {M : ObjectProperty ((ihom A).obj C).HomotopyCategory}
    (h : ∀ F : A ⟶ C, M (mk (functionSpaceVertexEquiv A C F)) ↔
      L (mk (functionSpaceVertexEquiv B C (e.inv ≫ F)))) :
    ∃ α : (fullSubcategory _ M : SSet.{u}) ≅ (fullSubcategory _ L : SSet.{u}),
      α.hom ≫ (fullSubcategory _ L).ι = (fullSubcategory _ M).ι ≫ (pre e.inv).app C := by
  let α := fullSubcategoryPre (C := C) (P := M) (Q := L) e.inv fun F hF =>
    (mem_fullSubcategory_obj_zero _ _).2 ((h F).1 ((mem_fullSubcategory_obj_zero _ _).1 hF))
  let β := fullSubcategoryPre (C := C) (P := L) (Q := M) e.hom fun F hF =>
    (mem_fullSubcategory_obj_zero _ _).2 ((h _).2 (by
      rw [Iso.inv_hom_id_assoc]; exact (mem_fullSubcategory_obj_zero _ _).1 hF))
  have hα : α ≫ _ = _ := fullSubcategoryPre_ι _ _
  have hβ : β ≫ _ = _ := fullSubcategoryPre_ι _ _
  refine ⟨⟨α, β, ?_, ?_⟩, hα⟩
  · apply (cancel_mono (fullSubcategory _ M).ι).1
    rw [Category.assoc, hβ, reassoc_of% hα, ← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · apply (cancel_mono (fullSubcategory _ L).ι).1
    rw [Category.assoc, hα, reassoc_of% hβ, ← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **Restriction to the pairs that start at the least element.** Let `C` be a pointed
quasicategory with pushouts and let `e` be the map `i ↦ (⊥, i)` from the elements `i ≠ ⊥` to the
pairs. Then the restriction along `e` is a trivial Kan fibration from the gapped objects to all
functors. -/
theorem trivialKanFibrations_restriction (hC : IsPointed C)
    (hP : ∀ p : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsColimitCocone p c)
    {e : nerve {i : I // i ≠ ⊥} ⟶ nerve (OrderedPairs I)}
    (he : ∀ x, (e.app (op ⦋0⦌) x).obj 0 = ⟨(⊥, (x.obj 0).1), bot_le⟩) :
    trivialKanFibrations ((gapped I C).ι ≫ (pre e).app C) := by
  have hmem {B : SSet.{u}} {L : ObjectProperty ((ihom B).obj C).HomotopyCategory} (F : B ⟶ C) :
      functionSpaceVertexEquiv B C F ∈ (fullSubcategory _ L).obj (op ⦋0⦌) ↔
        L (mk (functionSpaceVertexEquiv B C F)) := mem_fullSubcategory_obj_zero _ _
  -- Restriction to the pairs in `Edge` is a trivial Kan fibration by left Kan extension.
  let s₁ := fullSubcategoryPre (C := C) (P := revGapped I C) (Q := edgeGapped I C)
    (nerveMap (posetSubIncl Edge)) fun F h => (hmem _).2 ((revGapped_iff hC F).1 ((hmem _).1 h)).2
  have t₁ : trivialKanFibrations s₁ :=
    trivialKanFibrations_restriction_of_isPointwiseLeftKan (posetFullIso Edge)
      (posetFullIso_hom_ι _) (revGapped_iff hC) (fun F _ x => by
        obtain ⟨u, rfl⟩ := nerveVertex_surjective x
        exact hasColimitAbove hC hP F u.unop) (fullSubcategoryPre_ι _ _)
  -- Restriction to the pairs in `Low` is a trivial Kan fibration by right Kan extension.
  let i₂ := (lowIso I).hom ≫ nerveMap (posetSubIncl (Low (I := I)))
  let s₂ := fullSubcategoryPre (C := C) (P := edgeGapped I C) (Q := ⊤) i₂
    fun F _ => (hmem _).2 trivial
  have t₂ : trivialKanFibrations s₂ :=
    trivialKanFibrations_restriction_of_isPointwiseRightKan (lowIso I ≪≫ posetFullIso Low)
      (by rw [Iso.trans_hom, Category.assoc, posetFullIso_hom_ι]) (edgeGapped_iff hC)
      (fun F _ x => by
        obtain ⟨u, rfl⟩ := nerveVertex_surjective x
        obtain ⟨q, hq, h⟩ := hasLimitBelow hC ((lowIso I).inv ≫ F) u.unop
        exact ⟨q, hq.trans (by simp only [Iso.trans_inv, Category.assoc]), h⟩)
      (fullSubcategoryPre_ι _ _)
  -- The gapped objects are the same as those on the pairs with the reversed order.
  let M : ObjectProperty ((ihom (nerve (OrderedPairs I))).obj C).HomotopyCategory := fun X ↦
    IsGapped ((functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv X))
  obtain ⟨α, hα⟩ := exists_iso_restriction (revIso I) (M := M) (L := revGapped I C) fun F => by
    rw [revGapped_mk, Iso.hom_inv_id_assoc]
    exact (hmem F).symm.trans (mem_gapped_iff F)
  have := isIso_fullSubcategory_top_inclusion ((ihom (nerve {i : I // i ≠ ⊥})).obj C)
  change trivialKanFibrations ((fullSubcategory _ M).ι ≫ (pre e).app C)
  have key : (fullSubcategory _ M).ι ≫ (pre e).app C =
      α.hom ≫ s₁ ≫ s₂ ≫ (fullSubcategory _ ⊤).ι := by
    have h : e = (i₂ ≫ nerveMap (posetSubIncl Edge)) ≫ (revIso I).inv :=
      nerve_hom_ext_of_vertices fun x => (he x).trans rfl
    rw [fullSubcategoryPre_ι, fullSubcategoryPre_ι_assoc, reassoc_of% hα, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← pre_map, ← pre_map, h]
  rw [key]
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
    (trivialKanFibrations.comp_mem _ _ t₁
      (trivialKanFibrations.comp_mem _ _ t₂ (trivialKanFibrations.of_isIso _)))

end HigherAlgebra.GappedObjects
