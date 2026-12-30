module

public import HigherAlgebra.Operad.Examples
public import HigherToposTheory.Chapter1.ReedyCategory
public import Mathlib.CategoryTheory.MorphismProperty.Retract
import HigherAlgebra.FinitePointed.UniqueLifting
import HigherAlgebra.Operad.InertActiveFactorization
import HigherToposTheory.Chapter2.NerveSimplices
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument

/-!
# Inert and active morphisms of finite pointed sets

Read an ordinary factorization from a triangle in the nerve. Unique lifting gives
the comparison isomorphism. Closure under retracts then identifies each class
as the orthogonal of the other.
-/

public section

open CategoryTheory HigherToposTheory

universe u

namespace HigherAlgebra.FinitePointed

private abbrev active : MorphismProperty FinitePointed.{u} := fun _ _ p =>
  p.toFun ⁻¹' {none} = {none}

-- Over the identity of the nerve the projected edges are the edges themselves.
-- The three faces give the first map, the second map and their composite.
open HigherToposTheory.NerveSimplices in
private theorem factor (X Z : FinitePointed.{u}) (f : X ⟶ Z) :
    ∃ (Y : FinitePointed.{u}) (i : X ⟶ Y) (a : Y ⟶ Z), inert i ∧ active a ∧ i ≫ a = f := by
  have h := Operad.HasInertLifts.isFactorizationSystem Operad.isInfinityOperad_id.{u}.1
  obtain ⟨σ, hσ, ⟨⟨M, N, g, hg, hgi⟩, _⟩, P, Q, k, hk, hka⟩ :=
    h.exists_factorization (nerveEdge f)
  obtain ⟨A, B, C, i, a, rfl⟩ := triangle_exists σ
  rw [triangle_face01, Category.comp_id] at hg
  rw [triangle_face12, Category.comp_id] at hk
  rw [triangle_face02] at hσ
  have leg {U V M N : FinitePointed.{u}} (W : MorphismProperty FinitePointed.{u})
      {l : U ⟶ V} {r : M ⟶ N} (e : nerveEdge l = nerveEdge r) (hr : W r) : W l := by
    cases arrow_eq_of_edge_eq (f := l) (f' := r) e
    exact hr
  have fac : ∃ (Y : FinitePointed.{u}) (l : A ⟶ Y) (r : Y ⟶ C),
      inert l ∧ active r ∧ l ≫ r = i ≫ a :=
    ⟨B, i, a, leg inert hg hgi, leg active hk hka, rfl⟩
  cases arrow_eq_of_edge_eq (f := i ≫ a) (f' := f) hσ
  exact fac

-- A split inclusion cannot send an ordinary point to the basepoint.
-- Pull the unique preimage back along the retraction.
private theorem inertRetracts : inert.{u}.IsStableUnderRetracts := by
  constructor
  intro A B X Y i j r hj b
  have sec (a) : r.r.left.toFun (r.i.left.toFun a) = a :=
    congrArg (fun k : A ⟶ A => k.toFun a) r.retract_left
  have sec' (a) : r.r.right.toFun (r.i.right.toFun a) = a :=
    congrArg (fun k : B ⟶ B => k.toFun a) r.retract_right
  have w (a) : j.toFun (r.i.left.toFun a) = r.i.right.toFun (i.toFun a) :=
    congrArg (fun k : A ⟶ Y => k.toFun a) r.i_w
  have w' (a) : i.toFun (r.r.left.toFun a) = r.r.right.toFun (j.toFun a) :=
    congrArg (fun k : X ⟶ B => k.toFun a) r.r_w
  cases h : r.i.right.toFun (some b) with
  | none =>
    have bad := sec' (some b)
    rw [h] at bad
    exact False.elim (Option.some_ne_none b (bad.symm.trans r.r.right.map_point))
  | some y =>
    obtain ⟨x, hx, uniq⟩ := hj y
    refine ⟨r.r.left.toFun x, ?_, ?_⟩
    · change i.toFun (r.r.left.toFun x) = some b
      rw [w', hx, ← h, sec']
    · intro a ha
      have he : r.i.left.toFun a = x := uniq _ (by
        change j.toFun (r.i.left.toFun a) = some y
        rw [w, ha, h])
      rw [← he, sec]

private theorem activeRetracts : active.{u}.IsStableUnderRetracts := by
  constructor
  intro A B X Y p q r hq
  change q.toFun ⁻¹' {none} = {none} at hq
  change p.toFun ⁻¹' {none} = {none}
  ext a
  change p.toFun a = none ↔ a = none
  refine ⟨fun ha => ?_, fun h => h.symm ▸ p.map_point⟩
  have w : q.toFun (r.i.left.toFun a) = r.i.right.toFun (p.toFun a) :=
    congrArg (fun k : A ⟶ Y => k.toFun a) r.i_w
  rw [ha] at w
  have hx : r.i.left.toFun a ∈ q.toFun ⁻¹' {none} := w.trans r.i.right.map_point
  rw [hq] at hx
  have sec : r.r.left.toFun (r.i.left.toFun a) = a :=
    congrArg (fun k : A ⟶ A => k.toFun a) r.retract_left
  rw [show r.i.left.toFun a = none from hx] at sec
  exact sec.symm.trans r.r.left.map_point

-- The two composites are forced to be identities by uniqueness for the self-squares.
private theorem comparison :
    ∀ (X Y Y' Z : FinitePointed.{u}) (i : X ⟶ Y) (a : Y ⟶ Z) (i' : X ⟶ Y') (a' : Y' ⟶ Z),
      inert i → active a → inert i' → active a' → i ≫ a = i' ≫ a' →
        ∃! e : Y ≅ Y', i ≫ e.hom = i' ∧ e.hom ≫ a' = a := by
  intro X Y Y' Z i a i' a' hi ha hi' ha' h
  have diag {B C : FinitePointed.{u}} (l : X ⟶ B) (r : C ⟶ Z)
      (hl : inert l) (hr : active r) (f : X ⟶ C) (g : B ⟶ Z) (w : f ≫ r = l ≫ g) :
      ∃! d : B ⟶ C, l ≫ d = f ∧ d ≫ r = g :=
    hasUniqueLiftingProperty_iff.mp (hasUniqueLiftingProperty_of_inert_active l r hl hr)
      (show CommSq f l r g from ⟨w⟩)
  obtain ⟨d, ⟨left, right⟩, uniq⟩ := diag i a' hi ha' i' a h.symm
  obtain ⟨e, ⟨left', right'⟩, _⟩ := diag i' a hi' ha i a' h
  have de : d ≫ e = 𝟙 Y := by
    apply (diag i a hi ha i a rfl).unique
    · exact ⟨by rw [← Category.assoc, left, left'], by rw [Category.assoc, right', right]⟩
    · exact ⟨Category.comp_id _, Category.id_comp _⟩
  have ed : e ≫ d = 𝟙 Y' := by
    apply (diag i' a' hi' ha' i' a' rfl).unique
    · exact ⟨by rw [← Category.assoc, left', left], by rw [Category.assoc, right, right']⟩
    · exact ⟨Category.comp_id _, Category.id_comp _⟩
  exact ⟨⟨d, e, de, ed⟩, ⟨left, right⟩, fun iso hIso => Iso.ext (uniq iso.hom hIso)⟩

private theorem liftOfUnique {A B X Y : FinitePointed.{u}} {i : A ⟶ B} {p : X ⟶ Y}
    (h : HasUniqueLiftingProperty i p) : HasLiftingProperty i p := by
  constructor
  intro f g sq
  obtain ⟨d, ⟨hd, hd'⟩, _⟩ := hasUniqueLiftingProperty_iff.mp h sq
  exact ⟨⟨⟨d, hd, hd'⟩⟩⟩

-- Once both properties are closed under retracts, the two converse directions
-- use the ordinary lifting property and Mathlib’s retract argument.
private theorem system : IsOrthogonalFactorizationSystem inert.{u} active.{u} where
  hasFactorization := by
    constructor
    intro X Z f
    obtain ⟨Y, i, a, hi, ha, fac⟩ := factor X Z f
    exact ⟨⟨Y, i, a, fac, hi, ha⟩⟩
  left_iff f := by
    refine ⟨fun hf _ _ p hp => hasUniqueLiftingProperty_of_inert_active f p hf hp, ?_⟩
    intro h
    obtain ⟨Y, i, a, hi, ha, fac⟩ := factor _ _ f
    let := liftOfUnique (h a ha)
    exact inertRetracts.of_retract (RetractArrow.ofLeftLiftingProperty fac) hi
  right_iff f := by
    refine ⟨fun hf _ _ i hi => hasUniqueLiftingProperty_of_inert_active i f hi hf, ?_⟩
    intro h
    obtain ⟨Y, i, a, hi, ha, fac⟩ := factor _ _ f
    let := liftOfUnique (h i hi)
    exact activeRetracts.of_retract (RetractArrow.ofRightLiftingProperty fac) ha

/-- Inert and active maps of finite pointed sets form an orthogonal factorization
system. The middle object is unique up to a unique compatible isomorphism,
and both classes are closed under retracts. -/
theorem inert_active_factorization_system :
    let active : MorphismProperty FinitePointed.{u} := fun _ _ p => p.toFun ⁻¹' {none} = {none}
    (∀ (X Z : FinitePointed.{u}) (f : X ⟶ Z),
      ∃ (Y : FinitePointed.{u}) (i : X ⟶ Y) (a : Y ⟶ Z), inert i ∧ active a ∧ i ≫ a = f) ∧
      (∀ (X Y Y' Z : FinitePointed.{u}) (i : X ⟶ Y) (a : Y ⟶ Z) (i' : X ⟶ Y') (a' : Y' ⟶ Z),
        inert i → active a → inert i' → active a' → i ≫ a = i' ≫ a' →
          ∃! e : Y ≅ Y', i ≫ e.hom = i' ∧ e.hom ≫ a' = a) ∧
      inert.{u}.IsStableUnderRetracts ∧ active.IsStableUnderRetracts ∧
      IsOrthogonalFactorizationSystem inert active :=
  ⟨factor, comparison, inertRetracts, activeRetracts, system⟩

end HigherAlgebra.FinitePointed
