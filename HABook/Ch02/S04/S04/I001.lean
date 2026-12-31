module

public import HASpec.Ch02.S04.S04.I001
import HigherAlgebra.Operad.CoproductDiagrams
import Mathlib.Algebra.BigOperators.Fin

/-!
# The wreath-product construction

Finite sequences in an ordinary category form a category whose morphisms consist of a
pointed map and a component morphism for each surviving input.
-/

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherAlgebra.FinitePointed (ChosenInput)
open HigherToposTheory (nerveEdge)
open HigherToposTheory.CocartesianSliceExponentials
open scoped Simplicial BigOperators

universe u

namespace HABook

private abbrev Input (M : FinitePointed.{u}) := ULift.{u} (Fin M.arity)
private abbrev Sequence (J : Type u) := Σ M : FinitePointed.{u}, Input M → J

private abbrev SequenceHom {J : Type u} [SmallCategory J] (A D : Sequence J) :=
  Σ α : A.1 ⟶ D.1, ∀ (i : Input A.1) (j : Input D.1),
    α.toFun (some i) = some j → (A.2 i ⟶ D.2 j)

private theorem survives_comp {A D E : FinitePointed.{u}} (f : A ⟶ D) (g : D ⟶ E)
    {i : Input A} {j : Input D} {k : Input E}
    (hf : f.toFun (some i) = some j) (hg : g.toFun (some j) = some k) :
    (f ≫ g).toFun (some i) = some k := by
  change g.toFun (f.toFun (some i)) = some k
  rw [hf, hg]

private theorem pointed_none {A D : FinitePointed.{u}} (f : A ⟶ D) :
    f.toFun none = none :=
  f.map_point

private def sequenceId {J : Type u} [SmallCategory J] (A : Sequence J) :
    SequenceHom A A :=
  ⟨𝟙 _, fun i j h ↦ (Option.some.inj h : i = j) ▸ 𝟙 (A.2 i)⟩

private def componentComp {J : Type u} [SmallCategory J] {A D E : Sequence J}
    (f : SequenceHom A D) (g : SequenceHom D E) (i : Input A.1) (k : Input E.1) :
    (v : Option (Input D.1)) → f.1.toFun (some i) = v →
      g.1.toFun v = some k → (A.2 i ⟶ E.2 k) := fun v ↦
    match v with
    | none => fun _ h ↦ by
        rw [pointed_none] at h
        contradiction
    | some j => fun hf hg ↦ f.2 i j hf ≫ g.2 j k hg

private def sequenceComp {J : Type u} [SmallCategory J] {A D E : Sequence J}
    (f : SequenceHom A D) (g : SequenceHom D E) : SequenceHom A E :=
  ⟨f.1 ≫ g.1, fun i k h ↦ componentComp f g i k (f.1.toFun (some i)) rfl h⟩

private theorem sequenceComp_component {J : Type u} [SmallCategory J] {A D E : Sequence J}
    (f : SequenceHom A D) (g : SequenceHom D E)
    {i : Input A.1} {j : Input D.1} {k : Input E.1}
    (hf : f.1.toFun (some i) = some j) (hg : g.1.toFun (some j) = some k) :
    (sequenceComp f g).2 i k (survives_comp f.1 g.1 hf hg) = f.2 i j hf ≫ g.2 j k hg := by
  have eval (v : Option (Input D.1)) (hv : v = some j)
      (h₁ : f.1.toFun (some i) = v) (h₂ : g.1.toFun v = some k) :
      componentComp f g i k v h₁ h₂ = f.2 i j hf ≫ g.2 j k hg := by
    subst v
    rfl
  exact eval _ hf _ _

private theorem sequenceHom_ext {J : Type u} [SmallCategory J] {A D : Sequence J}
    {f g : SequenceHom A D} (h : f.1 = g.1)
    (component : ∀ i j (hf : f.1.toFun (some i) = some j)
      (hg : g.1.toFun (some i) = some j), f.2 i j hf = g.2 i j hg) : f = g := by
  cases f with
  | mk α f =>
    cases g with
    | mk β g =>
      dsimp at h
      subst β
      congr
      funext i j hi
      exact component i j hi hi

private theorem intermediateInput {A D E : FinitePointed.{u}} (f : A ⟶ D) (g : D ⟶ E)
    {i : Input A} {k : Input E} (h : (f ≫ g).toFun (some i) = some k) :
    ∃ j : Input D, f.toFun (some i) = some j ∧ g.toFun (some j) = some k := by
  change g.toFun (f.toFun (some i)) = some k at h
  cases hi : f.toFun (some i) with
  | none => rw [hi, pointed_none] at h; contradiction
  | some j => exact ⟨j, rfl, hi ▸ h⟩

private instance sequenceCategory {J : Type u} [SmallCategory J] : SmallCategory (Sequence J) where
  Hom := SequenceHom
  id := sequenceId
  comp := sequenceComp
  id_comp f := by
    apply sequenceHom_ext (f := sequenceComp (sequenceId _) f) (Category.id_comp f.1)
    intro i j _ h
    rw [sequenceComp_component (sequenceId _) f (i := i) (j := i) (k := j) rfl h]
    exact Category.id_comp _
  comp_id f := by
    apply sequenceHom_ext (f := sequenceComp f (sequenceId _)) (Category.comp_id f.1)
    intro i j _ h
    rw [sequenceComp_component f (sequenceId _) (i := i) (j := j) (k := j) h rfl]
    exact Category.comp_id _
  assoc f g h := by
    apply sequenceHom_ext (Category.assoc f.1 g.1 h.1)
    intro i l hl _
    change ((f.1 ≫ g.1) ≫ h.1).toFun (some i) = some l at hl
    obtain ⟨k, hk, hl⟩ := intermediateInput (f.1 ≫ g.1) h.1 hl
    obtain ⟨j, hj, hk⟩ := intermediateInput f.1 g.1 hk
    rw [sequenceComp_component (sequenceComp f g) h
      (survives_comp f.1 g.1 hj hk) hl, sequenceComp_component f g hj hk,
      sequenceComp_component f (sequenceComp g h) hj (survives_comp g.1 h.1 hk hl),
      sequenceComp_component g h hk hl, Category.assoc]

private def sequenceProjection {J : Type u} [SmallCategory J] :
    Sequence J ⥤ FinitePointed.{u} where
  obj A := A.1
  map f := f.1

end HABook
