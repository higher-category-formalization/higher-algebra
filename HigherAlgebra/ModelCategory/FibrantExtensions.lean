module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# Weak equivalences and maps to fibrant objects

Let `i : A ⟶ B` be a map in a model category. Suppose that every map from `A` to a fibrant object
extends along `i`, and that two such extensions always agree in the localization. Then `i` is a weak
equivalence (`weakEquivalence_of_forall_isFibrant`).

To prove this, extend a fibrant replacement of `A` along `i` to a map `r : B ⟶ A'`. In the
localization `r` has a left and a right inverse, up to isomorphism, so `r` and `i` are invertible.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory

namespace HigherAlgebra

universe u v

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- A map `i : A ⟶ B` is a weak equivalence if every map from `A` to a fibrant object extends to `B`
and any two extensions of the same map agree in the localization. -/
theorem weakEquivalence_of_forall_isFibrant {A B : C} (i : A ⟶ B)
    (h₁ : ∀ (Z : C) [IsFibrant Z] (a : A ⟶ Z), ∃ b : B ⟶ Z, i ≫ b = a)
    (h₂ : ∀ (Z : C) [IsFibrant Z] (u v : B ⟶ Z), i ≫ u = i ≫ v →
      (weakEquivalences C).Q.map u = (weakEquivalences C).Q.map v) : WeakEquivalence i := by
  let L := (weakEquivalences C).Q
  have repl (X : C) :
      ∃ (X' : C) (j : X ⟶ X'), IsFibrant X' ∧ Cofibration j ∧ WeakEquivalence j := by
    let R := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C)
      (terminal.from X)
    have hj := (mem_trivialCofibrations_iff R.i).1 R.hi
    exact ⟨R.Z, R.i, (isFibrant_iff_of_isTerminal R.p terminalIsTerminal).2
      ((fibration_iff _).2 R.hp), hj⟩
  obtain ⟨A', j, _, _, _⟩ := repl A
  obtain ⟨B', k, _, _, _⟩ := repl B
  obtain ⟨r, hr⟩ := h₁ A' j
  have sq : CommSq (i ≫ k) j (terminal.from B') (terminal.from A') := ⟨terminal.hom_ext _ _⟩
  have iso {X Y : C} (f : X ⟶ Y) [WeakEquivalence f] : IsIso (L.map f) :=
    (weakEquivalence_iff_localization_isIso f).1 inferInstance
  have e₁ : IsIso (L.map i ≫ L.map r) := by
    rw [← L.map_comp, hr]
    exact iso j
  have e₂ : IsIso (L.map r ≫ L.map sq.lift) := by
    rw [← L.map_comp, h₂ B' (r ≫ sq.lift) k (by rw [reassoc_of% hr, sq.fac_left])]
    exact iso k
  have : IsSplitMono (L.map r) :=
    .mk' ⟨L.map sq.lift ≫ inv (L.map r ≫ L.map sq.lift), by simp [← Category.assoc]⟩
  have : IsSplitEpi (L.map r) :=
    .mk' ⟨inv (L.map i ≫ L.map r) ≫ L.map i, by simp⟩
  have : IsIso (L.map r) := isIso_of_mono_of_isSplitEpi _
  exact (weakEquivalence_iff_localization_isIso _).2 (IsIso.of_isIso_comp_right _ (L.map r))

end HigherAlgebra
