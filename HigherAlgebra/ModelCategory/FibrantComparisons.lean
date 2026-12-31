module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.AlgebraicTopology.ModelCategory.PathObject

/-!
# Invariance under changes of fibrant objects

Two factorizations of a map as a weak equivalence followed by a fibration
admit a common comparison by trivial fibrations. Consequently any test on
the fibration that is unchanged by precomposition with trivial fibrations
is independent of the factorization (Higher Algebra, Remark 2.3.3.7).

For a test on arrows between fibrant objects, we can instead check invariance
under trivial fibrations on both sides. Brown factorization and a path object
then give invariance under commutative squares with weak equivalences on both
sides. This applies in the slice over the arity nerve in HA 2.3.3.14.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

universe u v

namespace HigherAlgebra.ModelCategory

variable {M : Type u} [Category.{v} M] [ModelCategory M]

section Factorizations

variable {X Y Z S : M} {i : X ⟶ Y} {j : X ⟶ Z} {p : Y ⟶ S} {q : Z ⟶ S}

/-- Factor the map to the pullback of the two fibrations. The resulting
maps to Y and Z are fibrations by base change, and weak equivalences by
two-out-of-three. This needs no right properness or fibrancy of S. -/
theorem exists_common_fibration_factorization (w : i ≫ p = j ≫ q)
    [WeakEquivalence i] [WeakEquivalence j] [Fibration p] [Fibration q] :
    ∃ (W : M) (k : X ⟶ W) (a : W ⟶ Y) (b : W ⟶ Z),
      Cofibration k ∧ WeakEquivalence k ∧
      Fibration a ∧ WeakEquivalence a ∧ Fibration b ∧ WeakEquivalence b ∧
      k ≫ a = i ∧ k ≫ b = j ∧ a ≫ p = b ≫ q := by
  let d := MorphismProperty.factorizationData (trivialCofibrations M) (fibrations M)
    (pullback.lift i j w)
  have ha : d.i ≫ d.p ≫ pullback.fst p q = i := by
    rw [← Category.assoc, d.fac, pullback.lift_fst]
  have hb : d.i ≫ d.p ≫ pullback.snd p q = j := by
    rw [← Category.assoc, d.fac, pullback.lift_snd]
  exact ⟨d.Z, d.i, d.p ≫ pullback.fst p q, d.p ≫ pullback.snd p q, inferInstance,
    inferInstance, inferInstance, weakEquivalence_of_precomp_of_fac ha, inferInstance,
    weakEquivalence_of_precomp_of_fac hb, ha, hb, by rw [Category.assoc, pullback.condition,
      Category.assoc]⟩

/-- A property of fibrations with fixed target is independent of the chosen
factorization into a weak equivalence followed by a fibration, provided that
precomposition by trivial fibrations preserves and reflects the property. -/
theorem iff_of_fibration_factorizations (P : ∀ ⦃A : M⦄, (A ⟶ S) → Prop)
    (pre : ∀ {A B : M} (t : A ⟶ B) (g : B ⟶ S) [Fibration t] [WeakEquivalence t]
      [Fibration g], P (t ≫ g) ↔ P g)
    (w : i ≫ p = j ≫ q) [WeakEquivalence i] [WeakEquivalence j] [Fibration p] [Fibration q] :
    P p ↔ P q := by
  obtain ⟨_, _, a, b, _, _, _, _, _, _, _, _, hab⟩ := exists_common_fibration_factorization w
  exact (pre a p).symm.trans (hab.symm ▸ pre b q)

end Factorizations

section Arrows

variable (P : MorphismProperty M)
  (pre : ∀ {A B D : M} [IsFibrant A] [IsFibrant B] [IsFibrant D] (u : A ⟶ B) (f : B ⟶ D)
    [Fibration u] [WeakEquivalence u], P (u ≫ f) ↔ P f)
  (post : ∀ {A B D : M} [IsFibrant A] [IsFibrant B] [IsFibrant D] (f : A ⟶ B) (v : B ⟶ D)
    [Fibration v] [WeakEquivalence v], P (f ≫ v) ↔ P f)

include post in
/-- Postcomposition by a weak equivalence reduces to the two trivial
fibrations in a Brown factorization of that equivalence. -/
theorem iff_postcomp_of_weakEquivalence {A B D : M} [IsFibrant A] [IsFibrant B] [IsFibrant D]
    (f : A ⟶ B) (v : B ⟶ D) [WeakEquivalence v] : P (f ≫ v) ↔ P f := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (FibrantBrownFactorization v))
  have : IsFibrant d.Z := isFibrant_of_fibration d.r
  have hp := post (f ≫ d.i) d.p
  have hr := post (f ≫ d.i) d.r
  rw [Category.assoc, d.fac] at hp
  rw [Category.assoc, d.i_r, Category.comp_id] at hr
  exact hp.trans hr.symm

include pre post in
/-- Brown factorization gives two trivial fibrations with common source d.Z.
The induced maps d.Z ⟶ D agree after precomposition by d.i. Lift this common
restriction across a path object of D. Both endpoint maps are trivial fibrations. -/
theorem iff_precomp_of_weakEquivalence {A B D : M} [IsFibrant A] [IsFibrant B] [IsFibrant D]
    (u : A ⟶ B) (f : B ⟶ D) [WeakEquivalence u] : P (u ≫ f) ↔ P f := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (FibrantBrownFactorization u))
  have : IsFibrant d.Z := isFibrant_of_fibration d.r
  obtain ⟨Q, hQ⟩ := PathObject.exists_very_good D
  let a := d.r ≫ u ≫ f
  let b := d.p ≫ f
  have sq : CommSq (u ≫ f ≫ Q.ι) d.i Q.p (prod.lift a b) := by
    constructor
    apply prod.hom_ext <;> simp [a, b]
  have h₀ : sq.lift ≫ Q.p₀ = a := by rw [← Q.p_fst, sq.fac_right_assoc, prod.lift_fst]
  have h₁ : sq.lift ≫ Q.p₁ = b := by rw [← Q.p_snd, sq.fac_right_assoc, prod.lift_snd]
  calc
    P (u ≫ f) ↔ P a := (pre d.r _).symm
    _ ↔ P sq.lift := by simpa only [h₀] using post sq.lift Q.p₀
    _ ↔ P b := by simpa only [h₁] using (post sq.lift Q.p₁).symm
    _ ↔ P f := pre d.p _

include pre post in
/-- In a commuting square of fibrant objects whose vertical arrows are weak
equivalences, the horizontal maps satisfy the same test. -/
theorem iff_of_weakEquivalence_square {A B C D : M}
    [IsFibrant A] [IsFibrant B] [IsFibrant C] [IsFibrant D]
    {f : A ⟶ B} {g : C ⟶ D} {u : A ⟶ C} {v : B ⟶ D}
    (sq : CommSq f u v g) [WeakEquivalence u] [WeakEquivalence v] :
    P f ↔ P g := by
  rw [← iff_postcomp_of_weakEquivalence P post f v, sq.w]
  exact iff_precomp_of_weakEquivalence P pre post u g

end Arrows

end HigherAlgebra.ModelCategory
