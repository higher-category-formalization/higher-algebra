module

public import LeanFormalizations.Quasicategories.TwistedArrow
import LeanFormalizations.Quasicategories.LeftRightFibrations
import LeanFormalizations.Quasicategories.TwistedArrowHorn
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Twisted arrows of quasicategories

Properties of the twisted-arrow simplicial set `twistedArrow X` and its canonical projection
`twistedArrowProjection X : twistedArrow X ⟶ X ⨯ X.op`:

* `quasicategory_prod`: the binary product of two quasicategories is a quasicategory.
* `quasicategory_of_rightFibrations`: the domain of a right fibration over a quasicategory is a
  quasicategory.
* `eq_twistedArrowProjection_iff`: `twistedArrowProjection X` is uniquely characterized by
  restricting `n`-simplices along the left block `i ↦ i` and right block `i ↦ n + 1 + i`.
* `quasicategory_twistedArrow`: if `X` is a quasicategory, then `twistedArrow X` is a
  quasicategory.
-/

public section

open CategoryTheory Limits Opposite
open AugmentedSimplexCategory (inl' inr' inl'_eval inr'_eval)
open LeanFormalizations.Quasicategories (quasicategory_op rightFibrations
  rightFibrations_le_innerFibrations rightFibrations_twistedArrowProjection
  twistedArrow twistedArrowProjection twistedArrowProjection_fst twistedArrowProjection_snd
  twistedArrowSource_app twistedArrowTarget_app)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

/-- The binary product of two quasicategories is a quasicategory. -/
theorem quasicategory_prod (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] :
    (X ⨯ Y).Quasicategory := by
  have hX : SSet.innerFibrations (terminal.from X) :=
    (SSet.innerFibration_iff _).1 ((SSet.quasicategory_iff_innerFibration X).1 inferInstance)
  have hY : SSet.innerFibrations (terminal.from Y) :=
    (SSet.innerFibration_iff _).1 ((SSet.quasicategory_iff_innerFibration Y).1 inferInstance)
  refine (SSet.quasicategory_iff_innerFibration (X ⨯ Y)).2 ((SSet.innerFibration_iff _).2 ?_)
  intro A B j hj
  refine ⟨fun {f g} _ ↦ ?_⟩
  have : HasLiftingProperty j (terminal.from X) := hX j hj
  have : HasLiftingProperty j (terminal.from Y) := hY j hj
  have sq₁ : CommSq (f ≫ prod.fst) j (terminal.from X) (terminal.from B) :=
    ⟨terminal.hom_ext _ _⟩
  have sq₂ : CommSq (f ≫ prod.snd) j (terminal.from Y) (terminal.from B) :=
    ⟨terminal.hom_ext _ _⟩
  refine ⟨⟨⟨prod.lift sq₁.lift sq₂.lift, prod.hom_ext ?_ ?_, terminal.hom_ext _ _⟩⟩⟩
  · rw [Category.assoc, prod.lift_fst, sq₁.fac_left]
  · rw [Category.assoc, prod.lift_snd, sq₂.fac_left]

/-- The domain of a right fibration over a quasicategory is a quasicategory. -/
theorem quasicategory_of_rightFibrations {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) (hp : rightFibrations p) : X.Quasicategory := by
  have : SSet.InnerFibration p :=
    (SSet.innerFibration_iff p).2 (rightFibrations_le_innerFibrations p hp)
  exact SSet.quasicategory_of_innerFibration p

private theorem inl'_eq_of_val {n : ℕ} (a : ⦋n⦌ ⟶ ⦋n + n + 1⦌)
    (ha : ∀ i, (a.toOrderHom i : ℕ) = i) : a = inl' ⦋n⦌ ⦋n⦌ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext <|
    (ha i).trans (congrArg Fin.val (inl'_eval ⦋n⦌ ⦋n⦌ i)).symm))

private theorem inr'_eq_of_val {n : ℕ} (b : ⦋n⦌ ⟶ ⦋n + n + 1⦌)
    (hb : ∀ i, (b.toOrderHom i : ℕ) = n + 1 + i) : b = inr' ⦋n⦌ ⦋n⦌ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext <|
    (hb i).trans (congrArg Fin.val (inr'_eval ⦋n⦌ ⦋n⦌ i)).symm))

/-- A map `p : twistedArrow X ⟶ X ⨯ X.op` equals `twistedArrowProjection X` if and only if on
every `n`-simplex it restricts along the left block inclusion `i ↦ i` and the right block inclusion
`i ↦ n + 1 + i`. -/
theorem eq_twistedArrowProjection_iff {X : SSet.{u}} (p : twistedArrow X ⟶ X ⨯ X.op) :
    (∀ (n : ℕ) (a b : ⦋n⦌ ⟶ ⦋n + n + 1⦌),
      (∀ i, (a.toOrderHom i : ℕ) = i) → (∀ i, (b.toOrderHom i : ℕ) = n + 1 + i) →
      ∀ s : (twistedArrow X) _⦋n⦌,
        (p ≫ prod.fst).app (op ⦋n⦌) s = X.map a.op s ∧
        SSet.opObjEquiv ((p ≫ prod.snd).app (op ⦋n⦌) s) = X.map b.op s) ↔
    p = twistedArrowProjection X := by
  constructor
  · intro hp
    apply prod.hom_ext
    · rw [twistedArrowProjection_fst]
      refine SSet.hom_ext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      exact ((hp n (inl' ⦋n⦌ ⦋n⦌) (inr' ⦋n⦌ ⦋n⦌)
        (fun i ↦ congrArg Fin.val (inl'_eval ⦋n⦌ ⦋n⦌ i))
        (fun i ↦ congrArg Fin.val (inr'_eval ⦋n⦌ ⦋n⦌ i)) s).1).trans
        (twistedArrowSource_app X s).symm
    · rw [twistedArrowProjection_snd]
      refine SSet.hom_ext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      apply SSet.opObjEquiv.injective
      exact ((hp n (inl' ⦋n⦌ ⦋n⦌) (inr' ⦋n⦌ ⦋n⦌)
        (fun i ↦ congrArg Fin.val (inl'_eval ⦋n⦌ ⦋n⦌ i))
        (fun i ↦ congrArg Fin.val (inr'_eval ⦋n⦌ ⦋n⦌ i)) s).2).trans
        (twistedArrowTarget_app X s).symm
  · rintro rfl n a b ha hb s
    rw [inl'_eq_of_val a ha, inr'_eq_of_val b hb,
      twistedArrowProjection_fst, twistedArrowProjection_snd]
    exact ⟨twistedArrowSource_app X s, twistedArrowTarget_app X s⟩

/-- The twisted-arrow simplicial set of a quasicategory is a quasicategory. -/
theorem quasicategory_twistedArrow (X : SSet.{u}) [X.Quasicategory] :
    (twistedArrow X).Quasicategory := by
  have : X.op.Quasicategory := quasicategory_op
  have : (X ⨯ X.op).Quasicategory := quasicategory_prod X X.op
  exact quasicategory_of_rightFibrations (twistedArrowProjection X)
    (rightFibrations_twistedArrowProjection X)

end HigherAlgebra.Quasicategories
