module

public import HigherAlgebra.AdjointableDiagrams.DiagramSubcategories
import HigherToposTheory.Chapter1.FunctorSimplicialSets
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Restriction of admissible diagrams

Restriction along a map of simplicial sets preserves admissibility since the composite of an
edge with the map is again an edge. If the inclusion of admissible arrows is a categorical
fibration, the same holds for the inclusion of admissible diagrams of any shape and for
restriction along any monomorphism. In particular this applies to restriction from a simplex
to its boundary for the two adjointable diagram categories in HA 4.7.4.18.
-/

public section

open CategoryTheory MonoidalClosed HigherToposTheory SSet
open LeanFormalizations.Quasicategories (quasicategoryIsofibrations_pre_of_mono)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

variable (E : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop) (Q : SquareCondition.{u})
  {A B C : SSet.{u + 1}}

/-- A family of diagrams factors through the admissible diagrams exactly when its
restriction to every edge factors through the admissible arrows. -/
private theorem range_le_admissibleDiagrams_iff (f : A ⟶ (ihom B).obj catInfinity.{u}) :
    Subcomplex.range f ≤ admissibleDiagrams E Q B ↔
      ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ B,
        Subcomplex.range (f ≫ (pre e).app catInfinity.{u}) ≤ admissibleArrows E Q := by
  rw [admissibleDiagrams_eq_iInf, le_iInf_iff]
  simp only [Subcomplex.range_comp, Subcomplex.image_le_iff]

/-- Precomposition with a map of shapes restricts to admissible diagrams. -/
noncomputable def restrictAdmissible (i : A ⟶ B) :
    (admissibleDiagrams E Q B : SSet.{u + 1}) ⟶ (admissibleDiagrams E Q A : SSet.{u + 1}) :=
  Subcomplex.lift ((admissibleDiagrams E Q B).ι ≫ (pre i).app catInfinity.{u}) (by
    refine (range_le_admissibleDiagrams_iff E Q _).2 fun e ↦ ?_
    rw [Category.assoc, ← NatTrans.comp_app, ← pre_map]
    exact (range_le_admissibleDiagrams_iff E Q (admissibleDiagrams E Q B).ι).1
      (by simp) (e ≫ i))

/-- Restriction commutes strictly with the inclusions into the functor categories. -/
@[reassoc]
theorem restrictAdmissible_ι (i : A ⟶ B) :
    restrictAdmissible E Q i ≫ (admissibleDiagrams E Q A).ι =
      (admissibleDiagrams E Q B).ι ≫ (pre i).app catInfinity.{u} :=
  Subcomplex.lift_ι _ _

/-- Restriction along an identity is the identity. -/
@[simp]
theorem restrictAdmissible_id (A : SSet.{u + 1}) :
    restrictAdmissible E Q (𝟙 A) = 𝟙 _ := by
  rw [← cancel_mono (admissibleDiagrams E Q A).ι, restrictAdmissible_ι, pre_id,
    NatTrans.id_app, Category.comp_id, Category.id_comp]

/-- Restriction along a composite is the composite of the restrictions in reverse order. -/
theorem restrictAdmissible_comp (i : A ⟶ B) (j : B ⟶ C) :
    restrictAdmissible E Q (i ≫ j) = restrictAdmissible E Q j ≫ restrictAdmissible E Q i := by
  rw [← cancel_mono (admissibleDiagrams E Q A).ι, restrictAdmissible_ι, Category.assoc,
    restrictAdmissible_ι, restrictAdmissible_ι_assoc, pre_map, NatTrans.comp_app]

/-- If the inclusion of admissible arrows is a categorical fibration, so is the inclusion
of admissible diagrams of any shape. -/
theorem categoricalFibrations_admissibleDiagrams_ι (B : SSet.{u + 1})
    (h : categoricalFibrations (admissibleArrows E Q).ι) :
    categoricalFibrations (admissibleDiagrams E Q B).ι := by
  intro K L j hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hb : Subcomplex.range b ≤ admissibleDiagrams E Q B := by
    refine (range_le_admissibleDiagrams_iff E Q b).2 fun e ↦ ?_
    have ha : Subcomplex.range (a ≫ (admissibleDiagrams E Q B).ι) ≤ admissibleDiagrams E Q B :=
      (Subfunctor.range_comp_le _ _).trans (by simp)
    let t := Subcomplex.lift _ ((range_le_admissibleDiagrams_iff E Q _).1 ha e)
    have se : CommSq t j (admissibleArrows E Q).ι (b ≫ (pre e).app catInfinity.{u}) :=
      ⟨by rw [Subcomplex.lift_ι, sq.w, Category.assoc]⟩
    have := h j hj
    rw [← se.fac_right]
    exact (Subfunctor.range_comp_le _ _).trans (by simp)
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift b hb, ?_, Subcomplex.lift_ι _ _⟩
  rw [← cancel_mono (admissibleDiagrams E Q B).ι, Category.assoc, Subcomplex.lift_ι, sq.w]

/-- Restriction along a monomorphism is a categorical fibration when the inclusion of
admissible arrows is a categorical fibration. -/
theorem categoricalFibrations_restrictAdmissible (i : A ⟶ B) [Mono i]
    (h : categoricalFibrations (admissibleArrows E Q).ι) :
    categoricalFibrations (restrictAdmissible E Q i) := by
  have : ((ihom A).obj catInfinity.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hr : categoricalFibrations (restrictAdmissible E Q i ≫ (admissibleDiagrams E Q A).ι) := by
    rw [restrictAdmissible_ι]
    exact categoricalFibrations.comp_mem _ _ (categoricalFibrations_admissibleDiagrams_ι E Q B h)
      (categoricalFibrations_of_quasicategoryIsofibrations
        (quasicategoryIsofibrations_pre_of_mono i catInfinity.{u}))
  intro K L j hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  have := hr j hj
  have sq' : CommSq a j (restrictAdmissible E Q i ≫ (admissibleDiagrams E Q A).ι)
      (b ≫ (admissibleDiagrams E Q A).ι) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  refine CommSq.HasLift.mk' ⟨sq'.lift, sq'.fac_left, ?_⟩
  rw [← cancel_mono (admissibleDiagrams E Q A).ι, Category.assoc, sq'.fac_right]

end HigherAlgebra.AdjointableDiagrams
