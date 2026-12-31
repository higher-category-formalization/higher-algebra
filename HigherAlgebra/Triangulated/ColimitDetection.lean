module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Detecting colimit preservation in degree zero

Let `H` be a homological functor that detects zero objects by its integer shifts.
If `H` preserves colimits of a given shape, then a functor commuting with shift by one
preserves colimits of that shape exactly when its composite with `H` does.
For a represented functor the detection hypothesis says that maps from a fixed
object into all shifts of an object detect whether the latter is zero.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

namespace HigherAlgebra.Triangulated

/-- Commutation with a single shift by one suffices for an isomorphism at every
integer. No coherent family of commutation isomorphisms is required. -/
theorem nonempty_shiftIso_of_one {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D)
    (e : shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ)) (n : ℤ) :
    Nonempty (shiftFunctor C n ⋙ F ≅ F ⋙ shiftFunctor D n) := by
  induction n using Int.induction_on with
  | zero => exact ⟨Functor.CommShift.isoZero F ℤ⟩
  | succ n ih =>
    obtain ⟨i⟩ := ih
    exact ⟨Functor.CommShift.isoAdd i e⟩
  | pred n ih =>
    obtain ⟨i⟩ := ih
    have h : (-(n : ℤ) - 1) + 1 = -n := sub_add_cancel _ _
    refine ⟨Functor.fullyFaithfulCancelRight (shiftFunctor D (1 : ℤ)) ?_⟩
    exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (shiftFunctorAdd' C _ _ _ h).symm F ≪≫ i ≪≫
      Functor.isoWhiskerLeft F (shiftFunctorAdd' D _ _ _ h) ≪≫ (Functor.associator _ _ _).symm

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
  [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [Abelian A]

/-- If the shifts of a homological functor detect zero objects, they jointly
reflect isomorphisms. Indeed, a map inverted in every degree has zero cone. -/
theorem jointlyReflectIsomorphisms_shift (H : D ⥤ A) [H.IsHomological]
    (detect : ∀ Z : D, (∀ n : ℤ, IsZero (H.obj (Z⟦n⟧))) → IsZero Z) :
    JointlyReflectIsomorphisms (D := fun _ : ℤ => A) (fun n => shiftFunctor D n ⋙ H) := by
  let : H.ShiftSequence ℤ := Functor.ShiftSequence.tautological H ℤ
  refine ⟨fun {X Y} f hf => ?_⟩
  obtain ⟨Z, g, h, ht, hz⟩ := (H.mem_homologicalKernel_trW_iff f).mpr hf
  exact ((Triangle.mk f g h).isZero₃_iff_isIso₁ ht).mp (detect Z hz)

variable [HasShift C ℤ] (J : Type*) [Category* J] [HasColimitsOfShape J D]

/-- For a functor commuting with the shift by one, preservation of colimits of shape `J`
can be tested in degree zero. The isomorphisms for different shifts need not
be chosen coherently. -/
theorem preservesColimitsOfShape_iff_comp_homological (F : C ⥤ D)
    (comm : shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ))
    (H : D ⥤ A) [H.IsHomological] [PreservesColimitsOfShape J H]
    (detect : ∀ Z : D, (∀ n : ℤ, IsZero (H.obj (Z⟦n⟧))) → IsZero Z) :
    PreservesColimitsOfShape J F ↔ PreservesColimitsOfShape J (F ⋙ H) := by
  constructor
  · intro h
    infer_instance
  intro h
  refine ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
  have pres (n : ℤ) : PreservesColimit (K ⋙ F) (shiftFunctor D n ⋙ H) := by
    infer_instance
  apply (jointlyReflectIsomorphisms_shift H detect).jointlyReflectsColimit
  intro n
  have : PreservesColimitsOfShape J (F ⋙ shiftFunctor D n ⋙ H) := by
    obtain ⟨e⟩ := nonempty_shiftIso_of_one F comm n
    exact preservesColimitsOfShape_of_natIso
      ((Functor.associator (shiftFunctor C n) F H).symm ≪≫
        Functor.isoWhiskerRight e H ≪≫ Functor.associator _ _ _)
  exact isColimitOfPreserves (F ⋙ shiftFunctor D n ⋙ H) hc

/-- In particular, test with the abelian groups of maps out of `S`, provided
that these groups detect zero objects after allowing shifts of the target. -/
theorem preservesColimitsOfShape_iff_comp_preadditiveCoyoneda (F : C ⥤ D)
    (comm : shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ))
    (S : D) [PreservesColimitsOfShape J (preadditiveCoyoneda.obj (op S))]
    (detect : ∀ Z : D, (∀ n : ℤ, Subsingleton (S ⟶ Z⟦n⟧)) → IsZero Z) :
    PreservesColimitsOfShape J F ↔
      PreservesColimitsOfShape J (F ⋙ preadditiveCoyoneda.obj (op S)) :=
  preservesColimitsOfShape_iff_comp_homological J F comm (preadditiveCoyoneda.obj (op S))
    fun Z h => detect Z fun n => AddCommGrpCat.subsingleton_of_isZero (h n)

end HigherAlgebra.Triangulated
