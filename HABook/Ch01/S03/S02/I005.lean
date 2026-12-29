module

public import HASpec.Ch01.S03.S02.I005
import HigherAlgebra.Nerve.AbelianProjectiveObjects
import HigherToposTheory.Chapter5.AbelianSimplicialProjectivity

/-! # Proof of Higher Algebra, Remark 1.3.2.5 -/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory

universe v u

/-- Higher Algebra, Remark 1.3.2.5, in the corrected form of the statement. An object of an abelian
category is projective exactly when its functor to sets commutes with colimits of simplicial
objects. It is projective in the nerve exactly when it is zero. -/
theorem HABook.projectiveObjectsNerve : HASpec.projectiveObjectsNerve.{v, u} := by
  intro A _ _ Printed
  have h (P : A) : Printed P ↔ IsZero P := HigherAlgebra.isProjectiveObject_nerve_iff_isZero P
  have h' (P : A) (hP : Printed P) : Projective P := ((h P).1 hP).projective
  exact ⟨HigherAlgebra.hasColimitsOfShape_simplexCategoryOp,
    AbelianSimplicialProjectivity.projective_iff_preservesSimplicialColimits, h, h',
    fun H P hP => (h P).1 ((H P).1 hP), fun H P => ⟨fun hP => (h P).2 (H P hP), h' P⟩⟩
