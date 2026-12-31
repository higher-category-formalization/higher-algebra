module

public import HigherAlgebra.Stable.GeneratedOrthogonality
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.Stable.Generation.Presentability
import HigherAlgebra.Stable.Generation.Recognition

/-!
# Accessible t-structures from a small family of objects

The construction used in HA 1.4.3.4 and 1.4.4.13 starts from the right
orthogonal of a small family. Generate the nonnegative part under extensions
and small colimits, then use HA 1.4.4.11 to obtain its presentability and a
t-structure. The generator test identifies the prescribed negative part.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (leftMappingSpace)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable.Generation

/-- A class defined by contractibility of the mapping spaces from a small
family is the part in degrees at most −1 of a unique t-structure. The
nonnegative part of any such t-structure is presentable. -/
public theorem existsUnique_of_orthogonal {D : SSet.{u + 1}} [D.Quasicategory]
    (pres : IsPresentableQuasicategory.{u, u + 1} D) (st : IsStable D)
    (I : Type u) (X : I → D _⦋0⦌) (B : ObjectProperty D.HomotopyCategory)
    (test : ∀ y : D _⦋0⦌, B (mk y) ↔ ∀ i, IsWeaklyContractible (leftMappingSpace (X i) y)) :
    (∃! pq : ObjectProperty D.HomotopyCategory × ObjectProperty D.HomotopyCategory,
      IsTStructure pq.1 pq.2 ∧ shift pq.2 (-1) = B) ∧
    ∀ P Q : ObjectProperty D.HomotopyCategory, IsTStructure P Q → shift Q (-1) = B →
      IsPresentableQuasicategory.{u, u + 1} (fullSubcategory D P : SSet.{u + 1}) := by
  obtain ⟨P, hP, -⟩ := least X
  have hp := presentable pres st X P hP
  obtain ⟨Q, hT, -⟩ := recognition pres st P hp hP.1.2.2 hP.1.2.1
  have eq : shift Q (-1) = B := by
    ext Y
    induction Y using HomotopyCategory.rec with
    | mk y =>
      exact (hT.shift_right_neg_one_iff_of_generated st X hP.1.1
        (fun _ hu ext col ↦ hP.2 ⟨hu, ext, col⟩) y).trans (test y).symm
  constructor
  · refine ⟨(P, Q), ⟨hT, eq⟩, ?_⟩
    rintro ⟨P', Q'⟩ ⟨t', eq'⟩
    obtain ⟨ep, eq''⟩ := t'.eq_of_shift_right_neg_one_eq st hT (eq'.trans eq.symm)
    exact Prod.ext ep eq''
  · intro P' Q' t' eq'
    obtain ⟨rfl, -⟩ := t'.eq_of_shift_right_neg_one_eq st hT (eq'.trans eq.symm)
    exact hp

end HigherAlgebra.Stable.Generation
