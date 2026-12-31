module

public import HigherAlgebra.Stable.Generation.CompactExtensions
import HigherAlgebra.Stable.Generation.CompactModel
import HigherToposTheory.Chapter5.AccessibleCompactRanks

/-!
# Presentability of a class generated under extensions and small colimits

Choose a common compactness rank for the given family. Filtered colimits of
compact members of the least class form a presentable subclass closed under
extensions and small colimits. Minimality then gives equality.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherAlgebra.Stable
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

public section

namespace HigherAlgebra.Stable.Generation

/-- A colimit- and extension-closed class containing the given family. -/
@[expose] def Admissible {C : SSet.{u + 1}} {I : Type u} (X : I → C _⦋0⦌)
    (P : ObjectProperty C.HomotopyCategory) : Prop :=
  (∀ i, P (mk (X i))) ∧ ExtClosed P ∧ IsStableUnderSmallColimits.{u, u + 1} P

/-- Intersect all admissible classes. -/
theorem least {C : SSet.{u + 1}} {I : Type u} (X : I → C _⦋0⦌) :
    ∃! P : ObjectProperty C.HomotopyCategory, IsLeast {U | Admissible X U} P := by
  let P : ObjectProperty C.HomotopyCategory := fun Y ↦ ∀ U, Admissible X U → U Y
  have lower : ∀ U, Admissible X U → P ≤ U := fun U hU _ hx ↦ hx U hU
  have col : IsStableUnderSmallColimits.{u, u + 1} P := by
    apply isStableUnderSmallColimits_iff.mpr
    intro K _ q hq hbase U hU
    exact isStableUnderSmallColimits_iff.mp hU.2.2 q hq (fun k ↦ hbase k U hU)
  have ext : ExtClosed P :=
    fun σ hσ ha hb U hU ↦ hU.2.1 σ hσ (ha U hU) (hb U hU)
  have hP : Admissible X P := ⟨fun i U hU ↦ hU.1 i, ext, col⟩
  exact ⟨P, ⟨hP, fun U hU ↦ lower U hU⟩, fun U hU ↦ le_antisymm (hU.2 hP) (lower U hU.1)⟩

/-- The least admissible class coincides with its presentable compact model. -/
theorem presentable {C : SSet.{u + 1}} [C.Quasicategory]
    (hc : IsPresentableQuasicategory.{u, u + 1} C) (st : IsStable C)
    {I : Type u} (X : I → C _⦋0⦌) (P : ObjectProperty C.HomotopyCategory)
    (hP : IsLeast {U | Admissible X U} P) :
    IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C P : SSet.{u + 1}) := by
  obtain ⟨-, κ₀, hacc⟩ := hc.1
  obtain ⟨κ, -, hκ, hx⟩ := exists_forall_isKappaCompactObject_of_small hacc X
  obtain ⟨A, col, pres, ha, mem, witness⟩ := compactModel hc P hP.1.2.2 hκ
  have ext := closesExtensions hc st hκ P A hP.1.2.2 hP.1.2.1 col mem witness
  have eq : P = A := le_antisymm
    (hP.2 ⟨fun i ↦ mem (X i) (hP.1.1 i) (hx i), ext, col⟩) ha
  rw [eq]
  exact pres

end HigherAlgebra.Stable.Generation
