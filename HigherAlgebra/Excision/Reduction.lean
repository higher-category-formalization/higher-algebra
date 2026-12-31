module

public import HigherToposTheory.Chapter2.HFinalInvariance

/-!
# Testing reduction at a final vertex

The reduction condition in HA Definition 1.4.2.1(ii) is independent of the chosen
final vertex. This allows the pointwise test in Remark 1.4.2.3 to use a single
evaluation. The argument works for arbitrary simplicial sets with H-final vertices.
-/

public section

open CategoryTheory Opposite HigherToposTheory.SimplicialMap
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {C D : SSet.{u}} (F : C ⟶ D) {x y : C _⦋0⦌}

/-- The images of two H-final vertices are H-final simultaneously. -/
theorem isHFinal_image_iff (hx : IsHFinal x) (hy : IsHFinal y) :
    IsHFinal (F.app (op ⦋0⦌) x) ↔ IsHFinal (F.app (op ⦋0⦌) y) := by
  obtain ⟨tx⟩ := hx.isTerminal_homotopyCategory
  obtain ⟨ty⟩ := hy.isTerminal_homotopyCategory
  exact isHFinal_iff_of_homotopyCategoryIso
    ((SSet.mapHomotopyCategory F).mapIso (tx.uniqueUpToIso ty))

/-- To preserve all H-final vertices it suffices to preserve one chosen H-final vertex. -/
theorem preservesFinal_iff (hx : IsHFinal x) :
    (∀ z : C _⦋0⦌, IsHFinal z → IsHFinal (F.app (op ⦋0⦌) z)) ↔
      IsHFinal (F.app (op ⦋0⦌) x) :=
  ⟨fun h ↦ h x hx, fun h _ hz ↦ (isHFinal_image_iff F hx hz).mp h⟩

end HigherAlgebra.Excision
