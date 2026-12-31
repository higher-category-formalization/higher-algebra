module

public import HigherAlgebra.Stable.StableQuasicategory
public import Mathlib.CategoryTheory.Abelian.Basic
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.SuspensionUnit
import HigherAlgebra.Stable.Triangulated
import HigherAlgebra.Triangulated.SplitMonomorphisms

/-!
# Split monomorphisms in the homotopy category of a stable quasicategory

Let `C` be a stable quasicategory. Its homotopy category is additive
(`IsStable.exists_preadditive`). We prove two consequences of the triangulated structure.

* Every split monomorphism in the homotopy category has a cokernel
  (`IsStable.hasCokernel_of_isSplitMono`).
* If the homotopy category is abelian, every map `f` in it has a map `g` with `f ≫ g ≫ f = f`
  (`IsStable.exists_comp_comp_eq_self`).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HigherAlgebra.Pointed HigherAlgebra.Triangulated

universe u

namespace HigherAlgebra.Stable.IsStable

variable {C : SSet.{u}} [C.Quasicategory]

/-- The homotopy category of a stable quasicategory is additive. -/
theorem exists_preadditive (hC : IsStable C) :
    ∃ _ : Preadditive C.HomotopyCategory, HasFiniteBiproducts C.HomotopyCategory := by
  obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  exact ⟨inferInstance, .of_hasFiniteProducts⟩

private theorem exists_pretriangulated (hC : IsStable C) [Preadditive C.HomotopyCategory]
    [HasFiniteProducts C.HomotopyCategory] : ∃ (_ : HasZeroObject C.HomotopyCategory)
      (_ : HasShift C.HomotopyCategory ℤ)
      (_ : ∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive),
      Nonempty (Pretriangulated C.HomotopyCategory) := by
  have : HasZeroObject C.HomotopyCategory := hasZeroObject_of_hasTerminal_object
  have : HasBinaryBiproducts C.HomotopyCategory := .of_hasBinaryProducts
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  have := hC.isEquivalence_mapHomotopyCategory_suspension hσ
  obtain ⟨h₁, h₂, h₃, -⟩ := (triangulationAxioms_iff _ _).1 (hC.triangulationAxioms hσ)
  exact ⟨inferInstance, h₁, h₂, ⟨h₃⟩⟩

/-- In the homotopy category of a stable quasicategory every split monomorphism has a cokernel. -/
theorem hasCokernel_of_isSplitMono (hC : IsStable C) [Preadditive C.HomotopyCategory]
    [HasFiniteProducts C.HomotopyCategory] {X Y : C.HomotopyCategory} (s : X ⟶ Y)
    [IsSplitMono s] : HasCokernel s := by
  obtain ⟨_, _, _, ⟨_⟩⟩ := hC.exists_pretriangulated
  exact Triangulated.hasCokernel_of_isSplitMono s

/-- If the homotopy category of a stable quasicategory is abelian, then every map `f` in it has a
map `g` with `f ≫ g ≫ f = f`. -/
theorem exists_comp_comp_eq_self (hC : IsStable C) [Abelian C.HomotopyCategory]
    {X Y : C.HomotopyCategory} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨_, _, _, ⟨_⟩⟩ := hC.exists_pretriangulated
  exact Triangulated.exists_comp_comp_eq_self f

end HigherAlgebra.Stable.IsStable
