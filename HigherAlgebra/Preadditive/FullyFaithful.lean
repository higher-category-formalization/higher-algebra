module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Fully faithful functors are additive

A fully faithful functor from a preadditive category with binary products to a preadditive category
is additive. It is an equivalence onto its essential image, and equivalences preserve products.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HigherAlgebra

/-- A fully faithful functor from a preadditive category with binary products to a preadditive
category is additive. -/
theorem additive_of_fullyFaithful {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] [HasBinaryProducts A] (F : A ⥤ B) [F.Full] [F.Faithful] : F.Additive := by
  have : F.toEssImage.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  have h := Functor.additive_of_preserves_binary_products F.toEssImage
  exact ⟨fun {X Y f g} ↦ congrArg (fun k ↦ F.essImage.ι.map k) (h.map_add (f := f) (g := g))⟩

end HigherAlgebra
