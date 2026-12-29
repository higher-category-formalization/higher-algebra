module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Preadditive.OfBiproducts

/-!
# The identity matrix of a finite family

Let `x` be a finite family of objects in a category with binary biproducts. A morphism from the
coproduct of `x` to its product is an isomorphism if its matrix is the identity matrix. The category
does not need to be preadditive. Binary biproducts give a sum of morphisms, and the inverse is the
sum of the composites of the projections with the inclusions.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace HigherAlgebra.Additive

variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D] [HasBinaryBiproducts D]

attribute [local instance] SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts

private theorem comp_sum {ι : Type w} (s : Finset ι) {X Y Z : D} (f : X ⟶ Y) (g : ι → (Y ⟶ Z)) :
    f ≫ ∑ i ∈ s, g i = ∑ i ∈ s, f ≫ g i :=
  map_sum (⟨⟨fun g => f ≫ g, comp_zero⟩, SemiadditiveOfBinaryBiproducts.comp_add f⟩ :
    (Y ⟶ Z) →+ (X ⟶ Z)) g s

private theorem sum_comp {ι : Type w} (s : Finset ι) {X Y Z : D} (f : ι → (X ⟶ Y)) (g : Y ⟶ Z) :
    (∑ i ∈ s, f i) ≫ g = ∑ i ∈ s, f i ≫ g :=
  map_sum (⟨⟨fun f => f ≫ g, zero_comp⟩, fun f f' =>
    SemiadditiveOfBinaryBiproducts.add_comp f f' g⟩ : (X ⟶ Y) →+ (X ⟶ Z)) f s

/-- A morphism from a finite coproduct to the product of the same family is an isomorphism if its
matrix is the identity matrix. -/
theorem isIso_of_identityMatrix {ι : Type w} [Finite ι] {x : ι → D} {c : Cofan x} {p : Fan x}
    (hc : IsColimit c) (hp : IsLimit p) (m : c.pt ⟶ p.pt)
    (h₁ : ∀ j, c.inj j ≫ m ≫ p.proj j = 𝟙 (x j))
    (h₀ : ∀ j k, j ≠ k → c.inj j ≫ m ≫ p.proj k = 0) : IsIso m := by
  cases nonempty_fintype ι
  refine ⟨∑ j, p.proj j ≫ c.inj j, Cofan.IsColimit.hom_ext hc _ _ fun j => ?_,
    Fan.IsLimit.hom_ext hp _ _ fun k => ?_⟩
  · rw [comp_sum, comp_sum, Finset.sum_eq_single j (fun k _ hk => ?_)
      fun h => (h (Finset.mem_univ _)).elim, Category.comp_id]
    · have := congrArg (· ≫ c.inj j) (h₁ j)
      simpa only [Category.assoc, Category.id_comp] using this
    · have := congrArg (· ≫ c.inj k) (h₀ j k hk.symm)
      simpa only [Category.assoc, zero_comp] using this
  · rw [sum_comp, sum_comp, Finset.sum_eq_single k (fun j _ hj => ?_)
      fun h => (h (Finset.mem_univ _)).elim, Category.id_comp]
    · rw [Category.assoc, Category.assoc, h₁, Category.comp_id]
    · rw [Category.assoc, Category.assoc, h₀ j k hj, comp_zero]

end HigherAlgebra.Additive
