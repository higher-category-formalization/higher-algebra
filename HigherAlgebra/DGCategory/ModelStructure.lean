module

public import HigherAlgebra.DGCategory.QuasiEquivalence
public import HigherToposTheory.Chapter1.CombinatorialModelCategory

import HigherAlgebra.DGCategory.Generators
import HigherAlgebra.DGCategory.LocallyPresentable
import HigherAlgebra.DGCategory.MappingPath
import HigherAlgebra.ModelCategory.Recognition
import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunkEnlargement

/-!
# The model structure on differential graded categories

The category of small differential graded categories has a combinatorial model structure. Its weak
equivalences are the quasi-equivalences. Its fibrations are the functors that are surjective on
homogeneous elements and lift homotopy equivalences.
-/

public section

open CategoryTheory MorphismProperty HomotopicalAlgebra HigherToposTheory

universe v u u'

namespace HigherAlgebra.DGCat

private theorem exists_modelCategory (k : Type u) [CommRing k] :
    ∃ M : ModelCategory (DGCat.{u, u} k), letI := M;
      weakEquivalences (DGCat.{u, u} k) = quasiEquivalences k ∧
        HomotopicalAlgebra.fibrations (DGCat.{u, u} k) = fibrations k ∧
        IsCombinatorialModelCategory.{u} (DGCat.{u, u} k) := by
  obtain ⟨I, J, _, _, hI, hJ⟩ := exists_generators.{u} k
  have h := llp_fibrations_le_quasiEquivalences.{u, u} k
  exact ⟨modelCategoryOfRLP _ _ I J hI hJ h, rfl, rfl,
    isCombinatorialModelCategory_modelCategoryOfRLP _ _ I J hI hJ h⟩

/-- The model structure on small differential graded categories. -/
@[instance_reducible]
noncomputable def modelCategory (k : Type u) [CommRing k] : ModelCategory (DGCat.{u, u} k) :=
  (exists_modelCategory k).choose

/-- The model structure on small differential graded categories is combinatorial. Its weak
equivalences are the quasi-equivalences. Its fibrations are the functors that are surjective on
homogeneous elements and lift homotopy equivalences. -/
theorem modelCategory_classes (k : Type u) [CommRing k] :
    letI := modelCategory k
    weakEquivalences (DGCat.{u, u} k) = quasiEquivalences k ∧
      HomotopicalAlgebra.fibrations (DGCat.{u, u} k) = fibrations k ∧
      IsCombinatorialModelCategory.{u} (DGCat.{u, u} k) :=
  (exists_modelCategory k).choose_spec

/-- A category that is equivalent to the category of small differential graded categories has a
unique model structure whose weak equivalences and fibrations are the morphisms that correspond to
quasi-equivalences and to fibrations. This model structure is combinatorial. -/
theorem exists_modelCategory_of_isEquivalence {k : Type u} [CommRing k] {A : Type u'}
    [Category.{v} A] (Φ : A ⥤ DGCat.{u, u} k) [Φ.IsEquivalence] :
    ∃ M : ModelCategory A,
      (letI := M;
        (∀ ⦃C D : A⦄ (F : C ⟶ D), WeakEquivalence F ↔ quasiEquivalences k (Φ.map F)) ∧
        (∀ ⦃C D : A⦄ (F : C ⟶ D), Fibration F ↔ fibrations k (Φ.map F)) ∧
        IsCombinatorialModelCategory.{u} A) ∧
      ∀ M' : ModelCategory A,
        (letI := M';
          (∀ ⦃C D : A⦄ (F : C ⟶ D), WeakEquivalence F ↔ quasiEquivalences k (Φ.map F)) ∧
          ∀ ⦃C D : A⦄ (F : C ⟶ D), Fibration F ↔ fibrations k (Φ.map F)) → M' = M := by
  obtain ⟨h₁, h₂, h₃⟩ := modelCategory_classes k
  obtain ⟨M, hW, hF, hM⟩ := exists_modelCategory_of_equivalence Φ.asEquivalence (modelCategory k) h₃
  rw [h₁] at hW
  rw [h₂] at hF
  refine ⟨M, ⟨fun C D F => ?_, fun C D F => ?_, hM⟩, fun M' ⟨hW', hF'⟩ =>
    EnrichedModel.modelCategory_eq_of_fibrations_weakEquivalences ?_ ?_⟩
  · rw [weakEquivalence_iff, hW]; rfl
  · rw [fibration_iff, hF]; rfl
  · rw [hF]
    ext C D F
    exact (fibration_iff F).symm.trans (hF' F)
  · rw [hW]
    ext C D F
    exact (weakEquivalence_iff F).symm.trans (hW' F)

end HigherAlgebra.DGCat
