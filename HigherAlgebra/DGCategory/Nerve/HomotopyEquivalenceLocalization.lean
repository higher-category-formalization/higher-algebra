module

public import HigherAlgebra.DGCategory.Cylinder
public import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
import HigherAlgebra.DGCategory.Nerve.CylinderLocalization

/-!
# Inverting chain homotopy equivalences

Let `Q` be a property of chain complexes in a preadditive category, such that every complex with the
property `Q` has a cylinder with the property `Q`. Then the differential graded nerve of the
complexes with the property `Q` is the localization of the nerve of the ordinary category of these
complexes at the chain homotopy equivalences.
-/

public section

open CategoryTheory Opposite HigherToposTheory HigherAlgebra.DGNerve
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Preadditive A] {Q : ObjectProperty (ChainComplex A ℤ)}
  {M : (fullChainComplexDGCategory Q).NerveModel}

private theorem exists_isHomotopyInverse_iff {X Y : Q.FullSubcategory} (f : X ⟶ Y) :
    (∃ g, (fullChainComplexUnderlyingCategory Q).IsHomotopyInverse f g) ↔
      ∃ h : HomotopyEquiv X.obj Y.obj, h.hom = f.hom := by
  constructor
  · rintro ⟨g, h₁, h₂⟩
    obtain ⟨h₁⟩ := (exists_d_eq_chainMapEquivZeroCycles_sub_iff (f.hom ≫ g.hom) (𝟙 _)).1 h₁
    obtain ⟨h₂⟩ := (exists_d_eq_chainMapEquivZeroCycles_sub_iff (g.hom ≫ f.hom) (𝟙 _)).1 h₂
    exact ⟨⟨f.hom, g.hom, h₁, h₂⟩, rfl⟩
  · rintro ⟨h, hf⟩
    refine ⟨⟨h.inv⟩, (exists_d_eq_chainMapEquivZeroCycles_sub_iff (f.hom ≫ h.inv) (𝟙 _)).2 ?_,
      (exists_d_eq_chainMapEquivZeroCycles_sub_iff (h.inv ≫ f.hom) (𝟙 _)).2 ?_⟩
    · exact hf ▸ ⟨h.homotopyHomInvId⟩
    · exact hf ▸ ⟨h.homotopyInvHomId⟩

/-- Suppose that every complex with the property `Q` has a cylinder with the property `Q`. Then the
strict inclusion of the nerve of these complexes in their differential graded nerve is the
localization at the chain homotopy equivalences. -/
theorem isLocalizationAt_homotopyEquiv
    (hQ : ∀ X, Q X → ∃ Z, Q Z ∧ Nonempty ((chainComplexDGCategory A).Cylinder X Z))
    {θ : CategoryTheory.nerve Q.FullSubcategory ⟶ M.toSSet}
    (hθ : ∀ (n : ℕ) (F : ComposableArrows Q.FullSubcategory n),
      (M.equiv n (θ.app (op ⦋n⦌) F)).1 = ofComposableArrows fullChainMapEquivZeroCycles F) :
    IsLocalizationAt (fun _ _ e ↦ ∃ h : HomotopyEquiv _ _,
      h.hom = ((e.edge : ComposableArrows Q.FullSubcategory 1).map
        (homOfLE (Fin.zero_le 1))).hom) θ := by
  have h := isLocalizationAt_isHomotopyInverse (M := M) (U := fullChainComplexUnderlyingCategory Q)
    (fun X => ?_) hθ
  · have e : (fun ⦃x y⦄ (e : (CategoryTheory.nerve Q.FullSubcategory).Edge x y) =>
        ∃ g, (fullChainComplexUnderlyingCategory Q).IsHomotopyInverse
          ((e.edge : ComposableArrows Q.FullSubcategory 1).map (homOfLE (Fin.zero_le 1))) g) =
        fun x y e => ∃ h : HomotopyEquiv _ _, h.hom =
          ((e.edge : ComposableArrows Q.FullSubcategory 1).map (homOfLE (Fin.zero_le 1))).hom :=
      funext fun x => funext fun y => funext fun e => propext (exists_isHomotopyInverse_iff _)
    exact e ▸ h
  · obtain ⟨Z, hZ, ⟨c⟩⟩ := hQ X.obj X.property
    exact ⟨⟨Z, hZ⟩, ⟨{ c with }⟩⟩

end HigherAlgebra.DGCategory.NerveModel
