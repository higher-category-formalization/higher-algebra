module

public import HigherAlgebra.ModelCategory.BifibrantNerve
public import HigherAlgebra.ModelCategory.DerivedAdjunction
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Essential image of a derived left adjoint

For the localization in Higher Algebra, Corollary 2.3.1.8, the essential
image in Proposition 2.3.1.9 can be tested in the ordinary localization of
the model category. The criterion works for any such simplicial Quillen
adjunction, without assuming its derived left adjoint is a localization.
-/

open CategoryTheory HigherToposTheory HomotopicalAlgebra Opposite SSet
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.ModelCategory
noncomputable section

variable {C : Type (u + 1)} [Category.{u} C] [ModelCategory C]
  [EnrichedOrdinaryCategory SSet.{u} C] {F : C ⥤ C} {G : EnrichedFunctor SSet.{u} C C}
  {adj : F ⊣ enrichedUnderlying G} (q : IsQuillenAdjunction adj)
  (cof : ∀ X : C, IsCofibrant X) (hC : IsSimplicialModelCategory.{u} C)
  (h : ∀ X Y : C, IsIso (G.map (F.obj X) Y ≫
    eHomWhiskerRight SSet.{u} (adj.unit.app X) (G.obj Y)))

variable (U : simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C) ⟶
    simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C))
  (hU : IsQuasicategoryLeftAdjoint U (bifibrantRightNerveMap q cof))

local notation "Q" => MorphismProperty.Q (weakEquivalences C)

include h hU in
/-- The comparison identifies a value of the derived functor with the image
of the original left adjoint in the ordinary localization. -/
public theorem bifibrantLeftAdjoint_localized
    (Y : bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C) :
    Nonempty ((bifibrantNerveToLocalization hC).obj
      ((mapHomotopyCategory U).obj (mk ((coherentNerveVertexEquiv _).symm Y))) ≅
      (Q).obj (F.obj Y.down.obj)) := by
  obtain ⟨e⟩ := bifibrantLeftAdjoint_objIso q cof hC h hU Y
  refine ⟨(bifibrantNerveToLocalization hC).mapIso e ≪≫ ?_⟩
  rw [bifibrantNerveToLocalization_obj]
  erw [Equiv.apply_symm_apply]
  exact (Localization.isoOfHom (Q) (weakEquivalences C)
    (FibrantObject.HoCat.iResolutionObj (F.obj Y.down.obj))
    ((weakEquivalence_iff _).mp inferInstance)).symm

include h hU hC in
/-- A vertex belongs to the essential image exactly when it becomes isomorphic
in the ordinary localization to the image of `F` applied to a bifibrant object. -/
public theorem essentialImage_bifibrantLeftAdjoint_iff
    (x : (simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C)) _⦋0⦌) :
    essentialImageProperty U (mk x) ↔
      ∃ Y : bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C,
        Nonempty ((Q).obj ((coherentNerveVertexEquiv _ x).down.obj) ≅
          (Q).obj (F.obj Y.down.obj)) := by
  constructor
  · rintro ⟨z, ⟨e⟩⟩
    let y := z.as.as
    let Y := coherentNerveVertexEquiv _ y
    obtain ⟨ey⟩ := bifibrantLeftAdjoint_localized q cof hC h U hU Y
    dsimp only [Y] at ey
    erw [Equiv.symm_apply_apply] at ey
    exact ⟨Y, ⟨(eqToIso (bifibrantNerveToLocalization_obj hC x)).symm ≪≫
      (bifibrantNerveToLocalization hC).mapIso e.symm ≪≫ ey⟩⟩
  · rintro ⟨Y, ⟨e⟩⟩
    obtain ⟨ey⟩ := bifibrantLeftAdjoint_localized q cof hC h U hU Y
    exact ⟨mk ((coherentNerveVertexEquiv _).symm Y), ⟨(bifibrantNerveToLocalization hC).preimageIso
      (ey ≪≫ e.symm ≪≫ (eqToIso (bifibrantNerveToLocalization_obj hC x)).symm)⟩⟩

end
end HigherAlgebra.ModelCategory
