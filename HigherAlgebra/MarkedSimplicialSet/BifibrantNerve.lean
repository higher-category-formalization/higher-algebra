module

public import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
public import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
public import HigherToposTheory.Chapter3.MarkedSharpEnrichment
public import HigherToposTheory.Chapter4.CatInfinityMarkedModel
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter4.NecklaceColimit
-- The library defines the comparison of the ∞-category of small ∞-categories with the bifibrant
-- marked simplicial sets, but its formula on mapping spaces and its bijectivity are private.
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel

/-!
# The ∞-category of ∞-categories and marked simplicial sets

The bifibrant objects of the marked model structure are the ∞-categories with marked equivalences.
This gives an equivalence from the ∞-category of small ∞-categories to the coherent nerve of the
simplicial category of bifibrant marked simplicial sets (`exists_equivalenceMarking_functor`). It
sends an ∞-category `C` to `equivalenceMarking C`. On mapping spaces it is compatible with the
inclusions into the simplicial sets of all maps.
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed SSet
open HigherToposTheory (MarkedSSet SmallQuasicategory SmallSimplicialCategory
  bifibrantSimplicialCategory catInfinity catInfinitySimplicial simplicialNerveFunctor
  simplicialULiftExpComparison)
open HigherToposTheory.MarkedCartesianExcellentModel
open HigherToposTheory.MarkedSSet (SharpEnrichment sharpMapIncl)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- The fibrant objects depend only on the cofibrations and the weak equivalences. -/
private theorem isFibrant_iff_rlp (M : ModelCategory MarkedSSet.{u})
    (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
    (X : MarkedSSet.{u}) : IsFibrant X ↔
      (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp
        (Limits.terminal.from X) := by
  rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp, ← hC, ← hW]
  rfl

attribute [local instance] absoluteCartesianModelCategory

noncomputable local instance : EnrichedCategory SSet.{u} MarkedSSet.{u} :=
  inferInstanceAs (EnrichedCategory SSet.{u} SharpEnrichment.{u})

/-- The fibrant objects of the marked model structure are the ∞-categories with marked
equivalences. -/
theorem isFibrant_iff_marked (X : MarkedSSet.{u}) : IsFibrant X ↔ X.obj.Quasicategory ∧
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
      e ∈ X.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  obtain ⟨M, hC, hW, -, hF, -⟩ :=
    HigherToposTheory.MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  exact (isFibrant_iff_rlp _ absoluteCartesianModelCategory_cofibrations
    absoluteCartesianModelCategory_weakEquivalences X).trans
      ((isFibrant_iff_rlp M hC hW X).symm.trans (hF X))

/-- The statement of `exists_equivalenceMarking_functor` for marked simplicial sets with a given
description of the marked edges. -/
private theorem exists_functor (m : ∀ C : SmallQuasicategory.{u}, Set ((Δ[1] : SSet.{u}) ⟶ C.1))
    (c : ∀ (C : SmallQuasicategory.{u}) (x : C.1 _⦋0⦌), SSet.const x ∈ m C)
    (hm : ∀ C, m C = (HigherToposTheory.CatInfinityMarkedModel.markedValue C).marked) :
    ∃ b : ∀ C : SmallQuasicategory.{u}, IsCofibrant (MarkedSSet.mk C.1 (m C) (c C)) ∧
        IsFibrant (MarkedSSet.mk C.1 (m C) (c C)),
      let β (C : SmallQuasicategory.{u}) :
          bifibrantSimplicialCategory.{u, u + 1, u, 0} MarkedSSet.{u} :=
        ⟨⟨MarkedSSet.mk C.1 (m C) (c C), b C⟩⟩
      ∃ (l : ∀ C D : SmallQuasicategory.{u}, (C ⟶[SSet.{u + 1}] D) ⟶ (β C ⟶[SSet.{u + 1}] β D))
        (h₁ : ∀ C, eId SSet.{u + 1} C ≫ l C C = eId SSet.{u + 1} (β C))
        (h₂ : ∀ C D E, eComp SSet.{u + 1} C D E ≫ l C E =
          (l C D ⊗ₘ l D E) ≫ eComp SSet.{u + 1} (β C) (β D) (β E)),
        (∀ C D, l C D ≫ SSet.uliftFunctor.{u + 1, u}.map
            (sharpMapIncl (MarkedSSet.mk C.1 (m C) (c C)) (MarkedSSet.mk D.1 (m D) (c D))) ≫
          simplicialULiftExpComparison.{u, u + 1} C.1 D.1 = catInfinity.homInclusion C D) ∧
        IsCategoricalEquivalence (simplicialNerveFunctor.map (⟨β, l, h₁, h₂⟩ :
          catInfinitySimplicial.{u} ⟶
            bifibrantSimplicialCategory.{u, u + 1, u, 0} MarkedSSet.{u})) := by
  obtain rfl : m = fun C ↦ (HigherToposTheory.CatInfinityMarkedModel.markedValue C).marked :=
    funext hm
  have hC := absoluteCartesianModelCategory_cofibrations.{u}
  let F := HigherToposTheory.CatInfinityMarkedModel.comparison hC isFibrant_iff_marked.{u}
  have : ∀ C D, IsIso (F.map C D) :=
    HigherToposTheory.CatInfinityMarkedModel.comparison_hom_isIso hC isFibrant_iff_marked
  have : IsIso F := HigherToposTheory.isIso_of_bijective_obj F
    (HigherToposTheory.CatInfinityMarkedModel.comparison_obj_bijective hC isFibrant_iff_marked)
  exact ⟨fun C ↦ ⟨HigherToposTheory.CatInfinityMarkedModel.allCofibrant hC _,
      HigherToposTheory.CatInfinityMarkedModel.isFibrant_markedValue isFibrant_iff_marked C⟩,
    fun C D ↦ (HigherToposTheory.CatInfinityMarkedModel.homIso C D).hom, F.map_id, F.map_comp,
    HigherToposTheory.CatInfinityMarkedModel.homIso_hom_inclusion,
    IsCategoricalEquivalence.of_isIso (simplicialNerveFunctor.map F)⟩

/-- The simplicial functor that sends an ∞-category to itself with marked equivalences is an
equivalence from the ∞-category of small ∞-categories to the coherent nerve of the bifibrant marked
simplicial sets. On mapping spaces it is compatible with the inclusions into the simplicial sets of
all maps. -/
theorem exists_equivalenceMarking_functor :
    ∃ b : ∀ C : SmallQuasicategory.{u}, IsCofibrant (equivalenceMarking C.1) ∧
        IsFibrant (equivalenceMarking C.1),
      let β (C : SmallQuasicategory.{u}) :
          bifibrantSimplicialCategory.{u, u + 1, u, 0} MarkedSSet.{u} :=
        ⟨⟨equivalenceMarking C.1, b C⟩⟩
      ∃ (l : ∀ C D : SmallQuasicategory.{u}, (C ⟶[SSet.{u + 1}] D) ⟶ (β C ⟶[SSet.{u + 1}] β D))
        (h₁ : ∀ C, eId SSet.{u + 1} C ≫ l C C = eId SSet.{u + 1} (β C))
        (h₂ : ∀ C D E, eComp SSet.{u + 1} C D E ≫ l C E =
          (l C D ⊗ₘ l D E) ≫ eComp SSet.{u + 1} (β C) (β D) (β E)),
        (∀ C D, l C D ≫ SSet.uliftFunctor.{u + 1, u}.map
            (sharpMapIncl (equivalenceMarking C.1) (equivalenceMarking D.1)) ≫
          simplicialULiftExpComparison.{u, u + 1} C.1 D.1 = catInfinity.homInclusion C D) ∧
        IsCategoricalEquivalence (simplicialNerveFunctor.map (⟨β, l, h₁, h₂⟩ :
          catInfinitySimplicial.{u} ⟶
            bifibrantSimplicialCategory.{u, u + 1, u, 0} MarkedSSet.{u})) :=
  exists_functor (fun C ↦ (equivalenceMarking C.1).marked)
    (fun C ↦ (equivalenceMarking C.1).const_mem) fun C ↦ Set.ext fun e ↦
      (isEquivalenceEdge_iff_nonempty_invStruct e).trans
        (HigherToposTheory.CatInfinityMarkedModel.markedValue_marking C e).symm

end HigherAlgebra
