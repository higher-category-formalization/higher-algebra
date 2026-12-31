module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter4.CatInfinityMarkedSimplicialModel
import HigherToposTheory.Chapter6.AccessibleBousfieldLocalizationsUnconditional
-- The definition of the simplicial enrichment of the category of marked simplicial sets is not
-- exposed. It has to be compared with the enrichment by the marked mapping spaces.
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# The ∞-category of small ∞-categories is presentable

The ∞-category of small ∞-categories is isomorphic to the simplicial nerve of the bifibrant objects
of the model category of marked simplicial sets. This model category is combinatorial and
simplicial, so its underlying ∞-category is presentable.
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory SSet HigherToposTheory
open HigherToposTheory.MarkedSSet (SharpEnrichment)
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable

/-- Lifting the type of objects does not change a simplicial category up to isomorphism. -/
private noncomputable def liftObjectsIso (A : Type (u + 1)) [EnrichedCategory SSet.{u} A] :
    letI := uliftEnrichment.{u, u + 1, u} A
    simplicialEnrichmentULift.{u, u + 1} (ULift.{u} A) ≅
      simplicialEnrichmentULift.{u, u + 1} A := by
  letI := uliftEnrichment.{u, u + 1, u} A
  exact {
    hom :=
      { obj X := (show ULift A from X).down
        map _ _ := 𝟙 _
        map_id _ := Category.comp_id _
        map_comp _ _ _ := (Category.comp_id _).trans
          (((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm) }
    inv :=
      { obj X := ULift.up (show A from X)
        map _ _ := 𝟙 _
        map_id _ := Category.comp_id _
        map_comp _ _ _ := (Category.comp_id _).trans
          (((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm) }
    hom_inv_id := EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by simp; rfl
    inv_hom_id := EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by simp; rfl }

/-- The two forms of the underlying ∞-category of a simplicial model category are isomorphic. -/
private noncomputable def bifibrantNerveIso (A : Type (u + 1)) [Category.{u} A]
    [SimplicialCategory A] [ModelCategory A] :
    simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, u + 1, u, 0} A) ≅
      bifibrantNerve A :=
  (simplicialNerveFunctor.mapIso (liftObjectsIso (BifibrantObject A))).trans
    (simplicialNerveEnrichmentULiftIso.{u, u + 1} (BifibrantObject A))

/-- Presentability is invariant under isomorphism. -/
theorem isPresentableQuasicategory_of_iso {X Y : SSet.{u + 1}} [X.Quasicategory] (e : X ≅ Y)
    (h : IsPresentableQuasicategory.{u, u + 1} X) : IsPresentableQuasicategory.{u, u + 1} Y := by
  have := quasicategory_of_iso e.symm
  exact (isPresentableQuasicategory_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso e.hom)).1 h

/-- The coherent nerve of the bifibrant objects of a combinatorial simplicial model category is
presentable. -/
theorem isPresentableQuasicategory_nerve_bifibrantSimplicialCategory {A : Type (u + 1)}
    [Category.{u} A] [SimplicialCategory A] [ModelCategory A]
    (hcomb : IsCombinatorialModelCategory.{u} A) (hS : IsSimplicialModelCategory.{u} A)
    [(simplicialNerveFunctor.obj
      (bifibrantSimplicialCategory.{u, u + 1, u, 0} A)).Quasicategory] :
    IsPresentableQuasicategory.{u, u + 1}
      (simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, u + 1, u, 0} A)) :=
  have := quasicategory_of_iso (bifibrantNerveIso A).symm
  isPresentableQuasicategory_of_iso (bifibrantNerveIso A).symm
    (isPresentableQuasicategory_bifibrantNerve hcomb hS)

/-- The ∞-category of small ∞-categories is presentable. -/
theorem isPresentableQuasicategory_catInfinity :
    IsPresentableQuasicategory.{u, u + 1} catInfinity.{u} := by
  obtain ⟨M, G, hC, hW, -, -, hS, hP, hI, hG, hI', hG', ⟨e⟩⟩ :=
    CatInfinityMarkedModel.exists_absoluteSimplicialModelNerveIso.{u}
  let : ModelCategory SharpEnrichment.{u} := M
  let : SimplicialCategory SharpEnrichment.{u} :=
    CatInfinityMarkedModel.sharpEnrichedOrdinaryCategory
  have : IsLocallyPresentable.{u} SharpEnrichment.{u} := hP
  have : MorphismProperty.IsSmall.{u} (C := SharpEnrichment.{u})
    MarkedSSet.cofibrationGenerators := hI
  have : MorphismProperty.IsSmall.{u} (C := SharpEnrichment.{u}) G := hG
  have hcomb : IsCombinatorialModelCategory.{u} SharpEnrichment.{u} :=
    { isLocallyPresentable := hP
      exists_generatingCofibrations := ⟨_, hI, by
        refine Eq.trans ?_ (weakSaturation_eq_llp_rlp_of_isLocallyPresentable _).symm
        exact (trivialFibrations_llp _).symm.trans (congrArg MorphismProperty.llp hI'.symm)⟩
      exists_generatingTrivialCofibrations := ⟨G, hG, by
        refine Eq.trans ?_ (weakSaturation_eq_llp_rlp_of_isLocallyPresentable _).symm
        exact (fibrations_llp _).symm.trans (congrArg MorphismProperty.llp hG'.symm)⟩ }
  have h := isPresentableQuasicategory_bifibrantNerve hcomb hS
  have i : catInfinity.{u} ≅ bifibrantNerve SharpEnrichment.{u} :=
    e.trans (bifibrantNerveIso SharpEnrichment.{u})
  have : (bifibrantNerve SharpEnrichment.{u}).Quasicategory := quasicategory_of_iso i.symm
  exact isPresentableQuasicategory_of_iso i.symm h

end HigherAlgebra.Presentable
