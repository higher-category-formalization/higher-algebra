module

public import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
public import HigherAlgebra.MarkedSimplicialSet.MappingSpaceInclusion
public import HigherAlgebra.Operad.NaturalPreoperad
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter3.MarkedSharpEnrichment
import HigherAlgebra.MarkedSimplicialSet.AbsoluteEquivalences
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.Operad.Generalized.FamilyEdges
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Quasicategory.ProductProjection
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.EquivalenceCoreKan
-- The description `exists_uncurry_comp_sharpMapIncl_iff` of maps to the mapping space of two marked
-- simplicial sets and the lemma `markedCoreMap_pre_comp_sharpMapIncl` are private in this file.
import all HigherAlgebra.MarkedSimplicialSet.ConstantMappingSpace

/-!
# Mapping spaces into products with `N(Fin∗)`

Let `C` be an ∞-category. An edge of `C × N(Fin∗)` is inert if and only if its component in `C` is
an equivalence and its component in `N(Fin∗)` is inert (`isInertEdge_snd_iff`). So a map over
`N(Fin∗)` from a marked object `B` to `C × N(Fin∗)` that preserves marked edges is the same as a map
from `B` to `C` that sends marked edges to equivalences. This gives an isomorphism of mapping spaces
(`exists_hom_prod_iso`).

If all marked edges of a marked ∞-category `Z` are invertible, then the mapping space from `Z` to
`C` is the largest Kan complex in the ∞-category of functors (`exists_sharpMap_iso_core`).

These descriptions are natural. For `D × N(Fin∗)` they give a map from functors `C ⟶ D` to maps
`C × N(Fin∗) ⟶ D × N(Fin∗)` (`exists_core_to_hom_prod`), and a restriction map along a weak
equivalence `Z ⟶ B`, which is a weak homotopy equivalence (`exists_hom_prod_to_core`).

We also show that the mapping spaces into an ∞-category over `N(Fin∗)` in which inert morphisms have
coCartesian lifts are Kan complexes (`HasInertLifts.kanComplex_hom`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsEquivalenceEdge MarkedSSet simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedSSet (absoluteCartesianEquivalences markedCoreMap sharpMapIncl)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- A pair of invertible edges is an invertible edge of the product. -/
private theorem nonempty_invStruct_lift {A K : SSet.{u}} (a : (Δ[1] : SSet.{u}) ⟶ A)
    (b : (Δ[1] : SSet.{u}) ⟶ K) (ha : Nonempty (Edge.mk' (SSet.yonedaEquiv a)).InvStruct)
    (hb : Nonempty (Edge.mk' (SSet.yonedaEquiv b)).InvStruct) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv (lift a b))).InvStruct := by
  obtain ⟨I⟩ := ha
  obtain ⟨J⟩ := hb
  exact ⟨⟨I.inv.tensor J.inv, I.homInvId.tensor J.homInvId, I.invHomId.tensor J.invHomId⟩⟩

/-- Two subobjects that factor through each other are isomorphic. -/
private theorem exists_iso_of_mono {A B Y : SSet.{u}} (a : A ⟶ Y) (b : B ⟶ Y) [Mono a] [Mono b]
    (f : A ⟶ B) (hf : f ≫ b = a) (g : B ⟶ A) (hg : g ≫ a = b) : ∃ i : A ≅ B, i.hom ≫ b = a :=
  ⟨⟨f, g, by rw [← cancel_mono a, Category.assoc, hg, hf, Category.id_comp],
    by rw [← cancel_mono b, Category.assoc, hf, hg, Category.id_comp]⟩, hf⟩

/-- Let `Z` be a marked simplicial set whose marked edges are invertible. Then the mapping space
from `Z` to an ∞-category `C` with marked equivalences is the largest Kan complex in the ∞-category
of functors from `Z` to `C`. -/
theorem exists_sharpMap_iso_core (Z : MarkedSSet.{u})
    (hZ : ∀ a ∈ Z.marked, Nonempty (Edge.mk' (SSet.yonedaEquiv a)).InvStruct)
    (C : SSet.{u}) [C.Quasicategory] :
    ∃ i : (MarkedSSet.sharpMap Z (equivalenceMarking C) : SSet.{u}) ≅
        (equivalenceCore ((ihom Z.obj).obj C) : SSet.{u}),
      i.hom ≫ (equivalenceCore ((ihom Z.obj).obj C)).ι = sharpMapIncl Z (equivalenceMarking C) := by
  have := kanComplex_sharpMap_equivalenceMarking Z C
  let F := (ihom Z.obj).obj C
  have hF : F.Quasicategory := HigherToposTheory.quasicategory_ihom _ _
  have : (equivalenceCore F : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_equivalenceCore F
  obtain ⟨g, hg⟩ := (exists_uncurry_comp_sharpMapIncl_iff (X := Z) (Y := equivalenceMarking C)
    (uncurry (equivalenceCore F).ι)).2 fun a ha f ↦ by
      refine (isEquivalenceEdge_iff_nonempty_invStruct _).2 ?_
      have hf : Nonempty (Edge.mk' (SSet.yonedaEquiv f)).InvStruct := edge_mem_equivalenceCore_iff.1
        (range_le_equivalenceCore_of_kanComplex (𝟙 _) _ ⟨_, rfl⟩)
      exact (nonempty_invStruct_lift a f (hZ a ha) hf).map fun I ↦
        (I.map (uncurry (equivalenceCore F).ι)).ofEq
          (SSet.yonedaEquiv_comp (lift a f) (uncurry (equivalenceCore F).ι)).symm
  exact exists_iso_of_mono _ _ ((equivalenceCoreLiftEquiv _ _).symm (sharpMapIncl Z _))
    ((equivalenceCoreLiftEquiv _ _).apply_symm_apply _) g (uncurry_injective hg)

namespace Operad

/-- **Mapping spaces into a product.** The mapping space from `B` to `C × N(Fin∗)` is the mapping
space of marked simplicial sets from `B` to `C`, where the equivalences of `C` are marked. -/
theorem exists_hom_prod_iso (B : MarkedOver inertEdges.{u}) (C : SSet.{u}) [C.Quasicategory] :
    ∃ i : (B ⟶[SSet.{u}] naturalPreoperad (snd C FinitePointed.nerve.{u})) ≅
        (MarkedSSet.sharpMap B.obj.left (equivalenceMarking C) : SSet.{u}),
      i.hom ≫ sharpMapIncl B.obj.left (equivalenceMarking C) =
        homInclusion B (naturalPreoperad (snd C FinitePointed.nerve.{u})) ≫
          (ihom B.obj.left.obj).map (fst C FinitePointed.nerve.{u}) := by
  let P := naturalPreoperad (snd C FinitePointed.nerve.{u})
  let p := fst C FinitePointed.nerve.{u}
  have := quasicategory_of_innerFibration (snd C FinitePointed.nerve.{u})
  have hP {K : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ K) (h : K ⟶ C ⊗ FinitePointed.nerve.{u}) :
      e ≫ h ∈ P.obj.left.marked ↔ e ≫ h ≫ snd _ _ ∈ inertEdges ∧ IsEquivalenceEdge (e ≫ h ≫ p) := by
    rw [← Category.assoc, ← Category.assoc]
    exact (Set.ext_iff.1 (marked_naturalPreoperad _) _).trans (isInertEdge_snd_iff _)
  obtain ⟨hw, hm⟩ := (exists_uncurry_comp_homInclusion_iff
    (uncurry (homInclusion B P))).1 ⟨𝟙 _, congrArg uncurry (Category.id_comp _)⟩
  have hm' := (exists_uncurry_comp_sharpMapIncl_iff
    (uncurry (sharpMapIncl B.obj.left (equivalenceMarking C)))).1
      ⟨𝟙 _, congrArg uncurry (Category.id_comp _)⟩
  obtain ⟨f, hf⟩ := (exists_uncurry_comp_sharpMapIncl_iff (X := B.obj.left)
    (Y := equivalenceMarking C) (uncurry (homInclusion B P) ≫ p)).2 fun a ha t ↦
      ((hP _ _).1 (hm a ha t)).2
  let b : B.obj.left.obj ⊗ (MarkedSSet.sharpMap B.obj.left (equivalenceMarking C) : SSet.{u}) ⟶
      C ⊗ FinitePointed.nerve.{u} :=
    lift (uncurry (sharpMapIncl B.obj.left (equivalenceMarking C))) (fst _ _ ≫ B.obj.hom.hom)
  have hb₁ : b ≫ p = uncurry (sharpMapIncl B.obj.left (equivalenceMarking C)) := lift_fst _ _
  have hb₂ : b ≫ snd _ _ = fst _ _ ≫ B.obj.hom.hom := lift_snd _ _
  obtain ⟨g, hg⟩ := (exists_uncurry_comp_homInclusion_iff (X := B) (Y := P) b).2
    ⟨hb₂, fun a ha t ↦ (hP _ b).2 ⟨by
      rw [hb₂, lift_fst_assoc]
      exact B.property a ha, by
      rw [hb₁]
      exact hm' a ha t⟩⟩
  have hf' : f ≫ sharpMapIncl B.obj.left (equivalenceMarking C) =
      homInclusion B P ≫ (ihom B.obj.left.obj).map p :=
    uncurry_injective (hf.trans (uncurry_natural_right _ _).symm)
  have hg' : g ≫ homInclusion B P ≫ (ihom B.obj.left.obj).map p =
      sharpMapIncl B.obj.left (equivalenceMarking C) := by
    apply uncurry_injective
    rw [← Category.assoc]
    exact (uncurry_natural_right _ _).trans ((congrArg (· ≫ p) hg).trans hb₁)
  refine ⟨⟨f, g, ?_, ?_⟩, hf'⟩
  · rw [← cancel_mono (homInclusion B P), Category.assoc, Category.id_comp]
    apply uncurry_injective
    refine (uncurry_natural_left _ _).trans ((congrArg (_ ◁ f ≫ ·) hg).trans ?_)
    apply CartesianMonoidalCategory.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ◁ f ≫ ·) hb₁).trans ?_)
      exact (uncurry_natural_left _ _).symm.trans hf
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ◁ f ≫ ·) hb₂).trans ?_)
      exact (whiskerLeft_fst_assoc _ _ _).trans hw.symm
  · rw [← cancel_mono (sharpMapIncl B.obj.left (equivalenceMarking C)), Category.assoc, hf', hg',
      Category.id_comp]

/-- For ∞-categories `C` and `D`, the product with `N(Fin∗)` gives a map to the mapping space from
`C × N(Fin∗)` to `D × N(Fin∗)`. It is defined on the largest Kan complex in the ∞-category of
functors from `C` to `D`. -/
theorem exists_core_to_hom_prod (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    ∃ κ : (equivalenceCore ((ihom C).obj D) : SSet.{u}) ⟶
        (naturalPreoperad (snd C FinitePointed.nerve.{u}) ⟶[SSet.{u}]
          naturalPreoperad (snd D FinitePointed.nerve.{u})),
      κ ≫ homInclusion _ _ ≫ (ihom (C ⊗ FinitePointed.nerve.{u})).map
          (fst D FinitePointed.nerve.{u}) =
        (equivalenceCore ((ihom C).obj D)).ι ≫ (pre (fst C FinitePointed.nerve.{u})).app D := by
  have := quasicategory_of_innerFibration (snd C FinitePointed.nerve.{u})
  obtain ⟨i, hi⟩ := exists_hom_prod_iso (naturalPreoperad (snd C FinitePointed.nerve.{u})) D
  obtain ⟨j, hj⟩ := exists_sharpMap_iso_core (equivalenceMarking C)
    (fun a ha ↦ (isEquivalenceEdge_iff_nonempty_invStruct a).1 ha) D
  let α : (naturalPreoperad (snd C FinitePointed.nerve.{u})).obj.left ⟶ equivalenceMarking C :=
    ⟨fst C FinitePointed.nerve.{u}, fun {e} he ↦ ((isInertEdge_snd_iff e).1
      ((Set.ext_iff.1 (marked_naturalPreoperad _) e).1 he)).2⟩
  refine ⟨j.inv ≫ markedCoreMap ((pre α).app (equivalenceMarking D)) ≫ i.inv, ?_⟩
  have h₁ := (Iso.inv_comp_eq i).2 hi.symm
  have h₂ := (Iso.inv_comp_eq j).2 hj.symm
  refine (Category.assoc _ _ _).trans ((congrArg (j.inv ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₁).trans (markedCoreMap_pre_comp_sharpMapIncl α _)))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pre α.hom).app D) h₂)

/-- Let `α : Z ⟶ B` be a weak equivalence of marked simplicial sets such that the marked edges of
`Z` are invertible. Restriction along `α` gives a map from the mapping space from `B` to
`C × N(Fin∗)` to the largest Kan complex in the ∞-category of functors from `Z` to `C`. This map is
a weak homotopy equivalence. -/
theorem exists_hom_prod_to_core (B : MarkedOver inertEdges.{u}) {Z : MarkedSSet.{u}}
    (hZ : ∀ a ∈ Z.marked, Nonempty (Edge.mk' (SSet.yonedaEquiv a)).InvStruct)
    {α : Z ⟶ B.obj.left} (hα : absoluteCartesianEquivalences α)
    (C : SSet.{u}) [C.Quasicategory] :
    ∃ κ : (B ⟶[SSet.{u}] naturalPreoperad (snd C FinitePointed.nerve.{u})) ⟶
        (equivalenceCore ((ihom Z.obj).obj C) : SSet.{u}),
      simplicialGeometricWeakEquivalences κ ∧
      κ ≫ (equivalenceCore ((ihom Z.obj).obj C)).ι =
        (homInclusion B (naturalPreoperad (snd C FinitePointed.nerve.{u})) ≫
          (ihom B.obj.left.obj).map (fst C FinitePointed.nerve.{u})) ≫ (pre α.hom).app C := by
  obtain ⟨i, hi⟩ := exists_hom_prod_iso B C
  obtain ⟨j, hj⟩ := exists_sharpMap_iso_core Z hZ C
  refine ⟨i.hom ≫ markedCoreMap ((pre α).app (equivalenceMarking C)) ≫ j.hom,
    MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) (MorphismProperty.comp_mem _ _ _
      ((absoluteCartesianEquivalences_iff α).1 hα C) (MorphismProperty.of_isIso _ _)), ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hj).trans (markedCoreMap_pre_comp_sharpMapIncl α _)))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pre α.hom).app C) hi)

/-- Let `q : X ⟶ N(Fin∗)` be an ∞-category in which inert morphisms have coCartesian lifts. Then the
mapping spaces of marked objects over `N(Fin∗)` into `X` are Kan complexes. -/
theorem HasInertLifts.kanComplex_hom {X : SSet.{u}} [X.Quasicategory]
    {q : X ⟶ FinitePointed.nerve.{u}} (hq : HasInertLifts q) (B : MarkedOver inertEdges.{u}) :
    (B ⟶[SSet.{u}] naturalPreoperad q).KanComplex := by
  have := MarkedOver.isLocallyPresentable const_mem_inertEdges.{u}
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u}
    (C := MarkedOver inertEdges.{u})
  have : HasFiniteLimits (MarkedOver inertEdges.{u}) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (MarkedOver inertEdges.{u}) :=
    hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  exact kanComplex_mapping const_mem_inertEdges B (isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.2
    ⟨(HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›,
      marked_naturalPreoperad q, hq⟩)

end Operad

end HigherAlgebra
