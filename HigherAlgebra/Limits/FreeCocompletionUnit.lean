module

public import HigherAlgebra.Quasicategory.ColimitPreservingSubcategory
public import HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import HigherToposTheory.Chapter5.AccKappaSubcategory
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria

/-!
# The functor to the free cocompletion

Let `𝒦` be a class of shapes such that every small quasicategory has a small free cocompletion under
colimits indexed by `𝒦`. We show that the functors from the quasicategories to their free
cocompletions form a natural transformation of functors from `Cat_∞` to `Cat_∞`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
  (edgeOfFunctor edgeFunctor_edgeOfFunctor)
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

noncomputable section

variable {𝒦 : ObjectProperty SSet.{u}}

private theorem exists_leftAdjoint_colimitPreservingSubcategory
    (hfree : ∀ (C : SSet.{u}) [C.Quasicategory], ∃ (P : SSet.{u}) (j : C ⟶ P),
      IsFreeCocompletion 𝒦 ∅ j) :
    ∃ L, IsQuasicategoryLeftAdjoint L (colimitPreservingSubcategory 𝒦).ι := by
  have := quasicategory_colimitPreservingSubcategory 𝒦
  have := quasicategory_catInfinityColimit 𝒦
  have := quasicategory_catInfinityColimit (⊥ : ObjectProperty SSet.{u})
  obtain ⟨L, hL, -⟩ := exists_leftAdjoint_catInfinityColimitInclusion
    (bot_le : (⊥ : ObjectProperty SSet.{u}) ≤ 𝒦) fun C ↦ by
      have := C.1.2
      obtain ⟨P, j, hj⟩ := hfree C.1.1
      refine ⟨⟨⟨P, hj.quasicategory⟩, hj.admits⟩, j, ?_⟩
      have h : colimitDiagramsIndexedBy (⊥ : ObjectProperty SSet.{u}) C.1.1 = ∅ := by
        ext ⟨K, q⟩
        exact ⟨fun h ↦ h.1.elim, False.elim⟩
      rwa [h]
  let e : catInfinityColimit 𝒦 ≅ (colimitPreservingSubcategory 𝒦 : SSet.{u + 1}) :=
    catInfinityColimitIsoSubcategory 𝒦
  have he : e.hom ≫ (colimitPreservingSubcategory 𝒦).ι = catInfinityColimitToCatInfinity 𝒦 :=
    catInfinityColimitIsoSubcategory_hom_ι 𝒦
  refine ⟨catInfinityColimitBotIso.inv ≫ L ≫ e.hom, hL.of_categoricalEquivalences
    (categoricalEquivalences.of_isIso catInfinityColimitBotIso.inv)
    (categoricalEquivalences.of_isIso e.inv) ?_ ?_⟩
  · simpa only [Category.assoc, e.hom_inv_id, Category.comp_id] using .refl _
  · have h : catInfinityColimitInclusion (bot_le : (⊥ : ObjectProperty SSet.{u}) ≤ 𝒦) =
        e.hom ≫ (colimitPreservingSubcategory 𝒦).ι ≫ catInfinityColimitBotIso.inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, catInfinityColimitBotIso_hom,
        catInfinityColimitInclusion_comp_toCatInfinity, he]
    rw [h, e.inv_hom_id_assoc]
    exact .refl _

private theorem catInfinityEdgeOf_edgeFunctor {x y : catInfinity.{u} _⦋0⦌} (e : Edge x y) :
    catInfinityEdgeOf (catInfinity.edgeFunctor e) = SSet.yonedaEquiv.symm e.edge :=
  congrArg Subtype.val (Equiv.symm_apply_apply _ _)

private theorem mem_subcategory_zero_iff (x : catInfinity.{u} _⦋0⦌) :
    x ∈ (colimitPreservingSubcategory 𝒦).obj (op ⦋0⦌) ↔
      AdmitsColimitsIndexedBy 𝒦 (catInfinity.vertexEquiv x).1 :=
  mem_catInfinitySubcategory_zero_iff (P := fun X ↦ AdmitsColimitsIndexedBy 𝒦 X.1)
    (R := fun _ _ f ↦ PreservesColimitsIndexedBy 𝒦 f)
    (fun C _ ↦ PreservesColimitsIndexedBy.id 𝒦 C.1) x

/-- An edge of `Cat_∞` belongs to the subcategory if its functor preserves colimits. -/
private theorem mem_subcategory_iff {x y : catInfinity.{u} _⦋0⦌} (e : Edge x y) :
    e.edge ∈ (colimitPreservingSubcategory 𝒦).obj (op ⦋1⦌) ↔
      AdmitsColimitsIndexedBy 𝒦 (catInfinity.vertexEquiv x).1 ∧
        AdmitsColimitsIndexedBy 𝒦 (catInfinity.vertexEquiv y).1 ∧
          PreservesColimitsIndexedBy 𝒦 (catInfinity.edgeFunctor e) := by
  have h := mem_catInfinitySubcategory_one_iff
    (P := fun X ↦ AdmitsColimitsIndexedBy 𝒦 X.1)
    (R := fun _ _ f ↦ PreservesColimitsIndexedBy 𝒦 f)
    (fun C _ ↦ PreservesColimitsIndexedBy.id 𝒦 C.1)
    ((catInfinity.edgeEquiv _ _).symm (catInfinity.edgeFunctor e))
  rw [Equiv.apply_symm_apply] at h
  exact (iff_of_eq (congrArg (· ∈ (colimitPreservingSubcategory 𝒦).obj (op ⦋1⦌))
    ((Equiv.symm_apply_eq _).1 (catInfinityEdgeOf_edgeFunctor e).symm))).trans h

private theorem admitsColimits_vertex (x : (colimitPreservingSubcategory 𝒦 : SSet.{u + 1}) _⦋0⦌) :
    AdmitsColimitsIndexedBy 𝒦 (catInfinity.vertexEquiv x.1).1 :=
  (mem_subcategory_zero_iff x.1).1 x.2

private theorem exists_edge_subcategory {x y : (colimitPreservingSubcategory 𝒦 : SSet.{u + 1}) _⦋0⦌}
    {f : (catInfinity.vertexEquiv x.1).1 ⟶ (catInfinity.vertexEquiv y.1).1}
    (hf : PreservesColimitsIndexedBy 𝒦 f) :
    ∃ e : Edge x y, catInfinity.edgeFunctor (e.map (colimitPreservingSubcategory 𝒦).ι) = f := by
  obtain ⟨e, rfl⟩ : ∃ e : Edge x.1 y.1, catInfinity.edgeFunctor e = f :=
    ⟨edgeOfFunctor f, edgeFunctor_edgeOfFunctor f⟩
  exact ⟨Edge.mk ⟨e.edge, (mem_subcategory_iff e).2
    ⟨admitsColimits_vertex x, admitsColimits_vertex y, hf⟩⟩
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), rfl⟩

private theorem preservesColimits_edgeFunctor
    {x y : (colimitPreservingSubcategory 𝒦 : SSet.{u + 1}) _⦋0⦌} (e : Edge x y) :
    PreservesColimitsIndexedBy 𝒦
      (catInfinity.edgeFunctor (e.map (colimitPreservingSubcategory 𝒦).ι)) :=
  ((mem_subcategory_iff _).1 e.edge.2).2.2

private theorem isFreeCocompletion_component
    (hfree : ∀ (C : SSet.{u}) [C.Quasicategory], ∃ (P : SSet.{u}) (j : C ⟶ P),
      IsFreeCocompletion 𝒦 ∅ j)
    {L : catInfinity.{u} ⟶ (colimitPreservingSubcategory 𝒦 : SSet.{u + 1})}
    (η : AdjunctionUnitTransformation L (colimitPreservingSubcategory 𝒦).ι)
    (hη : η.IsUnit) (x : catInfinity.{u} _⦋0⦌) :
    IsFreeCocompletion 𝒦 ∅ (catInfinity.edgeFunctor (η.component x)) := by
  have := quasicategory_colimitPreservingSubcategory 𝒦
  have := (catInfinity.vertexEquiv x).2
  let z := L.app (op ⦋0⦌) x
  let G := mapHomotopyCategory (colimitPreservingSubcategory 𝒦).ι
  have := (catInfinity.vertexEquiv z.1).2
  obtain ⟨y, j, hj⟩ : ∃ (y : (colimitPreservingSubcategory 𝒦 : SSet.{u + 1}) _⦋0⦌)
      (j : (catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y.1).1),
        IsFreeCocompletion 𝒦 ∅ j := by
    obtain ⟨P, j, hj⟩ := hfree (catInfinity.vertexEquiv x).1
    obtain ⟨P, rfl⟩ : ∃ P' : SmallQuasicategory.{u}, P = P'.1 := ⟨⟨P, hj.quasicategory⟩, rfl⟩
    obtain ⟨y, rfl⟩ := catInfinity.vertexEquiv.surjective P
    exact ⟨⟨y, (mem_subcategory_zero_iff y).2 hj.admits⟩, j, hj⟩
  have := (catInfinity.vertexEquiv y.1).2
  obtain ⟨k, hk, hjk⟩ := hj.exists_extension (admitsColimits_vertex z)
    (g := catInfinity.edgeFunctor (η.component x)) fun _ _ h ↦ False.elim h
  obtain ⟨a, rfl⟩ : ∃ a : Edge x y.1, catInfinity.edgeFunctor a = j :=
    ⟨edgeOfFunctor j, edgeFunctor_edgeOfFunctor j⟩
  obtain ⟨c, rfl⟩ := exists_edge_subcategory hk
  obtain ⟨φ, hφ⟩ := (η.bijective_component_comp hη x y).2 (homMk a)
  obtain ⟨b, rfl⟩ : ∃ b : Edge z y, homMk b = φ := exists_edge_of_homotopyCategory_hom φ
  have hab := (catInfinity.homMk_comp_eq_iff_areHomotopic _ _ _).1 hφ
  have hac := (catInfinity.homMk_comp_eq_iff_areHomotopic a _ _).2 hjk.symm
  have hbc : homMk b ≫ homMk c = 𝟙 _ := (η.bijective_component_comp hη x z).1
    (((congrArg (homMk (η.component x) ≫ ·) (G.map_comp (homMk b) (homMk c))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map (homMk c)) hφ).trans hac))).trans
      ((congrArg (homMk (η.component x) ≫ ·) (G.map_id _)).trans (Category.comp_id _)).symm)
  let ι := (colimitPreservingSubcategory 𝒦).ι
  have hbc' := (catInfinity.homMk_comp_eq_iff_areHomotopic (b.map ι) (c.map ι) (Edge.id z.1)).1
    (((G.map_comp (homMk b) (homMk c)).symm.trans ((congrArg G.map hbc).trans (G.map_id _))).trans
      (HomotopyCategory.homMk_id _).symm)
  replace hbc' := (congrArg (AreHomotopic · _) (catInfinity.edgeFunctor_id z.1)).mp hbc'
  refine (hj.comp_categoricalEquivalences ((categoricalEquivalences_iff_exists_inverse _).2
    ⟨_, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hj.areHomotopic_of_comp hj.admits
      (hk.comp (preservesColimits_edgeFunctor b)) (.id 𝒦 _) ?_),
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hbc'.symm⟩)).of_areHomotopic hjk
  exact (congrArg₂ AreHomotopic (Category.assoc _ _ _) (Category.comp_id _).symm).mp
    ((hjk.comp_right (catInfinity.edgeFunctor (b.map ι))).trans hab.symm)

/-- Suppose that every small quasicategory has a small free cocompletion under colimits indexed by
`𝒦`. Then there is a natural transformation from the identity of `Cat_∞` to a functor that takes its
values in the subcategory of quasicategories with colimits indexed by `𝒦`, such that the component
at each quasicategory is the functor to a free cocompletion. -/
theorem exists_cocompletion_transformation
    (hfree : ∀ (C : SSet.{u}) [C.Quasicategory], ∃ (P : SSet.{u}) (j : C ⟶ P),
      IsFreeCocompletion 𝒦 ∅ j) :
    ∃ H : catInfinity.{u} ⊗ Δ[1] ⟶ catInfinity.{u}, ι₀ ≫ H = 𝟙 _ ∧
      Subcomplex.range (ι₁ ≫ H) ≤ colimitPreservingSubcategory 𝒦 ∧
      ∀ x : catInfinity.{u} _⦋0⦌, ∃ (P : SmallQuasicategory.{u})
        (j : (catInfinity.vertexEquiv x).1 ⟶ P.1),
          lift (SSet.const x) (𝟙 _) ≫ H = catInfinityEdgeOf j ∧ IsFreeCocompletion 𝒦 ∅ j := by
  have := quasicategory_colimitPreservingSubcategory 𝒦
  obtain ⟨L, hL⟩ := exists_leftAdjoint_colimitPreservingSubcategory hfree
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  refine ⟨η.h, η.h₀, ?_, fun x ↦ ⟨_, _, ?_, isFreeCocompletion_component hfree η hη x⟩⟩
  · rw [η.h₁]
    rintro n _ ⟨y, rfl⟩
    exact (L.app n y).2
  · rw [catInfinityEdgeOf_edgeFunctor, η.component_yoneda]

end

end HigherAlgebra.Limits
