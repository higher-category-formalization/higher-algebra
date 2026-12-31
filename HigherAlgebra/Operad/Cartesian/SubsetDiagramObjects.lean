module

public import HigherAlgebra.Operad.Cartesian.SubsetFamilies
public import HigherAlgebra.Operad.SubsetDiagrams
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Operad.SubsetDiagramEdges
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

/-!
# Objects that classify diagrams on chosen subsets

Let `D` be a simplicial set. Consider maps `q : E ⟶ N(Fin∗)` together with a map `ev` to `D` from
the base change of `q` along the category of finite pointed sets with a chosen subset. The pair
`(q, ev)` classifies diagrams on chosen subsets (`IsSubsetDiagramObject q ev`) if every map `f` from
`K` to `E` over `N(Fin∗)` is the same as a map to `D` from the base change of `K`. Such a pair is
unique up to isomorphism, and `SubsetDiagrams.classifier D` is a model. We transport two facts from
this model to all others: if `D` is a quasicategory, then `q` is a coCartesian fibration, and an
edge over `α : M ⟶ N` is coCartesian if and only if `ev` inverts it on the pairs of `α⁻¹ T` and `T`
for every subset `T` of `N`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherAlgebra.FinitePointed.ChosenSubset hiding lift
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge nerveEdge)
open scoped Simplicial

universe u

noncomputable section

namespace HigherAlgebra.Operad

variable {D E E' K L : SSet.{u}} {q : E ⟶ FinitePointed.nerve.{u}}
  {q' : E' ⟶ FinitePointed.nerve.{u}} {k : K ⟶ FinitePointed.nerve.{u}}
  {l : L ⟶ FinitePointed.nerve.{u}}

/-- The map between base changes given by a map over the nerve of finite pointed sets. -/
def subsetPairsMap (f : K ⟶ E) (hf : f ≫ q = k) :
    pullback k (nerveMap projection.{u}) ⟶ pullback q (nerveMap projection.{u}) :=
  pullback.lift (pullback.fst k (nerveMap projection) ≫ f) (pullback.snd k (nerveMap projection))
    (by rw [Category.assoc, hf, pullback.condition])

/-- The map between base changes of a composite. -/
theorem subsetPairsMap_comp (g : L ⟶ K) (hg : g ≫ k = l) (f : K ⟶ E) (hf : f ≫ q = k) :
    subsetPairsMap g hg ≫ subsetPairsMap f hf =
      subsetPairsMap (g ≫ f) (by rw [Category.assoc, hf, hg]) := by
  apply pullback.hom_ext
  · simp only [subsetPairsMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [subsetPairsMap, Category.assoc, pullback.lift_snd]

/-- The composite of a pair of maps with the map between base changes. -/
theorem lift_comp_subsetPairsMap (f : K ⟶ E) (hf : f ≫ q = k) (a : L ⟶ K)
    (b : L ⟶ nerve ChosenSubset.{u}) (h : a ≫ k = b ≫ nerveMap projection) :
    pullback.lift a b h ≫ subsetPairsMap f hf =
      pullback.lift (a ≫ f) b (by rw [Category.assoc, hf, h]) := by
  apply pullback.hom_ext
  · simp only [subsetPairsMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [subsetPairsMap, Category.assoc, pullback.lift_snd]

/-- The map between base changes given by the identity. -/
theorem subsetPairsMap_id : subsetPairsMap (𝟙 E) (Category.id_comp q) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [subsetPairsMap, pullback.lift_fst, Category.comp_id, Category.id_comp]
  · simp only [subsetPairsMap, pullback.lift_snd, Category.id_comp]

/-- A pair of `q : E ⟶ N(Fin∗)` and a map `ev` from its base change to `D` classifies diagrams on
chosen subsets if maps from `K` to `E` over `N(Fin∗)` correspond to maps from the base change of `K`
to `D`. -/
def IsSubsetDiagramObject (q : E ⟶ FinitePointed.nerve.{u})
    (ev : pullback q (nerveMap projection.{u}) ⟶ D) : Prop :=
  ∀ (K : SSet.{u}) (k : K ⟶ FinitePointed.nerve.{u}),
    Function.Bijective fun f : {f : K ⟶ E // f ≫ q = k} ↦ subsetPairsMap f.1 f.2 ≫ ev

/-- The diagram of a map to the classifier is the pullback of the universal diagram. -/
private theorem subsetPairsMap_comp_diagramEquiv (f : K ⟶ (SubsetDiagrams.classifier D).left)
    (hf : f ≫ (SubsetDiagrams.classifier D).hom = k) :
    subsetPairsMap f hf ≫ SubsetDiagrams.diagramEquiv D (SubsetDiagrams.classifier D).hom (𝟙 _) =
      SubsetDiagrams.diagramEquiv D k (Over.homMk f hf) := by
  have hi := SubsetDiagrams.diagramEquiv_naturality (C := D) (Over.homMk f hf)
    (𝟙 (SubsetDiagrams.classifier D))
  refine Eq.trans (congrArg (· ≫ _) ?_) (hi.symm.trans
    (congrArg (SubsetDiagrams.diagramEquiv D k) (Category.comp_id _)))
  apply pullback.hom_ext
  · rw [subsetPairsMap, pullback.lift_fst, pullback.lift_fst]
    rfl
  · rw [subsetPairsMap, pullback.lift_snd, pullback.lift_snd, Category.comp_id]

/-- The simplicial set `classifier D` classifies diagrams on chosen subsets. -/
theorem isSubsetDiagramObject_classifier (D : SSet.{u}) :
    IsSubsetDiagramObject (SubsetDiagrams.classifier D).hom
      (SubsetDiagrams.diagramEquiv D (SubsetDiagrams.classifier D).hom (𝟙 _)) := by
  intro K k
  refine (Function.Bijective.of_comp_iff' (SubsetDiagrams.diagramEquiv D k).symm.bijective _).1 ?_
  refine ⟨fun f g hfg ↦ Subtype.ext ?_, fun F ↦ ⟨⟨F.left, Over.w F⟩, ?_⟩⟩
  · have := (SubsetDiagrams.diagramEquiv D k).symm.injective hfg
    dsimp only at this
    rw [subsetPairsMap_comp_diagramEquiv, subsetPairsMap_comp_diagramEquiv] at this
    exact congrArg (fun F ↦ F.left) ((SubsetDiagrams.diagramEquiv D k).injective this)
  · rw [Function.comp_apply, subsetPairsMap_comp_diagramEquiv, Equiv.symm_apply_apply]
    rfl

variable {ev : pullback q (nerveMap projection.{u}) ⟶ D}
  {ev' : pullback q' (nerveMap projection.{u}) ⟶ D}

/-- Two objects that classify diagrams on chosen subsets are isomorphic. -/
theorem IsSubsetDiagramObject.exists_iso (h : IsSubsetDiagramObject q ev)
    (h' : IsSubsetDiagramObject q' ev') :
    ∃ (φ : E ≅ E') (hφ : φ.hom ≫ q' = q), subsetPairsMap φ.hom hφ ≫ ev' = ev := by
  obtain ⟨⟨f, hf⟩, hf'⟩ := (h' E q).2 ev
  obtain ⟨⟨g, hg⟩, hg'⟩ := (h E' q').2 ev'
  have h₁ : f ≫ g = 𝟙 E := by
    have := @(h E q).1 ⟨f ≫ g, by rw [Category.assoc, hg, hf]⟩ ⟨𝟙 E, Category.id_comp q⟩ (by
      change subsetPairsMap (f ≫ g) _ ≫ ev = subsetPairsMap (𝟙 E) _ ≫ ev
      rw [← subsetPairsMap_comp f hf g hg, Category.assoc, subsetPairsMap_id, Category.id_comp]
      exact (congrArg _ hg').trans hf')
    exact congrArg Subtype.val this
  have h₂ : g ≫ f = 𝟙 E' := by
    have := @(h' E' q').1 ⟨g ≫ f, by rw [Category.assoc, hf, hg]⟩ ⟨𝟙 E', Category.id_comp q'⟩ (by
      change subsetPairsMap (g ≫ f) _ ≫ ev' = subsetPairsMap (𝟙 E') _ ≫ ev'
      rw [← subsetPairsMap_comp g hg f hf, Category.assoc, subsetPairsMap_id, Category.id_comp]
      exact (congrArg _ hf').trans hg')
    exact congrArg Subtype.val this
  exact ⟨⟨f, g, h₁, h₂⟩, hf, hf'⟩

private theorem isCocartesianEdge_iso_iff (φ : E ≅ E') (hφ : φ.hom ≫ q' = q)
    (e : (Δ[1] : SSet.{u}) ⟶ E) : IsCocartesianEdge q e ↔ IsCocartesianEdge q' (e ≫ φ.hom) := by
  constructor
  · intro h
    refine HigherToposTheory.isCocartesianEdge_of_isPullback (a := φ.inv) (g := 𝟙 _) (p := q)
      (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq, hφ]⟩) _ ?_
    rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro h
    exact HigherToposTheory.isCocartesianEdge_of_isPullback (a := φ.hom) (g := 𝟙 _) (p := q')
      (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hφ]⟩) _ h

variable [D.Quasicategory]

/-- An object that classifies diagrams on chosen subsets in a quasicategory is a coCartesian
fibration over the nerve of finite pointed sets. -/
theorem IsSubsetDiagramObject.isCocartesianFibration (h : IsSubsetDiagramObject q ev) :
    IsCocartesianFibration q := by
  obtain ⟨φ, hφ, -⟩ := h.exists_iso (isSubsetDiagramObject_classifier D)
  exact HigherToposTheory.isCocartesianFibration_of_isPullback (q := φ.hom) (g := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hφ]⟩)
    (SubsetDiagrams.isCocartesianFibration D)

private theorem isCocartesianEdge_classifier_iff {M N : FinitePointed.{u}} (α : M ⟶ N)
    (e : (Δ[1] : SSet.{u}) ⟶ (SubsetDiagrams.classifier D).left)
    (he : e ≫ (SubsetDiagrams.classifier D).hom = nerveEdge α) :
    IsCocartesianEdge (SubsetDiagrams.classifier D).hom e ↔ ∀ T, IsEquivalenceEdge
      (pullback.lift e (nerveEdge (ChosenSubset.lift (ChosenSubset.mk N T) α))
        (he.trans (nerveEdge_comp_nerveMap projection
          (ChosenSubset.lift (ChosenSubset.mk N T) α)).symm) ≫
          SubsetDiagrams.diagramEquiv D (SubsetDiagrams.classifier D).hom (𝟙 _)) := by
  refine (SubsetDiagramEdges.isCocartesianEdge_iff_components α (Over.homMk e he)).trans
    (forall_congr' fun T ↦ Eq.to_iff (congrArg IsEquivalenceEdge ?_))
  have h : (pullbackSymmetry (nerveEdge α) (nerveMap projection.{u})).hom ≫
      HigherToposTheory.CocartesianSliceExponentials.transposeEquiv (nerveMap projection)
        (nerveEdge α) D (Over.homMk e he) =
      SubsetDiagrams.diagramEquiv D (nerveEdge α) (Over.homMk e he) := by
    simp only [SubsetDiagrams.diagramEquiv, Equiv.trans_apply, Iso.homCongr_symm,
      Iso.homCongr_apply, Iso.symm_inv, Iso.symm_hom, Iso.refl_inv, Category.comp_id]
  rw [← subsetPairsMap_comp_diagramEquiv, ← Iso.eq_inv_comp] at h
  let c : (Δ[1] : SSet.{u}) ⟶ pullback (nerveMap projection.{u}) (nerveEdge α) :=
    SubsetDiagramEdges.componentLift α T
  have hc : c ≫ (pullbackSymmetry (nerveEdge α) (nerveMap projection.{u})).inv =
      pullback.lift (𝟙 _) (nerveEdge (ChosenSubset.lift (ChosenSubset.mk N T) α))
        ((Category.id_comp _).trans (nerveEdge_comp_nerveMap projection
          (ChosenSubset.lift (ChosenSubset.mk N T) α)).symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_inv_comp_fst]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, pullbackSymmetry_inv_comp_snd]
      exact (pullback.lift_fst _ _ _).trans (pullback.lift_snd _ _ _).symm
  refine (congrArg (c ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hc).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))))
  exact (lift_comp_subsetPairsMap e he (𝟙 _) _ _).trans (by simp only [Category.id_comp])

/-- An edge over `α : M ⟶ N` of an object that classifies diagrams on chosen subsets is coCartesian
if and only if the universal diagram inverts it on the pairs of `α⁻¹ T` and `T` for all `T`. -/
theorem IsSubsetDiagramObject.isCocartesianEdge_iff (h : IsSubsetDiagramObject q ev) {x y : E _⦋0⦌}
    {e : Edge x y} {M N : FinitePointed.{u}} {α : M ⟶ N} (he : EdgeOver q e α) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) ↔
      ∀ T, IsIso (pullbackArrow ev e (ChosenSubset.lift (ChosenSubset.mk N T) α) he) := by
  obtain ⟨φ, hφ, hev⟩ := h.exists_iso (isSubsetDiagramObject_classifier D)
  have he' := (symm_edge_comp_eq_nerveEdge_iff e α).2 he
  rw [isCocartesianEdge_iso_iff φ hφ, isCocartesianEdge_classifier_iff α _
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφ).trans he'))]
  refine forall_congr' fun T ↦ Iff.trans (Eq.to_iff (congrArg IsEquivalenceEdge ?_))
    (isEquivalenceEdge_pullbackEdge_iff ev e (ChosenSubset.lift (ChosenSubset.mk N T) α) he)
  rw [← hev]
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  exact ((congrArg (· ≫ _) (yonedaEquiv_symm_pullbackEdge e
    (ChosenSubset.lift (ChosenSubset.mk N T) α) he)).trans
      (lift_comp_subsetPairsMap _ _ _ _ _)).symm

end HigherAlgebra.Operad
