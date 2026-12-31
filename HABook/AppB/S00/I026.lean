module

public import HASpec.AppB.S00.I026
import all HigherAlgebra.Fibrations.CocartesianSections
import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.PointwiseKanExtensionAdjunction
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import all LeanFormalizations.Quasicategories.EquivalenceCoreIsoClasses
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitPrism

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram strictSectionVertexEquiv
  strictSectionVertexEquiv_restriction strictSectionVertexEquiv_parameter
  sectionSpaceParameterFamily_eq)
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction sectionSpaceHomEquiv
  sectionSpaceHomEquiv_comp_parameter sectionSpaceHomEquiv_comp_restriction)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

variable {X S A B K : SSet.{u}}

private noncomputable def sections (f : X ⟶ S) (b : B ⟶ S) : (sectionSpace f b).Subcomplex :=
  fullSubcategory (sectionSpace f b) fun x ↦ ∀ e : (Δ[1] : SSet.{u}) ⟶ B,
    IsCocartesianEdgeOver f b (e ≫ (strictSectionVertexEquiv f b (HomotopyCategory.objEquiv x)).val) e

private theorem mem_sections (f : X ⟶ S) (b : B ⟶ S) (x : (sectionSpace f b) _⦋0⦌) :
    x ∈ (sections f b).obj (op ⦋0⦌) ↔ ∀ e : (Δ[1] : SSet.{u}) ⟶ B,
      IsCocartesianEdgeOver f b (e ≫ (strictSectionVertexEquiv f b x).val) e :=
  mem_fullSubcategory_obj_zero _ x

private theorem range_restriction (f : X ⟶ S) (b : B ⟶ S) (i : A ⟶ B)
    (hq : IsCocartesianFibration (pullback.snd f (i ≫ b))) :
    Subcomplex.range ((sections f b).ι ≫ sectionSpaceRestriction i f b) ≤ sections f (i ≫ b) := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  change ∀ e : (Δ[1] : SSet.{u}) ⟶ A, IsCocartesianEdgeOver f (i ≫ b)
    (e ≫ (strictSectionVertexEquiv f (i ≫ b)
      ((sectionSpaceRestriction i f b).app (op ⦋0⦌) x.val)).val) e
  rw [strictSectionVertexEquiv_restriction]
  intro e
  have he := (mem_sections f b x.val).1 x.property (e ≫ i)
  apply IsCocartesianEdgeOver.of_isLocallyCocartesianEdge hq
  · simp only [Category.assoc, (strictSectionVertexEquiv f b x.val).property]
  · simpa only [Category.assoc] using he.isLocallyCocartesianEdge

private noncomputable def restriction (f : X ⟶ S) (b : B ⟶ S) (i : A ⟶ B)
    (hq : IsCocartesianFibration (pullback.snd f (i ≫ b))) :
    (sections f b : SSet.{u}) ⟶ (sections f (i ≫ b) : SSet.{u}) :=
  Subcomplex.lift _ (range_restriction f b i hq)

private theorem restriction_ι (f : X ⟶ S) (b : B ⟶ S) (i : A ⟶ B)
    (hq : IsCocartesianFibration (pullback.snd f (i ≫ b))) :
    restriction f b i hq ≫ (sections f (i ≫ b)).ι =
      (sections f b).ι ≫ sectionSpaceRestriction i f b :=
  Subcomplex.lift_ι _ _

private theorem restriction_surjective_iff (f : X ⟶ S) (b : B ⟶ S) (i : A ⟶ B)
    (hq : IsCocartesianFibration (pullback.snd f (i ≫ b))) :
    Function.Surjective ((restriction f b i hq).app (op ⦋0⦌)) ↔
      ∀ s₀ : A ⟶ X, s₀ ≫ f = i ≫ b →
        (∀ e : (Δ[1] : SSet.{u}) ⟶ A, IsCocartesianEdgeOver f (i ≫ b) (e ≫ s₀) e) →
        ∃ s : B ⟶ X, s ≫ f = b ∧
          (∀ e : (Δ[1] : SSet.{u}) ⟶ B, IsCocartesianEdgeOver f b (e ≫ s) e) ∧ i ≫ s = s₀ := by
  let r := restriction f b i hq
  let e := strictSectionVertexEquiv f b
  let e₀ := strictSectionVertexEquiv f (i ≫ b)
  have restrict (x : (sections f b : SSet.{u}) _⦋0⦌) :
      (e₀ (r.app (op ⦋0⦌) x).val).val = i ≫ (e x.val).val :=
    strictSectionVertexEquiv_restriction f b i _
  constructor
  · intro h s₀ hs₀ hc₀
    let x₀ := e₀.symm ⟨s₀, hs₀⟩
    have hx₀ : e₀ x₀ = ⟨s₀, hs₀⟩ := e₀.apply_symm_apply _
    have hc : x₀ ∈ (sections f (i ≫ b)).obj (op ⦋0⦌) := by
      apply (mem_sections f (i ≫ b) x₀).2
      change ∀ t : (Δ[1] : SSet.{u}) ⟶ A, IsCocartesianEdgeOver f (i ≫ b) (t ≫ (e₀ x₀).val) t
      rw [hx₀]
      exact hc₀
    obtain ⟨x, hx⟩ := h ⟨x₀, hc⟩
    refine ⟨(e x.val).val, (e x.val).property, (mem_sections f b x.val).1 x.property, ?_⟩
    rw [← restrict x, hx]
    exact congrArg Subtype.val hx₀
  · intro h x₀
    obtain ⟨s, hs, hc, hi⟩ := h (e₀ x₀.val).val (e₀ x₀.val).property
      ((mem_sections f (i ≫ b) x₀.val).1 x₀.property)
    let x := e.symm ⟨s, hs⟩
    have hx : e x = ⟨s, hs⟩ := e.apply_symm_apply _
    have hp : x ∈ (sections f b).obj (op ⦋0⦌) := by
      apply (mem_sections f b x).2
      change ∀ t : (Δ[1] : SSet.{u}) ⟶ B, IsCocartesianEdgeOver f b (t ≫ (e x).val) t
      rw [hx]
      exact hc
    refine ⟨⟨x, hp⟩, Subtype.ext (e₀.injective (Subtype.ext ?_))⟩
    rw [restrict ⟨x, hp⟩]
    change i ≫ (e x).val = _
    rwa [hx]

private theorem relativeLimitSection {f : X ⟶ S} [InnerFibration f] {b : simplicialLeftCone K ⟶ S}
    (h : CocartesianSectionsAreLimits f b) (s : simplicialLeftCone K ⟶ pullback f b)
    (hs : s ≫ pullback.snd f b = 𝟙 _)
    (hc : ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone K,
      IsCocartesianEdge (pullback.snd f b) (e ≫ s)) :
    IsRelativeLimitDiagram (pullback.snd f b) s := by
  apply isRelativeLimitDiagram_of_isPullback (IsPullback.of_hasPullback f b)
  apply h
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  · intro e
    have he := (isCocartesianEdgeOver_fst_snd_iff f b (e ≫ s)).2 (hc e)
    rwa [Category.assoc e s (pullback.snd f b), hs, Category.comp_id, Category.assoc] at he

private theorem family_edge {T : SSet.{u}} (f : X ⟶ S) (b : A ⟶ S)
    (g : T ⟶ sectionSpace f b) (x : T _⦋0⦌) (a : (Δ[1] : SSet.{u}) ⟶ A) :
    a ≫ (strictSectionVertexEquiv f b (g.app (op ⦋0⦌) x)).val =
      lift a (SSet.const x) ≫ (sectionSpaceHomEquiv f b T g).val := by
  rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]
  simp only [← Category.assoc]
  congr 1

private theorem family_range_iff {T : SSet.{u}} (f : X ⟶ S) (b : A ⟶ S)
    (g : T ⟶ sectionSpace f b) :
    Subcomplex.range g ≤ sections f b ↔
      ∀ (a : (Δ[1] : SSet.{u}) ⟶ A) (x : T _⦋0⦌),
        IsCocartesianEdgeOver f b (lift a (SSet.const x) ≫ (sectionSpaceHomEquiv f b T g).val) a := by
  constructor
  · intro h a x
    rw [← family_edge]
    exact (mem_sections f b _).1 (h _ ⟨x, rfl⟩) a
  · intro h
    apply range_le_fullSubcategory_of_vertices
    intro x a
    change IsCocartesianEdgeOver f b (a ≫ (strictSectionVertexEquiv f b (g.app (op ⦋0⦌) x)).val) a
    rw [family_edge]
    exact h a x

section Comparison

variable {T U : SSet.{u}} {f : X ⟶ S} {b : B ⟶ S}
  (hq : IsCocartesianFibration (pullback.snd f b))
  (hop : IsCartesianFibration (opFunctor.map (pullback.snd f b))) (i : A ⟶ B)

private noncomputable def comparisonFamily
    (g : T ⟶ (cocartesianSectionsOp hop i).op) : A ⊗ T ⟶ pullback f b :=
  sectionFamily hop i (opFunctor.map g ≫ (opFunctorCompOpFunctorIso.app _).hom)

private theorem comparisonFamily_comp (g : U ⟶ (cocartesianSectionsOp hop i).op) (j : T ⟶ U) :
    comparisonFamily hop i (j ≫ g) = A ◁ j ≫ comparisonFamily hop i g := by
  simp only [comparisonFamily, Functor.map_comp, Category.assoc, sectionFamily_comp]

private theorem comparisonFamily_restriction {A' : SSet.{u}} (j : A' ⟶ A)
    (g : T ⟶ (cocartesianSectionsOp hop i).op) :
    comparisonFamily hop (j ≫ i) (g ≫ opFunctor.map (cocartesianSectionsOpRestriction hop i j)) =
      j ▷ T ≫ comparisonFamily hop i g := by
  rw [comparisonFamily, Functor.map_comp, Category.assoc]
  rw [show opFunctor.map (opFunctor.map (cocartesianSectionsOpRestriction hop i j)) ≫
      (opFunctorCompOpFunctorIso.app _).hom =
      (opFunctorCompOpFunctorIso.app _).hom ≫ cocartesianSectionsOpRestriction hop i j from
    opFunctorCompOpFunctorIso.hom.naturality _]
  rw [← Category.assoc, sectionFamily_restriction]
  rfl

private theorem comparisonFamily_injective :
    Function.Injective (comparisonFamily hop i (T := T)) := by
  have : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  intro g g' h
  exact opFunctor.map_injective ((cancel_mono (opFunctorCompOpFunctorIso.app _).hom).1
    (sectionFamily_injective hop i h))

private theorem comparisonFamily_spec (hi : IsCocartesianFibration (pullback.snd f (i ≫ b)))
    (g : T ⟶ (cocartesianSectionsOp hop i).op) :
    let F := comparisonFamily hop i g
    (F ≫ pullback.fst f b) ≫ f = fst A T ≫ i ≫ b ∧
      ∀ (a : (Δ[1] : SSet.{u}) ⟶ A) (x : T _⦋0⦌),
        IsCocartesianEdgeOver f (i ≫ b) (lift a (SSet.const x) ≫ F ≫ pullback.fst f b) a := by
  let F := comparisonFamily hop i g
  have h := isSectionFamily_sectionFamily hop i
    (opFunctor.map g ≫ (opFunctorCompOpFunctorIso.app _).hom)
  change IsSectionFamily (pullback.snd f b) i F at h
  refine ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, h.1, Category.assoc], ?_⟩
  intro a x
  have he : (lift a (SSet.const x) ≫ F) ≫ pullback.snd f b = a ≫ i := by
    rw [Category.assoc, h.1, lift_fst_assoc]
  have hc := (isCocartesianEdgeOver_fst_snd_iff f b (lift a (SSet.const x) ≫ F)).2 (h.2 a x)
  rw [he, Category.assoc] at hc
  apply IsCocartesianEdgeOver.of_isLocallyCocartesianEdge hi _ hc.isLocallyCocartesianEdge
  calc
    lift a (SSet.const x) ≫ (F ≫ pullback.fst f b) ≫ f =
        ((lift a (SSet.const x) ≫ F) ≫ pullback.snd f b) ≫ b := by
      simp only [Category.assoc, pullback.condition]
    _ = _ := by rw [he, Category.assoc]

include hq in
private theorem exists_comparisonFamily
    {F : A ⊗ T ⟶ X} (hF : F ≫ f = fst A T ≫ i ≫ b)
    (hc : ∀ (a : (Δ[1] : SSet.{u}) ⟶ A) (x : T _⦋0⦌),
      IsCocartesianEdgeOver f (i ≫ b) (lift a (SSet.const x) ≫ F) a) :
    ∃ g : T ⟶ (cocartesianSectionsOp hop i).op, comparisonFamily hop i g ≫ pullback.fst f b = F := by
  let l := pullback.lift F (fst A T ≫ i) (hF.trans (Category.assoc _ _ _).symm)
  have hl : IsSectionFamily (pullback.snd f b) i l := by
    refine ⟨pullback.lift_snd _ _ _, fun a x ↦ ?_⟩
    apply (isCocartesianEdgeOver_fst_snd_iff _ _ _).1
    rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_snd, lift_fst_assoc]
    apply IsCocartesianEdgeOver.of_isLocallyCocartesianEdge hq _ (hc a x).isLocallyCocartesianEdge
    rw [Category.assoc, hF, lift_fst_assoc, Category.assoc]
  obtain ⟨g, hg⟩ := exists_sectionFamily_eq hop i hl
  have : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let η := opFunctorCompOpFunctorIso.app (cocartesianSectionsOp hop i)
  obtain ⟨g', hg'⟩ := opFunctor.map_surjective (g ≫ η.inv)
  have he : opFunctor.map g' ≫ η.hom = g := by rw [hg', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨g', ?_⟩
  change sectionFamily hop i (opFunctor.map g' ≫ η.hom) ≫ pullback.fst f b = F
  rw [he, hg, pullback.lift_fst]

private noncomputable def comparisonMap (hi : IsCocartesianFibration (pullback.snd f (i ≫ b))) :
    (cocartesianSectionsOp hop i).op ⟶ (sections f (i ≫ b) : SSet.{u}) := by
  let F := comparisonFamily hop i (𝟙 ((cocartesianSectionsOp hop i).op))
  have h := comparisonFamily_spec hop i hi (𝟙 ((cocartesianSectionsOp hop i).op))
  let g := (sectionSpaceHomEquiv f (i ≫ b) _).symm ⟨F ≫ pullback.fst f b, h.1⟩
  refine Subcomplex.lift g ((family_range_iff f (i ≫ b) g).2 ?_)
  dsimp only [g]
  rw [Equiv.apply_symm_apply]
  exact h.2

private theorem comparisonMap_family (hi : IsCocartesianFibration (pullback.snd f (i ≫ b)))
    (g : T ⟶ (cocartesianSectionsOp hop i).op) :
    (sectionSpaceHomEquiv f (i ≫ b) T
      (g ≫ comparisonMap hop i hi ≫ (sections f (i ≫ b)).ι)).val =
      comparisonFamily hop i g ≫ pullback.fst f b := by
  have h := comparisonFamily_comp hop i (𝟙 ((cocartesianSectionsOp hop i).op)) g
  rw [Category.comp_id] at h
  rw [sectionSpaceHomEquiv_comp_parameter, comparisonMap, Subcomplex.lift_ι,
    Equiv.apply_symm_apply, h, Category.assoc]

set_option maxHeartbeats 800000 in
include hq in
private theorem comparisonMap_isIso (hi : IsCocartesianFibration (pullback.snd f (i ≫ b))) :
    IsIso (comparisonMap hop i hi) := by
  apply (isIso_iff_yoneda_map_bijective _).2
  intro T
  constructor
  · intro g g' hh
    apply comparisonFamily_injective hop i
    apply pullback.hom_ext
    · simpa only [← comparisonMap_family hop i hi, ← Category.assoc] using
        congrArg (fun m : T ⟶ (sections f (i ≫ b) : SSet.{u}) ↦
          (sectionSpaceHomEquiv f (i ≫ b) T (m ≫ (sections f (i ≫ b)).ι)).val) hh
    · exact (isSectionFamily_sectionFamily hop i _).1.trans
        (isSectionFamily_sectionFamily hop i _).1.symm
  · intro g
    let m := sectionSpaceHomEquiv f (i ≫ b) T (g ≫ (sections f (i ≫ b)).ι)
    have hr : Subcomplex.range (g ≫ (sections f (i ≫ b)).ι) ≤ sections f (i ≫ b) := by
      rintro d _ ⟨x, rfl⟩
      exact (g.app d x).property
    have hc := (family_range_iff f (i ≫ b) _).1 hr
    obtain ⟨g', hg'⟩ := exists_comparisonFamily hq hop i m.property hc
    refine ⟨g', (cancel_mono (sections f (i ≫ b)).ι).1 ?_⟩
    apply (sectionSpaceHomEquiv f (i ≫ b) T).injective
    apply Subtype.ext
    rw [Category.assoc, comparisonMap_family, hg']

end Comparison

private noncomputable def comparisonIso {f : X ⟶ S} {b : B ⟶ S}
    (hq : IsCocartesianFibration (pullback.snd f b)) (i : A ⟶ B) {c : A ⟶ S}
    (hc : i ≫ b = c) (hi : IsCocartesianFibration (pullback.snd f c)) :
    (cocartesianSectionsOp hq i).op ≅ (sections f c : SSet.{u}) := by
  subst c
  letI := comparisonMap_isIso hq hq i hi
  exact asIso (comparisonMap hq i hi)

private theorem comparisonIso_family {f : X ⟶ S} {b : B ⟶ S}
    (hq : IsCocartesianFibration (pullback.snd f b)) (i : A ⟶ B) {c : A ⟶ S}
    (hc : i ≫ b = c) (hi : IsCocartesianFibration (pullback.snd f c)) :
    (sectionSpaceHomEquiv f c _ ((comparisonIso hq i hc hi).hom ≫ (sections f c).ι)).val =
      comparisonFamily hq i (𝟙 _) ≫ pullback.fst f b := by
  subst c
  unfold comparisonIso
  simpa only [asIso_hom, Category.id_comp] using comparisonMap_family hq i hi (𝟙 _)

private noncomputable def comparisonArrowIso {f : X ⟶ S} {b : B ⟶ S}
    (hq : IsCocartesianFibration (pullback.snd f b)) (i : A ⟶ B)
    (hi : IsCocartesianFibration (pullback.snd f (i ≫ b))) :
    Arrow.mk (opFunctor.map (cocartesianSectionsOpRestriction hq (𝟙 B) i)) ≅
      Arrow.mk (restriction f b i hi) := by
  let D := opFunctor.map (cocartesianSectionsOpRestriction hq (𝟙 B) i)
  let e := comparisonIso hq (𝟙 B) (Category.id_comp _) hq
  let e₀ := comparisonIso hq (i ≫ 𝟙 B) (by simp) hi
  refine Arrow.isoMk e e₀ ((cancel_mono (sections f (i ≫ b)).ι).1 ?_)
  apply (sectionSpaceHomEquiv f (i ≫ b) _).injective
  apply Subtype.ext
  have he := comparisonIso_family hq (𝟙 B) (Category.id_comp _) hq
  have he₀ := comparisonIso_family hq (i ≫ 𝟙 B) (by simp) hi
  have hd := comparisonFamily_restriction hq (𝟙 B) i (𝟙 _)
  rw [Category.id_comp] at hd
  change (sectionSpaceHomEquiv f (i ≫ b) _ ((e.hom ≫ restriction f b i hi) ≫ _)).val =
    (sectionSpaceHomEquiv f (i ≫ b) _ ((D ≫ e₀.hom) ≫ _)).val
  rw [Category.assoc, restriction_ι, ← Category.assoc e.hom (sections f b).ι,
    sectionSpaceHomEquiv_comp_restriction, Category.assoc,
    sectionSpaceHomEquiv_comp_parameter f (i ≫ b) (e₀.hom ≫ (sections f (i ≫ b)).ι) D]
  change i ▷ _ ≫ (sectionSpaceHomEquiv f b _ (e.hom ≫ (sections f b).ι)).val =
    A ◁ D ≫ (sectionSpaceHomEquiv f (i ≫ b) _ (e₀.hom ≫ (sections f (i ≫ b)).ι)).val
  rw [he, he₀, ← Category.assoc, ← Category.assoc, ← hd]
  exact congrArg (· ≫ pullback.fst f b) (by
    simpa only [D, Category.comp_id] using
      comparisonFamily_comp hq (i ≫ 𝟙 B) (𝟙 _) D)

private theorem classifier_iff {f : X ⟶ S} {b : simplicialLeftCone K ⟶ S}
    (hq : IsCocartesianFibration (pullback.snd f b))
    (hi : IsCocartesianFibration (pullback.snd f (simplicialLeftConeDiagram.app K ≫ b)))
    (χ : simplicialLeftCone (SSet.uliftFunctor.{u + 1, u}.obj K) ⟶ catInfinity.{u})
    (hχ : ClassifiesCocartesianFibration (pullback.snd f b) ((uliftLeftConeIso K).hom ≫ χ)) :
    IsLimitDiagram χ ↔ categoricalEquivalences (restriction f b (simplicialLeftConeDiagram.app K) hi) := by
  have h := isLimitDiagram_iff_categoricalEquivalences_cocartesianSectionsOpRestriction hχ
  have hdiag : (uliftLeftConeIso.{u, u + 1} K).inv ≫
      ((uliftLeftConeIso.{u, u + 1} K).hom ≫ χ) = χ :=
    (uliftLeftConeIso K).inv_hom_id_assoc χ
  exact (iff_of_eq (congrArg IsLimitDiagram hdiag.symm)).trans
    (h.trans ((SSet.categoricalEquivalences_op_iff _).symm.trans
      (categoricalEquivalences.arrow_mk_iso_iff (comparisonArrowIso hq _ hi))))

private theorem essential_iff_surjective {C D : SSet.{u}} [D.Quasicategory] (r : C ⟶ D)
    (hr : SimplicialMap.IsCategoricalFibration r) :
    SimplicialMap.IsEssentiallySurjective r ↔ Function.Surjective (r.app (op ⦋0⦌)) := by
  constructor
  · intro h y
    let : (mapHomotopyCategory r).EssSurj := h
    obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory r) (HomotopyCategory.mk y)
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
    obtain ⟨d, h₀, h₁⟩ := LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices
      (x := r.app (op ⦋0⦌) x) (y := y) e
    have sq : CommSq (SSet.const x) coherentIso.sourceInclusion r d := ⟨by
      rw [coherentIso.sourceInclusion_eq_const, SSet.const_comp, SSet.const_comp, h₀]⟩
    have : Mono coherentIso.sourceInclusion := stdSimplex.isTerminalObj₀.mono_from _
    have := hr coherentIso.sourceInclusion
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        coherentIso.categoricalEquivalence_sourceInclusion)
    exact ⟨sq.lift.app (op ⦋0⦌) coherentIso.x₁,
      (congrArg (fun k : coherentIso.{u} ⟶ D ↦ k.app (op ⦋0⦌) coherentIso.x₁)
        sq.fac_right).trans h₁⟩
  · intro h
    apply Functor.essSurj_of_surj
    intro y
    obtain ⟨x, hx⟩ := h (HomotopyCategory.objEquiv y)
    exact ⟨HomotopyCategory.mk x, HomotopyCategory.objEquiv.injective hx⟩

private theorem categoricalFibrations_flatRestriction {Z Z' Y : MarkedSSetOver B}
    (j : Z ⟶ Z') (hj : MarkedSSet.cofibrations j.left) (hY : MarkedSSet.markedAnodyne.rlp Y.hom) :
    categoricalFibrations (MarkedSSet.flatMapOverPrecomp j Y) := by
  open MarkedSSet in
  let m := markedMapOverPrecomp j Y
  have hm := MarkedSSet.rlp_markedAnodyne_markedMapOverPrecomp j hj hY
  let : (MarkedSSet.flatMapOver Z Y : SSet.{u}).Quasicategory :=
    MarkedSSet.quasicategory_flatMapOver Z hY
  apply SSet.categoricalFibrations_of_quasicategoryIsofibrations
  rw [quasicategoryIsofibrations_iff]
  refine ⟨((MarkedSSet.rlp_markedAnodyne_iff _).1 hm).innerFibration, ?_⟩
  constructor
  intro a d sq
  let N := MarkedSSet.markedMapOver Z Y
  let N' := MarkedSSet.markedMapOver Z' Y
  have markedLift {T : SSet.{u}} [T.KanComplex] (g : T ⟶ N.obj) :
      ∃ g' : MarkedSSet.sharp.obj T ⟶ N, g'.hom = g := by
    have hc : MarkedSSet.markedCore N = equivalenceCore N.obj :=
      MarkedSSet.sharpMapOver_eq_equivalenceCore Z hY
    let k := (equivalenceCoreLiftEquiv T N.obj).symm g
    have hk : k ≫ (equivalenceCore N.obj).ι = g :=
      (equivalenceCoreLiftEquiv T N.obj).apply_symm_apply g
    have hr : Subcomplex.range g ≤ MarkedSSet.markedCore N := by
      rw [hc, ← hk]
      rintro d _ ⟨x, rfl⟩
      exact (k.app d x).property
    let g' := (MarkedSSet.sharpHomEquivMarkedCore T N).symm (Subcomplex.lift g hr)
    exact ⟨g', Subcomplex.lift_ι _ _⟩
  have : coherentIso.{u}.KanComplex := LeanFormalizations.Quasicategories.kanComplex_coherentInterval
  obtain ⟨d', hd'⟩ := markedLift d
  let a' : MarkedSSet.sharp.obj (Δ[0] : SSet.{u}) ⟶ N' :=
    { hom := a
      map_mem := fun {e} _ ↦ by
        rw [stdSimplex.isTerminalObj₀.hom_ext e (SSet.const (stdSimplex.obj₀Equiv.symm 0)),
          SSet.const_comp]
        exact N'.const_mem _ }
  let v := MarkedSSet.sharp.map coherentIso.sourceInclusion.{u}
  have sq' : CommSq a' v m d' := by
    constructor
    apply MarkedSSet.hom_ext
    change a ≫ m.hom = coherentIso.sourceInclusion ≫ d'.hom
    rw [hd']
    exact sq.w
  have hv : MarkedSSet.markedAnodyne v := by
    apply MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne
    apply (isRightAnodyne_iff_rightAnodyneExtensions _).1
    rw [coherentIso.sourceInclusion_eq_const]
    exact isRightAnodyne_coherentIso_vertex _
  have := hm v hv
  exact ⟨⟨⟨sq'.lift.hom, congrArg MarkedSSet.Hom.hom sq'.fac_left,
    (congrArg MarkedSSet.Hom.hom sq'.fac_right).trans hd'⟩⟩⟩

private theorem restriction_fibration {f : X ⟶ S} {b : B ⟶ S}
    (hq : IsCocartesianFibration (pullback.snd f b)) (i : A ⟶ B) [Mono i]
    (hi : IsCocartesianFibration (pullback.snd f (i ≫ b))) :
    SimplicialMap.IsCategoricalFibration (restriction f b i hi) := by
  apply SimplicialMap.IsCategoricalFibration.of_categoricalFibrations
  apply (categoricalFibrations.arrow_mk_iso_iff (comparisonArrowIso hq i hi)).1
  apply (categoricalFibrations_op_iff _).2
  apply categoricalFibrations_flatRestriction
  · apply (MarkedSSet.cofibrations_iff _).2
    change Mono (opFunctor.map i)
    have : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    infer_instance
  · exact MarkedSSet.rlp_markedAnodyne_naturalHom hq

private theorem sections_quasicategory {f : X ⟶ S} [InnerFibration f] (b : B ⟶ S) :
    (sections f b : SSet.{u}).Quasicategory := by
  have := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration f b
  exact PointwiseKanExtension.quasicategory_fullSubcategory _

open HigherToposTheory.PointwiseKanExtension (exists_rightMappingBoundaryPushout) in
set_option maxHeartbeats 1000000 in
private theorem restriction_mapping_trivial {f : X ⟶ S} [InnerFibration f]
    (b : simplicialLeftCone K ⟶ S)
    (x y : (sectionSpace f b) _⦋0⦌)
    (hy : IsRelativeLimitDiagram f (strictSectionVertexEquiv f b y).val) :
    trivialKanFibrations (rightMappingSpaceMap (sectionSpaceRestriction
      (simplicialLeftConeDiagram.app K) f b) x y) := by
  apply (trivialKanFibrations_iff _).2
  intro n
  constructor
  intro a d sq
  let J := simplicialLeftCone K
  let i := simplicialLeftConeDiagram.app K
  let R := sectionSpaceRestriction i f b
  let P := (Δ[0] : SSet.{u})
  let H := (∂Δ[n] : SSet.{u})
  let T := (Δ[n] : SSet.{u})
  let j := (boundary n).ι
  let x' := R.app (op ⦋0⦌) x
  let y' := R.app (op ⦋0⦌) y
  let F := rightMappingSpaceHomEquiv H x y a
  let G := rightMappingSpaceHomEquiv T x' y' d
  let e := simplicialJoinStdIso.{u} n 0
  let k := (boundary (n + 1)).ι
  obtain ⟨p, q, pb, hp, hq, _⟩ := exists_rightMappingBoundaryPushout.{u} n
  have w : simplicialJoinBifunctor.map (j ×ₘ 𝟙 P) ≫ G.val = F.val ≫ R := by
    have h := congrArg (fun m ↦ (rightMappingSpaceHomEquiv H x' y' m).val) sq.w
    rw [rightMappingSpaceMap_homEquiv, rightMappingSpaceHomEquiv_naturality] at h
    exact h.symm
  let f₀ := pb.desc F.val (SSet.const x) (F.property.1.trans (SSet.comp_const _ _).symm)
  let g₀ := e.inv ≫ G.val
  have hf₁ : p ≫ f₀ = F.val := pb.inl_desc _ _ _
  have hf₂ : q ≫ f₀ = SSet.const x := pb.inr_desc _ _ _
  have hsq : f₀ ≫ R = k ≫ g₀ := by
    apply pb.hom_ext
    · rw [← Category.assoc, hf₁, ← Category.assoc, hp]
      change F.val ≫ R = (_ ≫ e.hom) ≫ e.inv ≫ G.val
      rw [Category.assoc, Iso.hom_inv_id_assoc, w]
    · rw [← Category.assoc, hf₂, SSet.const_comp, ← Category.assoc, hq]
      change SSet.const x' = (_ ≫ e.hom) ≫ e.inv ≫ G.val
      rw [Category.assoc, Iso.hom_inv_id_assoc, G.property.1]
  let z := HigherAlgebra.SimplicialSet.JoinPrism.boundaryLast.{u} (Nat.succ_pos n)
  have hlast : simplicialJoinInr H P ≫ p = SSet.const z := by
    apply (cancel_mono k).1
    rw [Category.assoc, hp, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      simplicialJoinStdIso_inr, SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro t
    change ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom) t = Fin.last (n + 1)
    rw [AugmentedSimplexCategory.inr'_eval]
    apply Fin.ext
    simp
  have hz : f₀.app (op ⦋0⦌) z = y := by
    have h : (SSet.const z : P ⟶ _) ≫ f₀ = SSet.const y := by
      rw [← hlast, Category.assoc, hf₁, F.property.2]
    simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  let F₀ := sectionSpaceHomEquiv f b _ f₀
  let G₀ := sectionSpaceHomEquiv f (i ≫ b) _ g₀
  have hf₀ : F₀.val ≫ f = (J ◁ k) ≫ fst J Δ[n + 1] ≫ b := by
    rw [F₀.property, whiskerLeft_fst_assoc]
  have hg₀ : G₀.val ≫ f = (i ▷ Δ[n + 1]) ≫ fst J Δ[n + 1] ≫ b := by
    rw [G₀.property, whiskerRight_fst_assoc]
  have hfg : i ▷ (∂Δ[n + 1] : SSet.{u}) ≫ F₀.val = K ◁ k ≫ G₀.val := by
    have h := congrArg
      (fun a ↦ (sectionSpaceHomEquiv f (i ≫ b) (∂Δ[n + 1] : SSet.{u}) a).val) hsq
    rw [sectionSpaceHomEquiv_comp_restriction, sectionSpaceHomEquiv_comp_parameter] at h
    exact h
  have hlim : IsRelativeLimitDiagram f (lift (𝟙 J) (SSet.const z) ≫ F₀.val) := by
    have h : lift (𝟙 J) (SSet.const z) ≫ F₀.val = (strictSectionVertexEquiv f b y).val := by
      rw [← hz, strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq,
        ← Category.assoc]
      congr 1
    rwa [h]
  obtain ⟨L, hL, hL₁, hL₂⟩ :=
    HigherAlgebra.SimplicialSet.JoinPrism.fill_cone K (n + 1) (Nat.succ_pos n) f
      (fst J _ ≫ b) F₀.val G₀.val (hf₀.trans (Category.assoc _ _ _).symm)
      (hg₀.trans (Category.assoc _ _ _).symm) hfg hlim
  let l := (sectionSpaceHomEquiv f b (Δ[n + 1] : SSet.{u})).symm ⟨L, hL⟩
  have hl₁ : k ≫ l = f₀ := by
    apply (sectionSpaceHomEquiv f b _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    exact hL₁
  have hl₂ : l ≫ R = g₀ := by
    apply (sectionSpaceHomEquiv f (i ≫ b) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction, Equiv.apply_symm_apply]
    exact hL₂
  let L' := e.hom ≫ l
  have hLf : simplicialJoinBifunctor.map (j ×ₘ 𝟙 P) ≫ L' = F.val := by
    rw [← Category.assoc, ← hp, Category.assoc, hl₁, hf₁]
  have hLx : simplicialJoinInl T P ≫ L' = SSet.const x := by
    rw [← Category.assoc, ← hq, Category.assoc, hl₁, hf₂]
  have hLy : simplicialJoinInr T P ≫ L' = SSet.const y := by
    rw [← Category.id_comp (simplicialJoinInr T P), ← simplicialJoinInr_naturality j,
      Category.assoc, hLf, F.property.2]
  let lifts := (rightMappingSpaceHomEquiv T x y).symm ⟨L', hLx, hLy⟩
  refine ⟨⟨⟨lifts, ?_, ?_⟩⟩⟩
  · apply (rightMappingSpaceHomEquiv H x y).injective
    apply Subtype.ext
    rw [rightMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hLf
  · apply (rightMappingSpaceHomEquiv T x' y').injective
    apply Subtype.ext
    rw [rightMappingSpaceMap_homEquiv, Equiv.apply_symm_apply]
    change (e.hom ≫ l) ≫ R = G.val
    rw [Category.assoc, hl₂, Iso.hom_inv_id_assoc]

private theorem restriction_mapping {f : X ⟶ S} [InnerFibration f]
    (b : simplicialLeftCone K ⟶ S)
    (h : CocartesianSectionsAreLimits f b)
    (x y : (sectionSpace f b) _⦋0⦌) (hy : y ∈ (sections f b).obj (op ⦋0⦌)) :
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) f b) x y) := by
  let t := strictSectionVertexEquiv f b y
  let R := sectionSpaceRestriction (simplicialLeftConeDiagram.app K) f b
  have hT := restriction_mapping_trivial b x y (h t.val t.property ((mem_sections f b y).1 hy))
  have hI := LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ hT)
  have := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration f b
  have := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration f (simplicialLeftConeDiagram.app K ≫ b)
  have := HigherToposTheory.rightMappingSpace_kanComplex x y
  have := HigherToposTheory.rightMappingSpace_kanComplex (R.app (op ⦋0⦌) x) (R.app (op ⦋0⦌) y)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (R.app (op ⦋0⦌) x) (R.app (op ⦋0⦌) y)
  exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_iso_square _ _
    (rightMappingSpaceIso x y).hom (rightMappingSpaceIso _ _).hom
    (rightMappingSpaceIso_naturality R x y) hI

open LeanFormalizations.Quasicategories hiding rightMappingSpace in
private theorem restriction_mapping_sections {f : X ⟶ S} [InnerFibration f]
    (b : simplicialLeftCone K ⟶ S)
    (hi : IsCocartesianFibration (pullback.snd f (simplicialLeftConeDiagram.app K ≫ b)))
    (h : CocartesianSectionsAreLimits f b) (x y : (sections f b : SSet.{u}) _⦋0⦌) :
    HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (restriction f b (simplicialLeftConeDiagram.app K) hi) x y) := by
  let i := simplicialLeftConeDiagram.app K
  let R := sectionSpaceRestriction i f b
  let r := restriction f b i hi
  let j := (sections f b).ι
  let j₀ := (sections f (i ≫ b)).ι
  let jmap := LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y
  let jmap₀ := LeanFormalizations.Quasicategories.rightMappingSpaceMap j₀
    (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)
  have : IsIso jmap := isIso_rightMappingSpaceMap_fullSubcategory_ι _ x y
  have : IsIso jmap₀ := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  have w : LeanFormalizations.Quasicategories.rightMappingSpaceMap r x y ≫ jmap₀ =
      jmap ≫ LeanFormalizations.Quasicategories.rightMappingSpaceMap R x.val y.val := by
    change LeanFormalizations.Quasicategories.rightMappingSpaceMap r x y ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap j₀
          (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y) =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap R
          (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
    rw [← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp,
      ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    have h₁ := LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv (r ≫ j₀) x y (𝟙 _)
    have h₂ := LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv (j ≫ R) x y (𝟙 _)
    rw [Category.id_comp] at h₁ h₂
    exact h₁.trans ((congrArg (fun m ↦ _ ≫ m) (restriction_ι f b i hi)).trans h₂.symm)
  have h₀ := restriction_mapping b h x.val y.val y.property
  have := sections_quasicategory (f := f) b
  have := sections_quasicategory (f := f) (i ≫ b)
  have := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration f b
  have := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration f (i ≫ b)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (j₀.app (op ⦋0⦌) (r.app (op ⦋0⦌) x)) (j₀.app (op ⦋0⦌) (r.app (op ⦋0⦌) y))
  let e := asIso jmap
  let e₀ := asIso jmap₀
  apply hasSimplicialHomotopyInverse_of_iso_square _ _ e.inv e₀.inv _ h₀
  apply (cancel_mono e₀.hom).1
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap r x y
  let m₀ := LeanFormalizations.Quasicategories.rightMappingSpaceMap R
    (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
  change (m₀ ≫ e₀.inv) ≫ e₀.hom = (e.inv ≫ m) ≫ e₀.hom
  have hL : (m₀ ≫ e₀.inv) ≫ e₀.hom = m₀ :=
    (Category.assoc m₀ e₀.inv e₀.hom).trans
      ((congrArg (m₀ ≫ ·) e₀.inv_hom_id).trans (Category.comp_id m₀))
  have hR : (e.inv ≫ m) ≫ e₀.hom = m₀ :=
    (Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) w).trans (e.inv_hom_id_assoc m₀))
  exact hL.trans hR.symm

universe w

set_option maxHeartbeats 1600000 in
/-- Higher Algebra, Remark B.0.26. The restriction of coCartesian sections detects whether the
classifier is a limit diagram. Relative limits give full faithfulness, and vertex lifting
identifies the remaining essential-surjectivity test with strict extension. -/
public theorem fiberedObjectsByLimits : HASpec.fiberedObjectsByLimits.{u, w} := by
  unfold HASpec.fiberedObjectsByLimits
  intro _ _ _ _ _ _ _ _ S MS T A K p hp X _ hX
  let f := X.hom.hom
  have hmark : HasCocartesianMarking MS T X := hX
  have : InnerFibration f := hmark.1
  let i (α : A) := simplicialLeftConeDiagram.app (K α)
  have hq (α : A) : IsCocartesianFibration (pullback.snd f (p α)) :=
    hmark.isCocartesianFibration_pullback_snd (p α) (hp.2.2 α).1 (hp.2.2 α).2
  have hi (α : A) : IsCocartesianFibration (pullback.snd f (i α ≫ p α)) :=
    (isCocartesianFibration_pullback_snd_comp_iff f (p α) (i α)).1
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) (hq α))
  let r (α : A) := restriction f (p α) (i α) (hi α)
  have hfib (α : A) : SimplicialMap.IsCategoricalFibration (r α) := by
    have : Mono (i α) := LeanFormalizations.Quasicategories.mono_inr _ _
    change SimplicialMap.IsCategoricalFibration (restriction f (p α) (i α) (hi α))
    exact restriction_fibration (hq α) (i α) (hi α)
  have hs (α : A) : (sections f (p α) : SSet.{u}).Quasicategory := sections_quasicategory _
  have hs₀ (α : A) : (sections f (i α ≫ p α) : SSet.{u}).Quasicategory :=
    sections_quasicategory _
  have hequiv (α : A) (h : CocartesianSectionsAreLimits f (p α)) :
      categoricalEquivalences (r α) ↔ SimplicialMap.IsEssentiallySurjective (r α) :=
    (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      (r α)).trans (and_iff_left (restriction_mapping_sections (p α) (hi α) h))
  have hvertex (α : A) :
      SimplicialMap.IsEssentiallySurjective (r α) ↔ Function.Surjective ((r α).app (op ⦋0⦌)) :=
    essential_iff_surjective (r α) (hfib α)
  have hclass (α : A) : IsClassifiedByLimitDiagram (pullback.snd f (p α)) ↔
      categoricalEquivalences (r α) := by
    obtain ⟨χ, hχ⟩ := exists_classifiesCocartesianFibration (hq α)
    let χ' := (uliftLeftConeIso.{u, u + 1} (K α)).inv ≫ χ
    have hh : ClassifiesCocartesianFibration (pullback.snd f (p α))
        ((uliftLeftConeIso (K α)).hom ≫ χ') := by
      have hχ' : (uliftLeftConeIso.{u, u + 1} (K α)).hom ≫ χ' = χ :=
        (uliftLeftConeIso (K α)).hom_inv_id_assoc χ
      exact hχ' ▸ hχ
    exact (isClassifiedByLimitDiagram_iff hh).trans (classifier_iff (hq α) (hi α) χ' hh)
  dsimp only
  refine ⟨fun α ↦ ?_, fun h₆ ↦ ?_⟩
  · refine ⟨hq α, exists_classifiesCocartesianFibration (hq α), hs α, hs₀ α, r α,
      restriction_ι f (p α) (i α) (hi α), hfib α, classifier_iff (hq α) (hi α), fun h ↦ ?_⟩
    refine ⟨relativeLimitSection h, restriction_mapping_sections (p α) (hi α) h,
      restriction_mapping (p α) h, ?_, hequiv α h, hvertex α⟩
    exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
      (r α)).2 (restriction_mapping_sections (p α) (hi α) h)
  · have h₅ := forall_congr' fun α ↦ (hclass α).trans ((hequiv α (h₆ α)).trans
      ((hvertex α).trans (restriction_surjective_iff f (p α) (i α) (hi α))))
    exact ⟨h₅, ⟨fun h ↦ h₅.1 h.2.1, fun h ↦ ⟨hX, h₅.2 h, h₆⟩⟩⟩

end HABook
