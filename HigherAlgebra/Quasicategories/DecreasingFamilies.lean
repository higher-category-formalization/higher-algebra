module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.CartesianSectionColimits
-- Reuse the private lemma `isBifibration_id`.
import all HigherAlgebra.Quasicategories.LocalizationFamilies
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.CombinatorialModelPresentability
import HigherToposTheory.Chapter5.FactorizationLocalization

/-!
# Colimits for a decreasing family of full subcategories

Let `D s` be a class of objects of a quasicategory `C` for each vertex `s` of a simplicial set `S`,
such that `D t` is contained in `D s` for each edge `s ⟶ t`. We study the functors `S ⟶ C` whose
value at each `s` lies in `D s`. They form a full subcategory of `Fun(S, C)`.

A diagram in this full subcategory has a colimit if its values at each `s` have a colimit in the
full subcategory on `D s`, and the values of the colimit are these colimits. In general they are not
colimits in `C`.

For the proof we consider the pairs `(x, s)` with `x` in `D s`. They form a Cartesian fibration over
`S`, and its sections are the functors above. So the result on colimits of sections applies.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.CombinatorialModelPresentability (edgeOfSimplicialMap)
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv
  sectionSpaceHomEquiv_comp_parameter)
open SSet (Subcomplex stdSimplex Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {C S : SSet.{u}} (D : S _⦋0⦌ → ObjectProperty C.HomotopyCategory)

/-- The full subcategory of `Fun(S, C)` on the functors whose value at each vertex `s` lies in the
class `D s`. -/
@[expose] def pointwiseFullSubcategory : ((ihom S).obj C).Subcomplex :=
  fullSubcategory ((ihom S).obj C) fun X ↦
    ∀ s, D s ((SSet.mapHomotopyCategory (evalAtVertex s C)).obj X)

variable {D} in
theorem mem_pointwiseFullSubcategory {x : ((ihom S).obj C) _⦋0⦌} :
    x ∈ (pointwiseFullSubcategory D).obj (op ⦋0⦌) ↔
      ∀ s, D s (mk ((evalAtVertex s C).app (op ⦋0⦌) x)) :=
  mem_fullSubcategory_obj_zero _ _

/-- The evaluation at `s` of the functors with values in the classes `D s`. -/
@[expose] noncomputable def pointwiseEval (s : S _⦋0⦌) :
    (pointwiseFullSubcategory D : SSet.{u}) ⟶ (fullSubcategory C (D s) : SSet.{u}) :=
  Subcomplex.lift ((pointwiseFullSubcategory D).ι ≫ evalAtVertex s C)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ mem_pointwiseFullSubcategory.1 x.2 s)

@[reassoc]
theorem pointwiseEval_ι (s : S _⦋0⦌) :
    pointwiseEval D s ≫ (fullSubcategory C (D s)).ι =
      (pointwiseFullSubcategory D).ι ≫ evalAtVertex s C :=
  Subcomplex.lift_ι _ _

/-- The pairs `(x, s)` with `x` in the class `D s`. -/
private abbrev total : (C ⊗ S).Subcomplex :=
  fullSubcategory (C ⊗ S) fun X ↦
    D (SSet.HomotopyCategory.objEquiv X).2 (mk (SSet.HomotopyCategory.objEquiv X).1)

private abbrev proj : (total D : SSet.{u}) ⟶ S := (total D).ι ≫ snd C S

private theorem mem_total (x : (total D : SSet.{u}) _⦋0⦌) : D x.1.2 (mk x.1.1) :=
  (mem_fullSubcategory_obj_zero (C := C ⊗ S) _ x.1).1 x.2

private theorem exists_lift_total {T : SSet.{u}} (f : T ⟶ C ⊗ S)
    (h : ∀ x : T _⦋0⦌, D (f.app _ x).2 (mk (f.app _ x).1)) :
    ∃ g : T ⟶ (total D : SSet.{u}), g ≫ (total D).ι = f :=
  ⟨Subcomplex.lift f (range_le_fullSubcategory_of_vertices _ _ h), Subcomplex.lift_ι _ _⟩

private theorem isCartesianEdge_ι (P : ObjectProperty C.HomotopyCategory)
    (e : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u})) :
    IsCartesianEdge (fullSubcategory C P).ι e := by
  refine (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2 fun n d c sq _ ↦ ?_
  have h : Subcomplex.range c ≤ fullSubcategory C P := by
    refine range_le_fullSubcategory_of_vertices P c fun v ↦ ?_
    let v' : (SSet.horn (0 + n + 2) (Fin.last (0 + n + 2)) : SSet.{u}) _⦋0⦌ :=
      ⟨v, by rw [SSet.horn_obj_zero]; trivial⟩
    have hv := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v'
    change (d.app (op ⦋0⦌) v').1 = c.app (op ⦋0⦌) v at hv
    rw [← hv]
    exact (mem_fullSubcategory_obj_zero P _).1 (d.app (op ⦋0⦌) v').2
  have hl := Subcomplex.lift_ι c h
  exact CommSq.HasLift.mk' ⟨Subcomplex.lift c h, (cancel_mono (fullSubcategory C P).ι).1
    (by rw [Category.assoc, hl, ← sq.w]), hl⟩

private theorem comp_evalAtVertex_app {T : SSet.{u}} (g : T ⟶ (ihom S).obj C) (s : S _⦋0⦌)
    (t : T _⦋0⦌) : (g ≫ evalAtVertex s C).app (op ⦋0⦌) t = (uncurry g).app (op ⦋0⦌) (s, t) := by
  rw [comp_evalAtVertex]
  change (uncurry g).app _ ((lift (SSet.const s) (𝟙 T)).app _ t) = _
  congr 1
  exact Prod.ext (by change (SSet.const s : T ⟶ S).app _ t = s; simp) rfl

/-- The total space of the family has the functors with values in the classes `D s` as its
sections. -/
private theorem exists_sectionsIso : ∃ e : (pointwiseFullSubcategory D : SSet.{u}) ≅
      sectionSpace (proj D) (𝟙 S),
    e.inv ≫ (pointwiseFullSubcategory D).ι =
      curry ((sectionSpaceHomEquiv (proj D) (𝟙 S) _ (𝟙 _)).1 ≫ (total D).ι ≫ fst C S) := by
  let v := (sectionSpaceHomEquiv (proj D) (𝟙 S) _ (𝟙 _)).1
  have hv : v ≫ proj D = fst S _ :=
    (sectionSpaceHomEquiv (proj D) (𝟙 S) _ (𝟙 _)).2.trans (Category.comp_id _)
  have hr : Subcomplex.range (curry (v ≫ (total D).ι ≫ fst C S)) ≤ pointwiseFullSubcategory D := by
    refine range_le_fullSubcategory_of_vertices _ _ fun t s ↦ ?_
    change D s (mk ((evalAtVertex s C).app _ ((curry (v ≫ (total D).ι ≫ fst C S)).app _ t)))
    have h := comp_evalAtVertex_app (curry (v ≫ (total D).ι ≫ fst C S)) s t
    rw [uncurry_curry] at h
    let z : (S ⊗ sectionSpace (proj D) (𝟙 S)) _⦋0⦌ := ⟨s, t⟩
    have h₁ := mem_total D (v.app (op ⦋0⦌) z)
    have h₂ := ConcreteCategory.congr_hom (congr_app hv (op ⦋0⦌)) z
    change (v.app (op ⦋0⦌) z).1.2 = s at h₂
    rw [h₂] at h₁
    exact (congrArg (fun z ↦ D s (mk z)) h).mpr h₁
  obtain ⟨g, hg⟩ := exists_lift_total D (lift (uncurry (pointwiseFullSubcategory D).ι) (fst S _))
    (by
      rintro ⟨s, t⟩
      have h := mem_pointwiseFullSubcategory.1 t.2 s
      exact (congrArg (fun z ↦ D s (mk z))
        (comp_evalAtVertex_app (pointwiseFullSubcategory D).ι s t)).mp h)
  have hgq : g ≫ proj D = fst S _ ≫ 𝟙 S := by
    rw [reassoc_of% hg, Category.comp_id, CartesianMonoidalCategory.lift_snd]
  let i := (sectionSpaceHomEquiv (proj D) (𝟙 S) (pointwiseFullSubcategory D : SSet.{u})).symm
    ⟨g, hgq⟩
  have hi : (sectionSpaceHomEquiv (proj D) (𝟙 S) _ i).1 = g := by rw [Equiv.apply_symm_apply]
  have hcomp {T : SSet.{u}} (h : T ⟶ sectionSpace (proj D) (𝟙 S)) :
      (sectionSpaceHomEquiv (proj D) (𝟙 S) _ h).1 = S ◁ h ≫ v := by
    rw [← sectionSpaceHomEquiv_comp_parameter]
    exact congrArg (fun k ↦ (sectionSpaceHomEquiv (proj D) (𝟙 S) _ k).1) (Category.comp_id h).symm
  refine ⟨⟨i, Subcomplex.lift _ hr, ?_, ?_⟩, Subcomplex.lift_ι _ hr⟩
  · rw [← cancel_mono (pointwiseFullSubcategory D).ι, Category.assoc, Subcomplex.lift_ι]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← hcomp, hi, reassoc_of% hg,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]
  · apply (sectionSpaceHomEquiv (proj D) (𝟙 S) _).injective
    apply Subtype.ext
    rw [hcomp, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hcomp, hi,
      ← cancel_mono (total D).ι, Category.assoc, hg]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← uncurry_natural_left,
        Subcomplex.lift_ι, uncurry_curry, Category.assoc]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_fst]
      exact hv.symm

/-- The fiber of the total space over `s` is the full subcategory on the class `D s`. -/
private theorem exists_fiberIso (s : S _⦋0⦌) :
    ∃ φ : Limits.pullback (proj D) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≅
        (fullSubcategory C (D s) : SSet.{u}),
      φ.hom ≫ (fullSubcategory C (D s)).ι = Limits.pullback.fst _ _ ≫ (total D).ι ≫ fst C S := by
  let π := Limits.pullback.fst (proj D) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  have hs : π ≫ (total D).ι ≫ snd C S = SSet.const s := by
    rw [Limits.pullback.condition (f := proj D), SSet.comp_const]
  have hw : Subcomplex.range (π ≫ (total D).ι ≫ fst C S) ≤ fullSubcategory C (D s) :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have h₁ := mem_total D (π.app _ x)
      have h₂ := ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) x
      rw [show (SSet.const s : Limits.pullback (proj D) (SSet.const s) ⟶ S).app _ x = s by simp]
        at h₂
      change (π.app (op ⦋0⦌) x).1.2 = s at h₂
      rw [h₂] at h₁
      exact h₁
  obtain ⟨g, hg⟩ := exists_lift_total D (lift (fullSubcategory C (D s)).ι (SSet.const s)) fun x ↦ by
    change D ((SSet.const s : (fullSubcategory C (D s) : SSet.{u}) ⟶ S).app _ x) (mk x.1)
    rw [show (SSet.const s : (fullSubcategory C (D s) : SSet.{u}) ⟶ S).app _ x = s by simp]
    exact (mem_fullSubcategory_obj_zero _ _).1 x.2
  refine ⟨⟨Subcomplex.lift _ hw, Limits.pullback.lift g (stdSimplex.isTerminalObj₀.from _) ?_, ?_,
    ?_⟩, Subcomplex.lift_ι _ hw⟩
  · rw [reassoc_of% hg, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
  · apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp, ← cancel_mono (total D).ι,
        Category.assoc, hg]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Subcomplex.lift_ι, Category.assoc]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const, Category.assoc, hs]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [← cancel_mono (fullSubcategory C (D s)).ι, Category.assoc, Subcomplex.lift_ι,
      Limits.pullback.lift_fst_assoc, reassoc_of% hg, CartesianMonoidalCategory.lift_fst,
      Category.id_comp]

private theorem exists_sectionsIso_eval : ∃ e : (pointwiseFullSubcategory D : SSet.{u}) ≅
      sectionSpace (proj D) (𝟙 S), ∀ s : S _⦋0⦌,
    ∃ φ : Limits.pullback (proj D) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≅
        (fullSubcategory C (D s) : SSet.{u}),
      e.hom ≫ strictFiberSectionEvaluation (proj D) s ≫ φ.hom = pointwiseEval D s := by
  obtain ⟨e, he⟩ := exists_sectionsIso D
  refine ⟨e, fun s ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exists_fiberIso D s
  refine ⟨φ, ?_⟩
  rw [← cancel_mono (fullSubcategory C (D s)).ι, ← cancel_epi e.inv]
  simp only [Category.assoc]
  rw [e.inv_hom_id_assoc, hφ, pointwiseEval_ι, reassoc_of% he, comp_evalAtVertex, uncurry_curry]
  have h := comp_strictFiberSectionEvaluation_fst (proj D) s (𝟙 _)
  rw [Category.id_comp] at h
  rw [reassoc_of% h]

variable [C.Quasicategory]

private theorem isCartesianFibration_proj (hD : ∀ {s t : S _⦋0⦌}, Edge s t → D t ≤ D s) :
    IsCartesianFibration (proj D) := by
  have hs : IsCartesianFibration (snd C S) := by
    simpa only [Category.id_comp] using
      (isBifibration_id C S).isCartesianFibration_snd
  refine ⟨(SSet.innerFibration_iff _).2 (SSet.innerFibrations.comp_mem _ _
    ((SSet.innerFibration_iff _).1 (innerFibration_fullSubcategory_ι _))
    ((SSet.innerFibration_iff _).1 hs.innerFibration)), fun f y hy ↦ ?_⟩
  let z := SSet.yonedaEquiv y
  have hz : z.1.2 = f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    have h := congrArg SSet.yonedaEquiv hy
    rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_comp] at h
  obtain ⟨e, he⟩ := exists_lift_total D (lift (SSet.const z.1.1) f) fun i ↦ by
    have h₁ : D (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) (mk z.1.1) := hz ▸ mem_total D z
    change D (f.app (op ⦋0⦌) i) (mk ((SSet.const z.1.1 : Δ[1] ⟶ C).app (op ⦋0⦌) i))
    rw [show (SSet.const z.1.1 : Δ[1] ⟶ C).app (op ⦋0⦌) i = z.1.1 by simp]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · exact hD (edgeOfSimplicialMap f) _ h₁
    · exact h₁
  refine ⟨e, ?_, ?_, isCartesianEdge_comp _ _ e (isCartesianEdge_ι _ e) ?_⟩
  · rw [← cancel_mono (total D).ι, Category.assoc, he]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    have h : (SSet.const z.1.1 : Δ[1] ⟶ C).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = z.1.1 := by
      simp
    exact Prod.ext h hz.symm
  · rw [reassoc_of% he, CartesianMonoidalCategory.lift_snd]
  · rw [he]
    have h := (isBifibration_id C S).isCartesianEdge_snd_iff
      (lift (SSet.const z.1.1) f)
    rw [Category.id_comp] at h
    refine h.2 ?_
    have h₁ : lift (SSet.const z.1.1) f ≫ 𝟙 (C ⊗ S) ≫ fst C S = SSet.const z.1.1 :=
      CartesianMonoidalCategory.lift_fst _ _
    rw [h₁]
    exact isEquivalenceEdge_const _

variable {D} {K : SSet.{u}}

/-- Colimits of the values of `p` give colimits in the fibers of the total space. -/
private theorem exists_isInfinityColimit_eval {E : SSet.{u}} {e : E ⟶ sectionSpace (proj D) (𝟙 S)}
    {s : S _⦋0⦌} {φ : Limits.pullback (proj D) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≅
      (fullSubcategory C (D s) : SSet.{u})}
    [(Limits.pullback (proj D) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).Quasicategory]
    {v : E ⟶ (fullSubcategory C (D s) : SSet.{u})}
    (hφ : e ≫ strictFiberSectionEvaluation (proj D) s ≫ φ.hom = v) (p : K ⟶ E)
    (hp : ∃ c : simplicialRightCone K ⟶ (fullSubcategory C (D s) : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ c = p ≫ v ∧ IsColimitDiagram c) :
    ∃ w : (simplicialUndercategory
      ((p ≫ e) ≫ strictFiberSectionEvaluation (proj D) s)) _⦋0⦌, IsInfinityColimit _ w := by
  obtain ⟨c, hc, hc'⟩ := hp
  refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c ≫ φ.inv, ?_⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
  · have h : simplicialRightConeDiagram.app K ≫ c ≫ φ.inv =
        (p ≫ e) ≫ strictFiberSectionEvaluation (proj D) s := by
      rw [reassoc_of% hc, ← hφ]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact h
  · rw [Equiv.apply_symm_apply]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso φ.inv) c).2 hc'

/-- **Colimits for a decreasing family of full subcategories.** Let `p` be a diagram of functors
`S ⟶ C` whose value at `s` lies in `D s`. Suppose that the values of `p` at each `s` have a colimit
in the full subcategory on `D s`. Then `p` has a colimit among these functors, and its values are
the colimits of the values of `p`. -/
theorem exists_isColimitDiagram_pointwiseFullSubcategory
    (hD : ∀ {s t : S _⦋0⦌}, Edge s t → D t ≤ D s)
    (p : K ⟶ (pointwiseFullSubcategory D : SSet.{u}))
    (hp : ∀ s, ∃ c : simplicialRightCone K ⟶ (fullSubcategory C (D s) : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ c = p ≫ pointwiseEval D s ∧ IsColimitDiagram c) :
    ∃ c : simplicialRightCone K ⟶ (pointwiseFullSubcategory D : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        ∀ s, IsColimitDiagram (c ≫ pointwiseEval D s) := by
  obtain ⟨e, he⟩ := exists_sectionsIso_eval D
  have hq := isCartesianFibration_proj D hD
  have : ((ihom S).obj C).Quasicategory := functorSimplicialSet_quasicategory S C
  have : (pointwiseFullSubcategory D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : SSet.InnerFibration (proj D) := hq.innerFibration
  have : (sectionSpace (proj D) (𝟙 S)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration (proj D) (𝟙 S)
  have (s : S _⦋0⦌) :
      (Limits.pullback (proj D) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (Limits.pullback.snd (proj D) (SSet.const s))
  obtain ⟨c, hc, hc', hcs⟩ := IsCartesianFibration.exists_colimitDiagram_sectionSpace (proj D) hq
      (p ≫ e.hom) fun s ↦ by
    obtain ⟨φ, hφ⟩ := he s
    exact exists_isInfinityColimit_eval hφ p (hp s)
  refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e.inv) c).2 hc', fun s ↦ ?_⟩
  · rw [reassoc_of% hc, e.hom_inv_id, Category.comp_id]
  · obtain ⟨φ, hφ⟩ := he s
    have h := (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso φ.hom) _).2 (hcs s)
    have h' : (c ≫ e.inv) ≫ pointwiseEval D s =
        (c ≫ strictFiberSectionEvaluation (proj D) s) ≫ φ.hom := by
      rw [← hφ, Category.assoc, Category.assoc, e.inv_hom_id_assoc]
    exact (congrArg IsColimitDiagram h').mpr h

/-- A cone of functors `S ⟶ C` whose values at `s` lie in `D s` is a colimit cone among these
functors if its values at each `s` form a colimit cone in the full subcategory on `D s`. -/
theorem isColimitDiagram_of_forall_pointwiseEval (hD : ∀ {s t : S _⦋0⦌}, Edge s t → D t ≤ D s)
    {c : simplicialRightCone K ⟶ (pointwiseFullSubcategory D : SSet.{u})}
    (hc : ∀ s, IsColimitDiagram (c ≫ pointwiseEval D s)) : IsColimitDiagram c := by
  obtain ⟨e, he⟩ := exists_sectionsIso_eval D
  have hq := isCartesianFibration_proj D hD
  have : ((ihom S).obj C).Quasicategory := functorSimplicialSet_quasicategory S C
  have : (pointwiseFullSubcategory D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : SSet.InnerFibration (proj D) := hq.innerFibration
  have : (sectionSpace (proj D) (𝟙 S)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration (proj D) (𝟙 S)
  have (s : S _⦋0⦌) :
      (Limits.pullback (proj D) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (Limits.pullback.snd (proj D) (SSet.const s))
  refine (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e.hom) c).1
    ((IsCartesianFibration.isColimitDiagram_sectionSpace_iff (proj D) hq (c ≫ e.hom)
      fun s ↦ ?_).2 fun s ↦ ?_)
  · obtain ⟨φ, hφ⟩ := he s
    exact exists_isInfinityColimit_eval hφ (simplicialRightConeDiagram.app K ≫ c)
      ⟨c ≫ pointwiseEval D s, (Category.assoc _ _ _).symm, hc s⟩
  · obtain ⟨φ, hφ⟩ := he s
    refine (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso φ.hom) _).1 ?_
    have h : ((c ≫ e.hom) ≫ strictFiberSectionEvaluation (proj D) s) ≫ φ.hom =
        c ≫ pointwiseEval D s := by
      rw [← hφ, Category.assoc, Category.assoc]
    exact (congrArg IsColimitDiagram h).mpr (hc s)

end HigherAlgebra.Quasicategories
