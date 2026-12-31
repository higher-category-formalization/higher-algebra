module

public import HigherToposTheory.Chapter2.InitialSectionEvaluation
public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherAlgebra.Fibrations.SectionEvaluation
import HigherAlgebra.Quasicategory.CocartesianFamilyExtension
import HigherAlgebra.Quasicategory.MapsOverBaseChange

/-!
# Sections of a fibration with fibers in a limit closed subcategory

Let `p : X ⟶ S` be a categorical and locally coCartesian fibration, and let `C` be a replete
subcategory of `∞`-categories that is closed under limits. Suppose that the strict fibers of `p` and
the transport functors along the edges of `S` belong to `C`. Then the sections of `p` that send the
edges of a given set to locally coCartesian edges form an object of `C`, and a functor to them
belongs to `C` exactly if its composites with the evaluations do.

This form of the theorem speaks of strict fibers, and it describes a transport functor by a family
of locally coCartesian edges in `X`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherAlgebra.Quasicategory (const_one_comp_edge const_zero_comp_edge
  exists_fiber_iso_of_isPullback)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories hiding IsCocartesianEdge
open HigherToposTheory.IntervalCorrespondence (intervalFace)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Fibrations

variable {X S : SSet.{v}} {p : X ⟶ S}

private theorem pre_evalAtVertex {A B Y : SSet.{v}} (f : A ⟶ B) (a : A _⦋0⦌) :
    (pre f).app Y ≫ evalAtVertex a Y = evalAtVertex (f.app _ a) Y := by
  rw [comp_evalAtVertex, uncurry_pre, lift_whiskerRight_assoc, SSet.const_comp,
    ← Category.id_comp (evalAtVertex _ Y), comp_evalAtVertex, uncurry_id_eq_ev]

/-- The two evaluations of sections at a vertex agree up to an isomorphism. -/
private theorem exists_iso_vertexSections (p : X ⟶ S) (s : S _⦋0⦌) :
    ∃ γ : vertexSections p ((𝟙 S : S ⟶ S).app _ s) ≅ strictFiber p s,
      sectionVertexEvaluation p (𝟙 S) s ≫ γ.hom = strictFiberSectionEvaluation p s := by
  have key {w : (Δ[0] : SSet.{v}) ⟶ S} (hw : w = SSet.const s) :
      ∃ γ : sectionSpace p w ≅ strictFiber p s, γ.hom ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ pointCotensorNatIso.hom.app X := by
    subst hw
    exact ⟨pointSectionSpaceIso p _, pointSectionSpaceIso_hom_fst p _⟩
  obtain ⟨γ, h⟩ := key (SSet.yonedaEquiv_symm_zero s)
  have h' : pointCotensorNatIso.hom.app X =
      evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{v}) _⦋0⦌) X := by
    rw [pointCotensorNatIso_hom_app, ← Category.id_comp (evalAtVertex _ X), comp_evalAtVertex,
      uncurry_id_eq_ev]
  have h'' : (SSet.yonedaEquiv.symm s).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = s := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_app]
    simp
  refine ⟨γ, pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have h₃ : evalAtVertex s X = (pre (SSet.yonedaEquiv.symm s)).app X ≫
      pointCotensorNatIso.hom.app X :=
    ((congrArg (_ ≫ ·) h').trans ((pre_evalAtVertex _ _).trans
      (congrArg (evalAtVertex · X) h''))).symm
  rw [strictFiberSectionEvaluation_fst, Category.assoc, h, h₃]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (sectionSpaceRestrictTo_fst p _ _)).trans (Category.assoc _ _ _))

private theorem exists_family_of_isAssociatedLeft {M : SSet.{v}} {q : M ⟶ Δ[1]}
    {F : correspondenceFiber q 0 ⟶ correspondenceFiber q 1}
    (hF : (strictSectionIntervalCorrespondence q).IsAssociatedLeft F) :
    ∃ H : correspondenceFiber q 0 ⊗ (Δ[1] : SSet.{v}) ⟶ M, H ≫ q = snd _ _ ∧
      ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
        ∀ x, IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ H) := by
  obtain ⟨⟨H, hH, h₀, h₁⟩, hH'⟩ := hF
  have hι₀ : intervalFace (correspondenceFiber q 0) 0 = ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hι₁ : intervalFace (correspondenceFiber q 0) 1 = ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hι₀] at h₀
  rw [hι₁] at h₁
  exact ⟨H, hH, h₀.trans (Category.id_comp _),
    h₁.trans (congrArg (F ≫ ·) (Category.id_comp _)), hH'⟩

private theorem mor_of_isAssociatedLeft (C : LimitClosedCatSubcategory.{u, v})
    (hC : ∀ s, C.Obj (strictFiber p s))
    (hC' : ∀ {s t : S _⦋0⦌} (f : Edge s t) (Φ : strictFiber p s ⟶ strictFiber p t)
      (K : strictFiber p s ⊗ (Δ[1] : SSet.{v}) ⟶ X), ι₀ ≫ K = pullback.fst _ _ →
        ι₁ ≫ K = Φ ≫ pullback.fst _ _ → K ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge →
          (∀ x, IsLocallyCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ K)) → C.Mor Φ)
    (e : (Δ[1] : SSet.{v}) ⟶ S)
    (F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1)
    (hF : (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F) :
    C.Mor F := by
  obtain ⟨s, t, f, rfl⟩ : ∃ (s t : S _⦋0⦌) (f : Edge s t), SSet.yonedaEquiv.symm f.edge = e :=
    ⟨_, _, Edge.mk' (SSet.yonedaEquiv e), SSet.yonedaEquiv.symm_apply_apply e⟩
  obtain ⟨H, hH, hH₀, hH₁, hH'⟩ := exists_family_of_isAssociatedLeft hF
  have hinj {x y : S _⦋0⦌} (h : (SSet.const x : (Δ[0] : SSet.{v}) ⟶ S) = SSet.const y) : x = y := by
    rw [← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_zero] at h
    exact SSet.yonedaEquiv.symm.injective h
  have sq := IsPullback.of_hasPullback p (SSet.yonedaEquiv.symm f.edge)
  obtain ⟨φ, hφ⟩ := exists_fiber_iso_of_isPullback sq
    (hinj ((SSet.const_comp _ _).symm.trans (const_zero_comp_edge f _)))
  obtain ⟨ψ, hψ⟩ := exists_fiber_iso_of_isPullback sq
    (hinj ((SSet.const_comp _ _).symm.trans (const_one_comp_edge f _)))
  have hφ' := (Iso.inv_comp_eq _).2 hφ.symm
  have h := hC' f (φ.inv ≫ F ≫ ψ.hom) (φ.inv ▷ _ ≫ H ≫ pullback.fst _ _) ?_ ?_ ?_ fun x ↦ ?_
  · have h₁ := C.mor_comp (C.mor_comp (C.mor_of_iso φ (C.obj_of_iso φ.symm (hC s))) h)
      (C.mor_of_iso ψ.symm (hC t))
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.symm_hom, Iso.hom_inv_id,
      Category.comp_id] using h₁
  · rw [ι₀_comp_assoc, reassoc_of% hH₀, hφ']
  · rw [ι₁_comp_assoc, reassoc_of% hH₁, Category.assoc, Category.assoc, hψ]
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hH, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc]
    exact (isLocallyCocartesianEdge_iff_of_isPullback sq _).1 (hH' _).isLocallyCocartesianEdge

/-- Let `p` be a categorical and locally coCartesian fibration over a small simplicial set. Suppose
that the strict fibers and the functors given by families of locally coCartesian edges belong to a
limit closed subcategory `C`. Then the sections that send the edges in `E` to locally coCartesian
edges form an object of `C`, and `C` contains a functor to them exactly if it contains the
composites with all evaluations. -/
theorem limitClosed_edgeCocartesianSections (C : LimitClosedCatSubcategory.{u, v})
    (hS : ∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n)) (hp : categoricalFibrations p)
    (hl : IsLocallyCocartesianFibration p) (hC : ∀ s, C.Obj (strictFiber p s))
    (hC' : ∀ {s t : S _⦋0⦌} (f : Edge s t) (Φ : strictFiber p s ⟶ strictFiber p t)
      (K : strictFiber p s ⊗ (Δ[1] : SSet.{v}) ⟶ X), ι₀ ≫ K = pullback.fst _ _ →
        ι₁ ≫ K = Φ ≫ pullback.fst _ _ → K ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge →
          (∀ x, IsLocallyCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ K)) → C.Mor Φ)
    (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    C.Obj (edgeCocartesianSections p E) ∧
      ∀ {Z : SSet.{v}}, C.Obj Z → ∀ f : Z ⟶ (edgeCocartesianSections p E : SSet.{v}),
        C.Mor f ↔ ∀ s, C.Mor (f ≫ (edgeCocartesianSections p E).ι ≫
          strictFiberSectionEvaluation p s) := by
  have h₀ (s) : C.Obj (vertexSections p s) := by
    obtain ⟨γ, -⟩ := exists_iso_vertexSections p s
    exact C.obj_of_iso γ.symm (hC s)
  obtain ⟨h₁, h₂⟩ := locallyCocartesianSectionsStatement C p hS hp hl h₀
    (mor_of_isAssociatedLeft C hC hC') E
  refine ⟨h₁, fun hZ f ↦ (h₂ hZ f).trans (forall_congr' fun s ↦ ?_)⟩
  obtain ⟨γ, hγ⟩ := exists_iso_vertexSections p s
  rw [← hγ, ← C.mor_comp_iso_iff γ (h₀ s)]
  simp only [Category.assoc]

end HigherAlgebra.Fibrations
