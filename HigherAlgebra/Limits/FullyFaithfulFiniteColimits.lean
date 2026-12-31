module

public import HigherToposTheory.Chapter4.FiniteColimits
import HigherAlgebra.Limits.WeakInitial
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter5.RightFibrationColimits
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.RTopPullbacks.PresheafFunctor
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses

/-!
# Full faithfulness of functors that preserve finite colimits

Let `F` be a functor between quasicategories, where the source has finite colimits and `F` preserves
them. We show that `F` is fully faithful if the functor of homotopy categories is.

For an object `x` of the source we look at the quasicategory of objects `z` with a map from `F z` to
`F x`. It has finite colimits. The pair of `x` and the identity is weakly final, and all its
endomorphisms are invertible, so it is final. So `F`, as a functor to its image, has a right
adjoint, and a left adjoint is fully faithful if the functor of homotopy categories is.

## Main result

* `HigherAlgebra.Limits.isFullyFaithful_of_preservesFiniteColimits`
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet.HomotopyCategory
open HigherAlgebra.Quasicategories (mapHomotopyCategory_comp_eq_comp opEdge_surjective)
open HigherToposTheory.ToposShape (opHomEquiv opHomEquiv_homMk opHomEquiv_comp opHomEquiv_id)
open LeanFormalizations.Quasicategories (IsFinal)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet (stdSimplex InnerFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

noncomputable section

/-- The map from the point given by a vertex. -/
private abbrev pt {E : SSet.{u}} (y : E _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ E := SSet.const y

/-- In a quasicategory with finite colimits a weakly final object is final if all its endomorphisms
are invertible. -/
private theorem isFinal_of_weaklyFinal {R : SSet.{u}} [R.Quasicategory]
    (hR : AdmitsFiniteColimits R) {t : R _⦋0⦌} (h : ∀ r : R _⦋0⦌, Nonempty (SSet.Edge r t))
    (he : ∀ e : SSet.Edge t t, IsIso (homMk e)) : IsFinal R t := by
  have : R.op.Quasicategory := quasicategory_op
  have : R.op.op.Quasicategory := quasicategory_op
  refine (isFinal_iff_isInitial_op t).2 (isInitial_of_weaklyInitial
    ((RTopPullbacks.admitsFiniteColimits_iff_of_categoricalEquivalences
      (A := R) (B := R.op.op)
      (SSet.categoricalEquivalences.of_isIso (SSet.opFunctorCompOpFunctorIso.inv.app R))).1 hR) _
    (fun r ↦ (h (SSet.opObjEquiv r)).map opEdge) fun e ↦ ?_)
  obtain ⟨f, rfl⟩ := opEdge_surjective e
  rw [← opHomEquiv_homMk]
  exact ⟨opHomEquiv _ _ (inv (homMk f)), by rw [← opHomEquiv_comp, IsIso.inv_hom_id, opHomEquiv_id],
    by rw [← opHomEquiv_comp, IsIso.hom_inv_id, opHomEquiv_id]⟩

section Pullback

/-- Two simplices with the same image come from a simplex of the pullback. -/
private theorem exists_pullback_simplex {A B S : SSet.{u}} (f : A ⟶ S) (g : B ⟶ S) {n : ℕ}
    (a : A _⦋n⦌) (b : B _⦋n⦌) (h : f.app _ a = g.app _ b) :
    ∃ z : (pullback f g) _⦋n⦌, (pullback.fst f g).app _ z = a ∧ (pullback.snd f g).app _ z = b := by
  have e : SSet.yonedaEquiv.symm a ≫ f = SSet.yonedaEquiv.symm b ≫ g := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]; exact congrArg _ h
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ e), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- A simplex of a pullback is determined by its two projections. -/
private theorem pullback_simplex_ext {A B S : SSet.{u}} (f : A ⟶ S) (g : B ⟶ S) {n : ℕ}
    {z z' : (pullback f g) _⦋n⦌} (h₁ : (pullback.fst f g).app _ z = (pullback.fst f g).app _ z')
    (h₂ : (pullback.snd f g).app _ z = (pullback.snd f g).app _ z') : z = z' := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]; exact congrArg _ h₁
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]; exact congrArg _ h₂

variable {X E : SSet.{u}} [X.Quasicategory] [E.Quasicategory]

/-- The objects of `X` with a map from their image under `F` to `y`. -/
private abbrev Comma (F : X ⟶ E) (y : E _⦋0⦌) : SSet.{u} :=
  pullback (simplicialOvercategoryProjection (pt y)) F

omit [X.Quasicategory] in
private theorem isRightFibration_snd (F : X ⟶ E) (y : E _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightFibrations
      (pullback.snd (simplicialOvercategoryProjection (pt y)) F) :=
  LeanFormalizations.Quasicategories.rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection _))

private theorem quasicategory_comma (F : X ⟶ E) (y : E _⦋0⦌) : (Comma F y).Quasicategory :=
  (isRightFibration_simplicialOvercategoryProjection _).quasicategory_pullback F

/-- The objects of `X` with a map from their image to `y` have finite colimits. -/
private theorem admitsFiniteColimits_comma (hX : AdmitsFiniteColimits X) {F : X ⟶ E}
    (hF : PreservesFiniteColimits F) (y : E _⦋0⦌) : AdmitsFiniteColimits (Comma F y) := by
  intro K _ d
  let π := simplicialOvercategoryProjection (pt y)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  have : InnerFibration π := hπ.innerFibration
  have : (simplicialOvercategory (pt y)).Quasicategory := quasicategory_simplicialOvercategory _
  let p := d ≫ pullback.fst π F
  obtain ⟨a, ha, hac⟩ := hX K (d ≫ pullback.snd π F)
  have hab : simplicialRightConeDiagram.app K ≫ (a ≫ F) = p ≫ π := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) ha).trans ?_)
    simp only [p, Category.assoc, pullback.condition]
  have hc : IsInfinityColimit (p ≫ π)
      ((simplicialUndercategoryVertexEquiv (p ≫ π)).symm ⟨a ≫ F, hab⟩) := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hF K a hac
  obtain ⟨b, hb, hbc, hbq⟩ :=
    exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp (pt y) p ⟨_, hc⟩
  obtain ⟨l, hl, hlq, hlc⟩ := exists_isColimitDiagram_lift_of_isRightFibration hπ hbc hbq
    (hF K a hac) (hab.trans (congrArg (· ≫ π) hb.symm))
  let c : simplicialRightCone K ⟶ Comma F y := pullback.lift l a hlq
  have hcf : c ≫ pullback.fst π F = l := pullback.lift_fst _ _ _
  have hcs : c ≫ pullback.snd π F = a := pullback.lift_snd _ _ _
  have hrel : IsRelativeColimitDiagram (pullback.snd π F) c :=
    isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback π F) c (hcf.symm ▸
      (isRelativeColimitDiagram_iff_of_isColimitDiagram_comp (hlq.symm ▸ hF K a hac)).2 hlc)
  refine ⟨c, pullback.hom_ext ?_ ?_,
    (isRelativeColimitDiagram_iff_of_isColimitDiagram_comp (hcs.symm ▸ hac)).1 hrel⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcf).trans (hl.trans hb))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcs).trans ha)

omit [E.Quasicategory] in
private theorem overcategoryVertex_ofEq {a a' d : E _⦋0⦌} (f : SSet.Edge a d) (ha : a = a') :
    overcategoryVertex (f.ofEq ha rfl) = overcategoryVertex f := by
  subst ha; rfl

variable (F : X ⟶ E) [(SSet.mapHomotopyCategory F).Full]

/-- The pair of `x` and the identity of `F x` is weakly final. -/
private theorem nonempty_edge_comma {x : X _⦋0⦌} {t : (Comma F (F.app _ x)) _⦋0⦌}
    (h₁ : (pullback.fst _ F).app _ t = overcategoryVertex (SSet.Edge.id (F.app _ x)))
    (h₂ : (pullback.snd _ F).app _ t = x) (r) : Nonempty (SSet.Edge r t) := by
  let r' := (pullback.fst (simplicialOvercategoryProjection (pt (F.app _ x))) F).app (op ⦋0⦌) r
  have hr := congrArg (fun k ↦ k.app (op ⦋0⦌) r)
    (pullback.condition (f := simplicialOvercategoryProjection (pt (F.app _ x))) (g := F))
  let f := (overVertexEdgeStruct (F.app _ x) r').ofEq hr rfl
  have hf : overcategoryVertex f = r' :=
    (overcategoryVertex_ofEq _ hr).trans (overcategoryVertex_overVertexEdgeStruct _ r')
  obtain ⟨g', hg'⟩ := (SSet.mapHomotopyCategory F).map_surjective
    (X := mk ((pullback.snd _ F).app _ r)) (Y := mk x) (homMk f)
  obtain ⟨g, rfl⟩ : ∃ g : X.Edge ((pullback.snd _ F).app _ r) x, homMk g = g' :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g'
  obtain ⟨c⟩ := compStruct_of_homMk_comp_eq (e := g.map F) (f := SSet.Edge.id _) (g := f)
    (by rw [homMk_id, Category.comp_id]; exact hg')
  obtain ⟨e, he⟩ := exists_edge_overcategoryVertex_of_compStruct c
  obtain ⟨z, hz₁, hz₂⟩ := exists_pullback_simplex
    (simplicialOvercategoryProjection (pt (F.app _ x))) F e.edge g.edge he
  refine ⟨SSet.Edge.mk z (pullback_simplex_ext _ _ ?_ ?_) (pullback_simplex_ext _ _ ?_ ?_)⟩
  · rw [SSet.δ_naturality_apply, hz₁, e.src_eq]; exact hf
  · rw [SSet.δ_naturality_apply, hz₂, g.src_eq]
  · rw [SSet.δ_naturality_apply, hz₁, e.tgt_eq]; exact h₁.symm
  · rw [SSet.δ_naturality_apply, hz₂, g.tgt_eq]; exact h₂.symm

variable [(SSet.mapHomotopyCategory F).Faithful]

/-- The endomorphisms of the pair of `x` and the identity of `F x` are invertible. -/
private theorem isIso_homMk_comma {x : X _⦋0⦌} {t : (Comma F (F.app _ x)) _⦋0⦌}
    (h₁ : (pullback.fst _ F).app _ t = overcategoryVertex (SSet.Edge.id (F.app _ x)))
    (e : SSet.Edge t t) : IsIso (homMk e) := by
  have := quasicategory_comma F (F.app _ x)
  let p := simplicialOvercategoryProjection (pt (F.app _ x))
  rw [isIso_homMk_iff_nonempty_invStruct]
  refine LeanFormalizations.Quasicategories.rightFibrations_reflect_edgeInvStruct
    (isRightFibration_snd F _) e ((isIso_homMk_iff_nonempty_invStruct _).1 ?_)
  have hs : IsIso (homMk (overVertexEdgeStruct (F.app _ x)
      ((pullback.fst p F).app (op ⦋0⦌) t))) := by
    refine isIso_homMk_of_edge_eq (SSet.Edge.id (F.app _ x)) _ ?_ (by rw [homMk_id]; infer_instance)
    rw [h₁]
    exact (overVertexEdgeStruct_overcategoryVertex _).symm
  have h₂ := overEdge_comp_homMk (F.app _ x) (e.map (pullback.fst p F))
  have h₃ : IsIso (homMk ((e.map (pullback.fst p F)).map p)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hs (by rw [h₂]; exact hs)
  have h₄ : IsIso ((SSet.mapHomotopyCategory F).map (homMk (e.map (pullback.snd p F)))) :=
    isIso_homMk_of_edge_eq _ ((e.map (pullback.snd p F)).map F)
      (congrArg (fun k ↦ k.app (op ⦋1⦌) e.edge) (pullback.condition (f := p) (g := F))) h₃
  exact isIso_of_reflects_iso _ (SSet.mapHomotopyCategory F)

variable {F} in
private theorem exists_isFinal_comma (hX : AdmitsFiniteColimits X)
    (hF : PreservesFiniteColimits F) (x : X _⦋0⦌) : ∃ t, IsFinal (Comma F (F.app _ x)) t := by
  have := quasicategory_comma F (F.app _ x)
  obtain ⟨t, h₁, h₂⟩ := exists_pullback_vertex
    (simplicialOvercategoryProjection (pt (F.app _ x))) F
    (overcategoryVertex (SSet.Edge.id (F.app _ x))) x
    (simplicialOvercategoryProjection_overcategoryVertex _)
  exact ⟨t, isFinal_of_weaklyFinal (admitsFiniteColimits_comma hX hF _)
    (nonempty_edge_comma F h₁ h₂) (isIso_homMk_comma F h₁)⟩

end Pullback

/-- Let `F` be a functor that preserves finite colimits, and let its source have finite colimits.
If `F` is fully faithful on the homotopy categories, then `F` is fully faithful. -/
theorem isFullyFaithful_of_preservesFiniteColimits {X E : SSet.{u}} [X.Quasicategory]
    [E.Quasicategory] (hX : AdmitsFiniteColimits X) {F : X ⟶ E} (hF : PreservesFiniteColimits F)
    [(SSet.mapHomotopyCategory F).Full] [(SSet.mapHomotopyCategory F).Faithful] :
    SimplicialMap.IsFullyFaithful F := by
  let R : ObjectProperty E.HomotopyCategory := fun Y ↦ ∃ x : X _⦋0⦌, Y = mk (F.app (op ⦋0⦌) x)
  let i := (fullSubcategory E R).ι
  let G : X ⟶ fullSubcategory E R := SSet.Subcomplex.lift F
    (range_le_fullSubcategory_of_vertices R F fun x ↦ ⟨x, rfl⟩)
  have hG : G ≫ i = F := SSet.Subcomplex.lift_ι _ _
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι R
  have eH : SSet.mapHomotopyCategory F =
      SSet.mapHomotopyCategory G ⋙ SSet.mapHomotopyCategory i := by
    rw [← mapHomotopyCategory_comp_eq_comp, hG]
  let fG : (SSet.mapHomotopyCategory G).FullyFaithful :=
    .ofCompFaithful (G := SSet.mapHomotopyCategory i) (eH ▸ .ofFullyFaithful _)
  have := fG.full
  have := fG.faithful
  have hG' : PreservesFiniteColimits G := fun K _ c hc ↦ isColimitDiagram_of_fullSubcategory R _
    (by rw [Category.assoc, hG]; exact hF K c hc)
  obtain ⟨H, hH⟩ := (exists_rightAdjoint_iff_pullback_preservesRepresentability G).2
    ((preservesRepresentableRightFibrations_iff_pointOvercategories G).2 fun y ↦ by
      obtain ⟨x, hx⟩ := (mem_fullSubcategory_obj_zero R y.1).1 y.2
      obtain rfl : y = G.app (op ⦋0⦌) x := Subtype.ext (objEquiv.symm.injective
        (hx.trans (congrArg (fun k ↦ mk (k.app (op ⦋0⦌) x)) hG.symm)))
      exact ⟨(isRightFibration_iff_rightFibrations _).2 (isRightFibration_snd G _),
        exists_isFinal_comma hX hG' x⟩)
  rw [← hG]
  exact (hH.isFullyFaithful_iff_nonempty_fullyFaithful.2 ⟨fG⟩).comp hi

end

end HigherAlgebra.Limits
