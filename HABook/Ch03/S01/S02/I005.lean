module

public import HASpec.Ch03.S01.S02.I005
import HigherToposTheory.Chapter1.TypesPushouts
import HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateSuccessor

open CategoryTheory Limits Opposite
open HigherToposTheory (simplicialOvercategoryHomEquiv simplicialOvercategoryProjection)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinBifunctor)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

noncomputable section

/-- The slice in HA 3.1.2.5 presents the same evaluation as the pinned relative
link, with the two legs of the pullback interchanged. -/
private theorem sliceJoin_evaluation {A C S : SSet.{u}} (j : A ⟶ C) (σ : S ⟶ C) :
    simplicialJoinBifunctor.map
      ((pullbackSymmetry j (simplicialOvercategoryProjection σ)).hom ×ₘ 𝟙 S) ≫
        linkEvaluation j σ =
      (simplicialOvercategoryHomEquiv σ _ (pullback.snd j _)).val := by
  change HigherToposTheory.simplicialJoinBifunctor.map
      ((pullbackSymmetry j (simplicialOvercategoryProjection σ)).hom ×ₘ 𝟙 S) ≫
        linkEvaluation j σ = _
  rw [linkEvaluation_on_probe, pullbackSymmetry_hom_comp_fst]

/-- Restrict the pinned suffix-cell pushout to smaller stages when the attaching
map takes values in the smaller old stage. -/
private theorem isPushout_sliceCell_of_largerStage
    {A B C : SSet.{u}} (a : A ⟶ B) [Mono a] (ev : B ⟶ C)
    {L M N : C.Subcomplex} (hMN : M ≤ N)
    (hboundary : SSet.Subcomplex.range (a ≫ ev) ≤ L)
    (hboundaryM : SSet.Subcomplex.range (a ≫ ev) ≤ M)
    (hcompare : ∀ d (y : B.obj d), ev.app d y ∈ L.obj d → ev.app d y ∈ M.obj d)
    (heval : SSet.Subcomplex.range ev ≤ N)
    (hbig : IsPushout
      (SSet.Subcomplex.lift (a ≫ ev) hboundaryM) a
      (SSet.Subcomplex.homOfLE hMN) (SSet.Subcomplex.lift ev heval)) :
    IsPushout (SSet.Subcomplex.lift (a ≫ ev) hboundary) a
      (SSet.Subcomplex.homOfLE (le_sup_left : L ≤ L ⊔ SSet.Subcomplex.range ev))
      (SSet.Subcomplex.lift ev le_sup_right) where
  w := rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun d ↦ by
    let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
    have hb := hbig.map E
    have : Mono (a.app d) := (NatTrans.mono_iff_mono_app a).1 inferInstance d
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono
      (r' := L.ι.app d) (b' := ev.app d) (k := (L ⊔ SSet.Subcomplex.range ev).ι.app d)
      ?_ rfl rfl ?_ ?_
    · rw [Types.isPullback_iff]
      refine ⟨rfl, fun _ _ ⟨_, h⟩ ↦ (CategoryTheory.mono_iff_injective _).1 inferInstance h, ?_⟩
      intro x y h
      have h' : ev.app d y = x.val := h.symm
      let xM : M.obj d := ⟨x.val, h' ▸ hcompare d y (h'.symm ▸ x.property)⟩
      have hp := Types.isPullback_of_isPushout hb.flip
        ((CategoryTheory.mono_iff_injective (a.app d)).1 inferInstance)
      rw [Types.isPullback_iff] at hp
      obtain ⟨z, hz₁, hz₂⟩ := hp.2.2 y xM (Subtype.ext h')
      exact ⟨z, Subtype.ext (congrArg (fun t : M.obj d ↦ t.val) hz₂), hz₁⟩
    · ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨x, hx | ⟨y, hy⟩⟩ := x
      · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    · intro x y hx _ h
      exact HigherToposTheory.eq_of_isPushout_of_notMem_range hb.flip hx (Subtype.ext h))⟩

/-- The locally used categorical equivalence in the printed degenerate
attachment is already available at the pinned HTT revision. -/
private theorem sliceJoin_degenerateBoundary {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (s : OutsideSimplex P)
    (hdeg : s.2.val ∈ C.degenerate s.1) :
    SSet.categoricalAnodyneExtensions (outsideDegenerateBoundary P s).ι := by
  refine ⟨inferInstance, categoricalEquivalences_degenerateLinkJoinedBoundary_ι _ ?_⟩
  rwa [Equiv.apply_symm_apply]

end

end HABook
