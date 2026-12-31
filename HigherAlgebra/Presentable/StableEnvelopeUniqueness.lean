module

public import HigherAlgebra.Presentable.StableEnvelope
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits

/-!
# Uniqueness of stable envelopes

Let `u : C' ⟶ C` be a stable envelope of `C` and let `E` be a presentable stable ∞-category. Every
functor from `E` to `C` with a left adjoint lifts along `u` to a functor from `E` to `C'` with a
left adjoint, up to equivalence, and the lift is unique up to equivalence. It follows that a functor
with a left adjoint between two stable envelopes of `C` is an equivalence if it is compatible with
the two functors to `C`.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsStableQuasicategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable

variable {C C' E : SSet.{u + 1}} [C.Quasicategory] [C'.Quasicategory] [E.Quasicategory]
  {v : C' ⟶ C}

omit [C.Quasicategory] [E.Quasicategory] in
/-- A functor with a left adjoint gives a vertex of `rightAdjointFunctors E C`. -/
private theorem exists_vertex {g : E ⟶ C} (hg : ∃ L, IsQuasicategoryLeftAdjoint L g) :
    ∃ x : (rightAdjointFunctors E C : SSet.{u + 1}) _⦋0⦌, x.1 = functionSpaceVertexEquiv E C g :=
  ⟨⟨functionSpaceVertexEquiv E C g, (mem_fullSubcategory_obj_zero _ _).2
    ((congrArg (fun F ↦ ∃ L : C ⟶ E, IsQuasicategoryLeftAdjoint L F)
      (Equiv.symm_apply_apply _ g)).mpr hg)⟩, rfl⟩

omit [C'.Quasicategory] in
/-- Let `v` be a stable envelope of `C`. Two functors with left adjoints from a presentable stable
∞-category to the source of `v` are equivalent if their composites with `v` are equivalent. -/
theorem IsStableEnvelope.areHomotopic_of_comp (hv : IsStableEnvelope C v)
    (hE : IsPresentableQuasicategory.{u, u + 1} E) (hEs : IsStableQuasicategory E) {f g : E ⟶ C'}
    (hf : ∃ L, IsQuasicategoryLeftAdjoint L f) (hg : ∃ L, IsQuasicategoryLeftAdjoint L g)
    (h : AreHomotopic (f ≫ v) (g ≫ v)) : AreHomotopic f g := by
  obtain ⟨φ, hφ, hφe⟩ := hv.2.2.2.2 E hE hEs
  obtain ⟨x, hx⟩ := exists_vertex hf
  obtain ⟨y, hy⟩ := exists_vertex hg
  have hff : SimplicialMap.IsFullyFaithful ((rightAdjointFunctors E C').ι ≫ (ihom E).map v) := by
    rw [← hφ]
    exact CompactlyGeneratedLocalization.isFullyFaithful_comp
      (CompactlyGeneratedLocalization.isFullyFaithful_of_categoricalEquivalences hφe)
      (isFullyFaithful_fullSubcategory_ι _)
  obtain ⟨H⟩ := hff.ordinary
  obtain ⟨i⟩ := (areHomotopic_iff_nonempty_iso _ _).1 h
  rw [areHomotopic_iff_nonempty_iso, ← hx, ← hy]
  rw [← functionSpaceVertexEquiv_post, ← functionSpaceVertexEquiv_post, ← hx, ← hy] at i
  exact ⟨(mapHomotopyCategory (rightAdjointFunctors E C').ι).mapIso
    (H.preimageIso (X := mk x) (Y := mk y) i)⟩

/-- Let `v` be a stable envelope of `C`. Every functor with a left adjoint from a presentable stable
∞-category to `C` is equivalent to the composite of `v` with a functor that has a left adjoint. -/
theorem IsStableEnvelope.exists_areHomotopic_comp (hv : IsStableEnvelope C v)
    (hE : IsPresentableQuasicategory.{u, u + 1} E) (hEs : IsStableQuasicategory E) {g : E ⟶ C}
    (hg : ∃ L, IsQuasicategoryLeftAdjoint L g) :
    ∃ f : E ⟶ C', (∃ L, IsQuasicategoryLeftAdjoint L f) ∧ AreHomotopic (f ≫ v) g := by
  obtain ⟨φ, hφ, hφe⟩ := hv.2.2.2.2 E hE hEs
  obtain ⟨y, hy⟩ := exists_vertex hg
  have := isEquivalence_hoFunctor_map_of_categoricalEquivalences hφe
  obtain ⟨x, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory φ) (mk y)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  refine ⟨(functionSpaceVertexEquiv E C').symm x.1, Quasicategory.prop_fullSubcategory x, ?_⟩
  have e : (φ.app (op ⦋0⦌) x).1 = ((ihom E).map v).app (op ⦋0⦌) x.1 := by
    have e := ConcreteCategory.congr_hom (congr_app hφ (op ⦋0⦌)) x
    exact e
  rw [areHomotopic_iff_nonempty_iso, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply, ← hy,
    ← e]
  exact ⟨(mapHomotopyCategory (rightAdjointFunctors E C).ι).mapIso i⟩

/-- Let `f` be a functor with a left adjoint between the sources of two stable envelopes `v` and `w`
of `C`. If `f ≫ v = w`, then `f` is an equivalence. -/
theorem IsStableEnvelope.categoricalEquivalences_of_comp_eq {w : E ⟶ C} (hv : IsStableEnvelope C v)
    (hw : IsStableEnvelope C w) {f : E ⟶ C'} (hf : ∃ L, IsQuasicategoryLeftAdjoint L f)
    (h : f ≫ v = w) : SSet.categoricalEquivalences f := by
  obtain ⟨-, hs, hp, ha, -⟩ := id hv
  obtain ⟨-, hs', hp', -, -⟩ := id hw
  obtain ⟨g, hg, hgw⟩ := hw.exists_areHomotopic_comp hp hs ha
  obtain ⟨L, hL⟩ := id hf
  obtain ⟨M, hM⟩ := id hg
  refine (categoricalEquivalences_iff_exists_inverse f).2 ⟨g,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ?_,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ?_⟩
  · refine hw.areHomotopic_of_comp hp' hs' ⟨_, isQuasicategoryLeftAdjoint_comp _ _ _ _ hM hL⟩
      ⟨_, isQuasicategoryLeftAdjoint_of_iso (Iso.refl E)⟩ ?_
    rw [Category.assoc, Category.id_comp]
    nth_rewrite 2 [← h]
    exact hgw.comp_left f
  · refine hv.areHomotopic_of_comp hp hs ⟨_, isQuasicategoryLeftAdjoint_comp _ _ _ _ hL hM⟩
      ⟨_, isQuasicategoryLeftAdjoint_of_iso (Iso.refl C')⟩ ?_
    rwa [Category.assoc, h, Category.id_comp]

end HigherAlgebra.Presentable
