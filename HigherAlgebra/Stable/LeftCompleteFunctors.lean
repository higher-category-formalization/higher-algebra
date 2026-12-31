module

public import HigherAlgebra.Stable.BoundedObjects
public import HigherAlgebra.Stable.LeftCompletionFunctor
public import HigherAlgebra.Stable.TExact
import HigherAlgebra.Stable.BoundedCompleteComparison
import HigherAlgebra.Stable.LeftCompletionBounded
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.HypercompleteModelPresentation
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Functors between left complete stable quasicategories

Let `F` be a t-exact functor between stable quasicategories with t-structures. Then `F` induces a
functor of the left completions, which commutes with the canonical functors to the left completions.
If the two t-structures are left complete, then these canonical functors are equivalences.

A left completion depends only on the left bounded objects. So if `F` is fully faithful on the left
bounded objects, then the functor of the left completions is fully faithful, and hence `F` is fully
faithful. If `F` is fully faithful and all truncations of an object `y` are in the essential image,
then the tower of `y` is the image of a tower, and so `y` is in the essential image.

## Main results

* `HigherAlgebra.Stable.IsTExact.isFullyFaithful_of_isLeftComplete`
* `HigherAlgebra.Stable.IsTExact.essImage_of_isLeftComplete`
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.AccessibleLocalization (isFullyFaithful_of_categoricalEquivalences)
open HigherToposTheory.HypercompletePresentation (isFullyFaithful_of_comp
  nonempty_iso_of_isFullyFaithful)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherToposTheory.FilteredDiagonalBaseChange (isFullyFaithful_ihom_map)
open HigherAlgebra.Nerve
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {P Q : ObjectProperty C.HomotopyCategory} {P' Q' : ObjectProperty D.HomotopyCategory} {F : C ⟶ D}

/-- **Full faithfulness on all objects.** Let `F` be a t-exact functor between stable
quasicategories with left complete t-structures. If the restriction of `F` to the left bounded
objects is fully faithful, then `F` is fully faithful. -/
theorem IsTExact.isFullyFaithful_of_isLeftComplete (hF : IsTExact P Q P' Q' F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    (hc : IsLeftComplete Q) (hc' : IsLeftComplete Q')
    (hb : SimplicialMap.IsFullyFaithful ((fullSubcategory C (bounded Q)).ι ≫ F)) :
    SimplicialMap.IsFullyFaithful F := by
  obtain ⟨θ, hθ, hθe⟩ := hc
  obtain ⟨θ', hθ', hθe'⟩ := hc'
  have := quasicategory_leftCompletion Q'
  obtain ⟨F', hF'⟩ := hF.exists_leftCompletion hC hD h h'
  -- The functor of the left completions is fully faithful, because the towers are left bounded.
  have hB := h.isClosedUnderFiberSequences_bounded_right hC
  obtain ⟨i, hi⟩ := (IsTExact.ι (P := P) (Q := Q) hC hB).exists_leftCompletion
    (hB.isStable_fullSubcategory hC) hC (h.isTStructure_bounded_right hC) h
  have := h.isIso_leftCompletion_bounded hC hi
  have h₁ : SimplicialMap.IsFullyFaithful F' := by
    suffices SimplicialMap.IsFullyFaithful (F' ≫ (leftCompletion Q').ι) from
      isFullyFaithful_of_comp (isFullyFaithful_fullSubcategory_ι _) this
    have e : F' ≫ (leftCompletion Q').ι =
        inv i ≫ (leftCompletion (restrictClass (bounded Q) Q)).ι ≫
          (ihom intNerve).map ((fullSubcategory C (bounded Q)).ι ≫ F) := by
      rw [hF', IsIso.eq_inv_comp, Functor.map_comp, ← Category.assoc, hi, Category.assoc]
    rw [e]
    exact (isFullyFaithful_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _)).comp
        ((isFullyFaithful_fullSubcategory_ι _).comp (isFullyFaithful_ihom_map hb))
  exact isFullyFaithful_of_comp (isFullyFaithful_of_categoricalEquivalences hθe')
    (isFullyFaithful_of_areHomotopic (hF.areHomotopic_leftCompletion hC hD h h' hθ hθ' hF')
      ((isFullyFaithful_of_categoricalEquivalences hθe).comp h₁))

/-- The class of towers is closed under isomorphisms. -/
private theorem mem_leftCompletion_of_iso (hC : IsStable C) (h : IsTStructure P Q)
    {x y : ((ihom intNerve).obj C) _⦋0⦌} (i : mk x ≅ mk y)
    (hx : x ∈ (leftCompletion Q).obj (op ⦋0⦌)) : y ∈ (leftCompletion Q).obj (op ⦋0⦌) := by
  rw [mem_leftCompletion_iff hC h] at hx ⊢
  refine ⟨(h.isTruncationPair_diagonalShift hC 0).isClosedUnderIsomorphisms_right.of_iso i hx.1,
    (cofiberShift_iff hC).2 fun m n hmn ↦ ?_⟩
  exact (isClosedUnderIsomorphisms_shift hC h.1 _).of_iso
    ((mapHomotopyCategory (hC.stepCofiber hmn)).mapIso i) ((cofiberShift_iff hC).1 hx.2 m n hmn)

/-- **Objects with truncations in the essential image.** Let `F` be a fully faithful t-exact functor
between stable quasicategories with left complete t-structures. If all truncations `τ≤n y` of an
object `y` are in the essential image of `F`, then `y` is in the essential image of `F`. -/
theorem IsTExact.essImage_of_isLeftComplete (hF : IsTExact P Q P' Q' F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    (hc : IsLeftComplete Q) (hc' : IsLeftComplete Q') (hf : SimplicialMap.IsFullyFaithful F)
    {y : D _⦋0⦌} (hy : ∀ (n : ℤ) (b : D _⦋0⦌) (g : Edge y b),
      IsLocalizationMorphism (shift Q' n) (SSet.yonedaEquiv.symm g.edge) →
        (mapHomotopyCategory F).essImage (mk b)) :
    (mapHomotopyCategory F).essImage (mk y) := by
  obtain ⟨θ, hθ, hθe⟩ := hc
  obtain ⟨θ', hθ', hθe'⟩ := hc'
  have := quasicategory_leftCompletion Q'
  let T := θ' ≫ (leftCompletion Q').ι
  -- The tower of `y` lifts to a diagram `G` in `C`.
  obtain ⟨G, ⟨i⟩⟩ := hf.exists_lift_of_mem_essImage
    ((SSet.functionSpaceVertexEquiv intNerve D).symm (T.app _ y)) fun k ↦ by
      obtain ⟨η, hη⟩ := hθ'
      have hk := hη (level k) y
      rw [intVertex_level, ← homEdge_yoneda η (k, y)] at hk
      have := hy _ _ (homEdge η (k, y)) hk
      rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app]
      exact (congrArg (fun z ↦ (mapHomotopyCategory F).essImage
        (mk ((uncurry T).app (op ⦋0⦌) (k, z)))) (const_app_zero_vertex y k)).mpr this
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    Equiv.apply_symm_apply] at i
  -- The diagram `G` is a tower, because `F` detects towers.
  have hP : P'.inverseImage (mapHomotopyCategory F) = P := by
    ext X
    induction X using SSet.HomotopyCategory.rec with
    | mk x => exact (hF.of_isFullyFaithful hf hC hD h h' x).1
  have hQ : Q'.inverseImage (mapHomotopyCategory F) = Q := by
    ext X
    induction X using SSet.HomotopyCategory.rec with
    | mk x => exact (hF.of_isFullyFaithful hf hC hD h h' x).2
  have hG : IsTower Q G := by
    have := (hF.1.isTower_comp_iff hC hD (by rwa [hP, hQ]) h' (G := G)).1 (by
      have := (mem_fullSubcategory_obj_zero _ _).1
        (mem_leftCompletion_of_iso hD h' i.symm (θ'.app _ y).2)
      exact ((SSet.functionSpaceVertexEquiv intNerve D).symm_apply_apply (G ≫ F)) ▸ this)
    rwa [hQ] at this
  let g : (leftCompletion Q : SSet.{u}) _⦋0⦌ := ⟨SSet.functionSpaceVertexEquiv intNerve C G,
    (mem_fullSubcategory_obj_zero _ _).2
      ((SSet.functionSpaceVertexEquiv intNerve C).symm_apply_apply G ▸ hG)⟩
  -- So `G` is the tower of an object `x`, and the towers of `F x` and `y` are equivalent.
  obtain ⟨F', hF'⟩ := hF.exists_leftCompletion hC hD h h'
  have hg : (leftCompletion Q').ι.app (op ⦋0⦌) (F'.app _ g) =
      SSet.functionSpaceVertexEquiv intNerve D (G ≫ F) := by
    refine (ConcreteCategory.congr_hom (congr_app hF' (op ⦋0⦌)) g).trans ?_
    exact (SSet.functionSpaceVertexEquiv_post _ _).symm
  obtain ⟨j⟩ := nonempty_iso_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _)
    (y := F'.app _ g) (y' := θ'.app _ y) (eqToIso (congrArg mk hg) ≪≫ i)
  have := SimplicialMap.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hθe)
  obtain ⟨X, ⟨l⟩⟩ : ∃ X, Nonempty ((mapHomotopyCategory θ).obj X ≅ mk g) :=
    ⟨_, ⟨(mapHomotopyCategory θ).objObjPreimageIso _⟩⟩
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  obtain ⟨k⟩ := (hF.areHomotopic_leftCompletion hC hD h h' hθ hθ' hF').iso_app_zero x
  obtain ⟨e⟩ := nonempty_iso_of_isFullyFaithful (isFullyFaithful_of_categoricalEquivalences hθe')
    (y := F.app _ x) (y' := y) (k.symm ≪≫ (mapHomotopyCategory F').mapIso l ≪≫ j)
  exact ⟨mk x, ⟨e⟩⟩

end HigherAlgebra.Stable
