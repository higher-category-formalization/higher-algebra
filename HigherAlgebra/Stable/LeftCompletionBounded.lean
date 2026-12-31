module

public import HigherAlgebra.Stable.BoundedObjects
public import HigherAlgebra.Stable.LeftCompletionFunctor
public import HigherAlgebra.Stable.TExact
import HigherAlgebra.Quasicategories.DiagramsInFullSubcategory
import HigherAlgebra.Quasicategories.DirectedUnions
import HigherAlgebra.Stable.LeftCompletionComparison
import HigherAlgebra.Stable.LeftCompletionMap
import HigherAlgebra.Stable.TStructureInvariance
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter6.LocalizationIntersection

/-!
# The left completion and the left bounded objects

Let `C` be a stable quasicategory with a t-structure whose classes `C≥0` and `C≤0` are `P` and `Q`,
and let `θ` be a canonical functor from `C` to its left completion. We compare `C` and its left
completion with the full subcategory `C⁺` of the left bounded objects, which is the union of the
classes `C≤n`.

The functor `θ` is t-exact, and it restricts to an equivalence from `C⁺` to the left bounded objects
of the left completion. This follows from the equivalences on the classes `C≤n`, because these
classes form an increasing sequence. The inclusion of `C⁺` into `C` induces an isomorphism of the
left completions. Indeed the value of a tower at `n` lies in `C≤-n`, so that each tower in `C` is a
tower in `C⁺`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

namespace IsLeftCompletionFunctor

variable {θ : C ⟶ leftCompletion Q}

/-- A canonical functor to the left completion is t-exact. -/
theorem isTExact (hC : IsStable C) (h : IsTStructure P Q) (hθ : IsLeftCompletionFunctor Q θ) :
    IsTExact P Q (leftCompletionClass Q P) (leftCompletionClass Q Q) θ :=
  .of_vertices (hθ.isExact hC h) (fun _ ↦ hθ.leftCompletionClass_left hC h)
    fun _ ↦ hθ.leftCompletionClass_right hC h

/-- **The left completion does not change the left bounded objects.** A canonical functor from a
stable quasicategory with a t-structure to its left completion restricts to an equivalence between
the full subcategories of the left bounded objects. -/
theorem exists_categoricalEquivalences_bounded (hC : IsStable C) (h : IsTStructure P Q)
    (hθ : IsLeftCompletionFunctor Q θ) :
    ∃ θ₁ : (fullSubcategory C (bounded Q) : SSet.{u}) ⟶
        (fullSubcategory (leftCompletion Q : SSet.{u}) (bounded (leftCompletionClass Q Q)) :
          SSet.{u}),
      θ₁ ≫ (fullSubcategory _ (bounded (leftCompletionClass Q Q))).ι =
        (fullSubcategory C (bounded Q)).ι ≫ θ ∧ SSet.categoricalEquivalences θ₁ := by
  have : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  refine exists_categoricalEquivalences_directedUnion (R := fun n : ℤ ↦ shift Q n)
    (S := fun n : ℤ ↦ shift (leftCompletionClass Q Q) n)
    (fun m n ↦ ⟨max m n, h.shift_right_mono hC (le_max_left m n),
      h.shift_right_mono hC (le_max_right m n)⟩) fun n ↦ ?_
  rw [h.shift_leftCompletionClass hC h.2.1]
  exact hθ.exists_categoricalEquivalences_shift_right hC h n

/-- Let `x` be a left bounded object. If all values of the tower `θ x` lie in a class `R` that is
closed under isomorphisms, then `x` lies in `R`, because `x` is equivalent to one of these
values. -/
theorem prop_of_leftCompletionClass (hθ : IsLeftCompletionFunctor Q θ)
    {R : ObjectProperty C.HomotopyCategory} (hR : R.IsClosedUnderIsomorphisms) {x : C _⦋0⦌}
    (hx : bounded Q (mk x)) (hx' : leftCompletionClass Q R (mk (θ.app (op ⦋0⦌) x))) : R (mk x) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨e, he⟩ := hθ.exists_edge x (-n)
  rw [neg_neg] at he
  have := he.isIso_homMk_of_mem hn
  exact hR.of_iso (asIso (homMk e)).symm (leftCompletionClass_iff.1 hx' (-n))

/-- The restriction of a canonical functor to the left bounded objects preserves and detects both
classes of the t-structure. -/
theorem restrictClass_iff_of_comp_ι_eq (hC : IsStable C) (h : IsTStructure P Q)
    (hθ : IsLeftCompletionFunctor Q θ) {θ₁ : (fullSubcategory C (bounded Q) : SSet.{u}) ⟶
      (fullSubcategory (leftCompletion Q : SSet.{u}) (bounded (leftCompletionClass Q Q)) :
        SSet.{u})}
    (e : θ₁ ≫ (fullSubcategory _ (bounded (leftCompletionClass Q Q))).ι =
      (fullSubcategory C (bounded Q)).ι ≫ θ)
    (X : (fullSubcategory C (bounded Q) : SSet.{u}).HomotopyCategory) :
    (restrictClass (bounded Q) P X ↔
        restrictClass (bounded (leftCompletionClass Q Q)) (leftCompletionClass Q P)
          ((SSet.mapHomotopyCategory θ₁).obj X)) ∧
      (restrictClass (bounded Q) Q X ↔
        restrictClass (bounded (leftCompletionClass Q Q)) (leftCompletionClass Q Q)
          ((SSet.mapHomotopyCategory θ₁).obj X)) := by
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  have hx := (mem_fullSubcategory_obj_zero _ _).1 x.2
  have e₁ : (θ₁.app (op ⦋0⦌) x).1 = θ.app (op ⦋0⦌) x.1 := by
    have := ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) x
    exact this
  have key {R : ObjectProperty C.HomotopyCategory} (hR : R.IsClosedUnderIsomorphisms)
      (hR' : R (mk x.1) → leftCompletionClass Q R (mk (θ.app (op ⦋0⦌) x.1))) :
      R (mk x.1) ↔ leftCompletionClass Q R (mk (θ₁.app (op ⦋0⦌) x).1) := by
    rw [e₁]
    exact ⟨hR', hθ.prop_of_leftCompletionClass hR hx⟩
  exact ⟨key h.1 (hθ.leftCompletionClass_left hC h), key h.2.1 (hθ.leftCompletionClass_right hC h)⟩

end IsLeftCompletionFunctor

/-- Let `F` be an exact functor, and suppose that the preimages of the classes `P'` and `Q'` form a
t-structure. Then a diagram is a tower exactly when its composite with `F` is a tower. -/
theorem IsExact.isTower_comp_iff {D : SSet.{u}} [D.Quasicategory]
    {P' Q' : ObjectProperty D.HomotopyCategory} {F : C ⟶ D} (hF : IsExact F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure (P'.inverseImage (SSet.mapHomotopyCategory F))
      (Q'.inverseImage (SSet.mapHomotopyCategory F))) (h' : IsTStructure P' Q')
    {G : intNerve.{u} ⟶ C} :
    IsTower Q' (G ≫ F) ↔ IsTower (Q'.inverseImage (SSet.mapHomotopyCategory F)) G := by
  refine and_congr (forall_congr' fun n ↦ ?_)
    (forall₂_congr fun m n ↦ forall_congr' fun hmn ↦ ?_)
  · rw [shift_inverseImage hC hD hF h'.2.1]
    exact Iff.rfl
  · rw [← Category.assoc]
    exact hF.isLocalizationMorphism_iff hC hD h h'

/-- **The left completion only depends on the left bounded objects.** The inclusion of the left
bounded objects into `C` induces an isomorphism of the left completions. -/
theorem IsTStructure.isIso_leftCompletion_bounded (hC : IsStable C) (h : IsTStructure P Q)
    {i : (leftCompletion (restrictClass (bounded Q) Q) : SSet.{u}) ⟶ leftCompletion Q}
    (hi : i ≫ (leftCompletion Q).ι = (leftCompletion (restrictClass (bounded Q) Q)).ι ≫
      (ihom intNerve).map (fullSubcategory C (bounded Q)).ι) : IsIso i := by
  have hB := h.isClosedUnderFiberSequences_bounded_right hC
  refine isIso_diagrams_fullSubcategory (R := bounded Q) (fun x hx k ↦ ⟨-level k, ?_⟩)
    (fun y ↦ ?_) hi
  · have := hx.1 (level k)
    rwa [intVertex_level] at this
  · refine Iff.trans ?_ (iff_of_eq (congrArg (IsTower Q)
      (functionSpaceVertexEquiv_symm_ihom_map (fullSubcategory C (bounded Q)).ι y).symm))
    exact ((hB.isExact_ι hC).isTower_comp_iff (hB.isStable_fullSubcategory hC) hC
      (h.isTStructure_bounded_right hC) h).symm

end HigherAlgebra.Stable
