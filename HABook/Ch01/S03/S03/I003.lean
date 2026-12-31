module

public import HASpec.Ch01.S03.S03.I003
import HigherAlgebra.CategoryTheory.UniqueUpToIso
import HigherAlgebra.DGCategory.Nerve.DerivedLeftComplete
import HigherAlgebra.DGCategory.Nerve.DerivedUniversalProperty
import HigherAlgebra.DGCategory.Nerve.HomologyFunctors
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.FunctorHomotopyCategories
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.TruncationFunctors

/-! # Proof of Higher Algebra, Remark 1.3.3.3 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory
open HigherAlgebra.Quasicategories HigherAlgebra.Stable

universe v u

/-- Higher Algebra, Remark 1.3.3.3. The derived ∞-category is left complete, and its universal
property determines it up to equivalence. Right exact functors from `A` to the heart of a stable
∞-category with a left complete t-structure extend to the derived ∞-category in a unique way. -/
theorem HABook.derivedUniversalExtension : HASpec.derivedUniversalExtension.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus incl vertex FiberSequence
    CofiberSequence Stable Suspension shift IsTStructure Exact TExact Z point arrow diagram IsTower
    completion Canonical LeftComplete heart ho functors restrict Extends UniqueExtension Universal
  refine ⟨fun N e ↦ ?_, fun D D' _ _ P Q P' Q' hD tD cD hD' tD' cD' j j' u u' τ hτ ↦ ?_⟩
  · intro cx geZero leZero IsMapOf IsH0
    let M : (fullChainComplexDGCategory ChMinus).NerveModel :=
      ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
          (isCoherent_fullChainComplexDGCategory_iff x).symm),
        fun m n α s => (e.2 m n α s).trans
          (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
    refine ⟨M.isLeftComplete_coconnective, fun H hH j hj ↦ ?_⟩
    have u (C : SSet.{max u v}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory)
        (hC : IsStable C) (hT : HigherAlgebra.Stable.IsTStructure P Q) (hQ : IsLeftComplete Q)
        (τ : C ⟶ HigherToposTheory.fullSubcategory C Q) hτ :
        HasUniversalRestriction geZero leZero P Q j τ :=
      NerveModel.hasUniversalRestriction_of_isLeftComplete (M := M) (H := H)
        (fun x y t ↦ (NerveModel.exists_isChainMapOfFamily_iff (M := M) t 0).1 (hH x y t))
          hj hC hT hQ hτ
    refine ⟨u, fun C _ P Q hC hT hQ τ hτ ↦ ?_⟩
    obtain ⟨T, ⟨i⟩, h⟩ := u C P Q hC hT hQ τ hτ
    obtain ⟨h, _⟩ := (categoricalEquivalences_nerveComparison_comp_nerveMap_iff T).1 h
    exact ⟨h, fun f _ ↦ existsUnique_iso_of_iso_comp i (b := ⟨f, ‹_›⟩) (Iso.refl _),
      fun k ↦ existsUnique_iso_of_iso_comp i (b := ⟨k.functor, inferInstance⟩) (Iso.refl _)⟩
  · have h := HigherAlgebra.Stable.IsTStructure.isTruncationPair_right (C := D) hD tD
    obtain ⟨σ, hσ⟩ := h.isReflectiveSubcategory hD
    have u₁ : HasUniversalRestriction P Q P Q j σ := u D P Q hD tD cD σ hσ
    have u₂ : HasUniversalRestriction P' Q' P Q j' σ := u' D P Q hD tD cD σ hσ
    have u₃ : HasUniversalRestriction P' Q' P' Q' j' τ := u' D' P' Q' hD' tD' cD' τ hτ
    have := u₃.preservesFiniteColimits hτ
    obtain ⟨T, ⟨i⟩, h⟩ := u D' P' Q' hD' tD' cD' τ hτ
    obtain ⟨-, _⟩ := (categoricalEquivalences_nerveComparison_comp_nerveMap_iff T).1 h
    refine ⟨existsUnique_iso_of_iso_comp i (b := ⟨j', ‹_›⟩) (Iso.refl _), fun F ⟨a⟩ ↦ ?_⟩
    obtain ⟨b⟩ := nonempty_restrictAlong_obj_iso
      (F := diagram ((ho (functors P Q P' Q' j).ι).obj F))
      (S := projectiveHeartFunctors P Q P' Q' j) (X := F)
      (k := j ⋙ ho (heart P Q).ι) (θ := ho (τ ≫ (HigherToposTheory.fullSubcategory D' Q').ι))
      (congrArg SSet.HomotopyCategory.mk ((SSet.functionSpaceVertexEquiv D D').apply_symm_apply
        (SSet.HomotopyCategory.objEquiv ((ho (functors P Q P' Q' j).ι).obj F)))).symm
    exact IsRightTExactOnProjectives.categoricalEquivalences_and_mem_iff hD hD' tD tD' hτ hσ
      u₁ u₂ u₃ (mapHomotopyCategory_fullSubcategory_ι_obj_mem
        (P := projectiveHeartFunctors P Q P' Q' j) F) ⟨b.symm ≪≫ a⟩
