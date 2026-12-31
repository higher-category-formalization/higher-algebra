module

public import HigherAlgebra.DGCategory.Nerve.DerivedTStructure
public import HigherAlgebra.Stable.ExactFunctor
import HigherAlgebra.DGCategory.Nerve.BoundedComplexes
import HigherAlgebra.DGCategory.Nerve.DerivedHeart
import HigherAlgebra.DGCategory.Nerve.DerivedShift
import HigherAlgebra.Projective.RightExactExtension
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Stable.HeartAbelian
import HigherAlgebra.Stable.HeartFunctorExactness

/-!
# Right t-exact functors on the derived quasicategory

Let `A` be an abelian category with enough projective objects, and let `M` be the nerve of the
complexes of projective objects of `A` that vanish in low degrees. Let `F` be a right t-exact
functor from `M` to a stable quasicategory `C` with a t-structure. On the heart of `M`, which is
equivalent to `A` by homology in degree zero, the functor `F` followed by the truncation to `C≤0`
gives a functor `f` from `A` to the heart of `C`. We show that `f` exists, is unique up to
isomorphism and is right exact.

Suppose that only zero objects of `C` lie in `shift C≥0 n` for all `n`, and that `F` sends the
objects of the heart with projective homology to the heart. Then `F` is left t-exact if and only if
it sends the heart to the heart, and if and only if `f` is exact.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory HigherAlgebra.Homology
open HigherAlgebra.Quasicategories HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open HomologicalComplex (homologyMap)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughProjectives A]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}
  {H : M.toSSet.HomotopyCategory ⥤ A}

/-- Homology in degree zero is an equivalence from the homotopy category of the heart to `A`. -/
theorem isEquivalence_heart_homology (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y),
    ComposableArrows.mk₁ (H.map (homMk t)) =
      ComposableArrows.mk₁ (homologyMap (complexMap t) 0)) :
    (mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙
      H).IsEquivalence := by
  obtain ⟨G, hG, hG'⟩ := M.exists_isEquivalence_homotopyCategory_heart
  have := M.quasicategory
  have : (M.heart : SSet).Quasicategory := fullSubcategory_quasicategory _
  have h : mapHomotopyCategory (M.heart).ι ⋙ H = G :=
    homotopyCategory_functor_ext fun x y t ↦ by
      obtain ⟨t, rfl, rfl⟩ := t
      exact congrArg ComposableArrows.arrowEquiv ((hH _ _ _).trans (hG' _).symm)
  exact h ▸ hG

variable {C : SSet.{max u v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {F : M.toSSet ⟶ C} {τ : C ⟶ (fullSubcategory C Q : SSet.{max u v})}

/-- Let `F` be an exact functor from the derived quasicategory of `A` to `C` that sends connective
objects to `P`. There is, up to isomorphism, exactly one functor `f` from `A` to the heart of `C`
such that `f (H x)` is the truncation `τ (F x)` for `x` in the heart. It is right exact. If `F`
sends the objects of the heart with projective homology to the heart, and only zero objects lie in
`shift P n` for all `n`, then `F` is left t-exact if and only if it sends the heart to the heart,
and if and only if `f` is exact. -/
theorem leftTExact_criterion (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y),
      ComposableArrows.mk₁ (H.map (homMk t)) =
        ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
    (hC : IsStable C) (h : IsTStructure P Q)
    (hsep : ∀ x : C _⦋0⦌, (∀ n, shift P n (SSet.HomotopyCategory.mk x)) →
      LeanFormalizations.Quasicategories.IsZero C x)
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι) (hF : IsExact F)
    (hFP : ∀ X, M.connective X → P ((mapHomotopyCategory F).obj X))
    (hproj : ∀ X, (M.connective ⊓ M.coconnective) X → Projective (H.obj X) →
      (P ⊓ Q) ((mapHomotopyCategory F).obj X)) :
    let Underlying (f : A ⥤ (fullSubcategory C (P ⊓ Q) : SSet.{max u v}).HomotopyCategory) : Prop :=
      Nonempty (mapHomotopyCategory ((fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ≫
        F ≫ τ ≫ (fullSubcategory C Q).ι) ≅
          mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙ H ⋙
            f ⋙ mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι)
    (∃ f, Underlying f) ∧ (∀ f g, Underlying f → Underlying g → Nonempty (f ≅ g)) ∧
      ∀ f, Underlying f → PreservesFiniteColimits f ∧
        [IsExact F ∧ ∀ X, M.coconnective X → Q ((mapHomotopyCategory F).obj X),
          ∀ X, (M.connective ⊓ M.coconnective) X → (P ⊓ Q) ((mapHomotopyCategory F).obj X),
          PreservesFiniteLimits f ∧ PreservesFiniteColimits f].TFAE := by
  intro Underlying
  have := M.quasicategory
  have : HasFiniteBiproducts (isProjective A).FullSubcategory := .of_hasFiniteCoproducts
  have hM := (quasicategory_and_isStable_of_boundedBelow M).2
  let Φ := mapHomotopyCategory
    (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙ H
  have : Φ.IsEquivalence := isEquivalence_heart_homology hH
  obtain ⟨_⟩ := h.nonempty_abelian_heart hC
  obtain ⟨f, hf⟩ := h.exists_heart_functor (P' := M.connective) (Q' := M.coconnective)
    (Φ := Φ) hC hτ hFP
  refine ⟨⟨f, (hf f).2 ⟨Iso.refl _⟩⟩, fun g g' hg hg' ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨i⟩ := (hf g).1 hg
    obtain ⟨j⟩ := (hf g').1 hg'
    exact ⟨i.symm ≪≫ j⟩
  · obtain ⟨h₁, h₂⟩ := h.preservesFiniteColimits_and_leftTExact_tfae hC hM
      M.isTStructure_of_projective (Φ := Φ) (f := g) hτ hF hFP hg
    refine ⟨h₁, ?_⟩
    have key := h₂ M.exists_shift_connective hsep fun X hX ↦ (hproj _ ?_ hX).2
    · have h₁₂ := key.out 1 2
      have h₁₃ := key.out 1 3
      tfae_have 1 ↔ 2 := (and_iff_right hF).trans (h₁₂.trans (forall₂_congr fun X hX ↦
        (and_iff_right (hFP X hX.1)).symm))
      tfae_have 1 ↔ 3 := (and_iff_right hF).trans (h₁₃.trans (and_iff_left h₁).symm)
      tfae_finish
    · induction X using SSet.HomotopyCategory.rec with
      | mk x => exact (mem_fullSubcategory_obj_zero _ _).1 x.2

end HigherAlgebra.DGCategory.NerveModel
