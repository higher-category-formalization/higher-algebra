module

public import HigherAlgebra.DGCategory.Nerve.UniversalProperty
public import HigherAlgebra.Stable.LeftCompletionFunctor
import HigherAlgebra.DGCategory.Nerve.RestrictionToProjectives
import HigherAlgebra.Stable.SeparatedTStructure
import HigherAlgebra.Stable.TExactFunctor

/-!
# The derived quasicategory and left complete t-structures

Let `A` be an abelian category with enough projective objects, and let `M` be the nerve of the
complexes of projective objects of `A` that vanish in low degrees. Let `C` be a stable quasicategory
with a left complete t-structure. We show that the right t-exact functors from `M` to `C` that send
the projective objects to the heart are equivalent to the right exact functors from `A` to the heart
of `C`. This combines the comparison on the heart with the equivalence between right t-exact
functors and functors on the projective objects in degree zero.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Homology HigherAlgebra.Stable
open HomologicalComplex (homologyMap)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughProjectives A]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}
  {H : M.toSSet.HomotopyCategory ⥤ A}
  {C : SSet.{max u v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {τ : C ⟶ (fullSubcategory C Q : SSet.{max u v})}

/-- **The universal property of the derived quasicategory.** Let `C` be a stable quasicategory with
a left complete t-structure. Every functor `T` that is determined by truncation is an equivalence
from the right t-exact functors that send the projective objects to the heart, to the nerve of the
category of right exact functors from `A` to the heart of `C`. -/
theorem IsDeterminedByTruncation.categoricalEquivalences_of_isLeftComplete
    (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y), ComposableArrows.mk₁ (H.map (homMk t)) =
      ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
    (hC : IsStable C) (h : IsTStructure P Q) (hQ : IsLeftComplete Q)
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι)
    {T : (fullSubcategory _ (derivedFunctors H P Q) : SSet.{max u v}).HomotopyCategory ⥤
      (A ⥤ᵣ (fullSubcategory C (P ⊓ Q) : SSet.{max u v}).HomotopyCategory)}
    (hT : IsDeterminedByTruncation H τ T) :
    SSet.categoricalEquivalences (homotopyCategoryNerveComparison
      (fullSubcategory _ (derivedFunctors H P Q) : SSet.{max u v}) ≫ nerveMap T) := by
  obtain ⟨j, hj, -⟩ := M.existsUnique_isDegreeZeroInclusion
  obtain ⟨θ, hθ, hθ'⟩ :=
    hj.exists_categoricalEquivalences_rightTExactFunctors hC h hQ
  have e {K E : SSet.{max u v}} (F : K ⟶ E) : functorOfObject (functorHomotopyObj F) = F :=
    (SSet.functionSpaceVertexEquiv K E).symm_apply_apply F
  refine hT.categoricalEquivalences hH hC h hτ hj (fun F ↦ ?_) (fun g hg J hJ c hc ↦ ?_) hθ hθ'
  · rw [e]
    refine and_congr_right' (Iff.trans ⟨fun h ↦ ⟨SSet.Subcomplex.lift _ h,
      SSet.Subcomplex.lift_ι _ h⟩, fun ⟨G, hG⟩ ↦ ?_⟩ (restrictsTo_iff_map_objects _ _ _))
    rintro n _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hG n) x ▸ (G.app n x).2
  · rw [e]
    have := hJ
    exact hg J c hc

/-- Let `C` be a stable quasicategory with a left complete t-structure. Then there is a functor that
is determined by truncation, and it is unique up to isomorphism. -/
theorem exists_isDeterminedByTruncation_of_isLeftComplete
    (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y), ComposableArrows.mk₁ (H.map (homMk t)) =
      ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
    (hC : IsStable C) (h : IsTStructure P Q) (hQ : IsLeftComplete Q)
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι) :
    (∃ T, IsDeterminedByTruncation (P := P) H τ T) ∧
      ∀ T T', IsDeterminedByTruncation (P := P) H τ T → IsDeterminedByTruncation (P := P) H τ T' →
        Nonempty (T ≅ T') := by
  obtain ⟨θ, ⟨η, hη⟩, hθ⟩ := hQ
  exact exists_isDeterminedByTruncation hH hC h (fun _ hx ↦ h.isZero_of_forall_shift hC hθ η
    (v := Nerve.intVertex) (fun k ↦ ⟨(k.obj 0).down, ComposableArrows.ext₀ rfl⟩) hη hx) hτ

/-- Let `j` be a functor from `A` to the heart that is inverse to homology in degree zero. Then `j`
has the universal property for functors to `C`, if the t-structure on `C` is left complete. -/
theorem hasUniversalRestriction_of_isLeftComplete
    (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y), ComposableArrows.mk₁ (H.map (homMk t)) =
      ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
    {j : A ⥤ (fullSubcategory M.toSSet
      (M.connective ⊓ M.coconnective) : SSet.{max u v}).HomotopyCategory}
    (hj : Nonempty (j ⋙ mapHomotopyCategory
      (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι ⋙ H ≅ 𝟭 A))
    (hC : IsStable C) (h : IsTStructure P Q) (hQ : IsLeftComplete Q)
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι) :
    HasUniversalRestriction M.connective M.coconnective P Q j τ := by
  obtain ⟨⟨T, hT⟩, -⟩ := exists_isDeterminedByTruncation_of_isLeftComplete hH hC h hQ hτ
  exact hT.hasUniversalRestriction hH h
    (hT.categoricalEquivalences_of_isLeftComplete hH hC h hQ hτ) hj

end HigherAlgebra.DGCategory.NerveModel
