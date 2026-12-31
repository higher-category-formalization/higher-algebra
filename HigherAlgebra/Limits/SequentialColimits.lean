module

public import HigherAlgebra.Nerve.SmallNerve
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherAlgebra.Nerve.CostructuredArrowCones
import HigherAlgebra.Limits.KanExtensionGluing

/-!
# Colimit cones on sequences

The natural numbers with a last element `⊤` are the natural numbers with a cone point. So a colimit
cone on a sequence `F` in a quasicategory is the same as a left Kan extension of `F` to
`WithTop ℕ`. The Kan extension at `⊤` is computed with the arrows `n ⟶ ⊤` (`natArrowsToTop`). We
prove that `F` has such a Kan extension if it has a colimit cone
(`exists_isPointwiseLeftKan_withTop`). The shape of a sequence has countably many simplices in each
degree (`countable_smallNerve_nat`).
-/

public section

open CategoryTheory HigherToposTheory
open HigherAlgebra.Nerve
open scoped Simplicial
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)

universe u

namespace HigherAlgebra.Limits

/-- The nerve of the natural numbers has countably many simplices in each degree. -/
theorem countable_smallNerve_nat (n : ℕ) : Countable ((smallNerve.{u} ℕ) _⦋n⦌) :=
  Function.Injective.countable (β := Fin (n + 1) → ℕ)
    (f := fun x i ↦ ULift.down ((show ComposableArrows (AsSmall.{u} ℕ) n from x).obj i))
    fun x y h ↦ ComposableArrows.ext (C := AsSmall.{u} ℕ) (F := x) (G := y)
      (fun i ↦ ULift.ext (congrFun h i)) fun _ _ ↦ ULift.ext (Subsingleton.elim _ _)

/-- The natural numbers are all numbers in `WithTop ℕ` except `⊤`. -/
theorem isFullInclusion_natToTop : IsFullInclusion
    (smallFunctor.{u} (WithTop.coe_mono (α := ℕ)).functor)
      (smallProperty (· ≠ (⊤ : WithTop ℕ))) := by
  have : (WithTop.coe_mono (α := ℕ)).functor.Full :=
    ⟨fun f ↦ ⟨homOfLE (WithTop.coe_le_coe.1 (leOfHom f)), Subsingleton.elim _ _⟩⟩
  have : (WithTop.coe_mono (α := ℕ)).functor.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  exact isFullInclusion_smallFunctor WithTop.coe_injective fun d ↦ WithTop.ne_top_iff_exists

/-- The arrows from the natural numbers to `⊤`. -/
abbrev natArrowsToTop : AsSmall.{u} ℕ ⥤
    CostructuredArrow (smallFunctor.{u} (WithTop.coe_mono (α := ℕ)).functor)
      (AsSmall.up.obj ⊤) where
  obj n := .mk (Y := n) (AsSmall.up.map (homOfLE le_top))
  map f := CostructuredArrow.homMk f (ULift.ext (Subsingleton.elim _ _))

/-- The arrows `n ⟶ ⊤` compute the colimit at `⊤` of a left Kan extension from the natural
numbers. -/
theorem hasInitialFactorizations_natArrowsToTop :
    HasInitialFactorizations (smallProperty (· ≠ (⊤ : WithTop ℕ))) natArrowsToTop.{u} := by
  rintro ⟨n⟩ hn f
  cases n with
  | top => exact absurd rfl hn
  | coe n =>
    exact ⟨⟨n⟩, 𝟙 _, ULift.ext (Subsingleton.elim _ _), fun t g _ ↦
      ⟨⟨homOfLE (WithTop.coe_le_coe.1 (leOfHom g.down))⟩, ULift.ext (Subsingleton.elim _ _),
        fun _ _ ↦ ULift.ext (Subsingleton.elim _ _)⟩⟩

/-- A sequence with a colimit cone has a left Kan extension to `WithTop ℕ`. -/
theorem exists_isPointwiseLeftKan_withTop {C : SSet.{u}} [C.Quasicategory]
    {c : simplicialRightCone (smallNerve.{u} ℕ) ⟶ C} (hc : IsColimitDiagram c) :
    ∃ d, smallNerveMap (WithTop.coe_mono (α := ℕ)).functor ≫ d =
        simplicialRightConeDiagram.app _ ≫ c ∧
      IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop ℕ))) d := by
  refine isFullInclusion_natToTop.exists_isPointwiseLeftKan _ fun ⟨d⟩ hd ↦ ?_
  obtain rfl : d = ⊤ := not_not.1 hd
  exact ⟨_, _, _, hasInitialFactorizations_natArrowsToTop, c, rfl, hc⟩

end HigherAlgebra.Limits
