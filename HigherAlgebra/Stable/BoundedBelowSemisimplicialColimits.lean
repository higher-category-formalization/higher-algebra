module

public import HigherAlgebra.SemiSimplicial.CokernelAugmentations
public import HigherAlgebra.Stable.HomotopyObjectFunctors
public import HigherAlgebra.Stable.LeftCompletionFunctor
import HigherAlgebra.Stable.HomotopyObjectsOfShifts
import HigherAlgebra.Stable.SemisimplicialColimits

/-!
# Colimits of bounded below semisimplicial objects

Let `C` be a stable quasicategory with a t-structure, and let `X` be a semisimplicial object with
terms in degrees `≥ k`. The shift by `-k` is a categorical equivalence, and it takes `X` to a
semisimplicial object with connective terms. So the results on connective semisimplicial objects
hold for `X`. If the t-structure is left complete, then `X` has a colimit. If the unnormalized
complexes of all `π q X` are exact in positive degrees, then `π q` of the colimit is the cokernel of
the last differential.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Limits HigherAlgebra.Nerve
open HigherAlgebra.SemiSimplicial
open SSet (mapHomotopyCategory Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Stable

section General

variable {C : SSet.{u}} [C.Quasicategory]

/-- A bounded below semisimplicial object has a colimit if the t-structure is left complete. -/
theorem IsTStructure.exists_isColimitOf_of_shift {P Q : ObjectProperty C.HomotopyCategory}
    (h : IsTStructure P Q)
    (hC : IsStable C) (hQ : IsLeftComplete Q) {k : ℤ}
    {X : smallNerve.{u} SemiSimplexCategoryᵒᵖ ⟶ C}
    (hX : ∀ a, shift P k ((homotopyDiagram X).obj a)) : ∃ W, IsColimitOf W X := by
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  refine exists_isColimitOf_of_comp.{u}
    (hC.categoricalEquivalences_shiftFunctor hσ hτ (-k))
    (h.exists_isColimitOf hC hQ fun n ↦ ?_)
  have := hC.shift_shiftFunctor_app h.1 hσ hτ (hX (op ⦋n⦌ₛ)) (-k)
  rwa [add_neg_cancel, shift_zero hC h.1] at this

end General

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A}
  [HasShift C.HomotopyCategory ℤ] [Abelian A] [Preadditive C.HomotopyCategory]
  [HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] [(heartFunctor π₀ e).IsHomological]
  {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}

/-- **Exact rows for bounded below objects.** Let `X` be a semisimplicial object with terms in
degrees `≥ k` such that the unnormalized complexes of all `π q X` are exact in positive degrees.
Then `π q` of the colimit of `X` is the cokernel of the last differential. -/
theorem isCokernelAugmentation_of_exactAt (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsDoubleTruncation P Q π₀) (hσ : IsSuspensionSection σ)
    (H : IsSuspensionTriangulation σ ι) {k : ℤ}
    {X : smallNerve.{max w v} SemiSimplexCategoryᵒᵖ ⟶ C}
    (hX : ∀ a, shift P k ((homotopyDiagram X).obj a))
    (hK : ∀ (q : ℤ) (n : ℕ), (SemiSimplicial.alternatingFaceMapComplex
      (homotopyDiagram X ⋙ homotopyObjectFunctor π₀ e q)).ExactAt (n + 1))
    {W : smallNerve.{max w v} (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ C} (hW : IsColimitOf W X)
    (q : ℤ) : IsCokernelAugmentation (homotopyDiagram W ⋙ homotopyObjectFunctor π₀ e q) := by
  obtain rfl := hW.1
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  have hE := hC.categoricalEquivalences_shiftFunctor hσ hτ (-k)
  have hY (n : ℕ) : P ((homotopyDiagram ((smallNerveMap WithInitial.incl.op ≫ W) ≫ shiftFunctor σ τ
    (-k))).obj (op ⦋n⦌ₛ)) := by
    have := hC.shift_shiftFunctor_app h.1 hσ hτ (hX (op ⦋n⦌ₛ)) (-k)
    rwa [add_neg_cancel, shift_zero hC h.1] at this
  have hKY (q : ℤ) (n : ℕ) : (SemiSimplicial.alternatingFaceMapComplex
      (homotopyDiagram ((smallNerveMap WithInitial.incl.op ≫ W) ≫ shiftFunctor σ τ (-k)) ⋙
      homotopyObjectFunctor π₀ e q)).ExactAt (n + 1) := by
    obtain ⟨i⟩ := hC.nonempty_shiftFunctor_comp_homotopyObjectFunctor_iso (π₀ := π₀) (e := e) hσ hτ
      ι (-k) q (q + k) (by omega)
    exact exactAt_alternatingFaceMapComplex_of_iso
      (Functor.isoWhiskerLeft (homotopyDiagram (smallNerveMap WithInitial.incl.op ≫ W)) i.symm)
        (hK (q + k) n)
  have key := (isCokernelAugmentation_iff.{max w v} (homotopyObjectFunctor π₀ e (q - k)) rfl
    (isValue_homotopyDiagram (W ≫ shiftFunctor σ τ (-k)) (toStar (op ⦋0⦌ₛ)))).2
      (isIso_cokernel_desc_of_exactAt.{v, w}
    (X := (smallNerveMap WithInitial.incl.op ≫ W) ≫ shiftFunctor σ τ (-k)) hC h hπ hσ H hY hKY
    (hW.comp hE)
    (a := (homotopyDiagram (W ≫ shiftFunctor σ τ (-k))).map (toStar (op ⦋0⦌ₛ)))
    (isValue_homotopyDiagram (W ≫ shiftFunctor σ τ (-k)) (toStar (op ⦋0⦌ₛ))) (q - k))
  obtain ⟨i⟩ := hC.nonempty_shiftFunctor_comp_homotopyObjectFunctor_iso (π₀ := π₀) (e := e) hσ hτ ι
    (-k) (q - k) q (by omega)
  exact IsCokernelAugmentation.of_comp.{max w v} _ i key

end HigherAlgebra.Stable
