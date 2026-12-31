module

public import HigherAlgebra.Stable.ConnectiveFilteredObjects
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# The homotopy object functors of a t-structure

Let `A` be an abelian category that is equivalent to the heart of a t-structure on a stable
quasicategory `C`. The homotopy object functor `π q` from the homotopy category of `C` to `A` is the
composite of the shift by `-q` and the functor to the heart. We show that `π q x` is zero if `x`
lies in degrees `≤ m` for some `m < q`. So an object of the heart has only one homotopy object which
can be different from zero, in degree `0`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe v w

namespace HigherAlgebra.Stable

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A}
  [HasShift C.HomotopyCategory ℤ] [Abelian A] [Preadditive C.HomotopyCategory]
  [HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] [(heartFunctor π₀ e).IsHomological]
  {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}

/-- The homotopy object functor `π q`. -/
noncomputable abbrev homotopyObjectFunctor (π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v}))
    (e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A) (q : ℤ) :
    C.HomotopyCategory ⥤ A :=
  CategoryTheory.shiftFunctor C.HomotopyCategory (-q) ⋙ heartFunctor π₀ e

/-- The homotopy object `π n x` is zero if `x` is in degrees `≤ m` and `m < n`. -/
theorem IsDoubleTruncation.isZero_heartFunctor_of_gt (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsDoubleTruncation P Q π₀) (hσ : IsSuspensionSection σ)
    (ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) {n m : ℤ} (hn : m < n) {x : C _⦋0⦌}
    (hx : shift Q m (mk x)) : IsZero ((heartFunctor π₀ e).obj ((mk x)⟦-n⟧)) := by
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  obtain ⟨i⟩ := hC.nonempty_shiftFunctor_iso hσ hτ ι (-n)
  let y := (shiftFunctor σ τ (-n)).app (op ⦋0⦌) x
  have hy : shift Q (-1) (mk y) := h.shift_right_mono hC (show m + -n ≤ -1 by lia) _
    (hC.shift_shiftFunctor_app h.2.1 hσ hτ hx (-n))
  have hz := hπ.isZero_of_right hC (h.isTruncationPair_left hC) h.2.2.2.1.2 hy
  obtain ⟨j⟩ := hπ.areHomotopic_ι_comp.nonempty_mapHomotopyCategory_iso
  refine ((heartFunctor π₀ e).map_isZero (isZero_homotopyCategory hz)).of_iso ?_
  exact (heartFunctor π₀ e).mapIso (i.app (mk x)) ≪≫
    ((mapHomotopyCategory e ⋙ nerveHomotopyCategoryFunctor A).mapIso
      (j.app (mk (π₀.app (op ⦋0⦌) y)))).symm

/-- The object `π q x` is zero for `q ≠ 0` if `x` lies in the heart. -/
theorem IsDoubleTruncation.isZero_homotopyObjectFunctor_of_heart (hC : IsStable C)
    (h : IsTStructure P Q) (hπ : IsDoubleTruncation P Q π₀) (hσ : IsSuspensionSection σ)
    (ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) {q : ℤ} (hq : q ≠ 0) {x : C _⦋0⦌}
    (hx : (P ⊓ Q) (mk x)) : IsZero ((homotopyObjectFunctor π₀ e q).obj (mk x)) := by
  obtain hq | hq := lt_or_gt_of_ne hq
  · exact hπ.isZero_heartFunctor hC h hσ ι hq ((shift_zero hC h.1).symm ▸ hx.1)
  · exact IsDoubleTruncation.isZero_heartFunctor_of_gt hC h hπ hσ ι hq
      ((shift_zero hC h.2.1).symm ▸ hx.2)

end HigherAlgebra.Stable
