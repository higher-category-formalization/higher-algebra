module

public import HigherAlgebra.Nerve.CostructuredArrowCones
public import HigherAlgebra.Stable.FullSubcategory
public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.TruncationExchange
import HigherToposTheory.Chapter5.SiftedPresheafGeneration

/-!
# Kan extensions and cofibers in the first class of a truncation pair

Let `(A, B)` be a truncation pair on a stable quasicategory, for example the objects in degrees
`≥ n` and `≤ n - 1` of a t-structure. The class `A` is closed under colimits and extensions. We
state two consequences.

* The cofiber of a map between objects of `A` is in `A`.
* Let `F` be a left Kan extension from a full subcategory of an ordinary category. If the values of
  `F` on this subcategory are in `A`, then all values are.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable.IsTruncationPair

variable {C : SSet.{u}} [C.Quasicategory] {A B : ObjectProperty C.HomotopyCategory}

/-- The cofiber of a map between objects of the first class is in the first class. -/
theorem isClosedUnderCofibers_left (hC : IsStable C) (h : IsTruncationPair A B) :
    IsClosedUnderCofibers A := by
  intro σ hσ h₀ h₁
  obtain ⟨f, g, hfg⟩ :=
    ((hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ).exists_hasFiberSequence
  obtain ⟨c, k, hk, hc⟩ := hfg.exists_rotate hC
  exact h.left_of_hasFiberSequence hC hk h₁ (h.left_of_isSuspension hc h₀)

/-- If the values of a left Kan extension on the full subcategory are in the first class, then all
values are. -/
theorem left_of_isPointwiseLeftKan (hC : IsStable C) (h : IsTruncationPair A B)
    {D : Type u} [SmallCategory D] {P : ObjectProperty (nerve D).HomotopyCategory}
    {F : nerve D ⟶ C} (hF : IsPointwiseLeftKan P F)
    (hP : ∀ d, objectsOf P d → A (mk (F.app (op ⦋0⦌) (nerveVertex d)))) (d : D) :
    A (mk (F.app (op ⦋0⦌) (nerveVertex d))) := by
  let L : CostructuredArrow (objectsOf P).ι d ⥤ CostructuredArrow (objectsOf P).ι d := 𝟭 _
  have hL : HasInitialFactorizations P L := fun x hx f ↦
    ⟨.mk (Y := (⟨x, hx⟩ : (objectsOf P).FullSubcategory)) f, 𝟙 _, Category.id_comp _,
      fun t' g' hg' ↦ ⟨CostructuredArrow.homMk (ObjectProperty.homMk g') hg',
        Category.id_comp _, fun k hk ↦ CostructuredArrow.hom_ext _ _
          (ObjectProperty.hom_ext _ ((Category.id_comp _).symm.trans hk))⟩⟩
  have hc := (isColimitDiagram_inducedCommaCone_iff (fun a ↦ a.property) hL F).1 (hF _)
  have hinl (t) : (costructuredCone L ≫ F).app (op ⦋0⦌) ((simplicialJoinInl _ _).app _
      (nerveVertex t)) = F.app _ (nerveVertex t.left.obj) :=
    congrArg (F.app _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (inl_costructuredCone L) (op ⦋0⦌)) (nerveVertex t))
  have hinr : colimitConeApex (costructuredCone L ≫ F) = F.app _ (nerveVertex d) := by
    rw [colimitConeApex, ← Category.assoc, inr_costructuredCone, SSet.const_comp,
      SSet.yonedaEquiv_const]
  rw [← hinr]
  refine stableUnderColimitsOfShape_iff.1 (h.stableUnderColimitsOfShape_left hC) _ hc fun k ↦ ?_
  obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective k
  exact (congrArg (fun x ↦ A (mk x)) (hinl t)).mpr (hP _ t.left.property)

end HigherAlgebra.Stable.IsTruncationPair
