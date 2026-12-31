module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Limits.SequentialDiagrams
public import HigherAlgebra.Stable.FiberSequences
public import HigherAlgebra.Stable.TStructure
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Quasicategories.NerveHomotopyCategory
import HigherAlgebra.Stable.ExactColimits
import HigherAlgebra.Stable.HeartAbelian
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.TruncationColimits

/-!
# Colimits in the heart of a t-structure

Let `C` be a stable quasicategory with a t-structure whose heart is equivalent to the nerve of an
abelian category `A`. Suppose that the class of coconnective objects is closed under colimits of
shape `J`. We prove that colimits of shape `J` in `A` are exact, and we state the case of sequential
colimits separately.

The inclusion of the heart in `C` preserves these colimits, and a map of the heart is a monomorphism
if and only if its cofiber is coconnective. So the general result on exact colimits applies.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Stable

section Nerve

variable {A : Type w} [Category.{v} A]

/-- A map of `A` is a monomorphism if and only if its class in the homotopy category of the nerve
is one. -/
private theorem mono_homMk_edgeMk_iff {x y : A} (φ : x ⟶ y) :
    Mono (homMk (nerve.edgeMk φ)) ↔ Mono φ := by
  have h : (nerveHomotopyCategoryFunctor A).map (homMk (nerve.edgeMk φ)) = φ :=
    (nerveHomotopyCategoryFunctor_map A _).trans (nerve.homEquiv_edgeMk φ)
  rw [← (nerveHomotopyCategoryFunctor A).mono_map_iff_mono, h]
  exact Iff.rfl

end Nerve

namespace IsTStructure

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {A : Type w} [Category.{v} A] {j : nerve A ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}

/-- Suppose that the heart is equivalent to the nerve of a category `A`. A map of `A` is a
monomorphism if and only if the cofiber of its image in `C` is coconnective. -/
theorem mono_iff_of_isCofiberSequence (hC : IsStable C) (h : IsTStructure P Q)
    (hj : SSet.categoricalEquivalences j) {x y : A} (φ : x ⟶ y)
    {σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ)
    (hs : squareTopEdge σ =
      SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge ≫ j ≫ (fullSubcategory C (P ⊓ Q)).ι) :
    Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) ↔ Mono φ := by
  obtain ⟨_⟩ := hC.hasFiniteProducts_and_nonempty_preadditive.2
  have := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hj
  let e := (nerve.edgeMk φ).map j
  let f : Edge (j.app (op ⦋0⦌) (nerveEquiv.symm x)).1 (j.app (op ⦋0⦌) (nerveEquiv.symm y)).1 :=
    e.map (fullSubcategory C (P ⊓ Q)).ι
  obtain ⟨g, hfg⟩ : ∃ g : Edge (j.app (op ⦋0⦌) (nerveEquiv.symm y)).1
      (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)), HasFiberSequence f g := by
    obtain ⟨f', p, g, q, hs'⟩ := exists_isSquareWithSides σ
    have key : ∀ {a b : C _⦋0⦌} (f : Edge a b), f.edge = f'.edge →
        ∃ g : Edge b (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)), HasFiberSequence f g := by
      intro a b f h₁
      obtain rfl := f.src_eq.symm.trans ((congrArg _ h₁).trans f'.src_eq)
      obtain rfl := f.tgt_eq.symm.trans ((congrArg _ h₁).trans f'.tgt_eq)
      obtain rfl : f = f' := Edge.ext h₁
      exact ⟨g, σ, _, p, q, (hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ, hs'⟩
    refine key f (SSet.yonedaEquiv.symm.injective ?_)
    refine Eq.trans ?_ (hs.symm.trans hs'.left.symm)
    exact (SSet.yonedaEquiv_symm_comp (nerve.edgeMk φ).edge
      (j ≫ (fullSubcategory C (P ⊓ Q)).ι)).symm
  rw [← mono_homMk_edgeMk_iff φ, ← h.mono_iff hC hfg (φ := homMk e)
    (SSet.mapHomotopyCategory_map_homMk _ _), ← (mapHomotopyCategory j).mono_map_iff_mono]
  exact iff_of_eq (congrArg Mono (SSet.mapHomotopyCategory_map_homMk j (nerve.edgeMk φ)).symm)

/-- **Exact colimits in the heart.** Let `C` be a stable quasicategory with a t-structure and with
colimits of shape `J`, and suppose that the class of coconnective objects is closed under them. If
the heart is equivalent to the nerve of an abelian category `A`, then colimits of shape `J` in `A`
are exact. -/
theorem hasExactColimitsOfShape (hC : IsStable C) (h : IsTStructure P Q) [Abelian A]
    {J : Type (max w v)} [SmallCategory J] [CategoryTheory.Limits.HasColimitsOfShape J A]
    (hK : HasColimitsOfShape (nerve J) C) (hQ : StableUnderColimitsOfShape Q (nerve J))
    (hj : SSet.categoricalEquivalences j) : HasExactColimitsOfShape J A :=
  hasExactColimitsOfShape_of_mono_iff hC hQ
    ((PreservesColimitsOfShape.of_categoricalEquivalences hj).comp
      (h.preservesColimitsOfShape_heart_ι hC hK hQ))
    fun φ _ hσ hs ↦ h.mono_iff_of_isCofiberSequence hC hj φ hσ hs

/-- **Exact sequential colimits in the heart.** Let `C` be a stable quasicategory with a t-structure
and with sequential colimits, and suppose that the class of coconnective objects is closed under
them. If the heart is equivalent to the nerve of an abelian category `A`, then sequential colimits
in `A` are exact. -/
theorem hasExactColimitsOfShape_nat (hC : IsStable C) (h : IsTStructure P Q) [Abelian A]
    [CategoryTheory.Limits.HasColimitsOfShape ℕ A] (hK : HasColimitsOfShape sequenceShape C)
    (hQ : StableUnderColimitsOfShape Q sequenceShape) (hj : SSet.categoricalEquivalences j) :
    HasExactColimitsOfShape ℕ A := by
  let e : ULift.{max w v} ℕ ≌ ℕ := ULift.orderIso.equivalence
  have := CategoryTheory.Limits.hasColimitsOfShape_of_equivalence (C := A) e.symm
  have := h.hasExactColimitsOfShape (J := ULift.{max w v} ℕ) hC hK hQ hj
  exact .of_domain_equivalence A e

end IsTStructure

end HigherAlgebra.Stable
