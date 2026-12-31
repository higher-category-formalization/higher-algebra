module

public import HigherAlgebra.FilteredObjects.ConstantFunctors
public import HigherAlgebra.FilteredObjects.SkeletalRow
public import HigherAlgebra.Stable.ConnectiveFilteredObjects
import HigherAlgebra.FilteredObjects.SkeletonLayers
import HigherAlgebra.GappedObjects.FilteredObjects
import HigherAlgebra.Limits.KanExtensionGluing
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Stable.ConnectiveKanExtensions
import HigherAlgebra.Stable.FiniteLimits

/-!
# Extension of a filtered object by zero

Let `E` be a sequence in a pointed quasicategory. An extension of `E` by zero is a functor `D` on
the integers which restricts to `E` on the natural numbers and is zero on the negative integers
(`IsExtensionByZero`).

Let `C` be a stable quasicategory with a t-structure, and let `E` be the filtered object of a
simplicial object with connective terms. We prove that `D` has connective layers
(`hasConnectiveLayers_of_simplicialObject`). At the step from `-1` to `0` the cofiber is `E 0`. At
the later steps it is a layer of the skeletal filtration.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.GappedObjects HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.FilteredObjects

/-- The inclusion of the natural numbers in the integers. -/
@[expose] def sequenceToInt : smallNerve.{u} ℕ ⟶ nerve (ULift.{u} ℤ) :=
  nerveMap (AsSmall.down ⋙ Monotone.functor (f := fun n : ℕ ↦ (⟨n⟩ : ULift.{u} ℤ))
    fun _ _ h ↦ Int.ofNat_le.2 h)

variable {C : SSet.{u}}

/-- A functor `D` from the integers is an extension by zero of a functor `E` from the natural
numbers if it restricts to `E` and is zero at the negative integers. -/
structure IsExtensionByZero (E : smallNerve.{u} ℕ ⟶ C) (D : nerve (ULift.{u} ℤ) ⟶ C) : Prop where
  /-- The restriction to the natural numbers. -/
  sequenceToInt_comp : sequenceToInt ≫ D = E
  /-- The values at the negative integers. -/
  isZero {n : ℤ} (hn : n < 0) : IsZero C (D.app (op ⦋0⦌) (nerveEquiv.symm ⟨n⟩))

/-- The maps of a sequence are the maps of its extension by zero. -/
theorem IsExtensionByZero.nerveEdge_comp {E : smallNerve.{u} ℕ ⟶ C} {D : nerve (ULift.{u} ℤ) ⟶ C}
    (hD : IsExtensionByZero E D) {k m : ℕ} (hm : k ≤ m) :
    nerveEdge (AsSmall.up.map (homOfLE hm)) ≫ E = SSet.yonedaEquiv.symm ((nerve.edgeMk (homOfLE
      (show (⟨k⟩ : ULift.{u} ℤ) ≤ ⟨m⟩ from Int.ofNat_le.2 hm))).map D).edge := by
  rw [← hD.sequenceToInt_comp, ← Category.assoc, Eq.comm, SSet.yonedaEquiv.symm_apply_eq,
    SSet.yonedaEquiv_comp]
  refine congrArg (D.app (op ⦋1⦌)) ?_
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

variable [C.Quasicategory]

variable {P Q : ObjectProperty C.HomotopyCategory}

/-- Let `D` be the extension of `E` by zero. If `E 0` is connective and the cofiber of
`E n ⟶ E (n + 1)` is in degrees `≥ n + 1` for all `n`, then `D` has connective layers. -/
theorem hasConnectiveLayers_of_isExtensionByZero (hC : IsStable C) (h : IsTStructure P Q)
    {E : smallNerve.{u} ℕ ⟶ C} {D : nerve (ULift.{u} ℤ) ⟶ C} (hD : IsExtensionByZero E D)
    (h₀ : P (mk (E.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj 0)))))
    (h₁ : ∀ (n : ℕ) (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), IsCofiberSequence τ →
      squareTopEdge τ = nerveEdge (AsSmall.up.map (homOfLE n.le_succ)) ≫ E →
        shift P (n + 1 : ℕ) (mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    HasConnectiveLayers P D := by
  refine ⟨hD.isZero, fun {m} hm τ hτ hτ' ↦ ?_⟩
  obtain rfl | hm := hm.eq_or_lt
  · have hP := h.isTruncationPair_left hC
    rw [show (-1 : ℤ) + 1 = 0 from rfl, shift_zero hC h.1]
    have e (i : Fin 2) : τ.app (op ⦋0⦌) (squareShapeVertex i 0) = _ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hτ' (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm i)
    refine hP.isClosedUnderCofibers_left hC _ hτ ?_ ?_
    · rw [e 0, edge_app_zero]
      exact (hP.left_iff hC).2 fun b _ ↦ ⟨hom_ext_of_isZero_left (hD.isZero (n := -1) (by lia))⟩
    · rw [e 1, edge_app_one]
      refine (congrArg (fun x ↦ P (mk x)) ?_).mpr h₀
      rw [← hD.sequenceToInt_comp]
      exact congrArg (D.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.add_one_le_iff.2 hm)
    exact h₁ n τ hτ (hτ'.trans (hD.nerveEdge_comp n.le_succ).symm)

/-- Let `E` be a sequence whose extension by zero has connective layers. The cofiber of `E k ⟶ E m`
is in degrees `≥ k + 1` for `k ≤ m`. -/
theorem _root_.HigherAlgebra.Stable.HasConnectiveLayers.shift_cofiber_sequence (hC : IsStable C)
    (h : IsTStructure P Q)
    {E : smallNerve.{u} ℕ ⟶ C} {D : nerve (ULift.{u} ℤ) ⟶ C} (hP : HasConnectiveLayers P D)
    (hD : IsExtensionByZero E D) (k m : ℕ) (hm : k ≤ m) (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hτ : IsCofiberSequence τ)
    (hτ' : squareTopEdge τ = nerveEdge (AsSmall.up.map (homOfLE hm)) ≫ E) :
    shift P (k + 1) (mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
  obtain ⟨Y, hY⟩ := exists_isExtension hC D
  exact hP.shift_cofiber_of_le hC h hY (by lia) (Int.ofNat_le.2 hm) hτ
    (hτ'.trans (hD.nerveEdge_comp hm))

private theorem hasConnectiveLayers_of_isSkeletal (hC : IsStable C) (h : IsTStructure P Q)
    {F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C} (hF : IsSkeletal F)
    (hP : ∀ a : skeletalPairs.FullSubcategory, 0 ≤ a.obj.degree →
      P (mk (F.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj a)))))
    {D : nerve (ULift.{u} ℤ) ⟶ C} (hD : IsExtensionByZero (smallNerveMap row ≫ F) D) :
    HasConnectiveLayers P D := by
  obtain ⟨G, hG, rfl⟩ := exists_extension_of_trivialKanFibrations
    (trivialKanFibrations_restrictSkeletalFiltration hC.admitsFiniteColimits) _ hF
  have hP' (a) (ha : simplicialPairs a) : P (mk (G.app _ (nerveVertex (AsSmall.up.obj a)))) :=
    (congrArg (fun x ↦ P (mk (G.app _ x))) (ComposableArrows.ext₀ rfl)).mp (hP ⟨a, ha.2⟩ ha.1)
  refine hasConnectiveLayers_of_isExtensionByZero hC h hD ?_ fun n τ hτ hτ' ↦ ?_
  · exact (congrArg (fun x ↦ P (mk (G.app _ x))) (ComposableArrows.ext₀ rfl)).mpr
      (connective_of_isSkeletalFiltration hC h hG hP' (0, op WithInitial.star))
  · refine shift_skeletonLayer hC h hG hP' n hτ (hτ'.trans ?_)
    rw [← Category.assoc, ← Category.assoc, Category.assoc (nerveEdge _)]
    refine congrArg (· ≫ G) ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ ?_))
    refine ComposableArrows.ext₁ rfl rfl (ULift.ext (Prod.ext (Subsingleton.elim _ _) ?_))
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Let `X` be a simplicial object with connective terms, and let `F` be the skeletal functor of `X`
on the pairs `(n, [m])`. The extension by zero of the filtered object `n ↦ F(n, [-1])` has
connective layers. -/
theorem hasConnectiveLayers_of_simplicialObject (hC : IsStable C) (h : IsTStructure P Q)
    {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
    (hX : ∀ n : ℕ, P (mk (X.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op ⦋n⦌))))))
    {F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C}
    (hF : smallNerveMap nonemptyInclusion ≫ F = smallNerveMap toSimplex ≫ X)
    (hF' : IsPointwiseLeftKan (smallProperty fun a : skeletalPairs.FullSubcategory ↦
      0 ≤ a.obj.degree) F)
    {D : nerve (ULift.{u} ℤ) ⟶ C} (hD : IsExtensionByZero (smallNerveMap row ≫ F) D) :
    HasConnectiveLayers P D := by
  refine hasConnectiveLayers_of_isSkeletal hC h
    ((isSkeletal_iff F).2 ⟨hF', hF ▸ isConstant_toSimplex X⟩) (fun a ha ↦ ?_) hD
  obtain ⟨⟨n, ⟨a⟩⟩, h'⟩ := a
  cases a with
  | star => exact absurd (show (0 : ℤ) ≤ -1 from ha) (by lia)
  | of m =>
    have key := congrArg (fun G ↦ G.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj
      (⟨(n, op m), Int.ofNat_le.1 h'⟩ : nonemptyPairs.FullSubcategory)))) hF
    refine (congrArg (fun x ↦ P (mk x)) ((Eq.trans ?_ key).trans ?_)).mpr (hX m.len)
    · exact congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    · exact congrArg (X.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

end HigherAlgebra.FilteredObjects
