module

public import HigherAlgebra.Nerve.SmallNerve
public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Limits.ColimitConeAt
import HigherAlgebra.Limits.KanExtensionAtObject
import HigherAlgebra.Limits.SequentialColimits
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Nerve.CostructuredArrowCones
import HigherAlgebra.Nerve.KanExtensionRestriction
import HigherAlgebra.Pointed.FiberUniqueness
import HigherAlgebra.Stable.CofiberOfTruncatedColimits
import HigherAlgebra.Stable.ConnectiveKanExtensions
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA

/-!
# Cofibers of the maps to a sequential colimit

Let `F` be a sequence in a stable quasicategory with colimit `F ⊤`, and let `A` be the first class
of a truncation pair, for example the objects in degrees `≥ n` of a t-structure. Fix a number `k`
and suppose that the cofiber of `F k ⟶ F m` is in `A` for all `m ≥ k`. We prove that the cofiber
of `F k ⟶ F ⊤` is in `A` (`IsTruncationPair.left_cofiber_to_top`).

The maps `F k ⟶ F (k + m)` form a map from a constant sequence to a shifted sequence, and both
extend to colimit cones on `WithTop ℕ`. So the cofibers form a colimit cone too. The class `A` is
closed under colimits.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.SimplicialSet
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-! ### Diagrams on the natural numbers with a last element -/

private abbrev last : (Δ[0] : SSet.{u}) ⟶ smallNerve.{u} (WithTop ℕ) :=
  SSet.const (nerveVertex (AsSmall.up.obj ⊤))

private theorem isRightConePoint_last : IsRightConePoint last.{u} := by
  let j := smallFunctor.{u} (WithTop.coe_mono (α := ℕ)).functor
  have hj := isFullInclusion_natToTop.{u}
  have := hj.full
  have := hj.faithful
  obtain ⟨e, -, h⟩ := exists_rightConeIso_nerve j hj.injective (AsSmall.up.obj ⊤)
    (fun d ↦ (not_congr ⟨congrArg ULift.down, ULift.ext⟩).trans (hj.property_iff d))
    (fun _ ↦ ⟨⟨⟨⟨homOfLE le_top⟩⟩, fun _ ↦ ULift.ext (Subsingleton.elim _ _)⟩⟩)
    fun _ f ↦ ULift.ext (top_le_iff.1 (leOfHom f.down))
  exact ⟨_, e, h⟩

variable {C : SSet.{u}} [C.Quasicategory]

private theorem isPointwiseLeftKan_iff (F : smallNerve.{u} (WithTop ℕ) ⟶ C) :
    IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop ℕ))) F ↔ IsColimitConeAt last F := by
  refine isPointwiseLeftKan_iff_isColimitConeAt isRightConePoint_last (fun x ↦ ?_) F
  obtain ⟨⟨n⟩, rfl⟩ := nerveVertex_surjective x
  rw [SSet.yonedaEquiv_const]
  exact not_congr ⟨fun h ↦ congrArg (fun n ↦ nerveVertex (AsSmall.up.obj n)) h,
    fun h ↦ congrArg (fun y : (smallNerve.{u} (WithTop ℕ)) _⦋0⦌ ↦ ULift.down (y.obj 0)) h⟩

/-- Constant diagrams are colimit cones. -/
private theorem isPointwiseLeftKan_const (k : WithTop ℕ) (F : smallNerve.{u} (WithTop ℕ) ⟶ C) :
    IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop ℕ)))
      (smallNerveMap ((Functor.const (WithTop ℕ)).obj k) ≫ F) := by
  have key {a b : WithTop ℕ} (f : a ⟶ b) :
      IsIso (smallHom (smallNerveMap ((Functor.const (WithTop ℕ)).obj k) ≫ F) f) :=
    (isIso_smallHom_smallNerveMap_comp_iff _ F f).2 (by
      change IsIso (smallHom F (𝟙 k))
      rw [smallHom_id]
      exact IsIso.id _)
  refine (isPointwiseLeftKan_iff_forall _).2 fun ⟨d⟩ hd ↦ ?_
  obtain rfl : d = ⊤ := not_not.1 hd
  refine (isColimitDiagram_inducedCommaCone_iff (fun n ↦ WithTop.coe_ne_top)
    hasInitialFactorizations_natArrowsToTop _).2 ?_
  exact (isColimitDiagram_costructuredCone_comp_iff (isWeaklyContractible_nerve_of_isInitial
    (c := AsSmall.up.obj 0) (IsInitial.ofUniqueHom
      (fun n ↦ AsSmall.up.map (homOfLE (Nat.zero_le (ULift.down n))))
      fun _ _ ↦ ULift.ext (Subsingleton.elim _ _))) _ _ fun _ _ _ ↦ key _).2 fun _ ↦ key _

/-- The functor `m ↦ k + m`. -/
private abbrev addLeft (k : ℕ) : WithTop ℕ ⥤ WithTop ℕ :=
  Monotone.functor (f := fun m ↦ (k : WithTop ℕ) + m) fun _ _ h ↦ add_le_add_right h _

private theorem isPointwiseLeftKan_addLeft (k : ℕ) {F : smallNerve.{u} (WithTop ℕ) ⟶ C}
    (hF : IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop ℕ))) F) :
    IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop ℕ))) (smallNerveMap (addLeft k) ≫ F) := by
  refine (isPointwiseLeftKan_iff_forall _).2 fun ⟨d⟩ hd ↦ ?_
  obtain rfl : d = ⊤ := not_not.1 hd
  refine (isColimitDiagram_inducedCommaCone_comp_iff
    (P := smallProperty (· ≠ (⊤ : WithTop ℕ)))
    (fun n hn ↦ WithTop.add_ne_top.2 ⟨WithTop.coe_ne_top, hn⟩) ?_ F).2 (hF _)
  rintro ⟨y⟩ hy f
  cases y with
  | top => exact absurd rfl hy
  | coe y =>
    refine ⟨AsSmall.up.obj ((y - k : ℕ) : WithTop ℕ), WithTop.coe_ne_top, ⟨homOfLE ?_⟩,
      ⟨homOfLE le_top⟩, ULift.ext (Subsingleton.elim _ _), fun ⟨z⟩ hz g _ _ ↦ ?_⟩
    · exact WithTop.coe_le_coe.2 (show y ≤ k + (y - k) by lia)
    · cases z with
      | top => exact absurd rfl hz
      | coe z =>
        have h : y ≤ k + z := WithTop.coe_le_coe.1 (leOfHom g.down)
        exact ⟨⟨homOfLE (WithTop.coe_le_coe.2 (by lia))⟩, ⟨ULift.ext (Subsingleton.elim _ _),
          ULift.ext (Subsingleton.elim _ _)⟩, fun _ _ ↦ ULift.ext (Subsingleton.elim _ _)⟩

/-- The maps `k ⟶ k + m` as a map from the product with the interval. -/
private def addCylinder (k : ℕ) :
    smallNerve.{u} (WithTop ℕ) ⊗ (Δ[1] : SSet.{u}) ⟶ smallNerve (WithTop ℕ) where
  app _ := ↾fun x ↦ show ComposableArrows (AsSmall.{u} (WithTop ℕ)) _ from
    { obj i := AsSmall.up.obj ((k : WithTop ℕ) +
        if stdSimplex.asOrderHom x.2 i = 0 then 0 else ULift.down (x.1.obj i))
      map {i j} f := AsSmall.up.map (homOfLE (add_le_add_right (by
        have h := (stdSimplex.asOrderHom x.2).monotone (leOfHom f)
        split_ifs with h₁ h₂
        · exact le_rfl
        · exact bot_le
        · exact absurd (Fin.le_zero_iff.1 (‹_ = _› ▸ h)) h₁
        · exact leOfHom (ULift.down (x.1.map f))) _))
      map_id _ := ULift.ext (Subsingleton.elim _ _)
      map_comp _ _ := ULift.ext (Subsingleton.elim _ _) }
  naturality _ _ _ := rfl

private theorem ι₀_addCylinder (k : ℕ) : SSet.ι₀ ≫ addCylinder.{u} k =
    smallNerveMap ((Functor.const (WithTop ℕ)).obj (k : WithTop ℕ)) := by
  ext d x
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
    heq_of_eq (ULift.ext (Subsingleton.elim _ _))

private theorem ι₁_addCylinder (k : ℕ) :
    SSet.ι₁ ≫ addCylinder.{u} k = smallNerveMap (addLeft k) := by
  ext d x
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
    heq_of_eq (ULift.ext (Subsingleton.elim _ _))

private theorem sliceRight_addCylinder (k : ℕ) (m : WithTop ℕ) :
    sliceRight (addCylinder.{u} k) (nerveVertex (AsSmall.up.obj m)) =
      nerveEdge (AsSmall.up.map (homOfLE (le_self_add : (k : WithTop ℕ) ≤ k + m))) := by
  rw [← SSet.yonedaEquiv.apply_eq_iff_eq]
  refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
  exact ComposableArrows.ext₁ rfl rfl (ULift.ext (Subsingleton.elim _ _))

/-- Let `F ⊤` be the colimit of a sequence `F` in a stable quasicategory, and let `A` be the first
class of a truncation pair. If the cofiber of `F k ⟶ F m` is in `A` for all `m ≥ k`, then the
cofiber of `F k ⟶ F ⊤` is in `A`. -/
theorem IsTruncationPair.left_cofiber_to_top (hC : IsStable C)
    {A B : ObjectProperty C.HomotopyCategory} (h : IsTruncationPair A B)
    {F : smallNerve.{u} (WithTop ℕ) ⟶ C}
    (hF : IsPointwiseLeftKan (smallProperty (· ≠ (⊤ : WithTop ℕ))) F) (k : ℕ)
    (hA : ∀ (m : ℕ) (hm : k ≤ m) (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), IsCofiberSequence τ →
      squareTopEdge τ = nerveEdge (AsSmall.up.map
        (homOfLE (WithTop.coe_le_coe.2 hm : (k : WithTop ℕ) ≤ m))) ≫ F →
      A (mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1))))
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ)
    (hσ' : squareTopEdge σ = nerveEdge (AsSmall.up.map
      (homOfLE (le_top : (k : WithTop ℕ) ≤ ⊤))) ≫ F) :
    A (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
  -- The cofibers of the maps `k ⟶ k + m` form a colimit cone.
  obtain ⟨c, hc, ht⟩ := hC.exists_isColimitConeAt_cofiber isRightConePoint_last
    (h := addCylinder k ≫ F)
    ((isPointwiseLeftKan_iff _).1
      ((congrArg (· ≫ F) (ι₀_addCylinder k)).symm ▸ isPointwiseLeftKan_const k F))
    ((isPointwiseLeftKan_iff _).1
      ((congrArg (· ≫ F) (ι₁_addCylinder k)).symm ▸ isPointwiseLeftKan_addLeft k hF))
  have ht' (m : WithTop ℕ) : ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberSequence τ ∧
      squareTopEdge τ = nerveEdge (AsSmall.up.map
        (homOfLE (le_self_add : (k : WithTop ℕ) ≤ k + m))) ≫ F ∧
      τ.app (op ⦋0⦌) (squareShapeVertex 1 1) = c.app _ (nerveVertex (AsSmall.up.obj m)) := by
    obtain ⟨τ, h₁, h₂, h₃⟩ := ht (nerveVertex (AsSmall.up.obj m))
    exact ⟨τ, h₁, h₂.trans (congrArg (· ≫ F) (sliceRight_addCylinder k m)), h₃⟩
  have key := h.left_of_isPointwiseLeftKan hC ((isPointwiseLeftKan_iff _).2 hc) (fun ⟨m⟩ hm ↦ ?_)
    (AsSmall.up.obj ⊤)
  · obtain ⟨τ, h₁, h₂, h₃⟩ := ht' ⊤
    obtain ⟨i⟩ := hσ.nonempty_iso h₁ (hσ'.trans h₂.symm)
    have := h.isClosedUnderIsomorphisms_left
    exact (A.prop_iff_of_iso i).2 (h₃ ▸ key)
  · cases m with
    | top => exact absurd rfl hm
    | coe m =>
      obtain ⟨τ, h₁, h₂, h₃⟩ := ht' m
      exact h₃ ▸ hA (k + m) (Nat.le_add_right _ _) τ h₁ h₂

end HigherAlgebra.Stable
