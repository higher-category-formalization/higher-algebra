module

public import HigherAlgebra.Pointed.LoopFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import HigherAlgebra.Limits.NerveSquares
import HigherAlgebra.Pointed.ZeroObjects
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Field.TransferInstance

/-!
# Fibers and cofibers in the nerve of a category

Let `D` be a small category with a zero object. If `D` has pushouts, then every arrow in the nerve
of `D` has a cofiber. If `D` has pullbacks, then every arrow in the nerve of `D` has a fiber. The
suspension of every object of the nerve is zero, since the mapping spaces have no loops. So the
suspension functor and the loop functor are not inverse to one another, unless all objects of `D`
are zero.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsZero IsPointed)
open scoped Simplicial ZeroObject

universe u

namespace HigherAlgebra.Pointed

/-- Two suspensions of the same object are isomorphic in the homotopy category. -/
theorem IsSuspensionSquare.nonempty_iso {C : SSet.{u}} [C.Quasicategory] {X S S' : C _⦋0⦌}
    {s s' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} (h : IsSuspensionSquare X S s)
    (h' : IsSuspensionSquare X S' s') :
    Nonempty (SSet.HomotopyCategory.mk S ≅ SSet.HomotopyCategory.mk S') := by
  obtain ⟨φ, hφ, -⟩ := h.existsUnique h'.toIsZeroSquare (𝟙 _)
  obtain ⟨ψ, hψ, -⟩ := h'.existsUnique h.toIsZeroSquare (𝟙 _)
  have k := hφ.comp hψ
  have k' := hψ.comp hφ
  rw [Category.comp_id] at k k'
  exact ⟨⟨φ, ψ, (h.existsUnique h.toIsZeroSquare (𝟙 _)).unique k (.id h.zero_zero h.one_one),
    (h'.existsUnique h'.toIsZeroSquare (𝟙 _)).unique k' (.id h'.zero_zero h'.one_one)⟩⟩

variable {D : Type u} [SmallCategory D]

/-- A vertex of the nerve is a zero object if and only if the object of the category is. -/
theorem isZero_nerve_iff (X : D) : IsZero (nerve D) (nerveEquiv.symm X) ↔ Limits.IsZero X := by
  refine ((isInitial_nerve_iff_nonempty_isInitial X).and
    (isFinal_nerve_iff_nonempty_isTerminal X)).trans ?_
  exact ⟨fun ⟨⟨h⟩, ⟨h'⟩⟩ => ⟨fun Y => ⟨⟨⟨h.to Y⟩, fun _ => h.hom_ext _ _⟩⟩,
    fun Y => ⟨⟨⟨h'.from Y⟩, fun _ => h'.hom_ext _ _⟩⟩⟩,
    fun h => ⟨⟨h.isInitial⟩, ⟨h.isTerminal⟩⟩⟩

variable [HasZeroObject D]

/-- If a category has a zero object and pushouts, then every arrow in its nerve has a cofiber. -/
theorem hasCofiber_nerve [HasPushouts D] (f : (Δ[1] : SSet.{u}) ⟶ nerve D) : HasCofiber f := by
  obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  obtain ⟨X, Y, a, rfl⟩ := ComposableArrows.mk₁_surjective a
  let g := (isZero_zero D).from_ X
  have s := IsPushout.of_hasPushout a g
  refine ⟨nerveSquare s.toCommSq, ⟨?_, isPushoutSquare_nerveSquare s⟩, ι₀_nerveSquare _⟩
  rw [nerveSquare_app_zero_one, isZero_nerve_iff]
  exact isZero_zero D

/-- If a category has a zero object and pullbacks, then every arrow in its nerve has a fiber. -/
theorem hasFiber_nerve [HasPullbacks D] (f : (Δ[1] : SSet.{u}) ⟶ nerve D) : HasFiber f := by
  have : (nerve D).op.Quasicategory := quasicategory_op
  have e : SSet.categoricalEquivalences (nerveOpIso D).hom :=
    SSet.categoricalEquivalences.of_isIso _
  obtain ⟨σ, ⟨h₁, h₂⟩, h₃⟩ := hasCofiber_nerve (oppositeEdge f ≫ (nerveOpIso D).inv)
  obtain ⟨τ, hτ⟩ := oppositeSquare_surjective (σ ≫ (nerveOpIso D).hom)
  refine ⟨τ, (isCofiberSequence_oppositeSquare_iff τ).1 (hτ ▸ ⟨⟨?_, ?_⟩, ?_⟩), ?_⟩
  · exact (ZeroToposDisjointCoproducts.isInitial_iff_of_categoricalEquivalences e _).1 h₁.1
  · exact (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences e _).1 h₁.2
  · exact (isPushoutSquare_comp_iff_of_categoricalEquivalences e σ).2 h₂
  · have h : oppositeEdge (squareRightEdge τ) = oppositeEdge f := by
      rw [← squareTopEdge_oppositeSquare, hτ]
      change (SSet.ι₀ ≫ σ) ≫ _ = _
      rw [h₃, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have : SSet.opFunctor.{u}.Faithful := SSet.opEquivalence.fullyFaithfulFunctor.faithful
    exact SSet.opFunctor.map_injective ((cancel_epi _).1 h)

private theorem exists_isPushoutSquare_nerve (X : D) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve D, IsPushoutSquare σ ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = nerveEquiv.symm X ∧
      IsZero (nerve D) (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
      IsZero (nerve D) (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
      IsZero (nerve D) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
  obtain ⟨Z, z⟩ := HasZeroObject.zero (C := D)
  have : Epi (z.from_ X) := ⟨fun _ _ _ => z.eq_of_src _ _⟩
  have s : IsPushout (z.from_ X) (z.from_ X) (𝟙 Z) (𝟙 Z) :=
    IsPushout.of_horiz_isIso_epi ⟨rfl⟩
  refine ⟨nerveSquare s.toCommSq, isPushoutSquare_nerveSquare s, nerveSquare_app_zero_zero _,
    ?_, ?_, ?_⟩
  · rwa [nerveSquare_app_one_zero, isZero_nerve_iff]
  · rwa [nerveSquare_app_zero_one, isZero_nerve_iff]
  · rwa [nerveSquare_app_one_one, isZero_nerve_iff]

/-- In the nerve of a category with a zero object, the suspension of every object is zero. -/
theorem isZero_suspension_nerve
    {σ : nerve D ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj (nerve D)} (hσ : IsSuspensionSection σ)
    (x : (nerve D) _⦋0⦌) : IsZero (nerve D) ((suspension σ).app _ x) := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨τ, h, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_isPushoutSquare_nerve X
  have hτ : IsSuspensionSquare (nerveEquiv.symm X) (τ.app _ (squareShapeVertex 1 1))
      (SSet.functionSpaceVertexEquiv _ _ τ) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by rwa [Equiv.symm_apply_apply]⟩ <;>
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
    all_goals assumption
  exact isZero_of_nonempty_iso h₁₁ (hτ.nonempty_iso (hσ.isSuspensionSquare _))

/-- If a category has a zero object and an object which is not zero, then the suspension functor of
its nerve is not an equivalence. -/
theorem not_categoricalEquivalences_suspension_nerve
    {σ : nerve D ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj (nerve D)} (hσ : IsSuspensionSection σ)
    {X : D} (hX : ¬ Limits.IsZero X) : ¬ SSet.categoricalEquivalences (suspension σ) := by
  intro h
  have z := isZero_suspension_nerve hσ (nerveEquiv.symm X)
  exact hX ((isZero_nerve_iff X).1
    ⟨(ZeroToposDisjointCoproducts.isInitial_iff_of_categoricalEquivalences h _).2 z.1,
      (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences h _).2 z.2⟩)

/-- There is a pointed quasicategory with a suspension functor and a loop functor, whose suspension
functor is not an equivalence. The example is the nerve of a category of finite-dimensional vector
spaces. -/
theorem exists_not_categoricalEquivalences_suspension :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C),
      IsPointed C ∧ IsSuspensionSection σ ∧ IsLoopSection τ ∧
        ¬ SSet.categoricalEquivalences (suspension σ) := by
  obtain ⟨k, ⟨_⟩⟩ : ∃ k : Type u, Nonempty (Field k) := ⟨ULift.{u} ℚ, ⟨Equiv.ulift.field⟩⟩
  let A := FGModuleCat.{u} k
  let D := SmallModel.{u} A
  let e : A ≌ D := equivSmallModel A
  have : HasPullbacks D := Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  have : HasPushouts D := Adjunction.hasColimitsOfShape_of_equivalence e.inverse
  have hz (X : A) : Limits.IsZero (e.functor.obj X) ↔ Limits.IsZero X :=
    ⟨.of_full_of_faithful_of_isZero e.functor X, fun h =>
      .of_full_of_faithful_of_isZero e.inverse _ ((e.unitIso.app X).isZero_iff.1 h)⟩
  have h₀ : Limits.IsZero (e.functor.obj 0) := (hz _).2 (isZero_zero A)
  have : HasZeroObject D := ⟨_, h₀⟩
  have z := (isZero_nerve_iff _).2 h₀
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection ⟨_, z⟩ (hasCofiber_nerve (D := D))
  obtain ⟨τ, hτ⟩ := exists_isLoopSection ⟨_, z⟩ (hasFiber_nerve (D := D))
  refine ⟨nerve D, inferInstance, σ, τ, ⟨_, z⟩, hσ, hτ,
    not_categoricalEquivalences_suspension_nerve hσ (X := e.functor.obj (.of k k))
      fun h => ?_⟩
  have h := ConcreteCategory.congr_hom (((hz _).1 h).eq_of_src (𝟙 _) 0) (1 : k)
  exact one_ne_zero h

end HigherAlgebra.Pointed
