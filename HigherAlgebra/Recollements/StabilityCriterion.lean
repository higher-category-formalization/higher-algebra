module

public import HigherAlgebra.Recollements.Reflections
public import HigherAlgebra.Stable.ClosedUnderFiberSequences
public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Localization.ReflectiveSubcategory
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Recollements.Coreflection
import HigherAlgebra.Recollements.Gluing
import HigherAlgebra.Recollements.Stable
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.FiberSequenceClosure
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.HomotopyPullback
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter6.FiniteLimitsFromPullbacks
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter7.ClosedComplementLocality
import HigherToposTheory.Chapter7.ToposShape.PointInitiality

/-!
# Stability of a recollement

Let `C` be a recollement of the full subcategories on the classes `P₀` and `P₁`, with the
reflection `L₀` onto the first part. We show that `C` is stable if and only if both parts are stable
and the restriction of `L₀` to the second part is exact: `IsRecollementWith.isStable_iff`.

If `C` is stable, then `P₀` and `P₁` form a truncation pair, and both classes are closed under fiber
sequences. So their full subcategories are stable. The restriction of `L₀` preserves finite limits,
hence it is exact.

Conversely, the gluing functor identifies `C` with a pullback of quasicategories. It is formed
from the arrows of the first part, the gluing arrows, and the target functors to the first part. The
gluing arrows form a quasicategory equivalent to the second part, and there the target functor is
the restriction of `L₀`. So the pullback is stable if both parts are stable and this restriction is
exact.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsZero arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- Let `g : D ⟶ A` be an exact functor of stable quasicategories. The quasicategory of the pairs of
an object `d` of `D` and an arrow of `A` with target `g d` is stable. -/
theorem IsExact.isStable_arrowTargetPullback {A D : SSet.{u}} [A.Quasicategory] [D.Quasicategory]
    {g : D ⟶ A} (hg : IsExact g) (hA : IsStable A) (hD : IsStable D) :
    IsStable (arrowTargetPullback g) := by
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) A
  have := Quasicategory.quasicategory_arrowTargetPullback g
  have : A.op.Quasicategory := quasicategory_op
  have h := isJoyalHomotopyCartesian_pullback_of_categoricalFibration (arrowEndpoint A 1) g
    (isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op
      (isStable_op_iff.2 hA).admitsFiniteColimits).categoricalFibrations
  exact isStable_of_isJoyalHomotopyPullback
    ((isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback h.toCommSq).1 h)
    (hA.functorCategory _) hD hA
    (isExact_evalAtVertex hA _) hg

end HigherAlgebra.Stable

namespace HigherAlgebra.Recollements

variable {C : SSet.{u}} [C.Quasicategory] {P₀ P₁ : ObjectProperty C.HomotopyCategory}
  {L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})} {L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})}

namespace IsRecollementWith

/-- In a stable recollement the class `P₀` is closed under fiber sequences. -/
theorem isClosedUnderFiberSequences_left (h : IsRecollementWith L₀ L₁) (hC : IsStable C) :
    IsClosedUnderFiberSequences P₀ := by
  have := h.isClosedUnderIsomorphisms_left
  obtain ⟨-, R, hR⟩ := (exists_isRecollement_iff hC this).1 ⟨P₁, h.isRecollement⟩
  exact isClosedUnderFiberSequences_of_isQuasicategoryLeftAdjoint hC h.isLeftAdjoint_left hR

/-- The two classes of a stable recollement form a truncation pair. -/
theorem isTruncationPair (h : IsRecollementWith L₀ L₁) (hC : IsStable C) :
    IsTruncationPair P₀ P₁ where
  isClosedUnderIsomorphisms_left := h.isClosedUnderIsomorphisms_left
  isClosedUnderIsomorphisms_right := h.isClosedUnderIsomorphisms_right
  left_of_isSuspension := by
    rintro x y ⟨σ, hσ, hz, rfl, rfl⟩ hx
    have h₀ := h.isClosedUnderFiberSequences_left hC
    exact (h₀.2 σ ((hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ) (h₀.prop_of_isZero hz)).1 hx
  right_of_isSuspension := by
    rintro x y ⟨σ, hσ, hz, rfl, rfl⟩ hy
    have := h.isClosedUnderIsomorphisms_right
    have h₁ := Localization.isStableUnderFiniteLimits_of_isQuasicategoryLeftAdjoint
      h.isLeftAdjoint_right
    exact h₁.prop_of_isPullbackSquare ((hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ).2
      (h₁.prop_of_isFinal hz.2) (h₁.prop_of_isFinal hσ.1.2) hy
  subsingleton_hom {x y} hx hy := by
    have := (h.isRecollement.prop_right_iff hC y).1 hy x hx
    obtain ⟨e⟩ := ToposShape.nonempty_unique_hom_of_isWeaklyContractible
      ((ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace
        _ _).2 this)
    exact e.instSubsingleton
  exists_hasFiberSequence x := by
    obtain ⟨v, hv⟩ :=
      (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.isLeftAdjoint_right
    obtain ⟨R, ε, -, hε⟩ := h.exists_rightAdjoint hC.1 hv
    obtain ⟨-, σ, hσ, ht, hr⟩ := hε x
    obtain ⟨f, g, hfg⟩ := hσ.exists_hasFiberSequence
    have e₀ : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = _ :=
      (ConcreteCategory.congr_hom (congr_app ht (op ⦋0⦌))
        (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (Quasicategories.edge_app_zero _)
    have e₁ : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = _ :=
      (ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌))
        (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (Quasicategories.edge_app_zero _)
    have e₂ : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = _ :=
      (ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌))
        (SSet.stdSimplex.obj₀Equiv.symm 1)).trans (Quasicategories.edge_app_one _)
    have : ∃ (a b : C _⦋0⦌) (f : SSet.Edge a (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
        (g : SSet.Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) b),
        HasFiberSequence f g ∧ P₀ (SSet.HomotopyCategory.mk a) ∧ P₁ (SSet.HomotopyCategory.mk b) :=
      ⟨_, _, f, g, hfg, e₀ ▸ Quasicategory.prop_fullSubcategory (R.app _ x),
        e₂ ▸ Quasicategory.prop_fullSubcategory (L₁.app _ x)⟩
    rwa [e₁] at this

/-- In a stable recollement the class `P₁` is closed under fiber sequences. -/
theorem isClosedUnderFiberSequences_right (h : IsRecollementWith L₀ L₁) (hC : IsStable C) :
    IsClosedUnderFiberSequences P₁ :=
  (h.isTruncationPair hC).isClosedUnderFiberSequences_right hC
    (h.isClosedUnderFiberSequences_left hC)

/-- A recollement is stable if and only if its two parts are stable and the restriction of `L₀` to
the second part is exact. -/
theorem isStable_iff (h : IsRecollementWith L₀ L₁) :
    IsStable C ↔ (IsStable (fullSubcategory C P₀ : SSet.{u}) ∧
      IsStable (fullSubcategory C P₁ : SSet.{u})) ∧ IsExact ((fullSubcategory C P₁).ι ≫ L₀) := by
  have := h.isClosedUnderIsomorphisms_left
  have := h.isClosedUnderIsomorphisms_right
  have := fullSubcategory_quasicategory (C := C) P₀
  have := fullSubcategory_quasicategory (C := C) P₁
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  have := fullSubcategory_quasicategory (gluingArrows P₁ L₀)
  constructor
  · intro hC
    have s₀ := (h.isClosedUnderFiberSequences_left hC).isStable_fullSubcategory hC
    have s₁ := (h.isClosedUnderFiberSequences_right hC).isStable_fullSubcategory hC
    exact ⟨⟨s₀, s₁⟩, ((h.isClosedUnderFiberSequences_right hC).isExact_ι hC).comp
      ((preservesFiniteLimits_iff_isExact hC s₀).1 h.preservesFiniteLimits_left)⟩
  · rintro ⟨⟨s₀, s₁⟩, hF⟩
    obtain ⟨u, hu⟩ :=
      (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.isLeftAdjoint_left
    obtain ⟨v, hv⟩ :=
      (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.isLeftAdjoint_right
    have := Quasicategory.quasicategory_arrowTargetPullback (gluingTarget P₁ L₀)
    have s := (isStable_iff_of_categoricalEquivalences
      (categoricalEquivalences_gluingUnit (P₁ := P₁) hu)).1 s₁
    have hG : IsExact (gluingTarget P₁ L₀) := by
      have e : AreHomotopic (gluingSource P₁ L₀ ≫ (fullSubcategory C P₁).ι ≫ L₀)
          (gluingTarget P₁ L₀) := by
        have := (areHomotopic_gluingSource_gluingUnit (P₁ := P₁) hu).comp_right (gluingTarget P₁ L₀)
        rwa [Category.assoc, gluingUnit_target, Category.id_comp] at this
      exact (isExact_iff_of_areHomotopic e).1
        ((IsExact.of_categoricalEquivalences (categoricalEquivalences_gluingSource hu)).comp hF)
    exact (isStable_iff_of_categoricalEquivalences
      (h.categoricalEquivalences_gluingFunctor hu hv)).2 (hG.isStable_arrowTargetPullback s₀ s)

end IsRecollementWith

end HigherAlgebra.Recollements
