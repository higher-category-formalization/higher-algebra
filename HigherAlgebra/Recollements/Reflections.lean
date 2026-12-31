module

public import HigherAlgebra.Recollements.Basic
public import HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Localization.ReflectiveSubcategory
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.RepresentedMorphisms
import HigherAlgebra.Quasicategory.FullSubcategory

/-!
# Recollements with given left adjoints

Let `C` be a recollement of the full subcategories on the classes `P₀` and `P₁` of objects. The
statement `IsRecollementWith L₀ L₁` says that `C` is such a recollement and that `L₀` and `L₁` are
left adjoints of the two inclusions. Since the conditions of a recollement do not depend on the
choice of the left adjoints, they hold for `L₀` and `L₁`. We give them names.

An object belongs to `P₀` if and only if `L₁` carries it to a final object:
`IsRecollementWith.prop_left_iff`. For the proof, suppose that `L₁ x` is final. Then both `L₀` and
`L₁` invert the unit `x ⟶ L₀ x`, so it is an equivalence.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits
  admitsFiniteLimits_iff_exists_isLimitDiagram)
open HigherToposTheory.SliceClassification (homEdge)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Recollements

variable {C : SSet.{u}} [C.Quasicategory] {P₀ P₁ : ObjectProperty C.HomotopyCategory}

/-- The quasicategory `C` is a recollement of the full subcategories on `P₀` and `P₁`, and `L₀` and
`L₁` are left adjoints of the inclusions. -/
structure IsRecollementWith (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u}))
    (L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})) : Prop where
  /-- The quasicategory is a recollement of the two full subcategories. -/
  isRecollement : IsRecollement C P₀ P₁
  /-- The functor `L₀` is left adjoint to the inclusion. -/
  isLeftAdjoint_left : IsQuasicategoryLeftAdjoint L₀ (fullSubcategory C P₀).ι
  /-- The functor `L₁` is left adjoint to the inclusion. -/
  isLeftAdjoint_right : IsQuasicategoryLeftAdjoint L₁ (fullSubcategory C P₁).ι

variable {L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})} {L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})}

omit [C.Quasicategory] in
/-- Left adjoints of the inclusions that satisfy the conditions of a recollement define one. -/
theorem IsRecollementWitness.isRecollementWith (h : IsRecollementWitness P₀ P₁ L₀ L₁)
    (hC : AdmitsFiniteLimits C) (hP₀ : P₀.IsClosedUnderIsomorphisms)
    (hP₁ : P₁.IsClosedUnderIsomorphisms)
    (h₀ : IsQuasicategoryLeftAdjoint L₀ (fullSubcategory C P₀).ι)
    (h₁ : IsQuasicategoryLeftAdjoint L₁ (fullSubcategory C P₁).ι) : IsRecollementWith L₀ L₁ :=
  ⟨⟨hC, ⟨hP₀, hP₁⟩, L₀, L₁, ⟨h₀, h₁⟩, h⟩, h₀, h₁⟩

omit [C.Quasicategory] in
/-- A recollement has left adjoints of the two inclusions. -/
theorem IsRecollement.exists_isRecollementWith (h : IsRecollement C P₀ P₁) :
    ∃ (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})) (L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})),
      IsRecollementWith L₀ L₁ :=
  have ⟨_, _, L₀, L₁, h', _⟩ := h
  ⟨L₀, L₁, h, h'.1, h'.2⟩

namespace IsRecollementWith

omit [C.Quasicategory] in
/-- The quasicategory has finite limits. -/
theorem admitsFiniteLimits (h : IsRecollementWith L₀ L₁) : AdmitsFiniteLimits C :=
  h.isRecollement.1

omit [C.Quasicategory] in
/-- The class `P₀` is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_left (h : IsRecollementWith L₀ L₁) :
    P₀.IsClosedUnderIsomorphisms :=
  h.isRecollement.2.1.1

omit [C.Quasicategory] in
/-- The class `P₁` is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_right (h : IsRecollementWith L₀ L₁) :
    P₁.IsClosedUnderIsomorphisms :=
  h.isRecollement.2.1.2

/-- The given left adjoints satisfy the conditions of a recollement. -/
theorem isRecollementWitness (h : IsRecollementWith L₀ L₁) : IsRecollementWitness P₀ P₁ L₀ L₁ :=
  h.isRecollement.witness h.isLeftAdjoint_left h.isLeftAdjoint_right

/-- The functor `L₀` preserves finite limits. -/
theorem preservesFiniteLimits_left (h : IsRecollementWith L₀ L₁) : PreservesFiniteLimits L₀ :=
  h.isRecollementWitness.1.1

/-- The functor `L₁` preserves finite limits. -/
theorem preservesFiniteLimits_right (h : IsRecollementWith L₀ L₁) : PreservesFiniteLimits L₁ :=
  h.isRecollementWitness.1.2

/-- The functor `L₁` carries the objects of `P₀` to final objects. -/
theorem isFinal_of_prop (h : IsRecollementWith L₀ L₁) (x : C _⦋0⦌)
    (hx : P₀ (SSet.HomotopyCategory.mk x)) :
    IsFinal C ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x) :=
  h.isRecollementWitness.2.1 x hx

/-- An edge is an equivalence if `L₀` and `L₁` carry it to equivalences. -/
theorem isEquivalenceEdge_of_comp (h : IsRecollementWith L₀ L₁) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (h₀ : IsEquivalenceEdge (f ≫ L₀)) (h₁ : IsEquivalenceEdge (f ≫ L₁)) : IsEquivalenceEdge f :=
  h.isRecollementWitness.2.2 f h₀ h₁

omit [C.Quasicategory] in
/-- A recollement has pullbacks. -/
theorem admitsPullbacks (h : IsRecollementWith L₀ L₁) : AdmitsPullbacks C := by
  have : (Λ[2, 2] : SSet.{u}).Finite := SSet.finite_of_mono (SSet.horn.{u} 2 2).ι
  exact fun p ↦ (admitsFiniteLimits_iff_exists_isLimitDiagram C).1 h.admitsFiniteLimits _ p

/-- The functor `L₀` of a recollement preserves pullback squares. -/
theorem isPullbackSquare_comp_left (h : IsRecollementWith L₀ L₁)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ) : IsPullbackSquare (σ ≫ L₀) := by
  have : (Λ[2, 2] : SSet.{u}).Finite := SSet.finite_of_mono (SSet.horn.{u} 2 2).ι
  exact (congrArg IsLimitDiagram (Category.assoc _ _ _)).mp
    (h.preservesFiniteLimits_left Λ[2, 2] _ hσ)

/-- The functor `L₁` of a recollement preserves pullback squares. -/
theorem isPullbackSquare_comp_right (h : IsRecollementWith L₀ L₁)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ) : IsPullbackSquare (σ ≫ L₁) := by
  have : (Λ[2, 2] : SSet.{u}).Finite := SSet.finite_of_mono (SSet.horn.{u} 2 2).ι
  exact (congrArg IsLimitDiagram (Category.assoc _ _ _)).mp
    (h.preservesFiniteLimits_right Λ[2, 2] _ hσ)

/-- If the functor `L₁` carries both ends of an edge to final objects, then it carries the edge to
an equivalence. -/
theorem isEquivalenceEdge_comp_right_of_isFinal (_ : IsRecollementWith L₀ L₁)
    {x y : C _⦋0⦌} (e : SSet.Edge x y)
    (hx : IsFinal C ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x))
    (hy : IsFinal C ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) y)) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge ≫ L₁) := by
  rw [← isEquivalenceEdge_comp_iff_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι P₁),
    Category.assoc,
    ← Quasicategories.yonedaEquiv_symm_edge_map,
    Quasicategories.Represents.isEquivalenceEdge_iff ⟨_, rfl, rfl⟩]
  exact Limits.isIso_of_isTerminal
    ((SimplicialMap.isHFinal_iff_isFinal _).2 hx).isTerminal_homotopyCategory.some
    ((SimplicialMap.isHFinal_iff_isFinal _).2 hy).isTerminal_homotopyCategory.some _

/-- Let `u` be a unit of the adjunction of `L₀`. If `L₁` carries `x` to a final object, then the
component of `u` at `x` is an equivalence. -/
theorem isEquivalenceEdge_homEdge_of_isFinal (h : IsRecollementWith L₀ L₁)
    {u : AdjunctionUnitTransformation L₀ (fullSubcategory C P₀).ι} (hu : u.IsUnit) {x : C _⦋0⦌}
    (hx : IsFinal C ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x)) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (homEdge u x).edge) :=
  have := h.isClosedUnderIsomorphisms_left
  h.isEquivalenceEdge_of_comp _ (Localization.isEquivalenceEdge_homEdge_comp_of_isUnit hu x)
    (h.isEquivalenceEdge_comp_right_of_isFinal _ hx
      (h.isFinal_of_prop _ (Quasicategory.prop_fullSubcategory (L₀.app _ x))))

/-- An object belongs to `P₀` if and only if `L₁` carries it to a final object. -/
theorem prop_left_iff (h : IsRecollementWith L₀ L₁) (x : C _⦋0⦌) :
    P₀ (SSet.HomotopyCategory.mk x) ↔
      IsFinal C ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x) := by
  refine ⟨h.isFinal_of_prop x, fun hx ↦ ?_⟩
  have := h.isClosedUnderIsomorphisms_left
  obtain ⟨u, hu⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.isLeftAdjoint_left
  have : IsIso (homMk (homEdge u x)) := (Quasicategories.Represents.isEquivalenceEdge_iff
    ⟨_, rfl, rfl⟩).1 (h.isEquivalenceEdge_homEdge_of_isFinal hu hx)
  exact P₀.prop_of_iso (asIso (homMk (homEdge u x))).symm
    (Quasicategory.prop_fullSubcategory (L₀.app _ x))

end IsRecollementWith

end HigherAlgebra.Recollements
