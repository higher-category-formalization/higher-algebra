module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Quasicategory.Cylinders
import HigherAlgebra.Recollements.Basic
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.LeftKanExtensionComparison
import HigherToposTheory.Chapter6.LocalizationIntersection

/-!
# Families of localization morphisms

Let `L` be a reflection of a quasicategory `C` onto the full subcategory on a class `P` of objects,
and let `η` be its unit. The component of `η` at `x` is the initial arrow from `x` to an object of
`P`. If `L` inverts an arrow `x ⟶ y` and `y` belongs to `P`, then the arrow agrees with the
component of `η` at `x` up to equivalence. Here this is proved for families of arrows, that is, for
cylinders `K ⊗ Δ[1] ⟶ C`. The homotopy comes from the naturality squares of `η` along the arrows of
the family.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

private theorem hom_ext_elements {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : X.obj d), f.app d x = g.app d x) : f = g :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ (h d)

/-- The map `(k, s, r) ↦ min s r`. -/
private def collar (K : SSet.{u}) : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) :=
  lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ intervalMin

variable {K C : SSet.{u}}

private theorem ι₀_collar : SSet.ι₀ ≫ lift (fst _ _) (collar K) = SSet.ι₀ := by
  refine hom_ext_elements fun d z ↦ Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
  change min (SSet.stdSimplex.asOrderHom z.2 i) 0 = 0
  exact min_eq_right (Fin.zero_le _)

private theorem ι₁_collar : SSet.ι₁ ≫ lift (fst _ _) (collar K) = lift (𝟙 _) (snd _ _) := by
  refine hom_ext_elements fun d z ↦ Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
  change min (SSet.stdSimplex.asOrderHom z.2 i) 1 = SSet.stdSimplex.asOrderHom z.2 i
  exact min_eq_left (Fin.le_last _)

/-- The map `(k, s, r) ↦ (k, min s r, s)`. -/
private def sweep (K : SSet.{u}) :
    (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (collar K)) (fst _ _ ≫ snd _ _)

private theorem ι₀_sweep : SSet.ι₀ ≫ sweep K = SSet.ι₀ ▷ (Δ[1] : SSet.{u}) := by
  refine hom_ext_elements fun d z ↦ Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)) rfl
  change min (SSet.stdSimplex.asOrderHom z.2 i) 0 = 0
  exact min_eq_right (Fin.zero_le _)

private theorem ι₁_sweep : SSet.ι₁ ≫ sweep K = lift (𝟙 _) (snd _ _) := by
  refine hom_ext_elements fun d z ↦ Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)) rfl
  change min (SSet.stdSimplex.asOrderHom z.2 i) 1 = SSet.stdSimplex.asOrderHom z.2 i
  exact min_eq_left (Fin.le_last _)

private theorem intervalEdge_collar_zero (k : K _⦋0⦌) :
    intervalEdge ((SSet.ι₀ : K ⟶ _).app (op ⦋0⦌) k) ≫
      lift (fst _ _) (collar K) = SSet.const
        ((SSet.ι₀ : K ⊗ (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌)
          ((SSet.ι₀ : K ⟶ _).app (op ⦋0⦌) k)) := by
  refine hom_ext_elements fun d z ↦ Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
  exact min_eq_left (Fin.zero_le (SSet.stdSimplex.asOrderHom z i))

private theorem intervalEdge_collar_one (k : K _⦋0⦌) :
    intervalEdge ((SSet.ι₁ : K ⟶ _).app (op ⦋0⦌) k) ≫
      lift (fst _ _) (collar K) =
        intervalEdge ((SSet.ι₁ : K ⟶ _).app (op ⦋0⦌) k) := by
  refine hom_ext_elements fun d z ↦ Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
  exact min_eq_right (Fin.le_last (SSet.stdSimplex.asOrderHom z i))

private theorem intervalEdge_sweep_zero (k : K _⦋0⦌) :
    intervalEdge ((SSet.ι₀ : K ⟶ _).app (op ⦋0⦌) k) ≫
      sweep K = SSet.const
        ((SSet.ι₀ : K ⊗ (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋0⦌)
          ((SSet.ι₀ : K ⟶ _).app (op ⦋0⦌) k)) := by
  refine hom_ext_elements fun d z ↦ Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)) rfl
  exact min_eq_left (Fin.zero_le (SSet.stdSimplex.asOrderHom z i))

private theorem intervalEdge_sweep_one (k : K _⦋0⦌) :
    intervalEdge ((SSet.ι₁ : K ⟶ _).app (op ⦋0⦌) k) ≫
      sweep K = intervalEdge k ≫ SSet.ι₁ := by
  refine hom_ext_elements fun d z ↦ Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)) rfl
  exact min_eq_right (Fin.le_last (SSet.stdSimplex.asOrderHom z i))

variable [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
  {L : C ⟶ (fullSubcategory C P : SSet.{u})}

/-- Let `η` be the unit of a reflection `L` onto the full subcategory on `P`. A family `τ` of arrows
whose targets have the property `P` and that `L` inverts is homotopic to the family of the
components of `η` at the sources of `τ`. -/
theorem areHomotopic_whiskerRight_comp_unit
    {η : AdjunctionUnitTransformation L (fullSubcategory C P).ι}
    (hη : η.IsUnit) (τ : K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (h₁ : ∀ k, P (mk ((SSet.ι₁ ≫ τ).app (op ⦋0⦌) k)))
    (h : ∀ k, IsEquivalenceEdge (intervalEdge k ≫ τ ≫ L)) :
    AreHomotopic τ ((SSet.ι₀ ≫ τ) ▷ (Δ[1] : SSet.{u}) ≫ η.h) := by
  let B : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ C := τ ▷ (Δ[1] : SSet.{u}) ≫ η.h
  have a₁ : AreHomotopic τ (lift (𝟙 _) (snd _ _) ≫ B) := by
    have := LeftKanExtensionComparison.areHomotopic_of_forall_isIsoAt
      (H := lift (fst _ _) (collar K) ≫ B)
      (Quasicategory.forall_vertex_cylinder
        (p := fun v ↦ IsEquivalenceEdge (intervalEdge v ≫ lift (fst _ _) (collar K) ≫ B))
        (fun k ↦ ?_) fun k ↦ ?_)
    · have e : SSet.ι₀ ≫ lift (fst _ _) (collar K) ≫ B = τ := by
        rw [← Category.assoc, ι₀_collar]
        exact congrArg (τ ≫ ·) η.h₀
      rwa [e, ← Category.assoc, ι₁_collar] at this
    · rw [← Category.assoc, intervalEdge_collar_zero]
      exact (congrArg IsEquivalenceEdge (SSet.const_comp _ B)).mpr (isEquivalenceEdge_const _)
    · rw [← Category.assoc, intervalEdge_collar_one]
      have := ((isUnit_iff_forall_isLocalizationMorphism η).1 hη _).isIso_homMk_of_mem (h₁ k)
      rw [← Category.assoc, SplitUniverseQuillen.intervalEdge_map]
      exact (isEquivalenceEdge_iff_homEdge η _).2 this
  have a₂ : AreHomotopic ((SSet.ι₀ ≫ τ) ▷ (Δ[1] : SSet.{u}) ≫ η.h)
      (lift (𝟙 _) (snd _ _) ≫ B) := by
    have := LeftKanExtensionComparison.areHomotopic_of_forall_isIsoAt (H := sweep K ≫ B)
      (Quasicategory.forall_vertex_cylinder
        (p := fun v ↦ IsEquivalenceEdge (intervalEdge v ≫ sweep K ≫ B)) (fun k ↦ ?_) fun k ↦ ?_)
    · have e₀ : SSet.ι₀ ≫ sweep K ≫ B = (SSet.ι₀ ≫ τ) ▷ (Δ[1] : SSet.{u}) ≫ η.h := by
        rw [← Category.assoc, ι₀_sweep, ← Category.assoc, ← comp_whiskerRight]
      have e₁ : SSet.ι₁ ≫ sweep K ≫ B = lift (𝟙 _) (snd _ _) ≫ B := by
        rw [← Category.assoc, ι₁_sweep]
      rwa [e₀, e₁] at this
    · rw [← Category.assoc, intervalEdge_sweep_zero]
      exact (congrArg IsEquivalenceEdge (SSet.const_comp _ B)).mpr (isEquivalenceEdge_const _)
    · rw [← Category.assoc, intervalEdge_sweep_one]
      have e : (intervalEdge k ≫ SSet.ι₁) ≫ B =
          (intervalEdge k ≫ τ ≫ L) ≫ (fullSubcategory C P).ι := by
        simp only [Category.assoc]
        exact congrArg (intervalEdge k ≫ ·) (congrArg (τ ≫ ·) η.h₁)
      rw [e, Recollements.isEquivalenceEdge_comp_iff_of_isFullyFaithful
        (isFullyFaithful_fullSubcategory_ι _)]
      exact h k
  exact a₁.trans a₂.symm

end HigherAlgebra.Localization
