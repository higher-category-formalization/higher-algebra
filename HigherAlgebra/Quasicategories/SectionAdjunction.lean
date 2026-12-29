module

public import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Sections which are left adjoints

Let `g : D ⟶ C` be a map of quasicategories with a section `f : C ⟶ D`. Then `f` is left adjoint to
`g` if, for all `x` and `y`, the map `g` is an equivalence from the mapping space of `f x` and `y`
to the mapping space of `x` and `g y`. The unit of the adjunction is constant.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

private theorem isIso_homotopyHomMap {f : C ⟶ D} {x y : C _⦋0⦌} (h : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y)) :
    IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  have : IsIso (toSimplicialGeometricHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y)) :=
    Localization.inverts toSimplicialGeometricHomotopyCategory
      simplicialGeometricWeakEquivalences _
        (simplicialGeometricWeakEquivalences_of_homotopyInverse h)
  rw [← isIso_comp_left_iff (rightMappingSpaceHomotopyIso x y).hom,
    ← rightMappingSpaceHomotopyIso_naturality]
  infer_instance

/-- The constant transformation from the identity to a composite which is the identity. -/
private noncomputable def constantUnit {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (h : f ≫ g = 𝟙 C) : AdjunctionUnitTransformation f g where
  h := CartesianMonoidalCategory.fst C Δ[1]
  h₀ := by simp
  h₁ := by simp [h]

omit [C.Quasicategory] [D.Quasicategory] in
private theorem constantUnit_component {f : C ⟶ D} {g : D ⟶ C} (h : f ≫ g = 𝟙 C) (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm ((constantUnit h).component x).edge = SSet.const x := by
  rw [AdjunctionUnitTransformation.component_yoneda]
  exact CartesianMonoidalCategory.lift_fst _ _

/-- Precomposition with a constant edge is invertible. -/
private theorem isIso_precompose_of_const {x y z : C _⦋0⦌} (e : Edge x y)
    (he : SSet.yonedaEquiv.symm e.edge = SSet.const x) :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
      (SimplicialMap.homotopyEnrichmentVertex C z)) := by
  -- The constant transformation of the identity is a unit.
  let η := constantUnit (Category.comp_id (𝟙 C))
  have hη : η.IsUnit := η.isUnit_of_strict (Category.comp_id _) rfl rfl
  have h := η.isUnit_iff_isIso_geometricHomMap.1 hη x z
  rw [η.geometricHomMap_eq] at h
  have := isIso_homotopyHomMap (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso (𝟙 C)
    ((𝟙 C : C ⟶ C).app (op ⦋0⦌) x) z)
  have h := (isIso_comp_left_iff _ _).1 h
  obtain rfl : y = x := by
    have h₁ : e.edge = (Edge.id x).edge := by
      rw [SSet.yonedaEquiv.symm_apply_eq.1 he, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      rfl
    rw [← e.tgt_eq, h₁, (Edge.id x).tgt_eq]
  have hc : η.component y = e := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [he, constantUnit_component]
  exact hc ▸ h

/-- A section `f` of `g` is left adjoint to `g` if `g` is an equivalence on the mapping spaces from
the objects `f x` to all objects. -/
theorem isQuasicategoryLeftAdjoint_of_section {f : C ⟶ D} {g : D ⟶ C} (h : f ≫ g = 𝟙 C)
    (hg : ∀ x y, HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap g (f.app (op ⦋0⦌) x) y)) :
    IsQuasicategoryLeftAdjoint f g := by
  let η := constantUnit h
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).2
    ⟨η, η.isUnit_iff_isIso_geometricHomMap.2 fun x y => ?_⟩
  rw [η.geometricHomMap_eq]
  have := isIso_homotopyHomMap (hg x y)
  have := isIso_precompose_of_const (z := g.app (op ⦋0⦌) y) (η.component x)
    (constantUnit_component h x)
  infer_instance

end HigherAlgebra.Quasicategories
