module

public import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.LocalizedKanMaps
import all HigherToposTheory.Chapter5.IndCompactMappingSpaces
import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence
import LeanFormalizations.Quasicategories.ExInfinityFibrant
import LeanFormalizations.Quasicategories.SubdivisionLastVertexEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Finite representatives of a span in the Kan homotopy category

Move each target into Ex∞, factor the map at a finite stage, and apply the
subdivision adjunction. Repeating this on the new source gives a single
finite model on which both maps are represented strictly.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.FiniteSpaces

private theorem finiteSubdivision (K : SSet.{u}) [K.Finite] : (SSet.sd.obj K).Finite := by
  let F := fun a : K.N => (Δ[a.dim] : SSet.{u})
  let f : ∐ F ⟶ K := Sigma.desc fun a => SSet.yonedaEquiv.symm a.simplex
  have : Epi f := by
    rw [← Subcomplex.range_eq_top_iff, range_eq_iSup_sigma_ι]
    simp only [f, Sigma.ι_comp_desc, Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
    exact N.iSup_subcomplex_eq_top K
  let : SSet.sd.{u}.IsLeftAdjoint := ⟨_, ⟨SSet.sdExAdjunction⟩⟩
  have : (SSet.sd.obj (∐ F)).Finite := by
    apply SSet.finite_of_isColimit (isColimitOfPreserves SSet.sd (coproductIsCoproduct F))
    exact fun j => IndCompactMappingSpaces.finite_sd_stdSimplex j.as.dim
  exact SSet.finite_of_epi (SSet.sd.map f)

-- The mate of an arrow into Ex represents the same localized map when
-- the source is identified by the last vertex and the target by the unit.
private theorem mateEquation {X Y : SSet.{u}} (f : X ⟶ SSet.ex.obj Y) :
    toKanHomotopyCategory.map (sdLastVertex.app X) ≫ toKanHomotopyCategory.map f =
      toKanHomotopyCategory.map ((SSet.sdExAdjunction.homEquiv X Y).symm f) ≫
        toKanHomotopyCategory.map (exUnit.app Y) := by
  let η : Y ⟶ SSet.ex.obj Y := exUnit.app Y
  let ε : SSet.sd.obj (SSet.ex.obj Y) ⟶ Y := SSet.sdExAdjunction.counit.app Y
  have hε : SSet.sd.map η ≫ ε = sdLastVertex.app Y :=
    (SSet.sdExAdjunction.homEquiv_counit _ _ η).symm.trans (exUnit_adjoint Y)
  have h : toKanHomotopyCategory.map (sdLastVertex.app (SSet.ex.obj Y)) =
      toKanHomotopyCategory.map ε ≫ toKanHomotopyCategory.map η := by
    have hi : IsIso (toKanHomotopyCategory.map (SSet.sd.map η)) :=
      (isIso_toKanHomotopyCategory_map_sd_iff η).mpr (isIso_toKanHomotopyCategory_map_exUnit Y)
    apply (cancel_epi (toKanHomotopyCategory.map (SSet.sd.map η))).mp
    rw [← Functor.map_comp, ← Category.assoc, ← Functor.map_comp, hε, ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map (sdLastVertex.naturality η)
  have nat : SSet.sd.map f ≫ sdLastVertex.app _ = sdLastVertex.app X ≫ f :=
    sdLastVertex.naturality f
  rw [← Functor.map_comp, ← nat]
  rw [Functor.map_comp, h, ← Category.assoc, ← Functor.map_comp]
  rw [SSet.sdExAdjunction.homEquiv_counit]

-- Descend through one adjunction at a time, recording the comparison
-- with the original arrow in the Kan homotopy category.
private theorem lowerStage {A B : SSet.{u}} [A.Finite] (n : ℕ)
    (f : A ⟶ (exIterate n).obj B) :
    ∃ (K : SSet.{u}) (_ : K.Finite) (w : K ⟶ A) (g : K ⟶ B),
      simplicialGeometricWeakEquivalences w ∧
      toKanHomotopyCategory.map w ≫ toKanHomotopyCategory.map f ≫
        toKanHomotopyCategory.map ((exInfinityι n).app B) =
      toKanHomotopyCategory.map g ≫ toKanHomotopyCategory.map (exInfinityUnit.app B) := by
  induction n generalizing A with
  | zero =>
    refine ⟨A, inferInstance, 𝟙 A, f, simplicialGeometricWeakEquivalences.of_isIso _, ?_⟩
    erw [toKanHomotopyCategory.map_id, Category.id_comp]
  | succ n ih =>
    let : (SSet.sd.obj A).Finite := finiteSubdivision A
    let g := (SSet.sdExAdjunction.homEquiv A ((exIterate n).obj B)).symm f
    obtain ⟨K, hK, w, k, hw, hk⟩ := ih g
    have hv := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mpr
      (isIso_toKanHomotopyCategory_map_sdLastVertex A)
    refine ⟨K, hK, w ≫ sdLastVertex.app A, k,
      simplicialGeometricWeakEquivalences.comp_mem _ _ hw hv, ?_⟩
    have eq : toKanHomotopyCategory.map (sdLastVertex.app A) ≫ toKanHomotopyCategory.map f =
        toKanHomotopyCategory.map g ≫ toKanHomotopyCategory.map (exUnit.app ((exIterate n).obj B)) :=
      mateEquation (Y := (exIterate n).obj B) f
    erw [Functor.map_comp, Category.assoc, ← Category.assoc _ (toKanHomotopyCategory.map f),
      eq, Category.assoc, ← Functor.map_comp (f := exUnit.app _), exInfinityι_succ]
    exact hk

private theorem finiteRepresentative {A B : SSet.{u}} [A.Finite]
    (φ : toKanHomotopyCategory.obj A ⟶ toKanHomotopyCategory.obj B) :
    ∃ (K : SSet.{u}) (_ : K.Finite) (w : K ⟶ A) (g : K ⟶ B),
      simplicialGeometricWeakEquivalences w ∧
      toKanHomotopyCategory.map w ≫ φ = toKanHomotopyCategory.map g := by
  let : (exInfinity.obj B).KanComplex := kanComplex_exInfinity B
  obtain ⟨f, hf⟩ := surjective_map_into_kan_of_geometric_localization
    (X := A) (Y := exInfinity.obj B) toKanHomotopyCategory
    (φ ≫ toKanHomotopyCategory.map (exInfinityUnit.app B))
  let : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op A)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits (coyoneda.obj (op A))
  let : IsFinitelyPresentable.{0} A :=
    (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize (X := A)).2 inferInstance
  obtain ⟨n, a, ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (exInfinityIsColimit B) f
  change A ⟶ (exIterate n).obj B at a
  change a ≫ (exInfinityι n).app B = f at ha
  obtain ⟨K, hK, w, g, hw, hg⟩ := lowerStage n a
  refine ⟨K, hK, w, g, hw, ?_⟩
  have := isIso_toKanHomotopyCategory_map_exInfinityUnit B
  apply (cancel_mono (toKanHomotopyCategory.map (exInfinityUnit.app B))).mp
  rw [Category.assoc, ← hf, ← ha, Functor.map_comp]
  exact hg

/-- Two arrows in the Kan homotopy category with finite common source
are represented by a strict span after a single finite change of source.
The targets can be arbitrary simplicial sets. -/
public theorem exists_finite_span_approximation {A B C : SSet.{u}} [A.Finite]
    (φ : toKanHomotopyCategory.obj A ⟶ toKanHomotopyCategory.obj B)
    (ψ : toKanHomotopyCategory.obj A ⟶ toKanHomotopyCategory.obj C) :
    ∃ (K : SSet.{u}) (_ : K.Finite) (w : K ⟶ A) (f : K ⟶ B) (g : K ⟶ C),
      simplicialGeometricWeakEquivalences w ∧
      toKanHomotopyCategory.map w ≫ φ = toKanHomotopyCategory.map f ∧
      toKanHomotopyCategory.map w ≫ ψ = toKanHomotopyCategory.map g := by
  obtain ⟨L, _, v, f, hv, hf⟩ := finiteRepresentative φ
  obtain ⟨K, hK, w, g, hw, hg⟩ := finiteRepresentative (toKanHomotopyCategory.map v ≫ ψ)
  refine ⟨K, hK, w ≫ v, w ≫ f, g,
    simplicialGeometricWeakEquivalences.comp_mem _ _ hw hv, ?_, ?_⟩
  · rw [Functor.map_comp, Category.assoc, hf, Functor.map_comp]
  · rwa [Functor.map_comp, Category.assoc]

end HigherAlgebra.FiniteSpaces
