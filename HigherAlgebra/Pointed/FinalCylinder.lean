module

public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.LimitConeMorphisms
import HigherToposTheory.Chapter5.AdjointFunctorCategories.FixedSourceIdentity
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.PresheafToposCotensors
import LeanFormalizations.Quasicategories.CoherentZeroTriangles
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Pointedness and cylinders with final source

In the proof of Higher Algebra, Proposition 2.3.1.9, the lower end of a
cylinder takes values among final objects. We first treat a specified
constant lower end, then show how to replace a varying one by a constant.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Quasicategories (edge_app_zero edge_app_one)
open HigherToposTheory
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}

-- A section sends x to an initial object of the fixed-source category.
-- Indeed, an edge from the initial identity to its image lies over an
-- endomorphism of the final x, so the left fibration detects its invertibility.
private theorem initial_of_section (hx : IsFinal C x)
    (s : C ⟶ fixedSourceArrows x) (hs : s ≫ fixedSourceArrowsTarget x = 𝟙 C) :
    IsInitial C x := by
  let p := fixedSourceArrowsTarget x
  have hp := leftFibrations_fixedSourceArrowsTarget x
  let : InnerFibration p := (innerFibration_iff _).2 (leftFibrations_le_innerFibrations _ hp)
  let : (fixedSourceArrows x).Quasicategory := quasicategory_of_innerFibration p
  have hi := isInitial_fixedSourceIdentityVertex x
  obtain ⟨a, ha, hb⟩ := hi.exists_hom (s.app (op ⦋0⦌) x)
  let e : Edge (fixedSourceIdentityVertex x) (s.app (op ⦋0⦌) x) := ⟨a, ha, hb⟩
  have h₀ : p.app (op ⦋0⦌) (fixedSourceIdentityVertex x) = x := by
    have h := fixedSourceArrowsHomEquiv_target x (SSet.yonedaEquiv.symm
      (fixedSourceIdentityVertex x))
    rw [fixedSourceIdentityVertex_cylinder, SSet.comp_const] at h
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv h.symm
  have h₁ : p.app (op ⦋0⦌) (s.app (op ⦋0⦌) x) = x := by
    change (s ≫ fixedSourceArrowsTarget x).app _ x = x
    rw [hs]
    rfl
  have hIso : IsIso (homMk e) := by
    apply isIso_homMk_of_isLeftFibration p ((isLeftFibration_iff_leftFibrations _).2 hp)
    obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
    exact Limits.isIso_of_isTerminal (h₀.symm ▸ t) (h₁.symm ▸ t) _
  have hi' := (SimplicialMap.isHInitial_iff_isInitial _).mp
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (homMk e))).mp
      ((SimplicialMap.isHInitial_iff_isInitial _).mpr hi))
  -- Fill the boundary after applying the section, then project the filler.
  apply isInitial_iff_boundary.mpr
  intro n f hf
  obtain ⟨g, hg⟩ := isInitial_iff_boundary.mp hi' n (f ≫ s) (by
    change s.app _ (f.app _ _) = _
    rw [hf])
  refine ⟨g ≫ fixedSourceArrowsTarget x, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, hs, Category.comp_id]

/-- A final vertex is initial if and only if the identity receives a
natural transformation from the constant functor at this vertex. -/
public theorem isInitial_iff_exists_constCylinder_of_isFinal (hx : IsFinal C x) :
    IsInitial C x ↔ ∃ h : C ⊗ Δ[1] ⟶ C, ι₀ ≫ h = SSet.const x ∧ ι₁ ≫ h = 𝟙 C := by
  constructor
  · intro hi
    let A : C.Subcomplex := ⊥
    have sq : CommSq (Subcomplex.isInitialBot.to _) A.ι (fixedSourceArrowsTarget x) (𝟙 C) :=
      ⟨Subsingleton.elim _ _⟩
    have := rlp_monomorphisms_fixedSourceArrowsTarget_of_isInitial x hi A.ι
      (MorphismProperty.monomorphisms.infer_property A.ι)
    let k := fixedSourceArrowsHomEquiv x sq.lift
    refine ⟨(β_ C (Δ[1] : SSet.{u})).hom ≫ k.val, ?_, ?_⟩
    · rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint]
      exact k.property
    · rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]
      exact (fixedSourceArrowsHomEquiv_target x sq.lift).trans sq.fac_right
  · rintro ⟨h, h₀, h₁⟩
    let k : {f : (Δ[1] : SSet.{u}) ⊗ C ⟶ C // leftCylinderEndpoint 0 C ≫ f = SSet.const x} :=
      ⟨(β_ C (Δ[1] : SSet.{u})).inv ≫ h, by
        rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, Iso.hom_inv_id_assoc, h₀]⟩
    apply initial_of_section hx ((fixedSourceArrowsHomEquiv x).symm k)
    rw [← fixedSourceArrowsHomEquiv_target, Equiv.apply_symm_apply]
    change leftCylinderEndpoint 1 C ≫ (β_ C (Δ[1] : SSet.{u})).inv ≫ h = _
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, Iso.hom_inv_id_assoc, h₁]

/-- A nonempty quasicategory is pointed exactly when its identity admits
a natural transformation from an endofunctor taking only final values. -/
public theorem isPointed_iff_exists_finalCylinder (c : C _⦋0⦌) :
    IsPointed C ↔ ∃ h : C ⊗ Δ[1] ⟶ C, ι₁ ≫ h = 𝟙 C ∧
      ∀ y : C _⦋0⦌, IsFinal C ((ι₀ ≫ h).app (op ⦋0⦌) y) := by
  constructor
  · rintro ⟨z, hi, hf⟩
    obtain ⟨h, h₀, h₁⟩ := (isInitial_iff_exists_constCylinder_of_isFinal hf).mp hi
    refine ⟨h, h₁, fun y => ?_⟩
    rw [h₀]
    simpa using hf
  · rintro ⟨h, h₁, hf⟩
    let z := (ι₀ ≫ h).app (op ⦋0⦌) c
    refine ⟨z, (isInitial_iff_exists_constCylinder_of_isFinal (hf c)).mpr ?_, hf c⟩
    -- The lower functor is final pointwise. Compose a map to it from the
    -- constant z with the given edge of the functor quasicategory.
    have ht : IsFinal ((ihom C).obj C) (functionSpaceVertexEquiv C C (ι₀ ≫ h)) := by
      apply SliceClassification.isFinal_functor_of_pointwise
      intro y
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact hf y
    obtain ⟨a, ha, hb⟩ := ht.exists_hom (functionSpaceVertexEquiv C C (SSet.const z))
    let e : Edge (functionSpaceVertexEquiv C C (SSet.const z))
        (functionSpaceVertexEquiv C C (ι₀ ≫ h)) := ⟨a, ha, hb⟩
    obtain ⟨b, _⟩ := exists_edge_of_homotopyCategory_hom
      (homMk e ≫ homMk (diagramCylinderEdge h rfl h₁))
    let k := uncurry (SSet.yonedaEquiv.symm b.edge)
    have hk (i) := curry_app_vertex k i
    simp only [k, curry_uncurry] at hk
    refine ⟨k, (functionSpaceVertexEquiv C C).injective ?_,
      (functionSpaceVertexEquiv C C).injective ?_⟩
    · exact (hk _).symm.trans (edge_app_zero b)
    · exact (hk _).symm.trans (edge_app_one b)

end HigherAlgebra.Pointed
