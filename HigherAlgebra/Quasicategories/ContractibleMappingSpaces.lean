module

public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter6.InfinityConnectiveLifting
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Contractible mapping spaces from the homotopy category

Let `P` be a class of objects of a quasicategory with finite limits that is stable under finite
limits. If there is exactly one map in the homotopy category from an object `a` to each object of
`P`, then the mapping spaces from `a` to the objects of `P` are contractible.

A sphere in the mapping space from `a` to `w` is a map from `a` to the cotensor of `w` with the
sphere, and it can be filled if this map factors through the constant spheres `w ⟶ w ^ ∂Δ[n]`. The
cotensor is a finite limit, so it is in `P`, and all maps from `a` to it are equal.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (leftMappingSpace leftMappingSpaceHomEquiv)
open SSet.HomotopyCategory (mk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategories

variable {C : SSet.{u}} [C.Quasicategory]

/-- If a class `P` of objects is stable under finite limits and there is exactly one map in the
homotopy category from `a` to each object of `P`, then the mapping spaces from `a` to the objects
of `P` are contractible. -/
theorem isWeaklyContractible_leftMappingSpace_of_isStableUnderFiniteLimits
    (hC : ∀ {K : SSet.{u}} [K.Finite] (p : K ⟶ C), ∃ c, IsInfinityLimit p c)
    {P : ObjectProperty C.HomotopyCategory} (hP : IsStableUnderFiniteLimits P) {a : C _⦋0⦌}
    (h : ∀ w : C _⦋0⦌, P (mk w) → Nonempty (Unique (mk a ⟶ mk w))) {w : C _⦋0⦌} (hw : P (mk w)) :
    IsWeaklyContractible (leftMappingSpace a w) := by
  have := LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex a w
  rw [← trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex,
    trivialKanFibrations_eq_rlp_monomorphisms, SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f f'} _ ↦ ?_⟩
  suffices ∃ φ : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace a w, (SSet.boundary n).ι ≫ φ = f by
    obtain ⟨φ, hφ⟩ := this
    exact ⟨⟨φ, hφ, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have hfin := SSet.finite_of_mono (SSet.boundary.{u} n).ι
  obtain ⟨c, hc⟩ := hC (SSet.const w : (∂Δ[n] : SSet.{u}) ⟶ C)
  rw [isInfinityLimit_iff_isLimitDiagram] at hc
  obtain ⟨κ, hκ⟩ := hc.exists_isConstantConeMorphism
    (simplicialOvercategoryVertexEquiv _ c).property
  set q := (simplicialOvercategoryVertexEquiv _ c).val with hq
  have hK := (simplicialOvercategoryVertexEquiv _ c).property
  -- The apex of the limit cone, a cotensor of `w` with a sphere, is in `P`.
  have hPq := @hP _ hfin q hc fun k ↦ by
    have := congrArg (fun f ↦ f.app (op ⦋0⦌) k) hK
    exact (congrArg (fun x ↦ P (mk x)) (this.trans (const_app_zero_vertex _ _))).mpr hw
  obtain ⟨uw⟩ := h w hw
  obtain ⟨uq⟩ := h _ hPq
  let e := leftMappingSpaceHomEquiv (∂Δ[n] : SSet.{u}) a w
  have hid : IsRightFibration (𝟙 C) := fun _ _ _ ↦ inferInstance
  obtain ⟨G, hG, hG'⟩ := hκ.exists_cone_extension hid (SSet.boundary n).ι hc (e f).val
    (e f).property.2 (a := a) ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (e f).property.1)
    fun g ↦ ⟨uw.default, uq.instSubsingleton.elim _ _⟩
  refine ⟨(leftMappingSpaceHomEquiv _ _ _).symm ⟨G, ?_, hG⟩, ?_⟩
  · refine Eq.trans ?_ (e f).property.1
    refine Eq.trans ?_ (congrArg (simplicialJoinInl _ _ ≫ ·) hG')
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ G) ((Category.id_comp _).symm.trans
      (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) (SSet.boundary n).ι).symm)
  · apply e.injective
    apply Subtype.ext
    refine (LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv_naturality _ _ _ _).trans ?_
    rw [Equiv.apply_symm_apply]
    exact hG'

end HigherAlgebra.Quasicategories
