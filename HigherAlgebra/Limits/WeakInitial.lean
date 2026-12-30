module

public import HigherToposTheory.Chapter4.FiniteColimits
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.OvercategoryOuterHornExtension
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import LeanFormalizations.Quasicategories.JoinExtensions
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.RTopPullbacks.PresheafFunctor

/-!
# Weakly initial objects in quasicategories with finite limits

A weakly initial vertex with only invertible endomorphisms is initial.
This test also applies in the undercategory of any diagram.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary boundaryFirstVertex)
open scoped Simplicial CategoryTheory.Prod

universe u
namespace HigherAlgebra.Limits

variable {C K : SSet.{u}} [C.Quasicategory]

/-- Undercategories of arbitrary diagrams inherit finite limits. This is the
dual of the existence assertion in HTT Proposition 1.2.13.8. -/
public theorem admitsFiniteLimits_simplicialUndercategory (hC : AdmitsFiniteColimits C.op)
    (p : K ⟶ C) : AdmitsFiniteColimits (simplicialUndercategory p).op := by
  let : C.op.Quasicategory := quasicategory_op
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let : (simplicialUndercategory p).op.Quasicategory := quasicategory_op
  let : (simplicialOvercategory (opFunctor.map p)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  apply (RTopPullbacks.admitsFiniteColimits_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (simplicialUndercategoryOpIso p).hom)).2
  refine (admitsFiniteColimits_iff_exists_isInfinityColimit _).2 fun L _ q ↦ ?_
  obtain ⟨z, hz, -⟩ := exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp _ q
    ((admitsFiniteColimits_iff_exists_isInfinityColimit _).1 hC L _)
  exact ⟨z, hz⟩

/-- Move a limit cone along an edge out of the weakly initial object. -/
private theorem coneWithApex (hC : AdmitsFiniteColimits C.op)
    (x : C _⦋0⦌) (h : ∀ y : C _⦋0⦌, Nonempty (Edge x y)) [K.Finite] (p : K ⟶ C) :
    ∃ a : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr _ _ ≫ a = p ∧ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ a) = x := by
  obtain ⟨c, -⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K p
  obtain ⟨e⟩ := h ((simplicialOvercategoryProjection p).app (op ⦋0⦌) c)
  obtain ⟨d, _, hd, -⟩ :=
    (isRightFibration_simplicialOvercategoryProjection p).isCartesianFibration.exists_cartesian_edge e
  refine ⟨_, (simplicialOvercategoryVertexEquiv p d).property, ?_⟩
  rw [simplicialOvercategoryVertexEquiv_apply_val,
    ← simplicialOvercategoryProjection_homEquiv, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply, hd]

/-- A weakly initial object in a quasicategory with finite limits is initial
if all of its endomorphisms are invertible. -/
public theorem isInitial_of_weaklyInitial (hC : AdmitsFiniteColimits C.op)
    (x : C _⦋0⦌) (h : ∀ y : C _⦋0⦌, Nonempty (Edge x y))
    (he : ∀ e : Edge x x, IsIso (HomotopyCategory.homMk e)) : IsInitial C x := by
  apply isInitial_iff_boundary.2
  intro n
  suffices ∀ p : (∂Δ[0 + n + 1] : SSet.{u}) ⟶ C,
      p.app (op ⦋0⦌) (boundaryFirstVertex (0 + n)) = x →
      ∃ g : Δ[0 + n + 1] ⟶ C, (boundary (0 + n + 1)).ι ≫ g = p by
    rwa [Nat.zero_add n] at this
  intro p hp
  obtain ⟨a, ha, hx⟩ := coneWithApex hC x h p
  -- The first leg is an endomorphism of x. The resulting outer horn fills.
  let a' : LeanFormalizations.Quasicategories.simplicialJoin
      (Δ[0] : SSet.{u}) ∂Δ[0 + n + 1] ⟶ C := a
  let e : Edge x x := Edge.mk (SSet.yonedaEquiv (boundaryConeInitialEdge n ≫ a'))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp,
        ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
        boundaryConeInitialEdge, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
        Category.id_comp]
      exact hx)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp,
        ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
        boundaryConeInitialEdge, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change ((simplicialJoinInr _ _ ≫ a).app _ _) = x
      rw [ha]
      exact hp)
  have hi : Nonempty (Edge.mk' (SSet.yonedaEquiv
      (boundaryConeInitialEdge n ≫ a' ≫ 𝟙 C))).InvStruct := by
    rw [Category.comp_id]
    exact ⟨((isIso_homMk_iff_nonempty_invStruct e).1 (he e)).some.ofEq rfl⟩
  obtain ⟨g, hg⟩ := exists_overcategoryJoin_extension_of_image_initialEquivalence n (𝟙 C)
    (.of_categoricalEquivalences _ (categoricalEquivalences.of_isIso _)) a hi
  refine ⟨simplicialJoinInr _ _ ≫ g, ?_⟩
  rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})),
    Category.assoc, hg, ha]

end HigherAlgebra.Limits
