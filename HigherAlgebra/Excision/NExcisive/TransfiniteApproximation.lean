module

public import HigherAlgebra.Excision.NExcisive.ApproximationStep
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfiniteDiagrams
import HigherToposTheory.Chapter5.ColimitPreservingFunctorPresentability
import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import all HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlus

/-!
# Transfinite towers of excisive approximation steps

For the postcomposition problem of [HA 7.3.1.14](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1286),
iterate the join-cube approximation step along any small ordinal. At each nonzero limit ordinal,
take the pointwise colimit of the preceding stages. A functor preserving small filtered colimits
preserves all these limit stages. Consequently, to test the postcomposed comparison against an
object of the target functor category, it suffices to test the postcomposed successor edges.

In particular every cube-excisive functor inverts the original comparison. Whether the last stage
is itself cube-excisive is a separate question.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.ColimitPreservingFunctorPresentability
  (admitsSmallColimits_functorCategory isColimitDiagram_functorCategory_iff)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open HigherToposTheory.LocalEquivalences (IsStronglySaturated representedEdge)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {S : Type (u + 1)} {A C D : SSet.{u + 1}} {α : Ordinal.{u}}
  {J : nerve (Set S) ⟶ (ihom A).obj A}

/-- A tower of approximation steps, with pointwise colimits at nonzero limit ordinals. -/
structure IsTransfiniteApproximationTower (J : nerve (Set S) ⟶ (ihom A).obj A)
    (X : nerve (Set.Iic α) ⟶ (ihom A).obj C) : Prop where
  step (β : Ordinal.{u}) (hβ : β < α) :
    IsApproximationStep J ((functionSpaceVertexEquiv A C).symm
      (X.app (op ⦋0⦌) (nerveIicVertex α ⟨β, hβ.le⟩)))
      (nerveIicEdge (α := α) (β := ⟨β, hβ.le⟩)
        (γ := ⟨Order.succ β, Order.succ_le_of_lt hβ⟩) (Order.le_succ β) ≫ X)
  limit (γ : Ordinal.{u}) (hγ : γ ≤ α) (hl : Order.IsSuccLimit γ) (a : A _⦋0⦌) :
    IsColimitDiagram (K := nerve (Set.Iio γ))
      (((nerveIicRightConeIso γ).hom ≫ nerveIicInclusion hγ ≫ X) ≫ evalAtVertex a C)

/-- Every functor starts a tower of any prescribed small ordinal length. -/
theorem IsJoinCube.exists_isTransfiniteApproximationTower [Finite S] [C.Quasicategory]
    (hJ : IsJoinCube J) (hC : AdmitsFiniteLimits C) (hc : AdmitsSmallColimits.{u, u + 1} C)
    (α : Ordinal.{u}) (F : A ⟶ C) :
    ∃ X : nerve (Set.Iic α) ⟶ (ihom A).obj C, IsTransfiniteApproximationTower J X ∧
      X.app (op ⦋0⦌) (nerveIicVertex α ⊥) = functionSpaceVertexEquiv A C F := by
  let : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h (x : ((ihom A).obj C) _⦋0⦌) : ∃ θ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom A).obj C,
      edgeSource θ = x ∧ IsApproximationStep J ((functionSpaceVertexEquiv A C).symm x) θ := by
    obtain ⟨_, θ, ha, hs⟩ := hJ.exists_isApproximationStep hC ((functionSpaceVertexEquiv A C).symm x)
    rw [Equiv.apply_symm_apply] at ha
    exact ⟨θ, ha.1, hs⟩
  choose θ hθ hs using h
  obtain ⟨X, h₀, hstep, hlim⟩ := exists_transfiniteDiagram (admitsSmallColimits_functorCategory A hc)
    α (functionSpaceVertexEquiv A C F) fun _ _ x ↦ ⟨θ x, hθ x⟩
  refine ⟨X, ⟨fun β hβ ↦ ?_, fun γ hγ hl ↦ ?_⟩, h₀⟩
  · rw [hstep β hβ]
    exact hs _
  · let : FunctorToTypes.Small.{u} (nerve (Set.Iio γ)) := small_nerve_Iio γ
    exact (isColimitDiagram_functorCategory_iff (K := nerve (Set.Iio γ)) hc _).1 (hlim γ hγ hl)

variable {X : nerve (Set.Iic α) ⟶ (ihom A).obj C}

/-- A strongly saturated class containing the postcomposed successor edges also contains the
postcomposed comparison, provided postcomposition preserves small filtered colimits. -/
theorem IsTransfiniteApproximationTower.mem_postcomp_of_isStronglySaturated [D.Quasicategory]
    (h : IsTransfiniteApproximationTower J X) (hD : AdmitsSmallColimits.{u, u + 1} D)
    {f : C ⟶ D} (hf : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K], IsFiltered K →
      ∀ q : simplicialRightCone K ⟶ C, IsColimitDiagram q → IsColimitDiagram (q ≫ f))
    {W : Set ((Δ[1] : SSet.{u + 1}) ⟶ (ihom A).obj D)} (hW : IsStronglySaturated.{u + 1, u} W)
    (hs : ∀ (β : Ordinal.{u}) (hβ : β < α),
      (nerveIicEdge (α := α) (β := ⟨β, hβ.le⟩)
        (γ := ⟨Order.succ β, Order.succ_le_of_lt hβ⟩) (Order.le_succ β) ≫ X) ≫ (ihom A).map f ∈ W) :
    (nerveIicEdge (α := α) (β := ⊥) (γ := ⊤) bot_le ≫ X) ≫ (ihom A).map f ∈ W := by
  let : ((ihom A).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [Category.assoc]
  refine transfiniteDiagram_edge_mem_of_isStronglySaturated
    (admitsSmallColimits_functorCategory A hD) hW (X ≫ (ihom A).map f) ?_ ?_
  · intro β hβ
    rw [← Category.assoc]
    exact hs β hβ
  · intro γ hγ hl
    let : FunctorToTypes.Small.{u} (nerve (Set.Iio γ)) := small_nerve_Iio γ
    refine (isColimitDiagram_functorCategory_iff (K := nerve (Set.Iio γ)) hD _).2 fun a ↦ ?_
    have hc := hf _ (isFiltered_nerve_Iio (pos_iff_ne_zero.2 hl.ne_bot)) _ (h.limit γ hγ hl a)
    let i := (nerveIicRightConeIso γ).hom
    have e : (i ≫ nerveIicInclusion hγ ≫ X ≫ (ihom A).map f) ≫ evalAtVertex a D =
        ((i ≫ nerveIicInclusion hγ ≫ X) ≫ evalAtVertex a C) ≫ f := by
      simp only [Category.assoc, ihom_map_comp_evalAtVertex]
    exact (congrArg (IsColimitDiagram (K := nerve (Set.Iio γ))) e).mpr hc

/-- A test object in the target functor category inverts the postcomposed comparison if it
inverts each postcomposed successor edge. -/
theorem IsTransfiniteApproximationTower.isEquivalenceEdge_representedEdge_postcomp [D.Quasicategory]
    (h : IsTransfiniteApproximationTower J X) (hD : AdmitsSmallColimits.{u, u + 1} D)
    {f : C ⟶ D} (hf : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K], IsFiltered K →
      ∀ q : simplicialRightCone K ⟶ C, IsColimitDiagram q → IsColimitDiagram (q ≫ f))
    {z : ((ihom A).obj D) _⦋0⦌} (hs : ∀ (β : Ordinal.{u}) (hβ : β < α),
      IsEquivalenceEdge (representedEdge z ((nerveIicEdge (α := α) (β := ⟨β, hβ.le⟩)
        (γ := ⟨Order.succ β, Order.succ_le_of_lt hβ⟩) (Order.le_succ β) ≫ X) ≫ (ihom A).map f))) :
    IsEquivalenceEdge (representedEdge z
      ((nerveIicEdge (α := α) (β := ⊥) (γ := ⊤) bot_le ≫ X) ≫ (ihom A).map f)) := by
  let : ((ihom A).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact h.mem_postcomp_of_isStronglySaturated hD hf
    (SmallSetLocality.isStronglySaturated_representedEquivalences
      (admitsSmallColimits_functorCategory A hD) z) hs

/-- Every cube-excisive test functor inverts the comparison from the first stage to the last. -/
theorem IsTransfiniteApproximationTower.isEquivalenceEdge_representedEdge [Finite S]
    [A.Quasicategory] [C.Quasicategory] (h : IsTransfiniteApproximationTower J X)
    (hJ : IsJoinCube J) (hC : AdmitsFiniteLimits C) (hc : AdmitsSmallColimits.{u, u + 1} C)
    {G : A ⟶ C} (hG : IsCubeExcisive S G) :
    IsEquivalenceEdge (representedEdge (functionSpaceVertexEquiv A C G)
      (nerveIicEdge (α := α) (β := ⊥) (γ := ⊤) bot_le ≫ X)) := by
  have h' := h.isEquivalenceEdge_representedEdge_postcomp hc (f := 𝟙 C) (fun _ _ _ _ hq ↦ hq)
    (z := functionSpaceVertexEquiv A C G) fun β hβ ↦ by
      rw [(ihom A).map_id, Category.comp_id]
      exact (h.step β hβ).isEquivalenceEdge_representedEdge hJ hC hG
  rwa [(ihom A).map_id, Category.comp_id] at h'

end HigherAlgebra.Excision
