module

public import HigherAlgebra.FinitePointed.InverseImageMaps
public import HigherAlgebra.Nerve.ReflectionHomotopy
public import HigherAlgebra.Operad.InertEdge
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import HigherAlgebra.Operad.InertLiftEdges
import HigherAlgebra.Fibrations.CocartesianCylinders
import HigherAlgebra.Fibrations.EdgeHomotopies
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Inert images for all subsets

Let `p : B ⟶ N(Fin∗)` be an inner fibration with coCartesian lifts of inert maps. An object of the
base change of `p` to the category of finite pointed sets with a chosen subset is an object of `B`
with a subset of its inputs. We choose an inert edge to the part given by the subset. These edges
form a homotopy which is constant on the objects with all inputs chosen.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory HigherAlgebra.Nerve HigherAlgebra.FinitePointed
open HigherAlgebra.FinitePointed.ChosenSubset (allInputs projection IsInverseImageMap)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.FreeAlgebras

noncomputable section

/-- Inert maps with full inverse image give a strict reflection of the finite pointed sets with a
chosen subset onto the finite pointed sets with all elements chosen. -/
private theorem exists_subsetReflection : ∃ R : StrictReflection allInputs.{u},
    ∀ x, IsInert (R.unit x).1 ∧ IsInverseImageMap (R.unit x) := by
  refine exists_strictReflection allInputs ChosenSubset.allInputs_obj_injective
    (fun {x z} u ↦ IsInert u.1 ∧ IsInverseImageMap u) ?_ ?_ ?_
  · intro x
    obtain ⟨N, g, hg, hg'⟩ := ChosenSubset.exists_isInverseImageMap_allInputs x
    exact ⟨N, g, hg, hg'⟩
  · intro N
    refine ⟨fun y ↦ ⟨some y, rfl, fun _ h ↦ h⟩, fun x ↦ ⟨fun _ ↦ ⟨x, Set.mem_univ _, rfl⟩,
      fun _ ↦ Set.mem_univ _⟩⟩
  · rintro x z f ⟨hf, hf'⟩ y
    refine ⟨fun a b hab ↦ ?_, fun g ↦ (hf'.existsUnique_factorization hf g).exists⟩
    exact (hf'.existsUnique_factorization hf (f ≫ allInputs.map b)).unique hab rfl

variable {B : SSet.{u}} (p : B ⟶ FinitePointed.nerve.{u})

/-- The objects of `B` with a chosen subset of their inputs. -/
abbrev subsetCover : SSet.{u} := pullback p (nerveMap projection.{u})

/-- All inputs of an object are chosen. -/
def subsetCoverSection : B ⟶ subsetCover p :=
  pullback.lift (𝟙 B) (p ≫ nerveMap allInputs) (by
    rw [Category.assoc, ChosenSubset.nerveMap_allInputs_projection]; rfl)

/-- The edges of the homotopy given by a strict reflection are the universal morphisms. -/
private theorem reflectionHomotopy_unit (R : StrictReflection allInputs.{u})
    (x : (nerve ChosenSubset.{u}) _⦋0⦌) :
    R.reflectionHomotopy.unit x = nerveEdge (R.unit (x.obj 0)) :=
  SSet.yonedaEquiv.injective ((WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder
    R.unitNatTrans x).trans (Equiv.apply_symm_apply _ _).symm)

/-- Suppose that `p` has coCartesian lifts of inert maps. Then there is a map from the objects of
`B` with a chosen subset of their inputs to `B` which is the target of inert edges to the parts
given by the subsets. It is the identity if all inputs are chosen, and it sends an edge over a
constant edge of `B` to a coCartesian edge. -/
theorem exists_subsetCoverMap [InnerFibration p] (hp : HasInertLifts p) :
    ∃ (R : StrictReflection allInputs.{u}) (g : subsetCover p ⟶ B),
      (∀ x, IsInert (R.unit x).1 ∧ IsInverseImageMap (R.unit x)) ∧
      subsetCoverSection p ≫ g = 𝟙 B ∧ g ≫ p = pullback.snd _ _ ≫ nerveMap R.functor ∧
      ∀ (e : (Δ[1] : SSet.{u}) ⟶ subsetCover p) (b : B _⦋0⦌),
        e ≫ pullback.fst _ _ = SSet.const b → IsCocartesianEdge p (e ≫ g) := by
  obtain ⟨R, hR⟩ := exists_subsetReflection.{u}
  have hconst (b : B _⦋0⦌) : IsCocartesianEdge p (SSet.const b) :=
    (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const p b)
  let s := subsetCoverSection p
  have hs : s ≫ pullback.fst _ _ = 𝟙 B := pullback.lift_fst _ _ _
  have hs' : s ≫ pullback.snd _ _ = p ≫ nerveMap allInputs := pullback.lift_snd _ _ _
  let b : subsetCover p ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
    pullback.snd _ _ ▷ _ ≫ R.reflectionHomotopy.homotopy ≫ nerveMap projection
  have hsb : s ▷ _ ≫ b = fst _ _ ≫ p := by
    rw [← comp_whiskerRight_assoc, hs', comp_whiskerRight, Category.assoc,
      reassoc_of% R.reflectionHomotopy.whiskerRight_homotopy,
      ChosenSubset.nerveMap_allInputs_projection,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) (Category.comp_id p)
  have hv (v : (subsetCover p) _⦋0⦌) : ∃ e : (Δ[1] : SSet.{u}) ⟶ B,
      e.app _ (stdSimplex.obj₀Equiv.symm 0) =
          (pullback.fst p (nerveMap projection)).app _ v ∧
        e ≫ p = lift (SSet.const v) (𝟙 _) ≫ b ∧ IsCocartesianEdge p e := by
    let x : ChosenSubset.{u} := ((pullback.snd p (nerveMap projection)).app _ v).obj 0
    have hv : p.app _ ((pullback.fst p (nerveMap projection)).app _ v) =
        ComposableArrows.mk₀ x.1 := by
      have h : pullback.fst p (nerveMap projection) ≫ p = pullback.snd _ _ ≫ nerveMap projection :=
        pullback.condition
      refine (congrArg (fun t ↦ t.app (op ⦋0⦌) v) h).trans ?_
      exact ComposableArrows.ext₀ rfl
    obtain ⟨e, he, he', he''⟩ := hp.exists_edge (hR x).1 hv
    refine ⟨e, he, ?_, he''⟩
    rw [he', ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    have h := reflectionHomotopy_unit R ((pullback.snd p (nerveMap projection)).app _ v)
    refine Eq.trans
      (HigherAlgebra.Quasicategory.nerveEdge_comp_nerveMap projection (R.unit x)).symm ?_
    exact (congrArg (· ≫ nerveMap projection) h).symm.trans (Category.assoc _ _ _)
  let A := Subcomplex.range s
  have hA : A.ι = (A.ι ≫ pullback.fst _ _) ≫ s := by
    rw [← cancel_epi (Subcomplex.toRange s), Category.assoc, Subcomplex.toRange_ι_assoc,
      reassoc_of% hs, Subcomplex.toRange_ι]
  obtain ⟨H, h₀, h₁, h₂, h₃⟩ := HigherAlgebra.Fibrations.exists_cocartesian_homotopy (p := p) A
    (pullback.fst _ _) (fst _ _ ≫ A.ι ≫ pullback.fst _ _) b (by
      rw [ι₀_fst_assoc]) (by
      rw [ι₀_comp_assoc, reassoc_of% R.reflectionHomotopy.ι₀_homotopy]
      exact pullback.condition) (by
      have e : A.ι ▷ Δ[1] ≫ b = fst _ _ ≫ (A.ι ≫ pullback.fst _ _) ≫ p := by
        rw [hA, comp_whiskerRight, Category.assoc, hsb,
          CartesianMonoidalCategory.whiskerRight_fst_assoc, ← hA]
      rw [e, Category.assoc]) (fun v ↦ by
      rw [CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
      exact hconst _) (fun v _ ↦ hv v)
  · refine ⟨R, ι₁ ≫ H, hR, ?_, ?_, fun e b he ↦ ?_⟩
    · have e : s ▷ Δ[1] = Subcomplex.toRange s ▷ _ ≫ A.ι ▷ _ := by
        rw [← comp_whiskerRight, Subcomplex.toRange_ι]
      rw [← ι₁_comp_assoc, e, Category.assoc, h₁,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, ι₁_fst_assoc,
        Subcomplex.toRange_ι_assoc, hs]
    · rw [Category.assoc, h₂, ι₁_comp_assoc, reassoc_of% R.reflectionHomotopy.ι₁_homotopy]
      exact congrArg (_ ≫ nerveMap R.functor ≫ ·) ChosenSubset.nerveMap_allInputs_projection
    · refine HigherAlgebra.Fibrations.isCocartesianEdge_ι₁_comp_of_cylinder H e (fun _ ↦ h₃ _) ?_
      rw [h₀, he]
      exact hconst b

end

end HigherAlgebra.Operad.FreeAlgebras
