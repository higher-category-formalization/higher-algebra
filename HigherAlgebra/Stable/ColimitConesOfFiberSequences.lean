module

public import HigherAlgebra.Stable.FiberSequences
public import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.PointwiseSuspension
import HigherAlgebra.Stable.ShiftFunctors
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.SaturatedPushoutSquares

/-!
# Colimit cones and fiber sequences

Let `C` be a stable quasicategory and `A ⟶ X ⟶ B` a fiber sequence of cones in `C` of the same
shape. If two of the three cones are colimit cones, then so is the third.

A fiber sequence of cones is a cofiber sequence, and colimits commute with colimits. So `B` is a
colimit cone if `A` and `X` are. For the other two cases we rotate the sequence and use that a cone
is a colimit cone exactly when its suspension is one, because the suspension functor of `C` is an
equivalence.

A cone is here a functor on a simplicial set `S` with a map `i` from the join of the base and a
point. So the results also apply to augmented simplicial objects.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open SSet (Edge)
open HigherToposTheory.LocalMorphismClasses (horn20_base_edges)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C K S : SSet.{u}} [C.Quasicategory] {i : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ S}

/-- A colimit in the quasicategory of cones, computed vertexwise, of colimit cones. -/
private theorem isColimitDiagram_apex {L : SSet.{u}}
    (q : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ (ihom S).obj C)
    (hq : ∀ x, IsColimitDiagram (q ≫ evalAtVertex x C))
    (h : ∀ l : L _⦋0⦌, IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm
      ((simplicialJoinInl L (Δ[0] : SSet.{u}) ≫ q).app (op ⦋0⦌) l)))
    {Y : ((ihom S).obj C) _⦋0⦌} (hY : SSet.yonedaEquiv (simplicialJoinInr L Δ[0] ≫ q) = Y) :
    IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm Y) := by
  subst hY
  exact isColimitDiagram_comp_of_pointwise i q (fun x ↦ hq _) h

/-- A zero object of the quasicategory of cones is a colimit cone. -/
theorem isColimitDiagram_of_isZero (hC : IsStable C)
    {Z : ((ihom S).obj C) _⦋0⦌} (hZ : IsZero _ Z) :
    IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm Z) := by
  refine isColimitDiagram_apex (L := ⊥_ SSet.{u})
    ((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
      SSet.const Z) (fun x ↦ ?_) (fun l ↦
    (((initial.to ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).app _ l).2 : False).elim) ?_
  · rw [Category.assoc, SSet.const_comp]
    exact (isInitial_iff_isColimitDiagram_empty _).1 (isZero_app_evalAtVertex hC x hZ).1
  · rw [SSet.comp_const, SSet.comp_const, SSet.yonedaEquiv_const]

private theorem spanVertex_cases (x : (Λ[2, 0] : SSet.{u}) _⦋0⦌)
    (P : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ → Prop)
    (h₀₀ : P (squareShapeVertex 0 0)) (h₁₀ : P (squareShapeVertex 1 0))
    (h₀₁ : P (squareShapeVertex 0 1)) :
    P ((simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom).app (op ⦋0⦌) x) := by
  have hx (y : (Λ[2, 0] : SSet.{u}) _⦋0⦌)
      (h : SSet.stdSimplex.obj₀Equiv x.val = SSet.stdSimplex.obj₀Equiv y.val) : x = y :=
    Subtype.ext (SSet.stdSimplex.obj₀Equiv.injective h)
  have h₁ (i : Fin 2) : (simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom).app _
        (SSet.horn₂₀.ι₀₁.app _ (SSet.stdSimplex.obj₀Equiv.symm i)) = squareShapeVertex i 0 := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, horn20_base_edges.1]
    rfl
  have h₂ (i : Fin 2) : (simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom).app _
        (SSet.horn₂₀.ι₀₂.app _ (SSet.stdSimplex.obj₀Equiv.symm i)) = squareShapeVertex 0 i := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, horn20_base_edges.2]
    rfl
  generalize hi : SSet.stdSimplex.obj₀Equiv x.val = i at hx
  fin_cases i
  · obtain rfl := hx (SSet.horn₂₀.ι₀₁.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) rfl
    exact h₁ 0 ▸ h₀₀
  · obtain rfl := hx (SSet.horn₂₀.ι₀₁.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) rfl
    exact h₁ 1 ▸ h₁₀
  · obtain rfl := hx (SSet.horn₂₀.ι₀₂.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) rfl
    exact h₂ 1 ▸ h₀₁

variable {A X B : ((ihom S).obj C) _⦋0⦌}

/-- In a fiber sequence of cones in a stable quasicategory, the third cone is a colimit cone if the
first and the second are. -/
theorem HasFiberSequence.isColimitDiagram_right (hC : IsStable C) {f : Edge A X} {g : Edge X B}
    (h : HasFiberSequence f g)
    (hA : IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm A))
    (hX : IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm X)) :
    IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm B) := by
  have hD := hC.functorCategory S
  have := quasicategory_ihom S C
  obtain ⟨σ, Z, p, q, hσ, hs⟩ := h
  have hpo : IsPushoutSquare σ := (hD.isPushoutSquare_iff_isPullbackSquare σ).2 hσ.2
  obtain ⟨-, -, h₂, -⟩ := isStable_iff_admitsPullbacks_and_admitsPushouts.1 hC
  obtain ⟨h₀₀, h₁₀, h₀₁, h₁₁⟩ := hs.corners
  have hZ : IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm Z) :=
    isColimitDiagram_of_isZero hC (h₀₁ ▸ hσ.1)
  refine isColimitDiagram_apex (horn20RightConeIsoSquare.hom ≫ σ)
    ((isColimitDiagram_functorSimplicialSet_iff _ fun _ ↦ h₂ _).1 hpo) (fun l ↦ ?_) ?_
  · refine spanVertex_cases l (fun v ↦ IsColimitDiagram
      (i ≫ (SSet.functionSpaceVertexEquiv S C).symm (σ.app _ v))) ?_ ?_ ?_
    · rwa [h₀₀]
    · rwa [h₁₀]
    · rwa [h₀₁]
  · rw [← Category.assoc, SaturatedPushoutSquares.inr_horn20RightConeIsoSquare]
    exact (congrArg SSet.yonedaEquiv (SSet.const_comp (squareShapeVertex 1 1) σ)).trans
      ((SSet.yonedaEquiv_const _).trans h₁₁)

/-- A cone in a stable quasicategory is a colimit cone exactly when its suspension is one. -/
theorem IsSuspension.isColimitDiagram_iff (hC : IsStable C) (h : IsSuspension A B) :
    IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm A) ↔
      IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm B) := by
  have hD := hC.functorCategory S
  have := quasicategory_ihom S C
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  have he : SSet.categoricalEquivalences (suspension σ) :=
    (SSet.categoricalEquivalences_iff_exists_inverse _).2 ⟨loopFunctor τ,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (hC.areHomotopic_suspension_comp_loopFunctor hσ hτ),
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (hC.areHomotopic_loopFunctor_comp_suspension hσ hτ)⟩
  rw [← isColimitDiagram_comp_iff_of_categoricalEquivalences he
    (i ≫ (SSet.functionSpaceVertexEquiv S C).symm A), Category.assoc]
  obtain ⟨hs, hz, h₀, h₁⟩ := isSuspensionSquare_iff.1
    ((isSuspensionSection_diagramSection (K := S) hC hσ).2 A)
  have ev (q) (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) : ((SSet.functionSpaceVertexEquiv _
      ((ihom S).obj C)).symm q).app (op ⦋0⦌) v =
        (evalAtVertex v _).app _ q := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  have h' : IsSuspension A (SSet.functionSpaceVertexEquiv _ C
      ((SSet.functionSpaceVertexEquiv _ C).symm A ≫ suspension σ)) := by
    refine ⟨_, hs, by rwa [ev], by rwa [ev], ?_⟩
    rw [ev, h₁, diagramSection_comp_evalAtVertex, ← SSet.functionSpaceVertexEquiv_post,
      Equiv.apply_symm_apply]
    rfl
  exact isColimitDiagram_iff_of_areHomotopic (AreHomotopic.comp_left i <|
    (areHomotopic_iff_nonempty_iso (C := S) _ _).2
      (h'.nonempty_iso_right hD (by rwa [Equiv.apply_symm_apply]) (Iso.refl _)))

/-- In a fiber sequence of cones in a stable quasicategory, the first cone is a colimit cone if the
second and the third are. -/
theorem HasFiberSequence.isColimitDiagram_left (hC : IsStable C) {f : Edge A X} {g : Edge X B}
    (h : HasFiberSequence f g)
    (hX : IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm X))
    (hB : IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm B)) :
    IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm A) := by
  have hD := hC.functorCategory S
  have := quasicategory_ihom S C
  obtain ⟨D, k, hk, hs⟩ := h.exists_rotate hD
  exact (hs.isColimitDiagram_iff hC).2 (hk.isColimitDiagram_right hC hX hB)

/-- In a fiber sequence of cones in a stable quasicategory, the second cone is a colimit cone if the
first and the third are. -/
theorem HasFiberSequence.isColimitDiagram_middle (hC : IsStable C) {f : Edge A X} {g : Edge X B}
    (h : HasFiberSequence f g)
    (hA : IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm A))
    (hB : IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm B)) :
    IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm X) := by
  have hD := hC.functorCategory S
  have := quasicategory_ihom S C
  obtain ⟨D, k, hk, hs⟩ := h.exists_rotate hD
  exact hk.isColimitDiagram_left hC hB ((hs.isColimitDiagram_iff hC).1 hA)

end HigherAlgebra.Stable
