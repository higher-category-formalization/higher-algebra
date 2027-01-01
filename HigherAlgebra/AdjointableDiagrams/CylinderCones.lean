module

public import HigherAlgebra.AdjointableDiagrams.CylinderComma
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TwoTipConeChart
-- Construct a cone in the cylinder from a cone in the base and a lift of its diagram.
import all HigherAlgebra.AdjointableDiagrams.CylinderComma
-- An edge between two limit cones on the same diagram is an equivalence at the cone points.
import all HigherToposTheory.Chapter4.WeakExponentialLimit.InjectiveLimitReflection
-- The source of an interval correspondence lies over the vertex `0`.
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence

/-!
# Cones from the source to the target of a Cartesian cylinder

Let `f : E ⟶ O` be a map. The fibers of its Cartesian cylinder over `0` and `1` are `O`, the
source, and `E`, the target. A cone in `O` and a lift of its diagram to `E` give a cone in the
cylinder whose cone point is in the source and whose diagram is in the target.

Apply this to the image in `O` of a cone `c` in `E` with cone point `y`. The new cone and the cone
`c` in the target have the same diagram, and the edge `f(y) ⟶ y` of the cylinder compares their cone
points. If a functor sends both cones to limit cones, it sends this edge to an equivalence. In the
proof of [HA 2.4.2.11](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=295) this shows that right
Kan extensions from the target invert Cartesian edges.
-/

public section

open CategoryTheory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory (IsEquivalenceEdge IsLimitDiagram IntervalCorrespondence simplicialJoin
  simplicialJoinBifunctor simplicialJoinInl simplicialJoinInl_naturality simplicialLeftCone
  simplicialLeftConeDiagram simplicialLeftConePoint)
open HigherToposTheory.CartesianIntervalCorrespondence
open HigherToposTheory.EndpointChain
open HigherToposTheory.PointwiseKanExtension (vertexAt)
open LeanFormalizations.Quasicategories (simplicialJoinColor simplicialJoinColor_naturality
  simplicialJoinInl_color simplicialJoinInr_color stdSimplex_hom_ext_on_vertices)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams.CartesianCylinder

noncomputable section

variable {K E O : SSet.{u}} (f : E ⟶ O)

/-! ### Objects of the source -/

private theorem sourceInclusion_projection : (correspondence f).sourceInclusion ≫ projection f =
    SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
  sourceInclusion_over (correspondence f)

/-- The objects of the source do not belong to the target. -/
theorem not_targetProperty_sourceInclusion (a : O _⦋0⦌) :
    ¬ targetProperty f (vertexAt ((correspondence f).sourceInclusion.app (op ⦋0⦌) a) 0) := by
  have h := ConcreteCategory.congr_hom (congr_app (sourceInclusion_projection f) (op ⦋0⦌)) a
  have hi : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
  intro h₁
  simp [vertexAt, hi] at h₁
  exact Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective (h.symm.trans h₁))

/-- Every object of the cylinder outside the target comes from the source. -/
theorem exists_sourceInclusion_eq {z : (cylinder f) _⦋0⦌}
    (hz : ¬ targetProperty f (vertexAt z 0)) :
    ∃ a, (correspondence f).sourceInclusion.app (op ⦋0⦌) a = z := by
  let i : O ⟶ cylinder f := (correspondence f).sourceInclusion
  suffices h : SSet.const ((toBase f).app (op ⦋0⦌) z) ≫ i = (SSet.const z : Δ[0] ⟶ _) by
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
    exact ⟨_, h'⟩
  refine hom_ext_zero ?_ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sourceInclusion_projection f)).trans
      (SSet.comp_const _ _))
  · rw [SSet.const_comp, projection_eq_zero f z hz]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (sourceInclusion_sourceCoordinate f)).trans ?_)
    rw [Category.comp_id, SSet.const_comp]

/-- A cone `c` in `O` with cone point `a` and a lift `l` of its diagram to `E` give a cone in the
cylinder over `c`, with cone point `a` in the source and diagram `l` in the target. -/
theorem exists_cone_of_lift {c : simplicialLeftCone K ⟶ O} {a : O _⦋0⦌}
    (hc : simplicialLeftConePoint.app K ≫ c = SSet.const a) {l : K ⟶ E}
    (hl : l ≫ f = simplicialLeftConeDiagram.app K ≫ c) :
    ∃ d : simplicialLeftCone K ⟶ cylinder f,
      simplicialLeftConePoint.app K ≫ d = SSet.const a ≫ (correspondence f).sourceInclusion ∧
      d ≫ toBase f = c ∧
      simplicialLeftConeDiagram.app K ≫ d = l ≫ (correspondence f).targetInclusion := by
  have hs := ConcreteCategory.congr_hom (congr_app (sourceInclusion_sourceCoordinate f) (op ⦋0⦌)) a
  obtain ⟨d, hb, hd, ht⟩ := exists_cone (not_targetProperty_sourceInclusion f a) c
    (hc.trans (congrArg SSet.const hs.symm)) (l ≫ (targetIso f).inv) (by
      rw [Category.assoc, ← targetIso_hom_comp, Iso.inv_hom_id_assoc, hl])
  refine ⟨d, by rw [SSet.const_comp]; exact hd, hb, ?_⟩
  exact ht.trans ((Category.assoc _ _ _).trans
    (congrArg (l ≫ ·) ((Iso.inv_comp_eq _).2 (targetIso_hom_targetInclusion f).symm)))

/-! ### The join of an edge with a diagram -/

section Join

-- The left cone is a join with a point only after unfolding its definition.
set_option backward.isDefEq.respectTransparency false

/-- The map from the join of an edge with `K` to the interval that is the identity on the edge and
sends `K` to `1`. -/
private def joinColor (K : SSet.{u}) : simplicialJoin Δ[1] K ⟶ Δ[1] :=
  (leftConeIntervalChart K).hom ≫ simplicialJoinColor Δ[0] (simplicialLeftCone K)

private theorem joinColor_target (K : SSet.{u}) :
    simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ joinColor K =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [joinColor, ← Category.assoc, leftConeIntervalChart_face₀]
  change LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (simplicialLeftCone K) ≫ _ = _
  rw [simplicialJoinInr_color, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem joinColor_source (K : SSet.{u}) :
    simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ joinColor K =
      simplicialJoinColor Δ[0] K := by
  rw [joinColor, ← Category.assoc, leftConeIntervalChart_face₁]
  exact simplicialJoinColor_naturality (𝟙 Δ[0]) (simplicialLeftConeDiagram.app K)

private theorem conePoint_joinColor (K : SSet.{u}) :
    simplicialJoinInl Δ[1] K ≫ joinColor K = 𝟙 _ := by
  have h (i : Fin 2) : stdSimplex.δ i ≫ simplicialJoinInl Δ[1] K ≫ joinColor K =
      stdSimplex.δ i := by
    rw [← Category.assoc, ← simplicialJoinInl_naturality (stdSimplex.δ i) (𝟙 K),
      Category.assoc]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    · rw [joinColor_target, SSet.comp_const, stdSimplex.δ_zero_eq_const]
    · rw [joinColor_source, stdSimplex.δ_one_eq_const]
      exact conePoint_color K
  apply stdSimplex_hom_ext_on_vertices
  intro v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  have h₀ := h 1
  have h₁ := h 0
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h₀
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h₁
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  · simpa only [SSet.yonedaEquiv_const, NatTrans.id_app, ConcreteCategory.id_apply] using
      congrArg SSet.yonedaEquiv h₀
  · simpa only [SSet.yonedaEquiv_const, NatTrans.id_app, ConcreteCategory.id_apply] using
      congrArg SSet.yonedaEquiv h₁

/-- The map from the join of an edge with `K` to the cone on `K` that contracts the edge. -/
private def contractEdge (K : SSet.{u}) : simplicialJoin Δ[1] K ⟶ simplicialLeftCone K :=
  simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from Δ[1] ×ₘ 𝟙 K)

private theorem face_contractEdge (K : SSet.{u}) (i : Fin 2) :
    simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) ≫ contractEdge K =
      𝟙 (simplicialLeftCone K) := by
  rw [contractEdge, ← CategoryTheory.Functor.map_comp]
  exact (congrArg simplicialJoinBifunctor.map
    (show (stdSimplex.δ i ×ₘ 𝟙 K) ≫ (stdSimplex.isTerminalObj₀.from Δ[1] ×ₘ 𝟙 K) =
      𝟙 _ from Prod.ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (Category.id_comp _))).trans
      (simplicialJoinBifunctor.map_id _)

private theorem lift_const_eq (a : K ⟶ E) (i : Fin 2) :
    lift a (SSet.const (stdSimplex.obj₀Equiv.symm i)) =
      a ≫ IntervalCorrespondence.intervalFace E i := by
  rw [IntervalCorrespondence.intervalFace, comp_lift, Category.comp_id, SSet.comp_const]

/-- Let `c` be a cone in `E` with cone point `y`. There is a cone in the cylinder over the image of
`c` in `O` with cone point `f(y)` in the source and with the diagram of `c` in the target. If a
functor sends this cone and the cone `c` in the target to limit cones, it sends the edge
`f(y) ⟶ y` of the cylinder to an equivalence. -/
theorem exists_cone_isEquivalenceEdge_crossEdge {c : simplicialLeftCone K ⟶ E}
    {y : E _⦋0⦌} (hy : simplicialLeftConePoint.app K ≫ c = SSet.const y) :
    ∃ d : simplicialLeftCone K ⟶ cylinder f,
      simplicialLeftConePoint.app K ≫ d =
        SSet.const (f.app (op ⦋0⦌) y) ≫ (correspondence f).sourceInclusion ∧
      d ≫ toBase f = c ≫ f ∧
      simplicialLeftConeDiagram.app K ≫ d =
        (simplicialLeftConeDiagram.app K ≫ c) ≫ (correspondence f).targetInclusion ∧
      ∀ {C : SSet.{u}} [C.Quasicategory] (F : cylinder f ⟶ C),
        IsLimitDiagram (d ≫ F) → IsLimitDiagram (c ≫ (correspondence f).targetInclusion ≫ F) →
        IsEquivalenceEdge ((crossEdgeOver f y).left ≫ F) := by
  let d := lift c (simplicialJoinColor Δ[0] K) ≫ (associatedRightCylinder f).hom
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · unfold d
    rw [← Category.assoc, comp_lift, conePoint_color, hy, lift_const_eq, Category.assoc,
      (associatedRightCylinder f).atSource, ← Category.assoc, SSet.const_comp]
  · unfold d toBase
    rw [Category.assoc, associatedRightCylinder_sourceCoordinate, lift_fst_assoc]
  · have h : simplicialLeftConeDiagram.app K ≫ simplicialJoinColor Δ[0] K =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
      (cone_isPullback K).w.trans (SSet.comp_const _ _)
    unfold d
    rw [← Category.assoc, comp_lift, h, lift_const_eq, Category.assoc,
      (associatedRightCylinder f).atTarget]
  · intro C _ F hd ht
    -- the two cones are the faces of a map from the join of the edge with `K`
    let t := lift (contractEdge K ≫ c) (joinColor K)
    have ha : simplicialJoinInl Δ[1] K ≫ t = IntervalCorrespondence.intervalEdge y := by
      have h : simplicialJoinInl Δ[1] K ≫ contractEdge K =
          stdSimplex.isTerminalObj₀.from Δ[1] ≫ simplicialLeftConePoint.app K :=
        simplicialJoinInl_naturality _ _
      unfold t
      rw [comp_lift, conePoint_joinColor, ← Category.assoc, h, Category.assoc, hy, SSet.comp_const]
    have hl : IsEquivalenceEdge
        (simplicialJoinInl Δ[1] K ≫ t ≫ (associatedRightCylinder f).hom ≫ F) := by
      apply HigherToposTheory.WeakExponentialLimit.isIso_limit_apex_edge
      intro i
      unfold t
      have hf : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) ≫ contractEdge K ≫ c = c :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ c) (face_contractEdge K i)).trans (Category.id_comp c))
      rw [← Category.assoc, comp_lift, hf]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> decide
      · rw [joinColor_target, lift_const_eq, Category.assoc, ← Category.assoc _ _ F,
          (associatedRightCylinder f).atTarget]
        exact ht
      · rw [joinColor_source, ← Category.assoc]
        exact hd
    rwa [← Category.assoc, ha, ← Category.assoc, associatedRightCylinder_edge] at hl

end Join

end

end HigherAlgebra.AdjointableDiagrams.CartesianCylinder
