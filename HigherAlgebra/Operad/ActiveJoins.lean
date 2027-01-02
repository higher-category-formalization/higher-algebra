module

public import HigherAlgebra.FinitePointed.InverseImageMaps
public import HigherAlgebra.Operad.StrictConcatenation
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.SubsetReflectionMaps
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
-- The descriptions `joinFace` and `joinFirst` of the faces of a join of two points are private.
import all HigherAlgebra.FactorizationSystems.FinalFactorization
-- The private theorem `exists_nerveEdge_iff` describes edges of a nerve.
import all HigherAlgebra.FactorizationSystems.Nerve
-- The private theorem `exists_nerveEdge_triangle` describes triangles in a nerve.
import all HigherAlgebra.Module.NullArrowRestriction
-- The definition of `mixedEdge`, which occurs in `join_edge_cases`, is not exposed.
import all HigherToposTheory.Chapter6.CartesianEdgeColimits

/-!
# Cones with active edges

Let `t` be a cone over the ∞-category of finite pointed sets. If the edges to the cone point are
active, then all edges of the cone are active. We prove this from the triangles of the cone.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory
open HigherAlgebra.FinitePointed
open HigherAlgebra.Operad.StrictConcatenation
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Operad

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {B T : SSet.{u}} {p : B ⟶ FinitePointed.nerve.{u}}

/-- The edge of the nerve of finite pointed sets is given by an active map. -/
@[expose] def IsActiveEdge (e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) : Prop :=
  ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ IsActive f

/-- The edge given by a map is active if and only if the map is active. -/
theorem isActiveEdge_nerveEdge_iff {M N : FinitePointed.{u}} {f : M ⟶ N} :
    IsActiveEdge (nerveEdge f) ↔ IsActive f :=
  FactorizationSystems.exists_nerveEdge_iff (W := fun _ _ f ↦ IsActive f)

/-- A constant edge in the nerve of finite pointed sets is active. -/
theorem isActiveEdge_const (x : FinitePointed.nerve.{u} _⦋0⦌) : IsActiveEdge (SSet.const x) := by
  obtain ⟨N, rfl⟩ := ComposableArrows.mk₀_surjective x
  exact ⟨N, N, 𝟙 N, (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq N).symm).symm,
    Set.ext fun _ ↦ Iff.rfl⟩

/-- A map whose edges lie over active maps factors through the active part. -/
theorem exists_lift_actSub (t : T ⟶ B)
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ T, IsActiveEdge (e ≫ t ≫ p)) :
    ∃ t' : T ⟶ (actSub p : SSet.{u}), t' ≫ (actSub p).ι = t := by
  refine ⟨Subcomplex.lift t ?_, Subcomplex.lift_ι _ _⟩
  rintro m _ ⟨x, rfl⟩ α
  obtain ⟨M, N, f, hf, ha⟩ := h (SSet.yonedaEquiv.symm (T.map α.op x))
  refine ⟨M, N, f, ?_, ha⟩
  rw [← hf, ← Category.assoc]
  refine congrArg (· ≫ p) (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
  exact congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (t.naturality α.op) x).symm

/-- The edges of the active part lie over active maps. -/
theorem isActiveEdge_actSub (e : (Δ[1] : SSet.{u}) ⟶ (actSub p : SSet.{u})) :
    IsActiveEdge (e ≫ (actSub p).ι ≫ p) := by
  obtain ⟨M, N, f, hf, ha⟩ := (SSet.yonedaEquiv e).2 (𝟙 _)
  refine ⟨M, N, f, Eq.trans ?_ hf, ha⟩
  rw [← Category.assoc]
  refine congrArg (· ≫ p) (SSet.yonedaEquiv.injective ?_)
  rw [op_id, B.map_id, Equiv.apply_symm_apply]
  rfl

/-- The edge of the join of `T` and a point from an object of `T` to the cone point. -/
@[expose] def coneEdge (x : (Δ[0] : SSet.{u}) ⟶ T) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin T (Δ[0] : SSet.{u}) :=
  (simplicialJoinStdIso 0 0).inv ≫ ⋆[x, 𝟙 (Δ[0] : SSet.{u})]

/-- The edge to the cone point starts at the given object. -/
theorem coneEdge_source (x : (Δ[0] : SSet.{u}) ⟶ T) :
    stdSimplex.δ 1 ≫ coneEdge x = x ≫ simplicialJoinInl T Δ[0] := by
  have h := (Iso.comp_inv_eq _).2 simplicialJoinStdIso_zero_zero_inl.{u}.symm
  exact (congrArg (· ≫ _) h).trans (simplicialJoinInl_naturality _ _)

/-- The edge to the cone point ends at the cone point. -/
theorem coneEdge_target (x : (Δ[0] : SSet.{u}) ⟶ T) :
    stdSimplex.δ 0 ≫ coneEdge x = simplicialJoinInr T Δ[0] := by
  have h := (Iso.comp_inv_eq _).2 simplicialJoinStdIso_zero_zero_inr.{u}.symm
  exact (congrArg (· ≫ _) h).trans ((simplicialJoinInr_naturality _ _).trans (Category.id_comp _))

/-- The edges to the cone point are compatible with maps of simplicial sets. -/
theorem coneEdge_comp {K : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ T) (t : T ⟶ K) :
    coneEdge x ≫ ⋆[t, 𝟙 (Δ[0] : SSet.{u})] = coneEdge (x ≫ t) := by
  rw [coneEdge, coneEdge, Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id]

/-- An edge `a` of `T` and the cone point give a triangle. If the long edge is active, then `a` is
active. If `a` and the edge from its end to the cone point are active, then the long edge is
active. -/
theorem isActiveEdge_cone (t : simplicialJoin T (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
    (a : (Δ[1] : SSet.{u}) ⟶ T) :
    (IsActiveEdge (coneEdge (stdSimplex.δ 1 ≫ a) ≫ t) →
      IsActiveEdge ((a ≫ simplicialJoinInl _ _) ≫ t)) ∧
    (IsActiveEdge ((a ≫ simplicialJoinInl _ _) ≫ t) →
      IsActiveEdge (coneEdge (stdSimplex.δ 0 ≫ a) ≫ t) →
        IsActiveEdge (coneEdge (stdSimplex.δ 1 ≫ a) ≫ t)) := by
  let σ := (simplicialJoinStdIso 1 0).inv ≫ ⋆[a, 𝟙 (Δ[0] : SSet.{u})]
  have hσ (k : Fin 2) : coneEdge (stdSimplex.δ k ≫ a) = stdSimplex.δ k.castSucc ≫ σ := by
    have hj := (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).2 (FactorizationSystems.joinFace.{u} k).symm))
    exact (coneEdge_comp _ _).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (· ≫ _) hj).symm.trans (Category.assoc _ _ _)))
  have hσ₂ : a ≫ simplicialJoinInl _ _ = stdSimplex.δ 2 ≫ σ :=
    (simplicialJoinInl_naturality _ _).symm.trans ((congrArg (· ≫ _)
      ((Iso.eq_comp_inv _).2 FactorizationSystems.joinFirst.{u})).trans (Category.assoc _ _ _))
  obtain ⟨M, N, K, f, g, hf, hg, hfg⟩ := Module.exists_nerveEdge_triangle (σ ≫ t)
  rw [hσ, hσ, hσ₂, Category.assoc, Category.assoc, Category.assoc, hf]
  change (IsActiveEdge (stdSimplex.δ 1 ≫ σ ≫ t) → _) ∧
    (_ → IsActiveEdge (stdSimplex.δ 0 ≫ σ ≫ t) → IsActiveEdge (stdSimplex.δ 1 ≫ σ ≫ t))
  rw [hg, hfg]
  simp only [isActiveEdge_nerveEdge_iff]
  exact ⟨IsActive.of_comp, FinitePointed.active_comp _ _ _ f g⟩

/-- If the edges from `T` to the cone point are active, then all edges of the cone are active. -/
theorem isActiveEdge_of_coneEdge
    (t : simplicialJoin T (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
    (h : ∀ x : (Δ[0] : SSet.{u}) ⟶ T, IsActiveEdge (coneEdge x ≫ t))
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin T (Δ[0] : SSet.{u})) : IsActiveEdge (e ≫ t) := by
  have hp {Z : SSet.{u}} (k k' : Z ⟶ (Δ[0] : SSet.{u})) : k = k' :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨x, y, rfl⟩ := CartesianEdgeColimits.join_edge_cases e
  · exact (isActiveEdge_cone t a).1 (h _)
  · rw [hp b (SSet.const (stdSimplex.obj₀Equiv.symm 0)), SSet.const_comp, SSet.const_comp]
    exact isActiveEdge_const _
  · have hx := h (SSet.const x)
    rwa [coneEdge, hp (𝟙 _) (SSet.const y)] at hx

end

end HigherAlgebra.Operad
