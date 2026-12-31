module

public import HigherAlgebra.DGCategory.Nerve.CylinderElements
public import HigherAlgebra.DGCategory.Nerve.OrdinaryNerve
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.DGCategory.UniverseLift
import HigherAlgebra.Localization.Composition
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Localization.OvercategoryCriterion
import Mathlib.Tactic.Abel

/-!
# The differential graded nerve as a localization

Let `D` be a differential graded category with an underlying category `C`, such that every object
has a cylinder. Let `W` be a set of morphisms of `C` that contains the inclusions into these
cylinders and that is inverted in the differential graded nerve of `D`. Then the strict inclusion
of the nerve of `C` in the differential graded nerve is the localization at `W`.

The inclusions into a cylinder have homotopy inverses. So the strict inclusion is in particular the
localization at the homotopy equivalences.

First the objects and the morphisms are assumed to lie in the same universe. The general case
follows by a universe lift.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherAlgebra.DGNerve HigherAlgebra.Localization
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

section Lift

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C}

/-- The lift of a cylinder. -/
private noncomputable def Cylinder.ulift {X Z : C} (c : D.Cylinder X Z) : D.ulift.Cylinder X Z where
  i₀ := ULift.up c.i₀
  i₁ := ULift.up c.i₁
  h := ULift.up c.h
  r₀ := ULift.up c.r₀
  r₁ := ULift.up c.r₁
  u := ULift.up c.u
  d_i₀ := congrArg ULift.up c.d_i₀
  d_i₁ := congrArg ULift.up c.d_i₁
  d_h := congrArg ULift.up c.d_h
  d_r₀ := congrArg ULift.up c.d_r₀
  d_r₁ := congrArg ULift.up c.d_r₁
  r₀_i₀ := congrArg ULift.up c.r₀_i₀
  r₀_i₁ := congrArg ULift.up c.r₀_i₁
  r₀_h := congrArg ULift.up c.r₀_h
  r₁_i₀ := congrArg ULift.up c.r₁_i₀
  r₁_i₁ := congrArg ULift.up c.r₁_i₁
  r₁_h := congrArg ULift.up c.r₁_h
  u_i₀ := congrArg ULift.up c.u_i₀
  u_i₁ := congrArg ULift.up c.u_i₁
  u_h := congrArg ULift.up c.u_h
  sum := congrArg ULift.up c.sum

/-- The lift of an underlying category. -/
private noncomputable def UnderlyingCategory.ulift [Category.{v} C] (U : D.UnderlyingCategory) :
    UnderlyingCategory (C := ULiftHom.{w} C) D.ulift where
  equiv := Equiv.ulift.trans (U.equiv.trans
    { toFun f := ⟨ULift.up f.1, congrArg ULift.up f.2⟩
      invFun f := ⟨f.1.down, congrArg ULift.down f.2⟩ })
  equiv_id X := congrArg ULift.up (U.equiv_id _)
  equiv_comp f g := congrArg ULift.up (U.equiv_comp f.down g.down)

end Lift

namespace Cylinder

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C} {X Z : C}
  (c : D.Cylinder X Z)

private theorem d_fold : (D.Map Z X).d 0 (-1) (c.r₀ + c.r₁) = 0 := by
  rw [map_add, c.d_r₀, c.d_r₁, neg_add_cancel]

private theorem d_h_comp_r₀ : (D.Map Z Z).d 1 0 (D.comp (add_zero 1) c.h c.r₀) =
    D.one Z - D.comp (add_zero 0) c.i₁ (c.r₀ + c.r₁) := by
  refine (D.leibniz (add_zero 1) c.h c.r₀).trans ?_
  have h₁ : (D.Map X Z).d 1 (1 - 1) c.h = c.i₀ - c.i₁ := c.d_h
  have h₂ : (D.Map Z X).d 0 (0 - 1) c.r₀ = -c.u := c.d_r₀
  rw [h₁, h₂, ← c.sum, Int.negOnePow_one, map_sub, LinearMap.sub_apply, map_neg, smul_neg,
    Units.neg_smul, one_smul, neg_neg, map_add]
  change _ - _ + D.comp (add_neg_cancel 1) c.h c.u = _
  abel

private theorem d_h_comp_r₁ : (D.Map Z Z).d 1 0 (D.comp (add_zero 1) c.h c.r₁) =
    D.comp (add_zero 0) c.i₀ (c.r₀ + c.r₁) - D.one Z := by
  refine (D.leibniz (add_zero 1) c.h c.r₁).trans ?_
  have h₁ : (D.Map X Z).d 1 (1 - 1) c.h = c.i₀ - c.i₁ := c.d_h
  have h₂ : (D.Map Z X).d 0 (0 - 1) c.r₁ = c.u := c.d_r₁
  rw [h₁, h₂, ← c.sum, Int.negOnePow_one, map_sub, LinearMap.sub_apply,
    Units.neg_smul, one_smul, map_add]
  change _ - _ + -D.comp (add_neg_cancel 1) c.h c.u = _
  abel

variable [Category.{v} C] (U : D.UnderlyingCategory)

/-- The first inclusion in a cylinder has a homotopy inverse. -/
theorem exists_isHomotopyInverse_inl : ∃ g, U.IsHomotopyInverse (c.inl U) g := by
  refine ⟨U.equiv.symm ⟨_, c.d_fold⟩, ⟨0, ?_⟩, D.comp (add_zero 1) c.h c.r₁, ?_⟩
  · rw [U.equiv_comp, U.equiv_id, Equiv.apply_symm_apply, equiv_inl, map_add,
      LinearMap.add_apply, c.r₀_i₀, c.r₁_i₀, add_zero, sub_self, map_zero]
  · rw [U.equiv_comp, U.equiv_id, Equiv.apply_symm_apply, equiv_inl, d_h_comp_r₁]

/-- The second inclusion in a cylinder has a homotopy inverse. -/
theorem exists_isHomotopyInverse_inr : ∃ g, U.IsHomotopyInverse (c.inr U) g := by
  refine ⟨U.equiv.symm ⟨_, c.d_fold⟩, ⟨0, ?_⟩, -D.comp (add_zero 1) c.h c.r₀, ?_⟩
  · rw [U.equiv_comp, U.equiv_id, Equiv.apply_symm_apply, equiv_inr, map_add,
      LinearMap.add_apply, c.r₀_i₁, c.r₁_i₁, zero_add, sub_self, map_zero]
  · rw [U.equiv_comp, U.equiv_id, Equiv.apply_symm_apply, equiv_inr, map_neg, d_h_comp_r₀,
      neg_sub]

end Cylinder

namespace NerveModel

/-- The case where objects and morphisms lie in the same universe. -/
private theorem isLocalizationAt_ofDiagram_of_cylinder {k : Type v} [CommRing k] {C : Type u}
    [SmallCategory C] {D : DGCategory.{u, u} k C} (U : D.UnderlyingCategory) (M : D.NerveModel)
    {Z : C → C} (c : ∀ X, D.Cylinder X (Z X)) {W : Set ((Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve C)}
    (h₀ : ∀ X, SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ((c X).inl U)) ∈ W)
    (h₁ : ∀ X, SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ((c X).inr U)) ∈ W)
    (hW : ∀ w ∈ W, IsEquivalenceEdge (w ≫ M.ofDiagram U (𝟭 C))) :
    IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W) (M.ofDiagram U (𝟭 C)) := by
  have := M.quasicategory
  refine isLocalizationAt_of_isEquivalenceAfterInverting hW (fun m => ?_) fun y => ?_
  · exact ⟨nerveEquiv.symm (M.vertex m),
      M.vertex_bijective.1 (M.vertex_ofDiagram U (𝟭 C) (nerveEquiv.symm (M.vertex m)))⟩
  · obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
    exact isEquivalenceAfterInverting_toOvercategoryBaseChange U M Y fun n =>
      isEquivalenceAfterInverting_elementsOver_const U c Y n h₀ h₁

variable {k : Type u} [CommRing k] {C : Type (max w v)} [Category.{v} C]
  {D : DGCategory.{max w v, v} k C} {U : D.UnderlyingCategory} {M : D.NerveModel}

/-- Suppose that every object of `D` has a cylinder. Let `W` be a set of edges of the nerve of the
underlying category that contains the inclusions into the cylinders. If the strict inclusion in the
differential graded nerve sends the edges in `W` to equivalences, then it is the localization at
`W`. -/
theorem isLocalizationAt_of_cylinder {Z : C → C} (c : ∀ X, D.Cylinder X (Z X))
    {W : Set ((Δ[1] : SSet.{max w v}) ⟶ CategoryTheory.nerve C)}
    (h₀ : ∀ X, SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ((c X).inl U)) ∈ W)
    (h₁ : ∀ X, SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ((c X).inr U)) ∈ W)
    {θ : CategoryTheory.nerve C ⟶ M.toSSet}
    (hθ : ∀ (n : ℕ) (F : ComposableArrows C n),
      (M.equiv n (θ.app (op ⦋n⦌) F)).1 = ofComposableArrows U.equiv F)
    (hW : ∀ w ∈ W, IsEquivalenceEdge (w ≫ θ)) :
    IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W) θ := by
  have := M.quasicategory
  let i : CategoryTheory.nerve (ULiftHom.{max w v} C) ⟶ CategoryTheory.nerve C :=
    { app _ := ↾fun F => F ⋙ ULiftHom.down }
  let i' : CategoryTheory.nerve C ⟶ CategoryTheory.nerve (ULiftHom.{max w v} C) :=
    { app _ := ↾fun F => F ⋙ ULiftHom.up }
  have : IsIso i := ⟨i', rfl, rfl⟩
  refine isLocalizationAt_of_isIso_comp i ?_
  have e : i ≫ θ = M.ulift.ofDiagram U.ulift (𝟭 _) := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun F => ?_
    refine (M.ulift.equiv Δ.unop.len).injective (Subtype.ext ?_)
    refine Eq.trans ?_ (M.ulift.equiv_ofDiagram U.ulift (𝟭 _) F).symm
    refine (congrArg (familyLift _) (hθ Δ.unop.len (i.app Δ F))).trans ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext J a b q hJ
    by_cases hq : q = 0
    · subst hq
      refine (congrArg liftEquiv (ofComposableArrows_pair U.equiv _ hJ)).trans ?_
      exact (ofComposableArrows_pair (C := ULiftHom.{max w v} C) (D := D.ulift)
        U.ulift.equiv _ hJ).symm
    · refine (congrArg liftEquiv (ofComposableArrows_eq_zero U.equiv _ hJ hq)).trans ?_
      exact (map_zero _).trans
        (ofComposableArrows_eq_zero (C := ULiftHom.{max w v} C) (D := D.ulift)
          U.ulift.equiv _ hJ hq).symm
  have hi {X Y : C} (f : X ⟶ Y) : SSet.yonedaEquiv.symm (ComposableArrows.mk₁
      (ULiftHom.up.map f)) ≫ i = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) := by
    refine (SSet.yonedaEquiv_symm_comp _ i).trans ?_
    exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [e]
  refine isLocalizationAt_ofDiagram_of_cylinder (W := {w | w ≫ i ∈ W}) U.ulift M.ulift
    (fun X => (c X).ulift)
    (fun X => ?_) (fun X => ?_) (fun w hw => ?_)
  · exact (congrArg (· ∈ W) (hi ((c X).inl U))).mpr (h₀ X)
  · exact (congrArg (· ∈ W) (hi ((c X).inr U))).mpr (h₁ X)
  · rw [← e]
    exact (congrArg IsEquivalenceEdge (Category.assoc w i θ)).mp (hW _ hw)

/-- If every object of `D` has a cylinder, then the strict inclusion of the nerve of the underlying
category in the differential graded nerve is the localization at the homotopy equivalences. -/
theorem isLocalizationAt_isHomotopyInverse (hD : ∀ X, ∃ Z, Nonempty (D.Cylinder X Z))
    {θ : CategoryTheory.nerve C ⟶ M.toSSet}
    (hθ : ∀ (n : ℕ) (F : ComposableArrows C n),
      (M.equiv n (θ.app (op ⦋n⦌) F)).1 = ofComposableArrows U.equiv F) :
    IsLocalizationAt (fun _ _ e ↦ ∃ g, U.IsHomotopyInverse
      ((e.edge : ComposableArrows C 1).map (homOfLE (Fin.zero_le 1))) g) θ := by
  choose Z c using hD
  let P (v : ComposableArrows C 1) : Prop :=
    ∃ g, U.IsHomotopyInverse (v.map (homOfLE (Fin.zero_le 1))) g
  have hs (v : (CategoryTheory.nerve C) _⦋1⦌) :
      P (SSet.yonedaEquiv (SSet.yonedaEquiv.symm v)) ↔ P v :=
    iff_of_eq (congrArg P (SSet.yonedaEquiv.apply_symm_apply v))
  have h := isLocalizationAt_of_cylinder (W := {w | P (SSet.yonedaEquiv w)}) (U := U)
    (fun X => (c X).some)
    (fun X => (hs _).2 ((c X).some.exists_isHomotopyInverse_inl U))
    (fun X => (hs _).2 ((c X).some.exists_isHomotopyInverse_inr U)) hθ fun w hw => ?_
  · have e : (fun ⦃x y⦄ (e : (CategoryTheory.nerve C).Edge x y) =>
        SSet.yonedaEquiv.symm e.edge ∈ {w | P (SSet.yonedaEquiv w)}) = fun x y e => P e.edge :=
      funext fun x => funext fun y => funext fun e => propext (hs e.edge)
    exact e ▸ h
  · obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective w
    obtain ⟨g, hg⟩ := (hs v).1 hw
    have := M.quasicategory
    refine (isEquivalenceEdge_yonedaEquiv_symm_comp_iff (SSet.Edge.mk' v) θ).2
      (isIso_homMk_of_edge_eq hg _ ?_)
    refine (congrArg edgeData (hθ 1 v)).trans ?_
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
      (ofComposableArrows_pair U.equiv v hasEnds_edge))))

end NerveModel

end HigherAlgebra.DGCategory
