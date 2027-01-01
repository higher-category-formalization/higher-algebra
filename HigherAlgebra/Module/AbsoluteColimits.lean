module

public import HigherAlgebra.Module.ModuleColimits
import HigherAlgebra.Operad.TensorFunctor
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct

/-!
# Absolute colimits and left modules

If every endofunctor of the module fiber preserves a colimit of the underlying diagram,
the diagram of left modules over a fixed algebra has a colimit, and the forgetful functor
preserves and detects its colimits. This applies in particular to split realizations
in HA 4.7.3.12.

To apply the criteria for module colimits, we construct the action from the binary operation
with inputs of colors `a` and `m` and output of color `m`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (AreHomotopic IsCocartesianFibration IsColimitDiagram
  simplicialRightCone simplicialRightConeDiagram)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra

open LeftModuleOperators
open FinitePointed (ρ isInert_ρ comp_ρ_toFun_eq_some_iff)

/-- The binary operation has the ordinary order on its unique fiber, so the module input
is last. -/
private theorem exists_binaryAction :
    ∃ act : actionObject.{u} ⟶ moduleColor,
      ∀ i, (projection.map act).toFun (some i) = some point := by
  let f : projection.obj actionObject.{u} ⟶ projection.obj moduleColor :=
    ⟨Option.map fun _ ↦ point, rfl⟩
  have h : FinitePointed.IsFiberwiseOrder f (fun a b ↦ a.down ≤ b.down) :=
    ⟨fun _ _ _ ↦ ⟨point, rfl, rfl⟩, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_trans,
      fun _ _ h k ↦ ULift.ext (le_antisymm h k), fun _ _ _ _ _ ↦ le_total _ _⟩
  let op : actionObject.{u}.1 ⟶ moduleColor.1 :=
    FiberOrderedOperators.Hom.ofRel f _ h
  refine ⟨⟨op, (isOperation_iff op).2 ⟨fun _ _ _ _ ↦ trivial, ?_⟩⟩, fun _ ↦ rfl⟩
  intro j _
  obtain rfl : j = point := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨second, rfl, rfl, fun _ hi _ ↦ hi, fun x _ ↦ ?_⟩
  exact (FiberOrderedOperators.Hom.rel_ofRel (S := actionObject.1) (T := moduleColor.1)
    h x second).2 (Fin.le_last x.down)

/-- The two inert projections give the direct sum used to define the action. -/
private theorem exists_actionProjections :
    ∃ (l : actionObject.{u} ⟶ algebraColor) (r : actionObject.{u} ⟶ moduleColor),
      projection.map l = ρ (projection.obj actionObject) first ∧
      projection.map r = ρ (projection.obj actionObject) second ∧
      projection.IsStronglyCocartesian (ρ (projection.obj actionObject) first) l ∧
      projection.IsStronglyCocartesian (ρ (projection.obj actionObject) second) r := by
  obtain ⟨l, hl, hcl⟩ := exists_map_eq_of_isInert (X := actionObject.{u}) (Y := algebraColor)
    (ρ _ first) (isInert_ρ _ _) fun i j h ↦ by
      obtain rfl : i = first := Option.some.inj
        ((comp_ρ_toFun_eq_some_iff (𝟙 _) first j (some i)).1 h)
      exact ⟨fun e ↦ False.elim (Fin.zero_ne_one (congrArg ULift.down
        (show first = second from e))), fun e ↦ False.elim e⟩
  obtain ⟨r, hr, hcr⟩ := exists_map_eq_of_isInert (X := actionObject.{u}) (Y := moduleColor)
    (ρ _ second) (isInert_ρ _ _) fun i j h ↦ by
      obtain rfl : i = second := Option.some.inj
        ((comp_ρ_toFun_eq_some_iff (𝟙 _) second j (some i)).1 h)
      exact ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  exact ⟨l, r, hl, hr, hcl, hcr⟩

private def inputColor : ULift.{u} (Fin 2) → LeftModuleOperators.{u} :=
  fun i ↦ match i with
  | ⟨0⟩ => algebraColor
  | ⟨1⟩ => moduleColor

private def inputLeg (l : actionObject.{u} ⟶ algebraColor) (r : actionObject.{u} ⟶ moduleColor) :
    ∀ i, actionObject ⟶ inputColor i :=
  fun i ↦ match i with
  | ⟨0⟩ => l
  | ⟨1⟩ => r

variable {X K : SSet.{u}} {q : X ⟶ nerve LeftModuleOperators.{u}}

/-- The map from the binary product to the product indexed by the two inputs. -/
private noncomputable def inputProjection (q : X ⟶ nerve LeftModuleOperators.{u}) :
    ∀ i, strictFiber q (ComposableArrows.mk₀ algebraColor) ⊗ ModuleFiber q ⟶
      strictFiber q (ComposableArrows.mk₀ (inputColor i)) :=
  fun i ↦ match i with
  | ⟨0⟩ => fst _ _
  | ⟨1⟩ => snd _ _

variable [X.Quasicategory]

/-- A coCartesian fibration of ∞-operads over the left module operad supplies an action
functor and compatible transports for the projections and the action. -/
private theorem exists_moduleAction (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) :
    ∃ (l : actionObject.{u} ⟶ algebraColor) (r act : actionObject.{u} ⟶ moduleColor),
      IsActionDiagram l r act ∧ ∃ FA FM L HA HM HL,
        IsEdgeTransport q (operatorEdge l) FA HA ∧
        IsEdgeTransport q (operatorEdge r) FM HM ∧
        IsEdgeTransport q (operatorEdge act) L HL ∧
        ∃ T : strictFiber q (ComposableArrows.mk₀ algebraColor) ⊗ ModuleFiber q ⟶ ModuleFiber q,
          AreHomotopic (lift FA FM ≫ T) L := by
  obtain ⟨l, r, hl, hr, hcl, hcr⟩ := exists_actionProjections.{u}
  obtain ⟨act, ha⟩ := exists_binaryAction.{u}
  have hd : IsActionDiagram l r act := by
    refine ⟨?_, ?_, ?_, ?_, ha⟩ <;> first | rw [hl]; rfl | rw [hr]; rfl
  have hs : IsDirectSum leftModuleOperad (N := projection.obj actionObject)
      (fun i ↦ ComposableArrows.mk₀ (inputColor i)) (ComposableArrows.mk₀ actionObject)
      (fun i ↦ operatorEdge (inputLeg l r i)) := by
    refine ⟨nerveMap_app_mk₀ projection _, fun i ↦ ?_⟩
    change ULift.{u} (Fin 2) at i
    match i with
    | ⟨0⟩ => exact isCocartesianLift_nerveMap l (ρ (projection.obj actionObject) first)
    | ⟨1⟩ => exact isCocartesianLift_nerveMap r (ρ (projection.obj actionObject) second)
  obtain ⟨G, F, L, hF, ⟨HL, hL⟩, hG⟩ :=
    isInfinityOperad_leftModule.exists_isTensorFunctor hq hX hs (operatorEdge act)
  obtain ⟨HA, hA⟩ := hF first
  obtain ⟨HM, hM⟩ := hF second
  refine ⟨l, r, act, hd, F first, F second, L, HA, HM, HL, hA, hM, hL,
    Pi.lift (inputProjection q) ≫ G, ?_⟩
  have he : lift (F first) (F second) ≫ Pi.lift (inputProjection q) = Pi.lift F := by
    apply Pi.hom_ext
    intro i
    erw [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π]
    match i with
    | ⟨0⟩ => exact lift_fst _ _
    | ⟨1⟩ => exact lift_snd _ _
  erw [← Category.assoc, he]
  exact hG

/-- A diagram of left modules over a fixed algebra has a colimit preserved by the forgetful
functor if the underlying diagram has a colimit preserved by every endofunctor of the module
fiber. -/
public theorem exists_isColimitDiagram_leftModulesOver_of_absolute
    (hq : IsCocartesianFibration q) (hX : IsInfinityOperad (q ≫ leftModuleOperad))
    {a : (LeftModuleAlgebras q) _⦋0⦌}
    (p : K ⟶ LeftModulesOver q a) {p₀ : simplicialRightCone K ⟶ ModuleFiber q}
    (hp : simplicialRightConeDiagram.app K ≫ p₀ = p ≫ underlyingModuleOver q a)
    (hp₀ : IsColimitDiagram p₀)
    (hpres : ∀ F : ModuleFiber q ⟶ ModuleFiber q, IsColimitDiagram (p₀ ≫ F)) :
    ∃ c, simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ underlyingModuleOver q a) := by
  obtain ⟨_, _, _, hd, _, _, _, _, _, _, hA, hM, hL, T, hT⟩ := exists_moduleAction hq hX
  exact exists_isColimitDiagram_leftModulesOver hd hA hM hL hT hq hX p hp hp₀
    fun c ↦ hpres (lift (SSet.const c) (𝟙 _) ≫ T)

/-- If the underlying diagram has a colimit preserved by every endofunctor of the module
fiber, a cone on the diagram of modules is a colimit exactly when its image is. -/
public theorem isColimitDiagram_leftModulesOver_iff_of_absolute
    (hq : IsCocartesianFibration q) (hX : IsInfinityOperad (q ≫ leftModuleOperad))
    {a : (LeftModuleAlgebras q) _⦋0⦌}
    (c : simplicialRightCone K ⟶ LeftModulesOver q a) {p₀ : simplicialRightCone K ⟶ ModuleFiber q}
    (hp : simplicialRightConeDiagram.app K ≫ p₀ =
      simplicialRightConeDiagram.app K ≫ c ≫ underlyingModuleOver q a)
    (hp₀ : IsColimitDiagram p₀)
    (hpres : ∀ F : ModuleFiber q ⟶ ModuleFiber q, IsColimitDiagram (p₀ ≫ F)) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ underlyingModuleOver q a) := by
  obtain ⟨_, _, _, hd, _, _, _, _, _, _, hA, hM, hL, T, hT⟩ := exists_moduleAction hq hX
  exact isColimitDiagram_leftModulesOver_iff hd hA hM hL hT hq hX c hp hp₀
    fun x ↦ hpres (lift (SSet.const x) (𝟙 _) ≫ T)

end HigherAlgebra
