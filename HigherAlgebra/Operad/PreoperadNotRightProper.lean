module

public import HigherAlgebra.Operad.ConstantPreoperads
import HigherAlgebra.MarkedSimplicialSet.ConstantModel
import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarkingFibrations
import HigherToposTheory.Chapter2.JoyalNotRightProper
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

/-!
# The model structure for ∞-operads is not right proper

The model structure for ∞-operads is not right proper (`not_isRightProper`). The counterexample
comes from the Joyal model structure. The inclusion of the inner horn into the triangle `Δ[2]` is a
categorical equivalence, the edge `{0, 2}` of `Δ[2]` is a categorical fibration, and the base change
is the inclusion of the two vertices into `Δ[1]`, which is not a categorical equivalence. We mark
the degenerate edges and use the constant maps to `⟨1⟩`. By the comparison with marked simplicial
sets this square has the same properties in the model structure for ∞-operads.

The point `⟨1⟩` is not an ∞-operad (`not_isMarkedOperad_point`).
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.SimplicialCategory HomotopicalAlgebra
open HigherAlgebra.Operad.SmallInfinityOperad (vertexOne)
open HigherToposTheory (IsRightProper MarkedSSet simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedCartesianExcellentModel SSet
open HigherToposTheory.MarkedSSet (absoluteCartesianEquivalences)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- An edge of a standard simplex is an equivalence only if it is constant. -/
private theorem exists_const_eq {n : ℕ} (e : (Δ[1] : SSet.{u}) ⟶ Δ[n])
    (he : HigherToposTheory.IsEquivalenceEdge e) : ∃ x, SSet.const x = e := by
  obtain ⟨I⟩ := (isEquivalenceEdge_iff_nonempty_invStruct e).1 he
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  rw [Equiv.apply_symm_apply] at I
  have h₁ : s 1 ≤ s 0 :=
    HigherToposTheory.le_of_hom_homotopyCategory_stdSimplex (HomotopyCategory.homMk I.inv)
  have h₀ : s 0 ≤ s 1 := stdSimplex.monotone_apply s (Fin.zero_le 1)
  refine ⟨Δ[n].δ 1 s, SSet.yonedaEquiv.injective ?_⟩
  rw [Equiv.apply_symm_apply]
  refine Eq.trans (b := Δ[n].σ 0 (Δ[n].δ 1 s)) ?_ ?_
  · exact congrArg (fun k ↦ (Δ[n] : SSet.{u}).map k (Δ[n].δ 1 s))
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  · ext j
    fin_cases j
    · rfl
    · exact congrArg Fin.val (le_antisymm h₀ h₁)

/-- The equivalences of a standard simplex are its degenerate edges. -/
private def flatIso (n : ℕ) :
    MarkedSSet.flat.obj (Δ[n] : SSet.{u}) ≅ equivalenceMarking Δ[n] where
  hom := ⟨𝟙 _, by
    rintro _ ⟨x, rfl⟩
    exact HigherToposTheory.isEquivalenceEdge_const x⟩
  inv := ⟨𝟙 _, fun {e} he ↦ exists_const_eq e he⟩
  hom_inv_id := MarkedSSet.hom_ext (Category.id_comp _)
  inv_hom_id := MarkedSSet.hom_ext (Category.id_comp _)

attribute [local instance] absoluteCartesianModelCategory

private theorem fibration_flat_map {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n])
    (hf : categoricalFibrations f) : Fibration (MarkedSSet.flat.map f) := by
  rw [fibration_iff, ← trivialCofibrations_rlp, trivialCofibrations,
    absoluteCartesianModelCategory_cofibrations, absoluteCartesianModelCategory_weakEquivalences]
  let e : Arrow.mk (MarkedSSet.flat.map f) ≅ Arrow.mk (equivalenceMarkingMap f) :=
    Arrow.isoMk (flatIso m) (flatIso n)
      (MarkedSSet.hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact (MorphismProperty.arrow_mk_iso_iff _ e).2 (rlp_equivalenceMarkingMap
    ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations f).2 hf))

private theorem weakEquivalence_flat_map_iff {A B : SSet.{u}} (f : A ⟶ B) :
    WeakEquivalence (MarkedSSet.flat.map f) ↔ IsCategoricalEquivalence f := by
  rw [weakEquivalence_iff, absoluteCartesianModelCategory_weakEquivalences]
  exact HigherToposTheory.MarkedSSet.isCartesianEquivalence_flatOverPointMap_iff f

/-- The model structure for ∞-operads is not right proper. -/
theorem not_isRightProper [ModelCategory (MarkedOver inertEdges.{u})]
    (hC : ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), Cofibration f ↔ Mono f.hom.left.hom)
    (hW : ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
      ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z)) :
    ¬ IsRightProper (MarkedOver inertEdges.{u}) := by
  intro h
  have hC' := cofibration_const_map_iff hC
  have hW' := weakEquivalence_const_map_iff hW
  have sq := isPullback_const_map const_vertexOne_mem
    (isPullback_flat_map HigherToposTheory.isPullback_boundary_one_horn_two_one.{u})
  have h₁ := (fibration_const_map_iff const_vertexOne_mem hC' hW' _).2
    (fibration_flat_map _ HigherToposTheory.categoricalFibrations_stdSimplex_δ_one.{u})
  have h₂ := (hW' _).2 ((weakEquivalence_flat_map_iff _).2
    HigherToposTheory.SimplicialMap.isCategoricalEquivalence_horn_two_one.{u})
  have h₃ := (HigherToposTheory.isRightProper_iff _).1 h sq h₁ h₂
  exact HigherToposTheory.SimplicialMap.not_isCategoricalEquivalence_boundary_one
    ((weakEquivalence_flat_map_iff _).1 ((hW' _).1 h₃))

/-- The point `⟨1⟩` with its constant edge marked is not an ∞-operad, because an ∞-operad has an
object over `⟨0⟩`. -/
theorem not_isMarkedOperad_point : ¬ IsMarkedOperad (point const_vertexOne_mem.{u}) := by
  rintro ⟨_, ⟨-, -, h⟩, -⟩
  obtain ⟨y, -, hy, -⟩ := h (FinitePointed.obj 0) (fun i ↦ i.down.elim0) fun i ↦ i.down.elim0
  have h : FinitePointed.obj.{u} 1 = FinitePointed.obj 0 :=
    congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) hy
  exact one_ne_zero (congrArg FinitePointed.arity h)

end HigherAlgebra.Operad
