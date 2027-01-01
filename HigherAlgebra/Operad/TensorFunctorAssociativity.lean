module

public import HigherAlgebra.Operad.TensorFunctor
public import HigherAlgebra.Operad.MultimorphismSpace
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.Examples
-- Reuse the maps forgetting or separating the last input and their projection formulas.
import all HigherAlgebra.Operad.SymmetricMonoidalSubcategory
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Associativity of a supplied binary tensor functor

Both adjacent block collapses followed by the binary fold give the same ternary fold.
This compares the two ways of tensoring the moving edge in HA 4.8.2.7.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift comp_lift_assoc)
open HigherAlgebra.FinitePointed (allToOne ρ)
open HigherToposTheory (AreHomotopic IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

local notation "one" => ComposableArrows.mk₀ (FinitePointed.obj 1)
local notation "two" => FinitePointed.obj 2
local notation "three" => FinitePointed.obj 3

private def forgetFirst : FinitePointed.obj.{u} 3 ⟶ two :=
  ⟨fun x ↦ x.bind fun i ↦ if i.down.val = 0 then none
    else some ⟨⟨i.down.val - 1, by
      have hi : i.down.val < 3 := i.down.isLt
      change i.down.val - 1 < 2
      omega⟩⟩, rfl⟩

private def firstOrRest : FinitePointed.obj.{u} 3 ⟶ two :=
  ⟨Option.map fun i ↦ ⟨if i.down.val = 0 then 0 else 1⟩, rfl⟩

variable {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}}
  {G : (strictFiber q one ⊗ strictFiber q one : SSet.{u}) ⟶ strictFiber q one}

/-- The two parenthesizations of the supplied tensor are homotopic as maps out of the
threefold product of the underlying ∞-category. -/
theorem IsTensorFunctor.areHomotopic_assoc (hq : IsCocartesianFibration q)
    (hq' : IsInfinityOperad q)
    (hG : IsTensorFunctor q (T' := fun _ : ULift.{u} (Fin 2) ↦ one)
      (fun i ↦ nerve.edgeMk (ρ two i)) (nerve.edgeMk (allToOne two))
      (lift (Pi.π (fun _ ↦ strictFiber q one) ⟨0⟩) (Pi.π (fun _ ↦ strictFiber q one) ⟨1⟩) ≫ G)) :
    let π₃ := Pi.π (fun _ : ULift.{u} (Fin 3) ↦ strictFiber q one)
    AreHomotopic (lift (lift (π₃ ⟨0⟩) (π₃ ⟨1⟩) ≫ G) (π₃ ⟨2⟩) ≫ G)
      (lift (π₃ ⟨0⟩) (lift (π₃ ⟨1⟩) (π₃ ⟨2⟩) ≫ G) ≫ G) := by
  dsimp only
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have qf := quasicategory_strictFiber (p := q) one
  have qf' := quasicategory_strictFiber (p := q) (nerveEquiv.symm (FinitePointed.obj 1))
  choose T hT using fun a : three ⟶ FinitePointed.obj 1 ↦
    exists_isEdgeTransport hq (nerve.edgeMk a)
  -- Evaluate the same binary comparison after transport along any of the four maps to ⟨2⟩.
  have pair (a : three ⟶ two) :
      AreHomotopic (lift (T (a ≫ ρ two ⟨0⟩)) (T (a ≫ ρ two ⟨1⟩)) ≫ G)
        (T (a ≫ allToOne two)) := by
    obtain ⟨A, _, hA⟩ := exists_isEdgeTransport hq (nerve.edgeMk a)
    obtain ⟨F, B, hF, ⟨_, hB⟩, e⟩ := hG
    have proj (i : ULift.{u} (Fin 2)) :=
      (hT (a ≫ ρ two i)).choose_spec.areHomotopic hq
        (hA.exists_comp ((nerve.nonempty_compStruct_iff a (ρ two i) _).2 rfl).some
          (hF i).choose_spec).choose_spec
    have fold := (hA.exists_comp ((nerve.nonempty_compStruct_iff a (allToOne two) _).2 rfl).some
      hB).choose_spec.areHomotopic hq (hT _).choose_spec
    refine (((proj ⟨0⟩).lift (proj ⟨1⟩)).comp_right G).trans (AreHomotopic.trans ?_ fold)
    erw [comp_lift_assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π] at e
    have h := e.comp_left A
    erw [comp_lift_assoc] at h
    exact h
  have hq₁ : IsInfinityOperad (q ≫ 𝟙 _) := by rwa [Category.comp_id]
  have eqv := isInfinityOperad_id.categoricalEquivalences_lift hq hq₁
    (isDirectSum_edgeMk_ρ three) (fun i ↦ hT (ρ three i))
  refine ((HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
    _).2 eqv).areHomotopic_of_comp ?_
  simp only [comp_lift_assoc]
  erw [Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π]
  have ab := pair (forgetLast 2)
  have left := pair (lastOrFirst 2)
  rw [forgetLast_ρ, forgetLast_ρ] at ab
  rw [lastOrFirst_ρ_zero, lastOrFirst_ρ_one, lastOrFirst_allToOne] at left
  have bc := pair forgetFirst
  have right := pair firstOrRest
  have b : forgetFirst.{u} ≫ ρ two ⟨0⟩ = ρ three ⟨1⟩ := by
    refine hom_ext fun ⟨i⟩ ↦ ?_
    change Fin 3 at i
    fin_cases i <;> rfl
  have c : forgetFirst.{u} ≫ ρ two ⟨1⟩ = ρ three ⟨2⟩ := by
    refine hom_ext fun ⟨i⟩ ↦ ?_
    change Fin 3 at i
    fin_cases i <;> rfl
  have a : firstOrRest.{u} ≫ ρ two ⟨0⟩ = ρ three ⟨0⟩ := by
    refine hom_ext fun ⟨i⟩ ↦ ?_
    change Fin 3 at i
    fin_cases i <;> rfl
  have rest : firstOrRest.{u} ≫ ρ two ⟨1⟩ = forgetFirst ≫ allToOne two := by
    refine hom_ext fun ⟨i⟩ ↦ ?_
    change Fin 3 at i
    fin_cases i <;> rfl
  have fold : firstOrRest.{u} ≫ allToOne two = allToOne three := hom_ext fun _ ↦ rfl
  rw [b, c] at bc
  rw [a, rest, fold] at right
  exact (((ab.lift (.refl _)).comp_right G).trans left).trans
    ((((AreHomotopic.refl _).lift bc).comp_right G).trans right).symm

end HigherAlgebra.Operad
