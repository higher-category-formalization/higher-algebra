module

public import HigherAlgebra.Localization.FiberwiseReflection
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Localization.LocalizationUnits
public import HigherAlgebra.Quasicategories.Triangles
import HigherAlgebra.Localization.InvertingEdgeClasses
import all HigherToposTheory.Chapter5.AdjunctionUnit
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.LeftExactLocalizations.RightImageUnit
import HigherToposTheory.Chapter7.SheafStalks

/-!
# Descent through a reflection

An arrow into the reflective subcategory inverted by both the reflector and a
functor detects that the functor inverts the corresponding component of the unit.
The witnesses need not be chosen naturally.
-/

universe u

namespace HigherAlgebra.Localization

open CategoryTheory Opposite HigherToposTheory
open HigherAlgebra.Localization HigherAlgebra.Quasicategories
open HigherToposTheory.SliceClassification (homEdge homEdge_naturality homEdge_yoneda)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

/-- A functor which inverts a reflection arrow at each object factors through the
reflector up to natural equivalence. -/
public theorem areHomotopic_of_pointwise_reflections
    {X Y D : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] [D.Quasicategory]
    {L : X ⟶ Y} {R : Y ⟶ X} (hLR : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) (H : X ⟶ D)
    (h : ∀ x : X _⦋0⦌, ∃ (y : Y _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ X),
      IsArrow e x (R.app (op ⦋0⦌) y) ∧ IsEquivalenceEdge (e ≫ L) ∧ IsEquivalenceEdge (e ≫ H)) :
    AreHomotopic H (L ≫ R ≫ H) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hLR
  have unit_iso (y : Y _⦋0⦌) : IsIso (homMk (homEdge η (R.app (op ⦋0⦌) y))) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 (η.component_invStruct_at_right_image hη hR y)
  refine areHomotopic_of_pointwise_isIso (η.h ≫ H) ?_ ?_ fun x ↦ ?_
  · rw [← Category.assoc, η.h₀, Category.id_comp]
  · rw [← Category.assoc, η.h₁, Category.assoc]
  obtain ⟨y, e, he, hL, hH⟩ := h x
  obtain ⟨a, rfl⟩ := he.exists_edge
  have h₁ := (isEquivalenceEdge_yonedaEquiv_symm_comp_iff a L).1 hL
  have h₂ := (isEquivalenceEdge_yonedaEquiv_symm_comp_iff a H).1 hH
  have hn := congrArg (mapHomotopyCategory H).map (homEdge_naturality η a)
  rw [Functor.map_comp, Functor.map_comp] at hn
  rw [← Category.assoc, ← homEdge_yoneda]
  apply (isEquivalenceEdge_yonedaEquiv_symm_comp_iff (homEdge η x) H).2
  have h₃ : IsIso ((mapHomotopyCategory R).map (homMk (a.map L))) := inferInstance
  refine (isIso_comp_right_iff _ ((mapHomotopyCategory H).map
    ((mapHomotopyCategory R).map (homMk (a.map L))))).1 ?_
  change IsIso ((mapHomotopyCategory H).map (homMk (homEdge η x)) ≫
    (mapHomotopyCategory H).map (homMk (a.map (L ≫ R))))
  rw [← hn]
  exact (isIso_comp_left_iff (homMk (a.map H))
    ((mapHomotopyCategory H).map (homMk (homEdge η (R.app (op ⦋0⦌) y))))).2
    (@Functor.map_isIso _ _ _ _ _ _ (mapHomotopyCategory H) _ (unit_iso y))

end HigherAlgebra.Localization
