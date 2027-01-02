module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.ConcatenationColimits
import HigherAlgebra.Monoidal.RelativeTensorFunctor.OperadicColimitsForward
import HigherAlgebra.Monoidal.RelativeTensorFunctor.WeakColimitInvariance
import HigherAlgebra.Operad.ConcatenationComparison
import HigherAlgebra.Operad.ConcatenationProjections

/-!
# Operadic colimits and one concatenation functor

A cone is an operadic colimit if its sums with all fixed objects are weak operadic colimits. We show
that it is enough to test this with one strict binary concatenation functor.
-/

public section

open CategoryTheory HigherAlgebra.Operad Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Operad.ConcatenationUniqueness HigherAlgebra.Operad.StrictConcatenation
open LeanFormalizations.Quasicategories (simplicialJoin)
open scoped Simplicial

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

variable {O C K : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

/-- A cone is an operadic colimit if its concatenations with all fixed objects are weak operadic
colimits, for one strict binary concatenation functor. -/
theorem isOperadicColimit_of_isWeakOperadicColimit_concat [InnerFibration q]
    (hp : IsInfinityOperad (q ≫ r))
    {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})}
    {F : (∏ᶜ fun _ : Fin 2 ↦ (actSub (q ≫ r) : SSet.{u})) ⟶ (actSub (q ≫ r) : SSet.{u})}
    (hF : IsConcat 2 (q ≫ r) F)
    (hc : ∀ y : (actSub (q ≫ r) : SSet.{u}) _⦋0⦌,
      isWeakOperadicColimit r q (c ≫ (activeSubcomplexIso (q ≫ r)).hom ≫
        Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const y) ≫ F ≫
          (activeSubcomplexIso (q ≫ r)).inv)) :
    isOperadicColimit r q c := by
  intro Y
  let y : (actSub (q ≫ r) : SSet.{u}) _⦋0⦌ := ⟨Y, mem_actSub_vertex (q ≫ r) Y⟩
  obtain ⟨G, hG⟩ := exists_isAddRightFunctor hp Y
  obtain ⟨β, hβ⟩ := hG.hasProjectionData
  let g := (activeSubcomplexIso (q ≫ r)).hom ≫
    Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const y)
  have hd := (hasProjectionData_of_isConcat hF).precomp g
  have hg : (fun i ↦ g ≫ Pi.π (fun _ : Fin 2 ↦ (actSub (q ≫ r) : SSet.{u})) i) =
      fun i : Fin 2 ↦ if i = 0 then (activeSubcomplexIso (q ≫ r)).hom else SSet.const y := by
    funext i
    rw [Category.assoc, Pi.lift_comp_π]
    split_ifs
    · exact Category.comp_id _
    · exact SSet.comp_const _ _
  rw [hg] at hd
  refine ⟨G, hG, (isWeakOperadicColimit_iff_of_areHomotopic ?_).1 (hc y)⟩
  have h := (areHomotopic_of_projectionData hp hd hβ).comp_left c
  simpa only [g, Category.assoc, activeSubcomplexIso_inv_ι] using h

end HigherAlgebra.Monoidal.RelativeTensorFunctor
