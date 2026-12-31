module

public import HigherAlgebra.Limits.EndofunctorTower
public import HigherAlgebra.Pointed.LoopTower
import all HigherAlgebra.Limits.EndofunctorTower
import all HigherToposTheory.Chapter7.ProductFiniteLimits
import all HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter6.ProductLimits
import HigherAlgebra.Pointed.CofiberSequences

/-!
# A zero object in the tower of loops

The loop functor preserves finite limits, which the levels of its tower detect.
Consequently a final object in the tower is levelwise final, hence levelwise
initial. Initiality lifts through the homotopy pullback defining the tower.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open SSet Opposite HigherToposTheory HigherAlgebra.Pointed HigherAlgebra.Limits
open LeanFormalizations.Quasicategories (IsPointed IsZero IsFinal IsInitial)
open scoped Simplicial

universe u
namespace HigherAlgebra.Pointed
open HigherAlgebra.Limits.EndofunctorTower
noncomputable section
variable {C : SSet.{u}}

private theorem isInitial_of_levels [C.Quasicategory] (f : C ⟶ C) (x : (tower f) _⦋0⦌)
    (hx : ∀ n, IsInitial C ((level f n).app (op ⦋0⦌) x)) : IsInitial (tower f) x := by
  let : ∀ n, ((Y f).obj (op n)).Quasicategory := fun _ => inferInstanceAs C.Quasicategory
  let : (tower f).Quasicategory := quasicategory_towerHomotopyEqualizer (Y f)
  let : (P f).Quasicategory := quasicategory_pi_of_factors (fun _ => inferInstance)
  let : ((ihom J).obj (P f)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (P f ⊗ P f).Quasicategory := SSet.quasicategory_of_innerFibration (snd _ _)
  let d := AmbientTower.towerDiagShift (Y f)
  let e := AmbientTower.towerCoherentEval (Y f)
  have : InnerFibration e :=
    ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).mp
      (AmbientTower.categoricalFibrations_towerCoherentEval (Y f))).1
  have hp : IsInitial (P f) ((a f).app (op ⦋0⦌) x) :=
    (isInitial_pi_iff _).mpr (fun m => hx m.down)
  have path_iff (j : J _⦋0⦌) :=
    isInitial_image_iff_of_joyalEquivalence
      (categoricalEquivalence_of_rlp_monomorphisms
        (AssociatedRelativeOvercategory.coherentEvaluation_rlp (P f) j)) ((b f).app (op ⦋0⦌) x)
  have he : IsInitial ((ihom J).obj (P f)) ((b f).app (op ⦋0⦌) x) := by
    apply (path_iff SSet.coherentIso.x₀).mp
    have h := congrArg (· ≫ fst (P f) (P f)) (pullback.condition (f := d) (g := e))
    unfold e d at h
    erw [Category.assoc, Category.assoc, AmbientTower.towerDiagShift,
      AmbientTower.towerCoherentEval, lift_fst, lift_fst, Category.comp_id] at h
    change IsInitial (P f) ((b f ≫ ev SSet.coherentIso.x₀ _).app (op ⦋0⦌) x)
    erw [← h]
    exact hp
  apply isInitial_of_isPullback (IsPullback.of_hasPullback d e).flip x he hp
  apply (HigherToposTheory.isInitial_prod_iff _ _).mpr
  constructor
  · change IsInitial (P f) ((b f ≫ e ≫ fst _ _).app (op ⦋0⦌) x)
    have h : e ≫ fst (P f) (P f) = ev SSet.coherentIso.x₀ (P f) := lift_fst _ _
    rw [h]
    exact (path_iff SSet.coherentIso.x₀).mpr he
  · change IsInitial (P f) ((b f ≫ e ≫ snd _ _).app (op ⦋0⦌) x)
    have h : e ≫ snd (P f) (P f) = ev SSet.coherentIso.x₁ (P f) := lift_snd _ _
    rw [h]
    exact (path_iff SSet.coherentIso.x₁).mpr he

/-- The homotopy limit of the loop tower of a pointed quasicategory with
finite limits is pointed. This is the zero object used in HA 1.4.2.24. -/
public theorem IsLoopSection.isPointed_loopTower [C.Quasicategory] (hc : IsPointed C)
    (lim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ q : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q)
    {t : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (ht : IsLoopSection t) :
    IsPointed (tower (loopFunctor t)) := by
  let f := loopFunctor t
  let K : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hi : Limits.IsInitial K := Subcomplex.isInitialBot
  have hp : AdmitsPullbacks C := fun p => lim _ p
  obtain ⟨exist, detect⟩ := ht.limitDiagrams_loopTower hc hp (lim K)
  obtain ⟨q, _, hq⟩ := exist (hi.to (tower f))
  let x := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ q)
  have hx : IsFinal (tower f) x := (isLimitDiagram_iff_isFinal_of_isInitial hi q).mp hq
  refine ⟨x, isInitial_of_levels f x (fun n => ?_), hx⟩
  have h : IsLimitDiagram (q ≫ level f n) := (detect q).mp hq n
  obtain ⟨z, hz⟩ := hc
  apply (isZero_of_isFinal hz (x := (level f n).app (op ⦋0⦌) x) ?_).1
  unfold x
  erw [← SSet.yonedaEquiv_comp, Category.assoc]
  exact (isLimitDiagram_iff_isFinal_of_isInitial hi _).mp h

end
end HigherAlgebra.Pointed
