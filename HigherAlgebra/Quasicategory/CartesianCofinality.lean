module

public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter4.Cofinality
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.Cofinality
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter5.FilteredInitialFiber

/-!
# Base change of weak equivalences over Kan complexes

For a Cartesian fibration the category in Quillen's Theorem A has the
homotopy type of the strict fiber. Over a Kan complex, a categorical
fibration is both Cartesian and coCartesian. If it is a weak homotopy
equivalence, its fibers are therefore weakly contractible and every
pullback is both left and right cofinal.

In [HA 2.3.3.23(2), p. 268](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=268)
only the target unary fiber is assumed Kan. The last result works with
the original square before restricting to that fiber.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsLeftCofinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {E S T P : SSet.{u}} {p : E ⟶ S}

/-- For a Cartesian fibration, the strict fiber computes the homotopy
type of the category occurring in the Quillen A test. -/
private theorem fiber_iff [S.Quasicategory] (hp : IsCartesianFibration p) (s : S _⦋0⦌) :
    IsWeaklyContractible (pullback p (SSet.const s : Δ[0] ⟶ S)) ↔
      IsWeaklyContractible (pullback p (simplicialUndercategoryProjection
        (SSet.const s : Δ[0] ⟶ S))) := by
  let q := simplicialUndercategoryProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  let d := simplicialUndercategoryIdVertex s
  have := quasicategory_simplicialUndercategory (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  have h := IsPullback.of_hasPullback p q
  have i := IsPullback.of_hasPullback (pullback.snd p q)
    (SSet.const d : (Δ[0] : SSet.{u}) ⟶ _)
  have w := i.paste_horiz h
  rw [SSet.const_comp, show q.app (op ⦋0⦌) d = s from
    simplicialUndercategoryProjection_app_idVertex s] at w
  exact (isWeaklyContractible_iff_of_iso w.isoPullback).symm.trans
    (isWeaklyContractible_initialFiber_iff_of_isPullback i
      (isCartesianFibration_of_isPullback h hp)
      ((SimplicialMap.isHInitial_iff_isInitial d).2 (isInitial_simplicialUndercategoryIdVertex s)))

/-- Over a quasicategory the fiber condition of HTT 4.1.3.2 is necessary as well. -/
theorem isCofinal_iff_isWeaklyContractible_fibers [S.Quasicategory] (hp : IsCartesianFibration p) :
    IsCofinal p ↔ ∀ s : S _⦋0⦌, IsWeaklyContractible (pullback p (SSet.const s : Δ[0] ⟶ S)) :=
  (isCofinal_iff_isWeaklyContractible_pullback p).trans
    (forall_congr' fun s ↦ (fiber_iff hp s).symm)

/-- A categorical fibration over a Kan complex which is a weak homotopy
equivalence is cofinal in both directions after arbitrary base change. -/
theorem cofinalities_of_isPullback_of_kanBase [S.KanComplex]
    {r : P ⟶ E} {a : P ⟶ T} {g : T ⟶ S}
    (sq : IsPullback r a p g) (hp : categoricalFibrations p)
    (hw : simplicialGeometricWeakEquivalences p) :
    IsCofinal a ∧ IsLeftCofinal a := by
  have hc := isCartesianFibration_iff_categoricalFibrations_of_kanComplex.mpr hp
  have hd := isCocartesianFibration_iff_categoricalFibrations_of_kanComplex.mpr hp
  have hf := (isCofinal_iff_isWeaklyContractible_fibers hc).mp
    ((isCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex p).mpr hw)
  have h (t : T _⦋0⦌) : IsWeaklyContractible (pullback a (SSet.const t : Δ[0] ⟶ T)) := by
    have i := (IsPullback.of_hasPullback a (SSet.const t : Δ[0] ⟶ T)).paste_horiz sq
    rw [SSet.const_comp] at i
    exact (isWeaklyContractible_iff_of_iso i.isoPullback).mpr (hf _)
  exact ⟨isCofinal_of_isCartesianFibration_of_isWeaklyContractible_fibers
    (isCartesianFibration_of_isPullback sq hc) h,
    isLeftCofinal_of_isCocartesianFibration_of_isWeaklyContractible_fibers
    (isCocartesianFibration_of_isPullback sq hd) h⟩

/-- Let the change of base `g` factor through a Kan complex `S`. It suffices
that the restriction of the categorical fibration `q` to `S` be a weak
homotopy equivalence. -/
theorem cofinalities_of_isPullback_over_kanBase [S.KanComplex]
    {X Y : SSet.{u}} {q : X ⟶ Y} {i : E ⟶ X} {j : S ⟶ Y}
    {b : P ⟶ X} {a : P ⟶ T} {g : T ⟶ Y}
    (sq : IsPullback b a q g) (bc : IsPullback i p q j)
    (k : T ⟶ S) (hk : k ≫ j = g) (hq : categoricalFibrations q)
    (hw : simplicialGeometricWeakEquivalences p) :
    IsCofinal a ∧ IsLeftCofinal a := by
  subst g
  have w : b ≫ q = (a ≫ k) ≫ j := sq.w.trans (Category.assoc _ _ _).symm
  have r : IsPullback (bc.lift b (a ≫ k) w) a p k :=
    IsPullback.of_right (by rw [bc.lift_fst]; exact sq) (bc.lift_snd _ _ _) bc
  exact cofinalities_of_isPullback_of_kanBase r (categoricalFibrations.of_isPullback bc hq) hw

end HigherAlgebra.Quasicategory
