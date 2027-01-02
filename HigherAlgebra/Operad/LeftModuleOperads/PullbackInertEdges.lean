module

public import HigherAlgebra.Operad.OperadFibration
import HigherAlgebra.Operad.MonoidalEnvelope
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.ProductProjection
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Inert edges of a base change of a fibration of ∞-operads

Let `q : X ⟶ B` be a fibration of ∞-operads, let `b : O ⟶ B` be a map of ∞-operads, and let `T` be
the fiber product of `X` and `O` over `B`. An edge of `T` with inert image in `O` is inert if and
only if its image in `X` is inert (`IsOperadFibration.isInertEdge_iff_of_isPullback`).

Both conditions say that the edge is coCartesian relative to the base. An inert edge of `B` has an
inert lift to `X` with a given source, so a coCartesian edge of `T` over it has a coCartesian image
in `X`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {B O T X : SSet.{u}} [B.Quasicategory] [O.Quasicategory] [X.Quasicategory]
  {p : X ⟶ FinitePointed.nerve.{u}} {s : B ⟶ FinitePointed.nerve.{u}}
  {r : O ⟶ FinitePointed.nerve.{u}} {q : X ⟶ B} {b : O ⟶ B} {k : T ⟶ X} {t : T ⟶ O}

/-- An edge of the base change `T` of a fibration of ∞-operads `q` along a map of ∞-operads `b` with
inert image in `O` is inert if and only if its image in `X` is inert. -/
theorem IsOperadFibration.isInertEdge_iff_of_isPullback (hq : IsOperadFibration p s q)
    (hp : HasInertLifts p) (hb : IsOperadMap r s b) (sq : IsPullback k t q b)
    {e : (Δ[1] : SSet.{u}) ⟶ T} (he : IsInertEdge r (e ≫ t)) :
    IsInertEdge (t ≫ r) e ↔ IsInertEdge p (e ≫ k) := by
  have : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  have : InnerFibration t := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations q))
  have hi : IsInertEdge s ((e ≫ k) ≫ q) := by
    rw [Category.assoc, sq.w, ← Category.assoc]
    exact hb.2 _ he
  rw [hq.isInertEdge_iff, and_iff_left hi]
  constructor
  · intro h
    have h' := (isCocartesianEdge_comp_iff_of_image t r e he.2).1 h.2
    obtain ⟨x, y, d, hd⟩ := Edge.exists_of_simplex (SSet.yonedaEquiv e)
    obtain rfl : e = SSet.yonedaEquiv.symm d.edge := (Equiv.eq_symm_apply _).2 hd.symm
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at hi
    obtain ⟨z, l, hl, hl'⟩ := hq.exists_inertLift hp _ ((d.map k).map q) hi
    have := isCocartesianEdge_map_of_isPullback sq d h' l ((hq.isInertEdge_iff _).1 hl).1
      (hl'.trans (ConcreteCategory.congr_hom (congr_app sq.w (op ⦋1⦌)) d.edge))
    rwa [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at this
  · intro h
    refine ⟨?_, isCocartesianEdge_of_isPullback_comp sq r h he.2⟩
    rw [← Category.assoc]
    exact he.1

end HigherAlgebra.Operad
