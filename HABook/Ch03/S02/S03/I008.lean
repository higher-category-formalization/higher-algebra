module

public import HASpec.Ch03.S02.S03.I008
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.DiagramExistenceTransport
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter5.ProductColimits

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open FinitePointed (ρ)
open scoped Simplicial

universe u

namespace HABook
noncomputable section

private def zeroMap (M N : FinitePointed.{u}) : M ⟶ N :=
  ⟨fun _ ↦ none, rfl⟩

private abbrev AtMostOneInput : MorphismProperty FinitePointed.{u} := fun M N f ↦
  ∀ (i : ULift.{u} (Fin N.arity)) (x y : Option (ULift.{u} (Fin M.arity))),
    f.toFun x = some i → f.toFun y = some i → x = y

private theorem atMostOneInput_of_factorization {O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    (hr : ∃ (_ : AtMostOneInput.IsMultiplicative)
      (r' : O ⟶ nerve (WideSubcategory AtMostOneInput)),
      r' ≫ nerveMap (wideSubcategoryInclusion AtMostOneInput) = r)
    {X Y : O _⦋0⦌} (a : Edge X Y) {M N : FinitePointed.{u}} {f : M ⟶ N}
    (ha : EdgeOver r a f) : AtMostOneInput f := by
  obtain ⟨_, r', rfl⟩ := hr
  let A := ComposableArrows.arrowEquiv (r'.app (op ⦋1⦌) a.edge)
  have hg : ComposableArrows.mk₁ A.hom = r'.app (op ⦋1⦌) a.edge :=
    Equiv.symm_apply_apply ComposableArrows.arrowEquiv _
  have w := congrArg ((nerveMap (wideSubcategoryInclusion AtMostOneInput)).app (op ⦋1⦌))
    hg
  have hArrow : Arrow.mk A.hom.hom = Arrow.mk f :=
    congrArg ComposableArrows.arrowEquiv (w.trans ha)
  exact (congrArg (fun B : Arrow FinitePointed.{u} ↦ AtMostOneInput B.hom) hArrow).mp A.hom.property

private theorem projection_eq_unary_or_zero {M N : FinitePointed.{u}} {f : M ⟶ N}
    (h : AtMostOneInput f) (j : ULift.{u} (Fin N.arity)) :
    (∃ i, f ≫ ρ N j = ρ M i) ∨
      f ≫ ρ N j = zeroMap M (FinitePointed.obj 0) ≫ zeroMap _ (FinitePointed.obj 1) := by
  classical
  by_cases hpre : ∃ x, f.toFun x = some j
  · obtain ⟨x, hx⟩ := hpre
    cases x with
    | none =>
        have hnone : f.toFun none = none := f.map_point
        rw [hnone] at hx
        cases hx
    | some i =>
        refine Or.inl ⟨i, ?_⟩
        apply Pointed.Hom.ext
        funext y
        change (if f.toFun y = some j then some _ else none) =
          (if y = some i then some _ else none)
        have hy : f.toFun y = some j ↔ y = some i := ⟨fun hy ↦ h j y (some i) hy hx,
          fun hy ↦ hy ▸ hx⟩
        simp only [hy]
  · refine Or.inr ?_
    apply Pointed.Hom.ext
    funext y
    change (if f.toFun y = some j then some _ else none) = none
    have hy : f.toFun y ≠ some j := fun h ↦ hpre ⟨y, h⟩
    simp [hy]

private theorem zeroMap_to_zero_isInert (M : FinitePointed.{u}) :
    FinitePointed.IsInert (zeroMap M (FinitePointed.obj 0)) :=
  fun i ↦ Fin.elim0 i.down

-- Factor an edge in the operad using the specified first coCartesian edge over Fin_*.
private theorem factorEdge {O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {X Y Z : O _⦋0⦌} {b : Edge X Y} {a : Edge X Z}
    {M N R : FinitePointed.{u}} {g : M ⟶ N} {f : N ⟶ R} {k : M ⟶ R}
    (hb : IsCocartesianLift r b g) (ha : EdgeOver r a k) (h : g ≫ f = k) :
    ∃ d : Edge Y Z, EdgeOver r d f ∧ Nonempty (Edge.CompStruct b d a) := by
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff g f k).2 h
  exact exists_edge_of_compStruct hb.2 a τ hb.1 ha

end
end HABook
