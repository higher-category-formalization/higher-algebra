module

public import HigherToposTheory.Chapter2.RelativeOvercategories
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices

/-!
# Relative limits in terms of overcategories

Relative limit diagrams are defined as opposites of relative colimit diagrams. We restate the
definition without opposites: a cone `c` is a limit relative to `p : X ⟶ Y` if and only if the
comparison map from the overcategory of `c` to the fiber product of the overcategories of the
underlying diagram and of `c ≫ p` is a trivial fibration.

For a composite of two inner fibrations `p` and `q`, a cone is a limit relative to `p` if it is a
limit relative to `p ≫ q` and its image under `p` is a limit relative to `q`. Relative limits are
also stable under base change.
-/

public section

open CategoryTheory Limits SSet
open HigherToposTheory (oppositeLimitConeDiagram simplicialLeftCone simplicialLeftConeOpIso
  simplicialOvercategoryRelativeComparison trivialKanFibrations)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (simplicialJoinInl simplicialJoinInr)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {I X Y Z : SSet.{u}}

/-- A cone `c` is a limit relative to `p` if and only if the comparison map from the overcategory of
`c` to the fiber product of the overcategories of the underlying diagram and of `c ≫ p` is a trivial
fibration. -/
theorem isRelativeLimitDiagram_iff (p : X ⟶ Y) (c : simplicialLeftCone I ⟶ X) :
    IsRelativeLimitDiagram p c ↔ trivialKanFibrations
      (simplicialOvercategoryRelativeComparison (simplicialJoinInr (Δ[0] : SSet.{u}) I) c p) := by
  let O := SSet.opFunctor.{u}
  let η (Z : SSet.{u}) : Z.op.op ≅ Z := opFunctorCompOpFunctorIso.app Z
  have hη {Z W : SSet.{u}} (f : Z ⟶ W) : O.map (O.map f) ≫ (η W).hom = (η Z).hom ≫ f :=
    opFunctorCompOpFunctorIso.hom.naturality f
  let i := (simplicialLeftConeOpIso I).inv
  have hi : simplicialJoinInl I.op (Δ[0] : SSet.{u}) ≫ i =
      O.map (simplicialJoinInr (Δ[0] : SSet.{u}) I) :=
    HigherToposTheory.simplicialLeftConeOpIso_inv_diagram I
  let j := O.map i ≫ (η (simplicialLeftCone I)).hom
  have : IsIso (O.map i) := Functor.map_isIso _ _
  have : IsIso j := inferInstance
  have hj : O.map (O.map c) = (η _).hom ≫ c ≫ (η X).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, hη]
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms]
  refine (HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp _ _).trans
    ((LeanFormalizations.Quasicategories.rlp_monomorphisms_relativeComparison_op_iff _ _ _).trans
      (Iff.trans ?_ ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
        (HigherToposTheory.simplicialOvercategoryRelativeComparisonIsoShared _ _ _)).symm))
  have e₁ := LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparisonIsoOfReindex
    (η I).hom j (O.map (simplicialJoinInl I.op (Δ[0] : SSet.{u})))
    (simplicialJoinInr (Δ[0] : SSet.{u}) I)
    ((hη _).symm.trans ((congrArg (O.map · ≫ _) hi.symm).trans
        ((congrArg (· ≫ _) (O.map_comp _ _)).trans (Category.assoc _ _ _))))
    (O.map (oppositeLimitConeDiagram c)) (c ≫ (η X).inv) (by
      rw [oppositeLimitConeDiagram, O.map_comp, hj, Category.assoc]) (O.map (O.map p))
  have e₂ := LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparisonIsoOfAmbient
    (simplicialJoinInr (Δ[0] : SSet.{u}) I) (η X) (η Y) (c ≫ (η X).inv) c (O.map (O.map p)) p
    ((Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (η X).inv_hom_id).trans (Category.comp_id _)))
    (hη p)
  exact (MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff (e₁.symm ≪≫ e₂)

private theorem isRelativeLimitDiagram_iff_op (p : X ⟶ Y) (c : simplicialLeftCone I ⟶ X) :
    IsRelativeLimitDiagram p c ↔ HigherToposTheory.IsRelativeColimitDiagram (opFunctor.map p)
      (oppositeLimitConeDiagram c) :=
  HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits _ _

private theorem innerFibration_op (p : X ⟶ Y) [InnerFibration p] :
    InnerFibration (opFunctor.map p) :=
  (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))

private theorem oppositeLimitConeDiagram_comp (c : simplicialLeftCone I ⟶ X) (p : X ⟶ Y) :
    oppositeLimitConeDiagram (c ≫ p) = oppositeLimitConeDiagram c ≫ opFunctor.map p := by
  rw [oppositeLimitConeDiagram, oppositeLimitConeDiagram, Functor.map_comp, Category.assoc]

/-- Let `p` and `q` be inner fibrations and `c` a cone whose image under `p` is a limit relative to
`q`. Then `c` is a limit relative to `p` if and only if it is a limit relative to `p ≫ q`. -/
theorem isRelativeLimitDiagram_iff_comp (p : X ⟶ Y) (q : Y ⟶ Z) [InnerFibration p]
    [InnerFibration q] {c : simplicialLeftCone I ⟶ X} (h : IsRelativeLimitDiagram q (c ≫ p)) :
    IsRelativeLimitDiagram p c ↔ IsRelativeLimitDiagram (p ≫ q) c := by
  have := innerFibration_op p
  have := innerFibration_op q
  rw [isRelativeLimitDiagram_iff_op, oppositeLimitConeDiagram_comp] at h
  rw [isRelativeLimitDiagram_iff_op, isRelativeLimitDiagram_iff_op, Functor.map_comp]
  exact HigherToposTheory.isRelativeColimitDiagram_iff_comp _ _ h

/-- Relative limits are stable under base change. Let `p'` be the pullback of an inner fibration
`p` along a map. A cone whose image is a limit relative to `p` is a limit relative to `p'`. -/
theorem isRelativeLimitDiagram_of_isPullback {X' Y' : SSet.{u}} {g : X' ⟶ X} {p' : X' ⟶ Y'}
    {p : X ⟶ Y} {b : Y' ⟶ Y} (sq : IsPullback g p' p b) [InnerFibration p]
    {c : simplicialLeftCone I ⟶ X'} (h : IsRelativeLimitDiagram p (c ≫ g)) :
    IsRelativeLimitDiagram p' c := by
  have := innerFibration_op p
  have := opEquivalence.{u}.isEquivalence_functor
  rw [isRelativeLimitDiagram_iff_op, oppositeLimitConeDiagram_comp] at h
  have : PreservesLimit (cospan p b) opFunctor.{u} :=
    inferInstanceAs (PreservesLimit (cospan p b) opEquivalence.functor)
  exact (isRelativeLimitDiagram_iff_op _ _).2
    (HigherToposTheory.isRelativeColimitDiagram_of_isPullback (sq.map opFunctor) _ h)

end HigherAlgebra.Quasicategory
