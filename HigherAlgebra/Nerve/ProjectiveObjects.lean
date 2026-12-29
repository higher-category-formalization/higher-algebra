module

public import HigherToposTheory.Chapter5.CompactProjectiveObjects
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter5.CorepresentedGenerators
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter6.SlicePresentability

/-!
# Projective objects in the nerve of a category

An object `x` of an ∞-category is projective if the functor to spaces that it corepresents commutes
with geometric realizations. We study this condition for the nerve of an ordinary category `C`.

Suppose that `x` is projective, and let `D` be a simplicial object of `C` whose colimit is a
terminal object of `C`. We prove that the category of arrows from `x` to the values of `D` is weakly
contractible. Its nerve is the restriction to the simplex category of a left fibration over the
colimit cone. The total space of this left fibration is equivalent to its fiber over the cone point.
This fiber is the space of maps from `x` to the terminal object, so it is contractible.

We also prove that an initial object is projective if `C` has colimits of simplicial objects.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (leftFibrations rightAnodyneExtensions_le_anodyneExtensions)
open scoped Simplicial

universe w

namespace HigherAlgebra

variable {C : Type w} [SmallCategory C]

/-- The simplex category in the universe `w`, with its arrows reversed. -/
abbrev LiftedSimplexOp : Type w := (AsSmall.{w} SimplexCategory)ᵒᵖ

private noncomputable abbrev underProjection (x : C) :=
  simplicialUndercategoryProjection (SSet.const (nerveVertex x) : (Δ[0] : SSet.{w}) ⟶ nerve C)

/-- The nerve of the category of arrows from `x` to the values of `F` is the restriction of the
undercategory of `x` along the nerve of `F`. -/
private theorem isWeaklyContractible_restriction_iff {J : Type w} [SmallCategory J] (F : J ⥤ C)
    (x : C) {K : SSet.{w}} (e : nerve J ≅ K) {f : K ⟶ nerve C} (hf : e.hom ≫ f = nerveMap F) :
    IsWeaklyContractible (pullback (underProjection x) f) ↔
      IsWeaklyContractible (nerve (StructuredArrow x F)) := by
  have h : IsPullback (nerveStructuredArrowToPullback F x ≫ pullback.snd _ _)
      (nerveMap (StructuredArrow.proj x F)) (underProjection x) (nerveMap F) := by
    have h := nerveStructuredArrowToPullback_fst F x
    refine (IsPullback.of_iso_pullback ⟨?_⟩ (nerveStructuredArrowIso F x) h rfl).flip
    rw [← h, Category.assoc, pullback.condition, Category.assoc]
    rfl
  have h' : IsPullback (nerveStructuredArrowToPullback F x ≫ pullback.snd _ _)
      (nerveMap (StructuredArrow.proj x F) ≫ e.hom) (underProjection x) f :=
    .of_iso h (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp) (by simp [hf])
  exact (isWeaklyContractible_iff_of_iso h'.isoPullback).symm

private abbrev realizationIndex : SSet.{w} := simplexCategoryNerve.op

private def realizationIndexIso : nerve LiftedSimplexOp.{w} ≅ realizationIndex.{w} :=
  nerveOpIso (AsSmall.{w} SimplexCategory)

/-- The cone in the nerve of `C` that is given by a cocone on a simplicial object. -/
private noncomputable def realizationCone {D : LiftedSimplexOp.{w} ⥤ C} (s : Cocone D) :
    simplicialRightCone realizationIndex.{w} ⟶ nerve C :=
  simplicialRightConeFunctor.map realizationIndexIso.inv ≫ nerveCoconeDiagram s

private theorem realizationCone_diagram {D : LiftedSimplexOp.{w} ⥤ C} (s : Cocone D) :
    realizationIndexIso.hom ≫ simplicialRightConeDiagram.app _ ≫ realizationCone s =
      nerveMap D := by
  have h := simplicialRightConeDiagram.naturality realizationIndexIso.{w}.inv
  refine (congrArg (realizationIndexIso.hom ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ nerveCoconeDiagram s) h.symm))).trans ?_
  refine (congrArg (realizationIndexIso.hom ≫ ·) (Category.assoc _ _ _)).trans ?_
  exact (Iso.hom_inv_id_assoc _ _).trans (nerveCoconeDiagram_inl s)

private theorem isColimitDiagram_realizationCone {D : LiftedSimplexOp.{w} ⥤ C} {s : Cocone D}
    (hs : IsColimit s) : IsColimitDiagram (realizationCone s) :=
  ((isCofinal_of_isIso _).isColimitDiagram_reindex_iff _).2
    ((isColimitDiagram_nerveCoconeDiagram_iff s).2 ⟨hs⟩)

private theorem realizationCone_point {D : LiftedSimplexOp.{w} ⥤ C} (s : Cocone D) :
    (stdSimplex.isoNerve.{w} 0).inv ≫ simplicialRightConePoint.app _ ≫ realizationCone s =
      nerveMap ((Functor.const (ULift.{w} (Fin 1))).obj s.pt) := by
  have h := simplicialRightConePoint.naturality realizationIndexIso.{w}.inv
  rw [Iso.inv_comp_eq]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveCoconeDiagram s) h.symm).trans ?_)
  refine (congrArg (· ≫ nerveCoconeDiagram s) (Category.id_comp _)).trans ?_
  refine (nerveCoconeDiagram_inr s).trans (SSet.yonedaEquiv.injective ?_)
  exact (Equiv.apply_symm_apply _ _).trans (ComposableArrows.ext₀ rfl)

/-- Let `x` be a projective object of the nerve of `C`. If a simplicial object `D` of `C` has a
colimit that is a terminal object of `C`, then the category of arrows from `x` to the values of `D`
is weakly contractible. -/
theorem isWeaklyContractible_nerve_structuredArrow_of_isProjectiveObject {x : C}
    (hx : IsProjectiveObject (nerveVertex x)) {D : LiftedSimplexOp.{w} ⥤ C} {s : Cocone D}
    (hs : IsColimit s) (hz : IsTerminal s.pt) :
    IsWeaklyContractible (nerve (StructuredArrow x D)) := by
  let c := realizationCone s
  let p := pullback.snd (underProjection x) c
  have hp : leftFibrations p := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
  -- The total space over the cone is equivalent to the fiber over the cone point.
  have h₁ : IsWeaklyContractible (pullback (underProjection x) c) := by
    refine (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions
        (rightAnodyneExtensions_le_anodyneExtensions _
          (rightAnodyneExtensions_leftFibration_rightCone_apexInclusion p hp)))).1 ?_
    refine (isWeaklyContractible_iff_of_iso (pullbackLeftPullbackSndIso _ _ _)).2 ?_
    refine (isWeaklyContractible_restriction_iff _ x (stdSimplex.isoNerve.{w} 0).symm
      (realizationCone_point s)).2 (isWeaklyContractible_nerve_of_isTerminal
        (c := StructuredArrow.mk (Y := ULift.up 0) (hz.from x)) ?_)
    have h (a b : ULift.{w} (Fin 1)) : a ≤ b := (Subsingleton.elim a.down b.down).le
    exact IsTerminal.ofUniqueHom (fun Y => StructuredArrow.homMk (homOfLE (h _ _))
      (hz.hom_ext _ _)) fun Y m => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
  -- Since `x` is projective, the restriction to the simplex category has the same homotopy type.
  have h₂ := (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    ((isColimitDiagram_compactTestCone_iff _ _).1
      (hx.3 rfl c (isColimitDiagram_realizationCone hs)))).2 h₁
  exact (isWeaklyContractible_restriction_iff D x realizationIndexIso (realizationCone_diagram s)).1
    ((isWeaklyContractible_iff_of_iso (pullbackLeftPullbackSndIso _ _ _)).1 h₂)

/-- An isomorphism of quasicategories carries projective objects to projective objects. -/
theorem isProjectiveObject_iso_app {X Y : SSet.{w}} [Y.Quasicategory] (i : X ≅ Y) {x : X _⦋0⦌}
    (hx : IsProjectiveObject x) : IsProjectiveObject (i.hom.app (op ⦋0⦌) x) := by
  have := hx.1
  have hi : categoricalEquivalences i.hom := categoricalEquivalences.of_isIso _
  exact ⟨inferInstance, fun K hK => exists_colimitDiagram_of_categoricalEquivalences hi (hx.2 hK),
    hx.3.map_categoricalEquivalence hi⟩

/-- If `C` has colimits of simplicial objects, then an initial object of `C` is projective in the
nerve of `C`. -/
theorem isProjectiveObject_nerveVertex_of_isInitial [HasColimitsOfShape LiftedSimplexOp.{w} C]
    {z : C} (hz : IsInitial z) : IsProjectiveObject (nerveVertex z) := by
  have hC : AdmitsColimitsIndexedBy realizationShape (nerve C) := by
    rintro K rfl d
    let D : LiftedSimplexOp.{w} ⥤ C := (nerveFunctor.preimage (X := Cat.of LiftedSimplexOp.{w})
      (Y := Cat.of C) (realizationIndexIso.hom ≫ d)).toFunctor
    have hD : nerveMap D = realizationIndexIso.hom ≫ d :=
      nerveFunctor.map_preimage (X := Cat.of LiftedSimplexOp.{w}) (Y := Cat.of C) _
    exact ⟨realizationCone (colimit.cocone D), (cancel_epi realizationIndexIso.hom).1
      ((realizationCone_diagram _).trans hD),
        isColimitDiagram_realizationCone (colimit.isColimit D)⟩
  -- An initial object is a coproduct of the empty family.
  let F : Discrete PEmpty.{w + 1} ⥤ C := Discrete.functor fun x => x.elim
  let s : Cocone F := ⟨z, { app := fun x => x.as.elim, naturality := fun x => x.as.elim }⟩
  have hs : IsColimit s := ⟨fun t => hz.to _, fun t x => x.as.elim, fun t m _ => hz.hom_ext _ _⟩
  have h := IsProjectiveObject.coproduct hC (A := PEmpty) (q := nerveCoconeDiagram s)
    ((isColimitDiagram_nerveCoconeDiagram_iff s).2 ⟨hs⟩) fun a => (a.obj 0).as.elim
  have e : colimitConeApex (nerveCoconeDiagram s) = nerveVertex z := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, colimitConeApex_const]
    exact nerveCoconeDiagram_inr s
  exact Eq.mp (congrArg (IsProjectiveObject (C := nerve C)) e) h

end HigherAlgebra
