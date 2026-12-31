module

public import HigherAlgebra.Excision.Cubes
public import HigherAlgebra.Limits.PosetKanArrows
public import HigherAlgebra.Quasicategories.Triangles
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherAlgebra.Limits.EquivalentCones
import HigherAlgebra.Quasicategories.PrecompositionFamilies
import HigherToposTheory.Chapter1.FinitePosetAttachment
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.RightKanExtensionLocality
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

/-!
# Cartesian replacement of cubes

A Cartesian cube is a right Kan extension of its restriction to the nonempty subsets. Hence every
arrow of cubes that is an equivalence on the nonempty subsets is inverted by the Cartesian cubes. If
the target has finite limits, then every cube has such an arrow to a Cartesian cube.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
  HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open HigherToposTheory.LocalEquivalences (representedEdge
  isIso_nativePrecomposition_iff_representedEdge)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits
  admitsFiniteLimits_iff_exists_isLimitDiagram)
open HigherToposTheory.UniversalToposSheafMorphisms (isEquivalenceEdge_const
  IsEquivalenceEdge.comp_functor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {S : Type u} {C : SSet.{u}}

/-- A Cartesian cube is the right Kan extension of its restriction to the nonempty subsets. -/
private theorem IsCartesianCube.isPointwiseRightKan [C.Quasicategory] {X : nerve (Set S) ⟶ C}
    (h : IsCartesianCube X) :
    IsPointwiseRightKan (vertexProperty fun T : Set S ↦ T.Nonempty) X := by
  refine (isPointwiseRightKan_iff_isLimitOver _ X).2 fun T ↦ ?_
  obtain rfl | hT := T.eq_empty_or_nonempty
  · exact (isLimitOver_congr (fun x ↦ ⟨fun h ↦ ⟨bot_le, h⟩, fun h ↦ h.2⟩) _ _).1 h
  · exact isLimitOver_of_mem (fun _ h ↦ h.1) ⟨le_rfl, hT⟩ X

/-- An arrow of cubes is inverted by a Cartesian cube if its values at the nonempty subsets are
equivalences. -/
theorem IsCartesianCube.isEquivalenceEdge_representedEdge [C.Quasicategory]
    {X : nerve (Set S) ⟶ C} (h : IsCartesianCube X)
    {f : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj C}
    (hf : ∀ T : Set S, T.Nonempty → IsEquivalenceEdge (f ≫ evalAtVertex (nerveVertex T) C)) :
    IsEquivalenceEdge (representedEdge (functionSpaceVertexEquiv _ C X) f) := by
  rw [← isIso_nativePrecomposition_iff_representedEdge]
  refine isIso_nativePrecomposition_of_isIso_restriction _ h.isPointwiseRightKan f ?_
  change IsEquivalenceEdge _
  exact isEquivalenceEdge_comp_pre hf

/-- An arrow between Cartesian cubes is an equivalence if its values at the nonempty subsets are
equivalences. -/
theorem IsCartesianCube.isEquivalenceEdge_of_nonempty [C.Quasicategory] {X Y : nerve (Set S) ⟶ C}
    (hX : IsCartesianCube X) (hY : IsCartesianCube Y)
    {f : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj C}
    (h : IsArrow f (functionSpaceVertexEquiv _ C X) (functionSpaceVertexEquiv _ C Y))
    (hf : ∀ T : Set S, T.Nonempty → IsEquivalenceEdge (f ≫ evalAtVertex (nerveVertex T) C)) :
    IsEquivalenceEdge f :=
  isEquivalenceEdge_of_representedEdge h (hX.isEquivalenceEdge_representedEdge hf)
    (hY.isEquivalenceEdge_representedEdge hf)

/-- Cubes that are joined by an equivalence are Cartesian at the same time. -/
theorem isCartesianCube_iff_of_isEquivalenceEdge [C.Quasicategory] {X Y : nerve (Set S) ⟶ C}
    {f : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj C}
    (h : IsArrow f (functionSpaceVertexEquiv _ C X) (functionSpaceVertexEquiv _ C Y))
    (hf : IsEquivalenceEdge f) : IsCartesianCube X ↔ IsCartesianCube Y := by
  have hR (T : Set S) (_ : T.Nonempty) : ∅ ≤ T := bot_le
  obtain ⟨c, ⟨hl, hr⟩, -⟩ := existsUnique_leftCone hR
  refine (isLimitOver_iff_of_cone hR hl hr X).trans
    (Iff.trans ?_ (isLimitOver_iff_of_cone hR hl hr Y).symm)
  have hc := h.map ((pre c).app C)
  rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre] at hc
  exact isLimitDiagram_iff_of_isEquivalenceEdge hc (IsEquivalenceEdge.comp_functor hf _)

/-- Every cube in a quasicategory with finite limits has an arrow to a Cartesian cube whose values
at the nonempty subsets are equivalences. -/
theorem exists_isCartesianCube [Finite S] [C.Quasicategory] (hC : AdmitsFiniteLimits C)
    (X : nerve (Set S) ⟶ C) : ∃ (Y : nerve (Set S) ⟶ C)
      (f : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj C), IsCartesianCube Y ∧
        IsArrow f (functionSpaceVertexEquiv _ C X) (functionSpaceVertexEquiv _ C Y) ∧
        ∀ T : Set S, T.Nonempty → IsEquivalenceEdge (f ≫ evalAtVertex (nerveVertex T) C) := by
  obtain ⟨c, ⟨hl, hr⟩, -⟩ := existsUnique_leftCone (R := fun T : Set S ↦ T.Nonempty) (a := ∅)
    fun _ _ ↦ bot_le
  have := isIso_leftCone_empty hl hr
  have : (nerve {T : Set S // T.Nonempty}).Finite := FinitePosetAttachment.nerveFin
  obtain ⟨q, hq, hlim⟩ := (admitsFiniteLimits_iff_exists_isLimitDiagram C).1 hC _
    (subsetInclusion (fun T : Set S ↦ T.Nonempty) ≫ X)
  have hY : IsCartesianCube (inv c ≫ q) := ⟨c, hl, hr, by rwa [IsIso.hom_inv_id_assoc]⟩
  have hXY : subsetInclusion (fun T : Set S ↦ T.Nonempty) ≫ inv c ≫ q =
      subsetInclusion (fun T : Set S ↦ T.Nonempty) ≫ X := by
    rw [← hq, ← hr, Category.assoc, IsIso.hom_inv_id_assoc]
  obtain ⟨f, hf, hf'⟩ := exists_isArrow_of_isPointwiseRightKan (F := X) hY.isPointwiseRightKan
    (f₀ := SSet.const (functionSpaceVertexEquiv _ C (subsetInclusion _ ≫ X)))
    (by rw [hXY]; exact isArrow_const _)
  refine ⟨_, f, hY, hf, fun T hT ↦ ?_⟩
  have h : f ≫ evalAtVertex (nerveVertex T) C =
      SSet.const (X.app (op ⦋0⦌) (nerveVertex T)) := by
    have h := SliceClassification.pre_evaluation (Z := C)
      (subsetInclusion fun T : Set S ↦ T.Nonempty) (nerveVertex ⟨T, hT⟩)
    refine (congrArg (f ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    rw [hf', SSet.const_comp, evalAtVertex_app_functionSpaceVertexEquiv]
    rfl
  rw [h]
  exact isEquivalenceEdge_const _

end HigherAlgebra.Excision
