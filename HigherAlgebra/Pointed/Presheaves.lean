module

public import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import all HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter5.TruncatedPresheaves
import HigherToposTheory.Chapter6.InitialSheaves
import HigherToposTheory.Chapter6.PresheafMappingContractibility
import all HigherToposTheory.Chapter7.ClosedComplementLocality
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.PresheafHomotopyDimension

/-!
# Locality and the Yoneda embedding for pointed presheaves

A presheaf is local for a map from the initial to the final presheaf exactly
when its value at a final object is final. Indeed, maps out of the initial
presheaf form a contractible space, and the final object represents the final
presheaf. The Yoneda lemma now identifies the remaining mapping space.

On a pointed quasicategory, each representable passes this test since a zero
object is also initial. In the full subcategory of presheaves passing the
test, the representable at a zero object is itself a zero object.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero IsPointed IsInitial IsFinal leftMappingSpace)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

/-- A map from an initial to a final presheaf exists. -/
theorem exists_initialToFinal_presheaves (C : SSet.{u}) [C.Quasicategory] :
    ∃ f : (Δ[1] : SSet.{u+1}) ⟶ printedPresheaves C,
      IsInitial (printedPresheaves C) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∧
      IsFinal (printedPresheaves C) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  have hi : IsInitial (presheaves C) (presheaves.ofSieve (⊥ : InfinitySieve C)) :=
    SiteSheaves.isInitial_presheaves_of_isEmpty fun _ => not_nonempty_iff.mp fun h =>
      InfinitySieve.bot_obj _ (SiteSheaves.nonempty_kanValue_ofSieve_iff.mp h)
  obtain ⟨t, ht⟩ := exists_isFinal_presheaves C
  obtain ⟨g, h₁, h₀⟩ := hi.exists_hom t
  refine ⟨SSet.yonedaEquiv.symm g, ?_, ?_⟩
  · change IsInitial (presheaves C) (edgeVertex (SSet.yonedaEquiv.symm g) 0)
    rwa [← edge_δ_one, Equiv.apply_symm_apply, h₁]
  · change IsFinal (presheaves C) (edgeVertex (SSet.yonedaEquiv.symm g) 1)
    rwa [← edge_δ_zero, Equiv.apply_symm_apply, h₀]

variable {C : SSet.{u}}

private theorem isWeaklyContractible_iff_final_evaluation (x : C _⦋0⦌)
    (F : (printedPresheaves C) _⦋0⦌) :
    IsWeaklyContractible (leftMappingSpace (printedYonedaVertex x) F) ↔
      IsFinal spaces.{u} ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app
        (op ⦋0⦌) F) := by
  have : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [← isTruncatedObject_neg_two_iff_isFinal,
    ← isHomotopyTruncated_rightMappingSpace_printedYonedaVertex_iff,
    ← isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace]
  simp only [IsHomotopyTruncated, le_refl, ite_eq_left]

variable [C.Quasicategory]

/-- Locality for any edge from an initial to a final presheaf is detected
by evaluation at any final object of the indexing quasicategory. -/
theorem isLocal_iff_isFinal_evaluation {x : C _⦋0⦌} (hx : IsFinal C x)
    {f : (Δ[1] : SSet.{u+1}) ⟶ printedPresheaves C}
    (hi : IsInitial (printedPresheaves C) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (ht : IsFinal (printedPresheaves C) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (F : (printedPresheaves C) _⦋0⦌) :
    IsSLocalObject {f} F ↔
      IsFinal spaces.{u} ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app
        (op ⦋0⦌) F) := by
  have : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [isSLocalObject_iff_nativePrecomposition, Set.forall_mem_singleton]
  refine (ClosedComplementLocality.isIso_nativePrecomposition_initial
    (V := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hi f ?_ ?_).trans ?_
  · rw [stdSimplex.δ_one_eq_const, SSet.const_comp]
  · rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
  obtain ⟨a⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr ht).isTerminal_homotopyCategory
  obtain ⟨b⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr
    (isFinal_printedYonedaVertex hx)).isTerminal_homotopyCategory
  have h := isHomotopyTruncated_rightMappingSpace_iff_of_iso_left (a.uniqueUpToIso b) F (-2)
  rw [← isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace,
    ← isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace] at h
  simp only [IsHomotopyTruncated, le_refl, ite_eq_left] at h
  exact h.trans (isWeaklyContractible_iff_final_evaluation x F)

private theorem isWeaklyContractible_leftMappingSpace_iff_of_fullyFaithful
    {D : SSet.{u}} [D.Quasicategory] {g : C ⟶ D} (hg : SimplicialMap.IsFullyFaithful g)
    (a b : C _⦋0⦌) :
    IsWeaklyContractible (leftMappingSpace a b) ↔
      IsWeaklyContractible (leftMappingSpace (g.app (op ⦋0⦌) a) (g.app (op ⦋0⦌) b)) :=
  isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
        g).mp hg a b))

/-- The Yoneda embedding factors through the full subcategory of presheaves
taking zero objects to final spaces. The lift is fully faithful and takes
each zero object to a zero object. -/
theorem exists_pointedYoneda (R : ObjectProperty (printedPresheaves C).HomotopyCategory)
    (hR : ∀ F : (printedPresheaves C) _⦋0⦌, R (HomotopyCategory.mk F) ↔
      ∀ x : C _⦋0⦌, IsZero C x → IsFinal spaces.{u}
        ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F)) :
    let E := fullSubcategory (printedPresheaves C) R
    ∃ j : (SSet.uliftFunctor.{u+1,u}).obj C ⟶ (E : SSet.{u+1}),
      j ≫ E.ι = printedYonedaEmbedding C ∧ SimplicialMap.IsFullyFaithful j ∧
      ∀ x : C _⦋0⦌, IsZero C x → IsZero (E : SSet.{u+1}) (j.app (op ⦋0⦌) (ULift.up x)) := by
  intro E
  have : ((SSet.uliftFunctor.{u+1,u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).mpr inferInstance
  have : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (E : SSet.{u+1}).Quasicategory := fullSubcategory_quasicategory _
  have hy := printedYonedaEmbedding_isFullyFaithful C
  have hi : SimplicialMap.IsFullyFaithful E.ι := isFullyFaithful_fullSubcategory_ι R
  have hr : Subcomplex.range (printedYonedaEmbedding C) ≤ E := by
    apply range_le_fullSubcategory_of_vertices
    intro a
    apply (hR _).mpr
    intro x hx
    apply (isWeaklyContractible_iff_final_evaluation x _).mp
    exact (isWeaklyContractible_leftMappingSpace_iff_of_fullyFaithful hy (ULift.up x) a).mp
      ((isInitial_iff_isWeaklyContractible_leftMappingSpace _).mp
        (isInitial_ulift_iff.mpr hx.1) a)
  let j := Subcomplex.lift _ hr
  have hj : j ≫ E.ι = printedYonedaEmbedding C := Subcomplex.lift_ι _ _
  have hji : SimplicialMap.IsFullyFaithful (j ≫ E.ι) := hj.symm ▸ hy
  refine ⟨j, hj, hji.of_comp hi, ?_⟩
  intro x hx
  constructor
  · apply (isInitial_iff_isWeaklyContractible_leftMappingSpace _).mpr
    intro F
    apply (isWeaklyContractible_leftMappingSpace_iff_of_fullyFaithful hi _ _).mpr
    exact (isWeaklyContractible_iff_final_evaluation x F.val).mpr
      ((hR F.val).mp ((mem_fullSubcategory_obj_zero R _).mp F.property) x hx)
  · exact isFinal_of_isFullyFaithful hi (isFinal_printedYonedaVertex hx.2)

end HigherAlgebra.Pointed
