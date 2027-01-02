module

public import HigherToposTheory.Chapter5.FreeCocompletionExistence
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.Limits.FreeCocompletionRelations
import HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint
import HigherToposTheory.Chapter6.CartesianClassifierUniqueness

/-!
# Free cocompletions with relations in the same universe

Let `𝒦` be an essentially small class of shapes. A small quasicategory with a small
collection of diagrams of these shapes has a small free cocompletion with these diagrams as
relations. We construct it in the next universe, prove that it is essentially small, and descend.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.IndAmbient (lift)
open LeanFormalizations.Quasicategories (fullyFaithfulSSetULift quasicategory_ulift_iff)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

/-- The class of `u`-small simplicial sets in the next universe is essentially small. -/
instance essentiallySmall_smallShapes :
    ObjectProperty.EssentiallySmall.{u + 1} smallShapes.{u, u + 1} :=
  ⟨.ofObj lift.{u, u + 1}.obj, inferInstance, fun K hK ↦
    have : FunctorToTypes.Small.{u} K := hK
    ⟨_, ObjectProperty.ofObj_apply _ (FunctorToTypes.shrink.{u} K),
      ⟨(simplicialShrinkLiftIso K).symm⟩⟩⟩

/-- A locally small free cocompletion of a small quasicategory with respect to an essentially small
class of shapes is essentially small. -/
theorem isEssentiallySmallQuasicategory_of_isFreeCocompletion {𝒦 : ObjectProperty SSet.{u}}
    [ObjectProperty.EssentiallySmall.{u} 𝒦] {C P : SSet.{u + 1}} [Small.{u} (C _⦋0⦌)]
    {R : DiagramCollection C} {j : C ⟶ P}
    (h : IsFreeCocompletion (universeLiftShapes.{u, u + 1} 𝒦) R j)
    (hP : IsLocallySmallQuasicategory.{u} P) : IsEssentiallySmallQuasicategory.{u} P := by
  let : P.Quasicategory := h.quasicategory
  obtain ⟨_, _, hQ, hQ'⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{u} 𝒦
  obtain ⟨I, K, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj.{u} ‹ObjectProperty SSet.{u}›
  -- A bound for the numbers of vertices of the shapes `K i`.
  let κ : Cardinal.{u} := max (Cardinal.mk (Σ i, (K i) _⦋0⦌)) Cardinal.aleph0
  refine h.isColimitGenerated.isEssentiallySmallQuasicategory h.admits hP
    (fun i ↦ lift.{u, u + 1}.obj (K i))
    (fun i ↦ ⟨K i, hQ _ (ObjectProperty.ofObj_apply K i), ⟨.refl _⟩⟩)
    (fun i n ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} ((K i).obj n))))
    (Cardinal.isRegular_succ (le_max_right _ _ : _ ≤ κ)) (fun i ↦ ?_) ?_
  · refine (hasCardinalLT_iff_of_equiv Equiv.ulift _).2 ?_
    simp only [HasCardinalLT, Cardinal.lift_id]
    exact Order.lt_succ_of_le ((Cardinal.mk_le_of_injective
      (f := fun x : (K i) _⦋0⦌ ↦ (⟨i, x⟩ : Σ i, (K i) _⦋0⦌))
        fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2).trans
        (le_max_left _ _))
  · rintro L ⟨L', hL', ⟨e⟩⟩
    obtain ⟨_, ⟨i⟩, ⟨e'⟩⟩ := hQ' L' hL'
    exact ⟨i, ⟨e ≪≫ lift.{u, u + 1}.mapIso e'⟩⟩

/-- Let `𝒦` be an essentially small class of shapes and let `R` be a small collection of
diagrams in `C` with shapes in `𝒦`. Then `C` has a free cocompletion with the relations `R` in the
same universe. -/
theorem exists_isFreeCocompletion_sameUniverse {𝒦 : ObjectProperty SSet.{u}}
    [ObjectProperty.EssentiallySmall.{u} 𝒦]
    {C : SSet.{u}} [C.Quasicategory] (R : DiagramCollection C) [Small.{u} R]
    (hR : ∀ x ∈ R, 𝒦 x.1) :
    ∃ (P : SSet.{u}) (j : C ⟶ P), IsFreeCocompletion 𝒦 R j := by
  have : (lift.{u, u + 1}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  have := small_universeLiftDiagrams (R := R)
  have : Small.{u} ((lift.{u, u + 1}.obj C) _⦋0⦌) := Small.mk' Equiv.ulift
  have hR' := universeLiftShapes_of_mem hR
  obtain ⟨_, _, _, -, -, -, -, hfree⟩ := exists_reflection_of_relations (A := C)
    (y := printedYonedaEmbedding C) ⟨𝟙 _, 𝟙 _, categoricalEquivalences.id_mem _,
      categoricalEquivalences.id_mem _, by simpa using .refl _⟩
    (universeLiftDiagrams.{u, u + 1} R) fun x hx ↦ universeLiftShapes_le_smallShapes _ (hR' x hx)
  obtain ⟨hbig, hloc⟩ := hfree _ universeLiftShapes_le_smallShapes hR'
  let := hbig.quasicategory
  have hess := isEssentiallySmallQuasicategory_of_isFreeCocompletion hbig hloc
  obtain ⟨Q, f, hf⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift _).1 hess
  let : ((SSet.uliftFunctor.{u + 1, u}).obj Q.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 Q.2
  obtain ⟨g, hg₁, hg₂⟩ :=
    (categoricalEquivalences_iff_exists_inverse f).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).1 hf)
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hg₂, hg₁⟩
  have h' := hbig.comp_categoricalEquivalences hg
  rw [← (fullyFaithfulSSetULift.{u, u + 1}).map_preimage (_ ≫ g)] at h'
  exact ⟨Q.1, _, .of_universeLift hR h'⟩

end HigherAlgebra.Limits
