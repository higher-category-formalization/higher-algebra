module

public import HigherToposTheory.Chapter5.ColimitClosure
public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter6.SlicePresentability
public import LeanFormalizations.Quasicategories.CardinalSmallness
import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
import HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint
import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
import HigherToposTheory.Chapter6.LocalClassesEffectiveEpimorphisms

/-!
# Smallness of a category generated under κ-small colimits

Reduce the generating shapes to pushouts and κ-small coproducts. Their
isomorphism classes admit a small family of representatives. HTT's transfinite
construction can then be applied directly.
-/

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

private def generators (κ : Cardinal.{u}) : ObjectProperty SSet.{u + 1} := fun K ↦
  K = (Λ[2, 0] : SSet.{u + 1}) ∨
    ∃ I : Type (u + 1), HasCardinalLT I κ ∧ K = nerve (Discrete I)

private theorem generators_small {κ : Cardinal.{u}} (hk : κ.IsRegular)
    {K : SSet.{u + 1}} (h : generators κ K) : IsKappaSmall K κ := by
  rcases h with rfl | ⟨I, hI, rfl⟩
  · exact hasCardinalLT_of_finite _ _ hk.aleph0_le
  · exact hasCardinalLT_discreteNerve_nonDegenerate hI

/-- Use one pushout shape and one discrete shape for each subset of a fixed
set of cardinality κ having size less than κ. -/
private def shape (κ : Cardinal.{u}) (s : Option {s : Set κ.out // HasCardinalLT s κ}) :
    SSet.{u + 1} :=
  match s with
  | .none => (Λ[2, 0] : SSet.{u + 1})
  | .some s => nerve (Discrete (ULift.{u + 1} s.val))

private theorem shape_mem (κ : Cardinal.{u}) (s : Option {s : Set κ.out // HasCardinalLT s κ}) :
    generators κ (shape κ s) := by
  cases s with
  | none => exact .inl rfl
  | some s =>
    exact .inr ⟨ULift.{u + 1} s.val, by simpa only [hasCardinalLT_ulift_iff] using s.property, rfl⟩

private theorem exists_shape (κ : Cardinal.{u}) (K : SSet.{u + 1}) (h : generators κ K) :
    ∃ s, Nonempty (K ≅ shape κ s) := by
  rcases h with rfl | ⟨I, hI, rfl⟩
  · exact ⟨none, ⟨Iso.refl _⟩⟩
  obtain ⟨f⟩ : Nonempty (I ↪ κ.out) := by
    apply Cardinal.lift_mk_le'.mp
    rw [Cardinal.mk_out]
    exact le_of_lt hI
  let s := Set.range f
  let e : I ≃ ULift.{u + 1} s := (Equiv.ofInjective f f.injective).trans Equiv.ulift.symm
  have hs : HasCardinalLT s κ :=
    (hasCardinalLT_iff_of_equiv (Equiv.ofInjective f f.injective) κ).1 hI
  refine ⟨some ⟨s, hs⟩, ⟨{
    hom := nerveMap (Discrete.equivalence e).functor
    inv := nerveMap (Discrete.equivalence e).inverse
    hom_inv_id := ?_
    inv_hom_id := ?_ }⟩⟩
  · have hf : (Discrete.equivalence e).functor ⋙ (Discrete.equivalence e).inverse = 𝟭 _ :=
      Discrete.functor_ext (fun i => Discrete.ext (e.symm_apply_apply i))
    exact congrArg nerveMap hf
  · have hf : (Discrete.equivalence e).inverse ⋙ (Discrete.equivalence e).functor = 𝟭 _ :=
      Discrete.functor_ext (fun i => Discrete.ext (e.apply_symm_apply i))
    exact congrArg nerveMap hf

/-- Let κ be regular and P a locally small quasicategory admitting κ-small
colimits. If the image of a diagram with a small set of vertices
generates P under such colimits, then P is essentially small. -/
public theorem isEssentiallySmallQuasicategory_of_isColimitGenerated
    {C P : SSet.{u + 1}} [Small.{u} (C _⦋0⦌)]
    {κ : Cardinal.{u}} (hP : IsKappaClosed P κ) {j : C ⟶ P}
    (hg : IsColimitGenerated (fun K ↦ IsKappaSmall K κ) j)
    (loc : IsLocallySmallQuasicategory.{u} P) : IsEssentiallySmallQuasicategory.{u} P := by
  let : P.Quasicategory := hP.quasicategory
  have hk := hP.isRegular
  have gen : IsColimitGenerated (generators κ) j := by
    intro T _ hT hcl
    apply hg T hT
    intro K hK
    exact LocalMorphismClasses.stableUnderColimitsOfShape_of_pushouts_coproducts hP T
      (hcl _ (.inl rfl)) (fun I hI ↦ hcl _ (.inr ⟨I, hI, rfl⟩)) hK
  have hshape (s) := generators_small hk (shape_mem κ s)
  exact gen.isEssentiallySmallQuasicategory
    (fun {_} hK ↦ hP.exists_colimitDiagram (generators_small hk hK)) loc
    (shape κ) (shape_mem κ) (fun s ↦ small_of_isKappaSmall hk (hshape s)) hk
    (fun s ↦ (hshape s).vertices) (exists_shape κ)

end HigherAlgebra.Quasicategories
