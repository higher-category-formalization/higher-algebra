module

public import HASpec.Ch07.S03.S01.I011
import HABook.Ch07.S03.S01.I007
import HABook.Ch07.S03.S01.I010
import HigherAlgebra.Excision.Reflective
import HigherAlgebra.FiniteSpaces.Smallness
import HigherAlgebra.Limits.SquareInvariance
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import LeanFormalizations.Quasicategories.CategoricalInverses

open CategoryTheory MonoidalClosed SSet Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Excision HigherAlgebra.FiniteSpaces
open HigherToposTheory.ZeroToposDisjointCoproducts
open HigherToposTheory.LiteralColimitPreservingPresentability (areHomotopic_pre)
open HigherToposTheory.PresentableFibrations
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u
namespace HABook

section
variable {A B D : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]

-- Unlike the reduced case in Excision.ChangeOfSource, constant functors are allowed.
private theorem restrictExcisive (D : SSet.{u}) {e : A ⟶ B} (he : categoricalEquivalences e) :
    ∃ r : (excisiveFunctors B D : SSet.{u}) ⟶ (excisiveFunctors A D : SSet.{u}),
      r ≫ (excisiveFunctors A D).ι = (excisiveFunctors B D).ι ≫ (pre e).app D := by
  let k := (excisiveFunctors B D).ι ≫ (pre e).app D
  have h : Subcomplex.range k ≤ excisiveFunctors A D := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    have hf := (mem_fullSubcategory_obj_zero _ _).mp x.property
    change IsExcisive ((functionSpaceVertexEquiv A D).symm
      (((pre e).app D).app (op ⦋0⦌) x.val))
    obtain ⟨F, hx⟩ := (functionSpaceVertexEquiv B D).surjective x.val
    change IsExcisive ((functionSpaceVertexEquiv B D).symm x.val) at hf
    rw [← hx, Equiv.symm_apply_apply] at hf
    rw [← hx, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    intro σ hσ
    rw [← Category.assoc]
    exact hf _ ((isPushoutSquare_comp_iff_of_categoricalEquivalences he σ).mpr hσ)
  exact ⟨Subcomplex.lift k h, Subcomplex.lift_ι _ _⟩

omit [A.Quasicategory] [B.Quasicategory] in
private theorem excisiveComposite {e : A ⟶ B} {g : B ⟶ A} (h : AreHomotopic (g ≫ e) (𝟙 B))
    {r : (excisiveFunctors B D : SSet.{u}) ⟶ (excisiveFunctors A D : SSet.{u})}
    {s : (excisiveFunctors A D : SSet.{u}) ⟶ (excisiveFunctors B D : SSet.{u})}
    (hr : r ≫ (excisiveFunctors A D).ι = (excisiveFunctors B D).ι ≫ (pre e).app D)
    (hs : s ≫ (excisiveFunctors B D).ι = (excisiveFunctors A D).ι ≫ (pre g).app D) :
    AreHomotopic (r ≫ s) (𝟙 _) := by
  let : ((ihom B).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  apply SliceClassification.areHomotopic_of_comp_fullSubcategory_ι
    (A := excisiveFunctors B D) ⟨_, rfl⟩
  rw [Category.assoc, hs, ← Category.assoc, hr, Category.assoc,
    ← NatTrans.comp_app, ← pre_map, Category.id_comp]
  have k := (areHomotopic_pre (D := D) h).comp_left (excisiveFunctors B D).ι
  rw [pre_id, NatTrans.id_app, Category.comp_id] at k
  exact k
end

private theorem presentableExcisiveModel (C : SSet.{u + 1}) [C.Quasicategory]
    (smallModel : ∀ (A : SSet.{u + 1}) [FunctorToTypes.Small.{u} A] [A.Quasicategory],
      IsPresentableQuasicategory.{u, u + 1} (excisiveFunctors A C : SSet.{u + 1})) :
    IsPresentableQuasicategory.{u, u + 1}
      (excisiveFunctors (pointedFiniteSpaces.{u} : SSet.{u + 1}) C : SSet.{u + 1}) := by
  let B : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : B.Quasicategory := pointedFiniteSpaces_quasicategory
  obtain ⟨A, smallA, qa, e, he⟩ := isEssentiallySmallQuasicategory_pointedFiniteSpaces.{u}
  obtain ⟨g, hA, hB⟩ := PresheafToposCotensors.exists_homotopyInverse he
  have hg : categoricalEquivalences g := (SSet.categoricalEquivalences_iff_exists_inverse _).mpr
    ⟨e, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hB,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hA⟩
  obtain ⟨r, hr⟩ := restrictExcisive C he
  obtain ⟨s, hs⟩ := restrictExcisive C hg
  let : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (excisiveFunctors A C : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (excisiveFunctors B C : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have es : categoricalEquivalences s := (SSet.categoricalEquivalences_iff_exists_inverse _).mpr
    ⟨r, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp (excisiveComposite hA hs hr),
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp (excisiveComposite hB hr hs)⟩
  exact IsPresentableQuasicategory.of_categoricalEquivalences es
    (smallModel A)

private theorem presentableTargetEvaluation {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsPresentableFibration.{u, u + 1} (arrowEndpoint C 1) :=
  ⟨ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_of_isPresentable hC,
    isCocartesianFibration_arrowEndpoint_one C, fun s => hC.fixedTargetArrowFiber (SSet.const s)⟩

/-- HA 7.3.1.11. Both the excisive model and any supplied tangent bundle map by
equivalences to the same stable envelope of target evaluation. -/
public theorem tangentBundlePresentable : HASpec.tangentBundlePresentable.{u} := by
  intro C _ hC
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨T, hT, v, hv, _, compare⟩ :=
    stableEnvelopeExistence _ C (arrowEndpoint C 1) (presentableTargetEvaluation hC)
  obtain ⟨⟨a, ha⟩, eval⟩ := excisiveTangentBundle.{u}
  let B : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : ((ihom B).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (excisiveFunctors B C : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨f, _, hf⟩ := compare _ _ (eval C hC a ha)
  have hExc := presentableExcisiveModel C fun A _ _ =>
    (isStronglyReflective_excisive (C := A) hC).2.2
  have pres := hExc.of_categoricalEquivalences hf
  refine ⟨⟨T, hT, v, hv⟩, ?_⟩
  intro TC _ e he
  obtain ⟨g, _, hg⟩ := compare TC e he
  exact (isPresentableQuasicategory_iff_of_categoricalEquivalences hg).mpr pres

end HABook
