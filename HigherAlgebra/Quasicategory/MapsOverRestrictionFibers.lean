module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Restriction equivalences on fibers of mapping categories

Suppose that restriction along `i : K ⟶ P` induces equivalences on full subcategories
of maps over `B` into both `X` and `S`. For a categorical fibration `p : X ⟶ S`,
identify maps over a specified `a : P ⟶ S` with a fiber of postcomposition by `p`.
Comparing the two fibers gives the corresponding restriction equivalence over `S`.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory (overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K P X S B : SSet.{u}} {p : X ⟶ S} {r : S ⟶ B} {a : P ⟶ S}

/-- Restriction on full mapping categories over a base descends to the fibers of
postcomposition. The properties on maps into `X` must be invariant under isomorphism,
and postcomposition must carry them to the specified properties on maps into `S`.
Only the two absolute restriction equivalences and their inclusion equations are needed. -/
public theorem exists_categoricalEquivalences_mapsOverRestriction
    [X.Quasicategory] [S.Quasicategory] [InnerFibration r]
    (hp : IsCategoricalFibration p) (i : K ⟶ P)
    {Q : (P ⟶ X) → Prop} {R : (P ⟶ S) → Prop} {Q' : (K ⟶ X) → Prop} {R' : (K ⟶ S) → Prop}
    [ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk (a ≫ r)) (Over.mk (p ≫ r))).HomotopyCategory ↦
        Q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left]
    [ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk ((i ≫ a) ≫ r)) (Over.mk (p ≫ r))).HomotopyCategory ↦
        Q' (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left]
    (hQ : ∀ F, Q F → R (F ≫ p)) (hQ' : ∀ F, Q' F → R' (F ≫ p)) (ha : R a)
    {f : (mapsOverSubcomplex (a ≫ r) (p ≫ r) Q : SSet.{u}) ⟶
      (mapsOverSubcomplex ((i ≫ a) ≫ r) (p ≫ r) Q' : SSet.{u})}
    {g : (mapsOverSubcomplex (a ≫ r) r R : SSet.{u}) ⟶
      (mapsOverSubcomplex ((i ≫ a) ≫ r) r R' : SSet.{u})}
    (hf : f ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre i).app X)
    (hg : g ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre i).app S)
    (ef : categoricalEquivalences f) (eg : categoricalEquivalences g) :
    ∃ m : (mapsOverSubcomplex a p Q : SSet.{u}) ⟶ (mapsOverSubcomplex (i ≫ a) p Q' : SSet.{u}),
      m ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre i).app X ∧
      categoricalEquivalences m := by
  obtain ⟨π, hπ⟩ := exists_comp_mapsOverInclusion_eq_comp_map p r (a ≫ r) hQ
  obtain ⟨π', hπ'⟩ := exists_comp_mapsOverInclusion_eq_comp_map p r ((i ≫ a) ≫ r) hQ'
  have comm : π ≫ g = f ≫ π' := by
    rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, hg, reassoc_of% hπ,
      Category.assoc, hπ', reassoc_of% hf, (pre i).naturality]
  obtain ⟨t, ht, j, hj, sq⟩ := exists_isPullback_mapsOverSubcomplex hπ ha
  have htg : (mapsOverInclusion _ _ _).app (op ⦋0⦌) (g.app (op ⦋0⦌) t) =
      functionSpaceVertexEquiv K S (i ≫ a) := by
    have ht₀ := (Equiv.symm_apply_eq _).1
      ((functionSpaceVertexEquiv_symm_mapsOverInclusion t).trans ht)
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hg, NatTrans.comp_app,
      ConcreteCategory.comp_apply, ht₀, functionSpaceVertexEquiv_pre]
  have ha' := prop_of_mapsOverSubcomplex (g.app (op ⦋0⦌) t)
  rw [htg, Equiv.symm_apply_apply] at ha'
  obtain ⟨t', ht', j', hj', sq'⟩ := exists_isPullback_mapsOverSubcomplex hπ' ha'
  have hc : (SSet.const t : (Δ[0] : SSet.{u}) ⟶ _) ≫ g = 𝟙 _ ≫ SSet.const t' := by
    rw [SSet.const_comp, Category.id_comp]
    apply congrArg (fun x ↦ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _))
    apply (mono_iff_injective ((mapsOverInclusion ((i ≫ a) ≫ r) r R').app (op ⦋0⦌))).1
      inferInstance
    symm
    rw [htg, ← Equiv.symm_apply_eq, functionSpaceVertexEquiv_symm_mapsOverInclusion, ht']
  let m := sq'.lift (j ≫ f) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc j, ← comm, ← Category.assoc j, sq.w, Category.assoc _ (SSet.const t),
        hc, Category.id_comp])
  have hm : m ≫ j' = j ≫ f := sq'.lift_fst _ _ _
  refine ⟨m, ?_, ?_⟩
  · rw [← hj', ← Category.assoc, hm, Category.assoc, hf, reassoc_of% hj]
  have : InnerFibration p := hp.innerFibration
  have : InnerFibration (p ≫ r) :=
    ⟨innerFibrations.comp_mem _ _ (mem_innerFibrations p) (mem_innerFibrations r)⟩
  have inst {L Y : SSet.{u}} (b : L ⟶ B) (q : Y ⟶ B) [InnerFibration q] :
      (overMappingSpace (Over.mk b) (Over.mk q)).Quasicategory :=
    have : InnerFibration (Over.mk q).hom := ‹InnerFibration q›
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have := inst (a ≫ r) (p ≫ r)
  have := inst (a ≫ r) r
  have := inst ((i ≫ a) ≫ r) (p ≫ r)
  have := inst ((i ≫ a) ≫ r) r
  have := quasicategory_mapsOverSubcomplex (a ≫ r) r R
  have := quasicategory_mapsOverSubcomplex ((i ≫ a) ≫ r) r R'
  have iso {Y Z : SSet.{u}} {k : Y ⟶ Z} (h : IsCategoricalFibration k) :
      quasicategoryIsofibrations k :=
    categoricalFibrations_le_quasicategoryIsofibrations k
      ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations k).1 h)
  exact HigherToposTheory.categoricalEquivalences_of_pullbackMap sq.flip sq'.flip
    (iso (isCategoricalFibration_mapsOverSubcomplex hp hπ))
    (iso (isCategoricalFibration_mapsOverSubcomplex hp hπ')) hc comm
    (categoricalEquivalences.id_mem _) eg ef (stdSimplex.isTerminalObj₀.hom_ext _ _) hm

end HigherAlgebra.Quasicategory
