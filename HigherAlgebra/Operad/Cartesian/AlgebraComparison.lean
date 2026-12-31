module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.Cartesian.WeakCartesianStructures
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.Operad.Cartesian.Algebras
import HigherAlgebra.Operad.Cartesian.CartesianMonoidalCriterion
import HigherAlgebra.Operad.Cartesian.FiniteProducts
import HigherAlgebra.Operad.Cartesian.ProductOperad
import HigherAlgebra.Operad.Cartesian.ProductOperadCartesian
import HigherAlgebra.Operad.MonoidalFunctorEquivalence
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter4.DiagramExistenceTransport
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence

/-!
# Algebras and monoid objects for a Cartesian structure

For a Cartesian structure `π : X ⟶ D` on a symmetric monoidal ∞-category, composition with `π`
identifies algebras in `X` with monoid objects in `D` for every ∞-operad. We lift `π` to a symmetric
monoidal equivalence to the product objects of `D`. Its composite with evaluation at all inputs is
exactly `π`, so the comparison for the product objects gives the required functor.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalClosed Opposite SSet
open HigherAlgebra.FinitePointed.ChosenSubset (projection)
open HigherToposTheory (AdmitsFiniteProducts IsCocartesianEdge IsCocartesianFibration
  fullSubcategory)
open HigherToposTheory.CartesianIntervalCorrespondence (isCocartesianEdge_iff_of_equivalence_over)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X D O : SSet.{u}} [X.Quasicategory] [D.Quasicategory] [O.Quasicategory]
  {p : X ⟶ FinitePointed.nerve.{u}} {π : X ⟶ D} {r : O ⟶ FinitePointed.nerve.{u}}

/-- Lift the given Cartesian structure along evaluation at all inputs. The lift is an equivalence
because it is one on the fiber over `⟨1⟩`. -/
private theorem exists_equivalence_productObjects {E : SSet.{u}} {q : E ⟶ FinitePointed.nerve.{u}}
    {ev : pullback q (nerveMap projection.{u}) ⟶ D} (h : IsSubsetDiagramObject q ev)
    (hπ : IsWeakCartesianStructure p π)
    (hV : categoricalEquivalences (nerveFiberι p (.obj 1) ≫ π)) (hD : AdmitsFiniteProducts D) :
    ∃ G : X ⟶ (fullSubcategory E (productObjects ev) : SSet.{u}),
      IsOperadMap p ((fullSubcategory E (productObjects ev)).ι ≫ q) G ∧
        categoricalEquivalences G ∧
          G ≫ (fullSubcategory E (productObjects ev)).ι ≫ allInputsSection q ≫ ev = π := by
  obtain ⟨hp, hop⟩ := hπ.2.1
  obtain ⟨θ, hθ, hθ'⟩ := h.exists_trivialKanFibrations_symmetricMonoidal
    (P := productObjects ev) (fun _ ↦ Iff.rfl) hop hp
  obtain ⟨s, hs⟩ := HigherToposTheory.trivialKanFibrations_surjective_app hθ' (op ⦋0⦌)
    ⟨functionSpaceVertexEquiv _ _ π, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 (by
      exact (congrArg (IsWeakCartesianStructure p) (Equiv.symm_apply_apply _ π)).mpr hπ)⟩
  obtain ⟨hG, hG'⟩ := prop_of_mapsOverSubcomplex s
  set G := (functionSpaceVertexEquiv _ _).symm ((mapsOverInclusion p _ _).app (op ⦋0⦌) s) with hG₀
  have hGπ : G ≫ (fullSubcategory E (productObjects ev)).ι ≫ allInputsSection q ≫ ev = π := by
    apply (functionSpaceVertexEquiv _ _).injective
    rw [← functionSpaceVertexEquiv_post, hG₀, Equiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hθ (op ⦋0⦌)) s).symm.trans
      (congrArg Subtype.val hs)
  refine ⟨G, hG, ?_, hGπ⟩
  have := h.quasicategory
  have := HigherToposTheory.fullSubcategory_quasicategory (productObjects ev)
  have hq := h.isInfinityOperad_productObjects hD
  have hw : G ≫ (fullSubcategory E (productObjects ev)).ι ≫ q = p := hG.1
  refine ((isInfinityOperad_id.categoricalEquivalences_tfae hp (by rwa [Category.comp_id])
    h.isCocartesianFibration_productObjects (by rwa [Category.comp_id]) hw
    (by rw [Category.comp_id, Category.comp_id, hw]) hG').out 1 3).2 fun N hN ↦ ?_
  obtain rfl : N = ComposableArrows.mk₀ (.obj 1) := hN
  refine categoricalEquivalences.of_postcomp _ _
    (h.categoricalEquivalences_nerveFiberι_comp hD) ?_
  rw [← Category.assoc, HigherToposTheory.baseChangeMap_fst, Category.assoc, hGπ]
  exact hV

omit [O.Quasicategory] in
/-- Postcomposition with an equivalence over the base preserves and reflects the inert-edge
condition on algebras. -/
private theorem exists_equivalence_algebras {Y : SSet.{u}} [Y.Quasicategory]
    {q : Y ⟶ FinitePointed.nerve.{u}} {G : X ⟶ Y}
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (hG : IsOperadMap p q G) (he : categoricalEquivalences G) (r : O ⟶ FinitePointed.nerve.{u}) :
    ∃ Φ : (algebraSubcomplex r p : SSet.{u}) ⟶ (algebraSubcomplex r q : SSet.{u}),
      Φ ≫ mapsOverInclusion r q (IsOperadMap r q) =
          mapsOverInclusion r p (IsOperadMap r p) ≫ (ihom O).map G ∧
        categoricalEquivalences Φ := by
  have hp' := hp.categoricalFibrations_of_arbitrary_base
  have hq' := hq.categoricalFibrations_of_arbitrary_base
  have hedge (e : (Δ[1] : SSet.{u}) ⟶ X) : IsCocartesianEdge p e ↔ IsCocartesianEdge q (e ≫ G) := by
    have := isCocartesianEdge_iff_of_equivalence_over G q hq' (by rwa [hG.1]) he e
    rwa [hG.1] at this
  have hclosed : ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (HigherToposTheory.overMappingSpace (Over.mk r) (Over.mk q)).HomotopyCategory ↦
        IsOperadMap r q
          (HigherToposTheory.overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left :=
    isClosedUnderIsomorphisms_operadMapProperty
  refine exists_categoricalEquivalences_mapsOverSubcomplex_comp (a := r)
    (Q := IsOperadMap r p) (Q' := IsOperadMap r q) hG.1 he hp' hq' fun F hF ↦ ?_
  refine ⟨fun H ↦ H.comp hG, fun H ↦ ⟨hF, fun e he ↦ ⟨?_, ?_⟩⟩⟩
  · rw [Category.assoc, hF]
    exact he.1
  · apply (hedge _).2
    rw [Category.assoc]
    exact (H.2 e he).2

/-- **Higher Algebra, Proposition 2.4.2.5.** Composition with a Cartesian structure induces an
equivalence from the ∞-category of algebras to the ∞-category of monoid objects. -/
theorem exists_categoricalEquivalences_operadMonoids (hπ : IsWeakCartesianStructure p π)
    (hV : categoricalEquivalences (nerveFiberι p (.obj 1) ≫ π)) (hr : IsInfinityOperad r) :
    ∃ θ : (algebraSubcomplex r p : SSet.{u}) ⟶ (operadMonoidSubcomplex r D : SSet.{u}),
      θ ≫ (operadMonoidSubcomplex r D).ι = mapsOverInclusion r p (IsOperadMap r p) ≫
          (ihom O).map π ∧
        categoricalEquivalences θ := by
  obtain ⟨hp, hop⟩ := hπ.2.1
  have hC := (hπ.isCartesianMonoidal hp hop hV).admitsFiniteProducts hp hop
  have hD : AdmitsFiniteProducts D := fun J _ d ↦
    HigherToposTheory.exists_limitDiagram_of_categoricalEquivalence hV d (hC J)
  let q := (SubsetDiagrams.classifier D).hom
  let ev := SubsetDiagrams.diagramEquiv D q (𝟙 _)
  have h : IsSubsetDiagramObject q ev := isSubsetDiagramObject_classifier D
  have := h.quasicategory
  have := HigherToposTheory.fullSubcategory_quasicategory (productObjects ev)
  obtain ⟨G, hG, he, hGπ⟩ := exists_equivalence_productObjects h hπ hV hD
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_equivalence_algebras hp h.isCocartesianFibration_productObjects
    hG he r
  obtain ⟨ψ, hψ, hψ'⟩ := h.exists_trivialKanFibrations_isOperadMap
    (P := productObjects ev) (fun _ ↦ Iff.rfl) hr.1
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hψ'
  refine ⟨Φ ≫ ψ, ?_, categoricalEquivalences.comp_mem _ _ hΦ'
    (categoricalEquivalence_of_rlp_monomorphisms hψ')⟩
  erw [Category.assoc, hψ, ← Category.assoc, hΦ, Category.assoc, ← Functor.map_comp, hGπ]
  rfl

end HigherAlgebra.Operad
