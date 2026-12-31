module

public import HigherAlgebra.Operad.Cartesian.CartesianMonoidal
public import HigherAlgebra.Operad.Cartesian.ProductObjects
public import HigherAlgebra.Operad.OperadMap
public import HigherAlgebra.Quasicategory.FunctorSubcategories
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter4.FullVertexImageFunctor
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherAlgebra.Operad.Cartesian.Algebras
import HigherAlgebra.Operad.Cartesian.CanonicalStructure
import HigherAlgebra.Operad.Cartesian.ProductOperad
import HigherAlgebra.Operad.Cartesian.ProductOperadCartesian
import HigherAlgebra.Operad.Cartesian.WeakCartesianRestriction
import HigherAlgebra.Operad.MonoidalFunctorEquivalence
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.SymmetricMonoidal
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Symmetric monoidal functors to the product objects

Let `p : X ⟶ N(Fin∗)` be a Cartesian symmetric monoidal ∞-category with fiber `C` over `⟨1⟩`, and
let `D` be an ∞-category. Let `q : E ⟶ N(Fin∗)` with `ev` classify diagrams on chosen subsets in
`D`, and let `D×` be the full subcategory of the objects with product values. Every symmetric
monoidal functor from `X` to `D×` gives a functor from `C` to `D`, by evaluation at the subset of
all elements and restriction to `C`. We show that this is an equivalence from the symmetric monoidal
functors to the functors that preserve finite products
(`IsSubsetDiagramObject.exists_categoricalEquivalences_symmetricMonoidal`).

If `D` is the fiber `C` itself and has finite products, then the identity of `C` comes from a
symmetric monoidal functor from `X` to `C×`. This functor is an equivalence
(`IsSubsetDiagramObject.exists_symmetricMonoidal_equivalence`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.FinitePointed.ChosenSubset (projection)
open HigherToposTheory (AdmitsFiniteProducts AreHomotopic IsCocartesianEdge IsCocartesianFibration
  PreservesFiniteProductDiagrams SimplicialMap.IsFullyFaithful fullSubcategory)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- A functor that is homotopic to a functor that preserves finite products preserves finite
products. -/
theorem _root_.HigherAlgebra.Quasicategory.preservesFiniteProductDiagrams_of_areHomotopic
    {C D : SSet.{u}} [D.Quasicategory] {F G : C ⟶ D} (hF : PreservesFiniteProductDiagrams F)
    (h : AreHomotopic F G) : PreservesFiniteProductDiagrams G :=
  fun J _ g hg ↦
    (HigherToposTheory.isLimitDiagram_iff_of_areHomotopic (h.comp_left g)).1 (hF J g hg)

variable {D E X : SSet.{u}} {q : E ⟶ FinitePointed.nerve.{u}}
  {ev : pullback q (nerveMap projection.{u}) ⟶ D} [D.Quasicategory] [X.Quasicategory]
  {p : X ⟶ FinitePointed.nerve.{u}} {P : ObjectProperty E.HomotopyCategory}

/-- The restriction of a symmetric monoidal functor to the product objects: evaluate at the subset
of all elements and restrict to the fiber over `⟨1⟩`. -/
@[expose] noncomputable def restrictSymmetricMonoidal (p : X ⟶ FinitePointed.nerve.{u})
    (ev : pullback q (nerveMap projection.{u}) ⟶ D) (P : ObjectProperty E.HomotopyCategory) :
    (mapsOverSubcomplex p ((fullSubcategory E P).ι ≫ q) (fun f ↦
      IsOperadMap p ((fullSubcategory E P).ι ≫ q) f ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e →
          IsCocartesianEdge ((fullSubcategory E P).ι ≫ q) (e ≫ f)) : SSet.{u}) ⟶
      (ihom (nerveFiber p (.obj 1))).obj D :=
  (mapsOverSubcomplex p ((fullSubcategory E P).ι ≫ q) _).ι ≫ pullback.fst _ _ ≫
    (ihom X).map ((fullSubcategory E P).ι ≫ allInputsSection q ≫ ev) ≫
      (pre (nerveFiberι p (.obj 1))).app D

/-- **Symmetric monoidal functors to the product objects.** Let `p` be a Cartesian symmetric
monoidal ∞-category with fiber `C` over `⟨1⟩`. The symmetric monoidal functors to the product
objects of `D` are equivalent to the functors from `C` to `D` that preserve finite products. -/
theorem IsSubsetDiagramObject.exists_categoricalEquivalences_symmetricMonoidal
    (h : IsSubsetDiagramObject q ev) (hP : ∀ w, P w ↔ productObjects ev w)
    (hC : IsCartesianMonoidal p) (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) :
    ∃ ψ : _ ⟶ (functorSubcategory (nerveFiber p (.obj 1)) D PreservesFiniteProductDiagrams :
        SSet.{u}),
      ψ ≫ (functorSubcategory _ D _).ι = restrictSymmetricMonoidal p ev P ∧
        categoricalEquivalences ψ := by
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ : _ ⟶ (functorSubcategory X D (IsWeakCartesianStructure p) : SSet.{u}),
      θ ≫ (functorSubcategory _ _ _).ι = mapsOverInclusion p ((fullSubcategory E P).ι ≫ q) _ ≫
        (ihom X).map ((fullSubcategory E P).ι ≫ allInputsSection q ≫ ev) ∧
          HigherToposTheory.trivialKanFibrations θ :=
    h.exists_trivialKanFibrations_symmetricMonoidal hP hop hp
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hθ'
  refine ⟨θ ≫ restrictFunctors (P := IsWeakCartesianStructure p) (nerveFiberι p (.obj 1))
    fun _ hF ↦ hF.preservesFiniteProductDiagrams hC, ?_, ?_⟩
  · rw [Category.assoc, restrictFunctors_ι, restrictSymmetricMonoidal]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hθ).trans ?_)
    rw [mapsOverInclusion, Category.assoc, Category.assoc]
    rfl
  · exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalence_of_rlp_monomorphisms hθ')
      (categoricalEquivalences_restrictFunctors_nerveFiberι hC hp hop D)

/-- Restriction to the fiber over `⟨1⟩` is fully faithful on symmetric monoidal functors. -/
theorem IsSubsetDiagramObject.isFullyFaithful_restrictSymmetricMonoidal
    (h : IsSubsetDiagramObject q ev) (hP : ∀ w, P w ↔ productObjects ev w)
    (hC : IsCartesianMonoidal p) (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) :
    HigherToposTheory.SimplicialMap.IsFullyFaithful (restrictSymmetricMonoidal p ev P) := by
  obtain ⟨ψ, hψ, hψ'⟩ := h.exists_categoricalEquivalences_symmetricMonoidal hP hC hp hop
  have := HigherToposTheory.functorSimplicialSet_quasicategory (nerveFiber p (.obj 1)) D
  rw [← hψ]
  exact HigherToposTheory.SimplicialMap.IsFullyFaithful.comp
    (HigherToposTheory.AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences hψ')
    (HigherToposTheory.isFullyFaithful_fullSubcategory_ι _)

/-- A functor is, up to equivalence, the restriction of a symmetric monoidal functor if and only if
it preserves finite products. -/
theorem IsSubsetDiagramObject.essImage_restrictSymmetricMonoidal_iff
    (h : IsSubsetDiagramObject q ev) (hP : ∀ w, P w ↔ productObjects ev w)
    (hC : IsCartesianMonoidal p) (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    (G : nerveFiber p (.obj 1) ⟶ D) :
    (mapHomotopyCategory (restrictSymmetricMonoidal p ev P)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ D G)) ↔
      PreservesFiniteProductDiagrams G := by
  obtain ⟨ψ, hψ, hψ'⟩ := h.exists_categoricalEquivalences_symmetricMonoidal hP hC hp hop
  rw [← hψ]
  constructor
  · rintro ⟨y, ⟨i⟩⟩
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    refine preservesFiniteProductDiagrams_of_areHomotopic (property_of_hom ψ y)
      ((HigherToposTheory.areHomotopic_iff_nonempty_iso _ _).2 ⟨?_⟩)
    rw [Equiv.apply_symm_apply]
    exact i
  · intro hG
    let v : (functorSubcategory (nerveFiber p (.obj 1)) D PreservesFiniteProductDiagrams :
        SSet.{u}) _⦋0⦌ :=
      ⟨functionSpaceVertexEquiv _ D G, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 (by
        exact (congrArg PreservesFiniteProductDiagrams (Equiv.symm_apply_apply _ G)).mpr hG)⟩
    have := h.quasicategory
    have := HigherToposTheory.fullSubcategory_quasicategory P
    have : InnerFibration ((fullSubcategory E P).ι ≫ q) :=
      (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
    have := quasicategory_mapsOverSubcomplex p ((fullSubcategory E P).ι ≫ q) fun f ↦
      IsOperadMap p ((fullSubcategory E P).ι ≫ q) f ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X,
        IsCocartesianEdge p e → IsCocartesianEdge ((fullSubcategory E P).ι ≫ q) (e ≫ f)
    have := HigherToposTheory.functorSimplicialSet_quasicategory (nerveFiber p (.obj 1)) D
    have : (functorSubcategory (nerveFiber p (.obj 1)) D PreservesFiniteProductDiagrams :
        SSet.{u}).Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
    obtain ⟨s, -, hs⟩ := (categoricalEquivalences_iff_exists_inverse ψ).1 hψ'
    obtain ⟨i⟩ := HigherToposTheory.AccessibleLocalization.areHomotopic_vertexIso
      ((HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs) v
    exact ⟨HomotopyCategory.mk (s.app (op ⦋0⦌) v),
      ⟨(mapHomotopyCategory (functorSubcategory _ D _).ι).mapIso i⟩⟩

/-- **The universal property of the unit.** Let `p` be a Cartesian symmetric monoidal ∞-category
whose fiber `C` over `⟨1⟩` has finite products. Then the identity of `C` comes from a symmetric
monoidal functor from `X` to the product objects of `C`, and this functor is an equivalence. -/
theorem IsSubsetDiagramObject.exists_symmetricMonoidal_equivalence
    {ev : pullback q (nerveMap projection.{u}) ⟶ nerveFiber p (.obj 1)}
    (h : IsSubsetDiagramObject q ev) (hP : ∀ w, P w ↔ productObjects ev w)
    (hC : IsCartesianMonoidal p) (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    (hC' : AdmitsFiniteProducts (nerveFiber p (.obj 1))) :
    ∃ F : X ⟶ (fullSubcategory E P : SSet.{u}),
      IsOperadMap p ((fullSubcategory E P).ι ≫ q) F ∧
        (∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e →
          IsCocartesianEdge ((fullSubcategory E P).ι ≫ q) (e ≫ F)) ∧
        categoricalEquivalences F ∧
          AreHomotopic (nerveFiberι p (.obj 1) ≫ F ≫ (fullSubcategory E P).ι ≫
            allInputsSection q ≫ ev) (𝟙 _) := by
  obtain ⟨T, R, K, L, hT⟩ := hC.hasFinalUnit hp hop |>.exists_totalTensorProduct hp hop
  have hT' := hT.isWeakCartesianStructure hC hp hop
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ : _ ⟶ (functorSubcategory X (nerveFiber p (.obj 1))
      (IsWeakCartesianStructure p) : SSet.{u}), θ ≫ (functorSubcategory _ _ _).ι =
        mapsOverInclusion p ((fullSubcategory E P).ι ≫ q) _ ≫
          (ihom X).map ((fullSubcategory E P).ι ≫ allInputsSection q ≫ ev) ∧
            HigherToposTheory.trivialKanFibrations θ :=
    h.exists_trivialKanFibrations_symmetricMonoidal hP hop hp
  obtain ⟨s, hs⟩ := HigherToposTheory.trivialKanFibrations_surjective_app hθ' (op ⦋0⦌)
    ⟨functionSpaceVertexEquiv _ _ T, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 (by
      exact (congrArg (IsWeakCartesianStructure p) (Equiv.symm_apply_apply _ T)).mpr hT')⟩
  obtain ⟨hF, hF'⟩ := prop_of_mapsOverSubcomplex s
  set F := (functionSpaceVertexEquiv _ _).symm ((mapsOverInclusion p _ _).app (op ⦋0⦌) s) with hF₀
  have hFT : F ≫ (fullSubcategory E P).ι ≫ allInputsSection q ≫ ev = T := by
    apply (functionSpaceVertexEquiv _ _).injective
    rw [← functionSpaceVertexEquiv_post, hF₀, Equiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hθ (op ⦋0⦌)) s).symm.trans
      (congrArg Subtype.val hs)
  have hj : AreHomotopic (nerveFiberι p (.obj 1) ≫ F ≫ (fullSubcategory E P).ι ≫
      allInputsSection q ≫ ev) (𝟙 _) := by
    rw [hFT]
    exact hT.areHomotopic
  refine ⟨F, hF, hF', ?_, hj⟩
  obtain rfl : P = productObjects ev := funext fun w ↦ propext (hP w)
  have := h.quasicategory
  have := HigherToposTheory.fullSubcategory_quasicategory (productObjects ev)
  have hq := h.isInfinityOperad_productObjects hC'
  have hw : F ≫ (fullSubcategory E (productObjects ev)).ι ≫ q = p := hF.1
  refine ((isInfinityOperad_id.categoricalEquivalences_tfae hp (by rwa [Category.comp_id])
    h.isCocartesianFibration_productObjects (by rwa [Category.comp_id]) hw
    (by rw [Category.comp_id, Category.comp_id, hw]) hF').out 1 3).2 fun N hN ↦ ?_
  obtain rfl : N = ComposableArrows.mk₀ (.obj 1) := hN
  refine categoricalEquivalences.of_postcomp _ _
    (h.categoricalEquivalences_nerveFiberι_comp hC') ?_
  rw [← Category.assoc, HigherToposTheory.baseChangeMap_fst, Category.assoc]
  exact (HigherToposTheory.categoricalEquivalences_iff_of_areHomotopic hj).2
    (categoricalEquivalences.id_mem _)

end HigherAlgebra.Operad
