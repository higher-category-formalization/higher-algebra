module

public import HigherAlgebra.Operad.Cartesian.CartesianMonoidal
public import HigherAlgebra.Operad.OperadMap
public import HigherAlgebra.Quasicategory.FunctorSubcategories
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherAlgebra.Operad.AlgebraCategory
import HigherAlgebra.Operad.Cartesian.FiniteProducts
import HigherAlgebra.Operad.Cartesian.ProductOperad
import HigherAlgebra.Operad.Cartesian.SymmetricMonoidalFunctors
import HigherAlgebra.Quasicategory.CocartesianFunctors
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Symmetric monoidal functors between Cartesian symmetric monoidal ∞-categories

Let `p : X ⟶ N(Fin∗)` and `q : Y ⟶ N(Fin∗)` be Cartesian symmetric monoidal ∞-categories. We show
that the restriction of a symmetric monoidal functor from `X` to `Y` to the fibers over `⟨1⟩`
preserves finite products, and that restriction is an equivalence from the symmetric monoidal
functors to the functors between the fibers that preserve finite products
(`IsCartesianMonoidal.exists_categoricalEquivalences_restrict`).

There is an equivalence from `Y` to the symmetric monoidal ∞-category of objects with product values
in the fiber of `Y`. For this target the result is known, and it is invariant under equivalence.
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed.ChosenSubset HigherAlgebra.Quasicategory Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration
  PreservesFiniteProductDiagrams fullSubcategory)
open HigherToposTheory.CartesianIntervalCorrespondence (isCocartesianEdge_iff_of_equivalence_over)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
  {q : Y ⟶ FinitePointed.nerve.{u}}

variable (p q) in
/-- A map over the nerve of finite pointed sets is a symmetric monoidal functor if it preserves
coCartesian edges. -/
@[expose] def IsSymmetricMonoidalFunctor (F : X ⟶ Y) : Prop :=
  IsOperadMap p q F ∧
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)

/-- The restriction of maps over the nerve of finite pointed sets to the fibers over `⟨1⟩`. -/
private theorem exists_restrict (Q : (X ⟶ Y) → Prop) :
    ∃ ψ : (mapsOverSubcomplex p q Q : SSet.{u}) ⟶
        (ihom (nerveFiber p (.obj 1))).obj (nerveFiber q (.obj 1)),
      ψ ≫ (ihom _).map (nerveFiberι q (.obj 1)) =
        mapsOverInclusion p q Q ≫ (pre (nerveFiberι p (.obj 1))).app Y := by
  have h : uncurry (mapsOverInclusion p q Q) ≫ q = fst _ _ ≫ p :=
    ((exists_comp_mapsOverInclusion_iff (uncurry (mapsOverInclusion p q Q))).1
      ⟨𝟙 _, (Category.id_comp _).trans (curry_uncurry _).symm⟩).1
  have h' : (nerveFiberι p (.obj 1) ▷ _ ≫ uncurry (mapsOverInclusion p q Q)) ≫ q =
      (fst _ _ ≫ stdSimplex.isTerminalObj₀.from _) ≫
        SSet.const (ComposableArrows.mk₀ (.obj 1)) := by
    rw [Category.assoc, h, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      Category.assoc, Category.assoc]
    refine congrArg (fst _ _ ≫ ·) (pullback.condition.trans ?_)
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨curry (pullback.lift _ _ h'), ?_⟩
  rw [← curry_natural_right]
  refine (congrArg curry (pullback.lift_fst _ _ _)).trans ?_
  rw [← curry_pre_app, curry_uncurry]

/-- **Restriction to the fibers over `⟨1⟩`.** For Cartesian symmetric monoidal ∞-categories, the
symmetric monoidal functors are equivalent to the functors between the fibers over `⟨1⟩` that
preserve finite products. -/
theorem IsCartesianMonoidal.exists_categoricalEquivalences_restrict [X.Quasicategory]
    [Y.Quasicategory] (hX : IsCartesianMonoidal p) (hp : IsCocartesianFibration p)
    (hop : IsInfinityOperad p) (hY : IsCartesianMonoidal q) (hq : IsCocartesianFibration q)
    (hoq : IsInfinityOperad q) :
    ∃ ψ : (mapsOverSubcomplex p q (IsSymmetricMonoidalFunctor p q) : SSet.{u}) ⟶
        (functorSubcategory (nerveFiber p (.obj 1)) (nerveFiber q (.obj 1))
          PreservesFiniteProductDiagrams : SSet.{u}),
      ψ ≫ (functorSubcategory _ _ _).ι ≫ (ihom _).map (nerveFiberι q (.obj 1)) =
          mapsOverInclusion p q _ ≫ (pre (nerveFiberι p (.obj 1))).app Y ∧
        categoricalEquivalences ψ := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_restrict (p := p) (q := q) (IsSymmetricMonoidalFunctor p q)
  have hD := hY.admitsFiniteProducts hq hoq
  -- the symmetric monoidal ∞-category of the objects with product values in the fiber of `Y`
  let D := nerveFiber q (.obj 1)
  let c := (SubsetDiagrams.classifier D).hom
  let ev := SubsetDiagrams.diagramEquiv D c (𝟙 _)
  have h : IsSubsetDiagramObject c ev := isSubsetDiagramObject_classifier D
  have := h.quasicategory
  have := HigherToposTheory.fullSubcategory_quasicategory (productObjects ev)
  let r := (fullSubcategory _ (productObjects ev)).ι ≫ c
  have hr : IsCocartesianFibration r := h.isCocartesianFibration_productObjects
  have hq' := hq.categoricalFibrations_of_arbitrary_base
  have hr' := hr.categoricalFibrations_of_arbitrary_base
  obtain ⟨G, hG, hG', hGe, hj⟩ := h.exists_symmetricMonoidal_equivalence (fun _ ↦ Iff.rfl)
    hY hq hoq hD
  let π := (fullSubcategory _ (productObjects ev)).ι ≫ allInputsSection c ≫ ev
  have hw : G ≫ r = q := hG.1
  have hedge (e : (Δ[1] : SSet.{u}) ⟶ Y) : IsCocartesianEdge q e ↔ IsCocartesianEdge r (e ≫ G) := by
    have := isCocartesianEdge_iff_of_equivalence_over G r hr' (by rwa [hw]) hGe e
    rwa [hw] at this
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have hclosed : ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (HigherToposTheory.overMappingSpace (Over.mk p) (Over.mk r)).HomotopyCategory ↦
        IsSymmetricMonoidalFunctor p r
          (HigherToposTheory.overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left :=
    { of_iso := fun i hF ↦ ⟨isClosedUnderIsomorphisms_operadMapProperty.of_iso i hF.1,
        (cocartesianFunctorProperty_isClosedUnderIsomorphisms p r).of_iso i hF.2⟩ }
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_categoricalEquivalences_mapsOverSubcomplex_comp (a := p)
    (Q := IsSymmetricMonoidalFunctor p q) (Q' := IsSymmetricMonoidalFunctor p r) hw hGe hq' hr'
    fun F hF ↦ ⟨fun H ↦ ⟨H.1.comp hG, fun e he ↦ by
        rw [← Category.assoc]
        exact hG' _ (H.2 e he)⟩,
      fun H ↦ ⟨⟨hF, fun e he ↦ ⟨by rw [Category.assoc, hF]; exact he.1, (hedge _).2 (by
        rw [Category.assoc]
        exact H.2 e he.2)⟩⟩, fun e he ↦ (hedge _).2 (by
          rw [Category.assoc]
          exact H.2 e he)⟩⟩
  obtain ⟨ψ', hψ', hψe⟩ : ∃ ψ' : (mapsOverSubcomplex p r (IsSymmetricMonoidalFunctor p r) :
      SSet.{u}) ⟶ (functorSubcategory (nerveFiber p (.obj 1)) D PreservesFiniteProductDiagrams :
        SSet.{u}), ψ' ≫ (functorSubcategory _ _ _).ι = mapsOverInclusion p r _ ≫
          (ihom X).map π ≫ (pre (nerveFiberι p (.obj 1))).app D ∧ categoricalEquivalences ψ' :=
    h.exists_categoricalEquivalences_symmetricMonoidal (fun _ ↦ Iff.rfl)
    hX hp hop
  let w := nerveFiberι q (.obj 1) ≫ G ≫ π
  have hw' : AreHomotopic w (𝟙 D) := hj
  have hcomp : (Φ ≫ ψ') ≫ (functorSubcategory _ _ _).ι = ψ₀ ≫ (ihom _).map w := by
    rw [Category.assoc, hψ', ← Category.assoc, hΦ, Category.assoc, ← Functor.map_comp_assoc,
      (pre (nerveFiberι p (.obj 1))).naturality, ← Category.assoc, ← hψ₀, Category.assoc,
      ← Functor.map_comp]
  have hhom : AreHomotopic ((Φ ≫ ψ') ≫ (functorSubcategory _ _ _).ι) ψ₀ := by
    have h₁ : ψ₀ ≫ (ihom _).map w = curry (uncurry ψ₀ ≫ w) := by
      rw [curry_natural_right, curry_uncurry]
    have h₂ := (HigherToposTheory.areHomotopic_curry_iff _ _).2 (hw'.comp_left (uncurry ψ₀))
    rw [Category.comp_id, curry_uncurry] at h₂
    rwa [hcomp, h₁]
  have hψ (F) : PreservesFiniteProductDiagrams
      ((functionSpaceVertexEquiv _ _).symm (ψ₀.app (op ⦋0⦌) F)) := by
    have h₁ := property_of_hom (Φ ≫ ψ') F
    have h₂ : (functionSpaceVertexEquiv _ _).symm
        (((Φ ≫ ψ') ≫ (functorSubcategory _ _ _).ι).app (op ⦋0⦌) F) =
          (functionSpaceVertexEquiv _ _).symm (ψ₀.app (op ⦋0⦌) F) ≫ w := by
      rw [hcomp, Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
      rfl
    rw [h₂] at h₁
    have h₃ := hw'.comp_left ((functionSpaceVertexEquiv _ _).symm (ψ₀.app (op ⦋0⦌) F))
    rw [Category.comp_id] at h₃
    exact preservesFiniteProductDiagrams_of_areHomotopic h₁ h₃
  refine ⟨liftFunctors ψ₀ hψ, by rw [liftFunctors_ι_assoc, hψ₀], ?_⟩
  have hD' := HigherToposTheory.functorSimplicialSet_quasicategory (nerveFiber p (.obj 1)) D
  have hD'' : (functorSubcategory (nerveFiber p (.obj 1)) D PreservesFiniteProductDiagrams :
      SSet.{u}).Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  refine (HigherToposTheory.categoricalEquivalences_iff_of_areHomotopic (f := Φ ≫ ψ') ?_).1
    (categoricalEquivalences.comp_mem _ _ hΦ' hψe)
  apply HigherToposTheory.PresheafToposCotensors.areHomotopic_of_comp_fullSubcategory_ι
  have h₁ := liftFunctors_ι ψ₀ hψ
  exact cast (congrArg (AreHomotopic _) h₁.symm) hhom

end HigherAlgebra.Operad
