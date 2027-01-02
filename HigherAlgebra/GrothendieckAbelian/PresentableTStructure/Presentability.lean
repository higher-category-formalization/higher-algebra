module

public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter6.SlicePresentability
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.GrothendieckAbelian.DerivedLocalization
import HigherAlgebra.GrothendieckAbelian.InjectiveModelStructure
import HigherAlgebra.GrothendieckAbelian.OrdinaryNerveLocalization
import HigherAlgebra.ModelCategory.CofibrantLocalization
import HigherAlgebra.Presentable.UniverseLift
import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
# Presentability of the derived ∞-category

Let `A` be a Grothendieck abelian category. The derived ∞-category of `A` is the localization of
the nerve of the category of chain complexes at the quasi-isomorphisms. These are the weak
equivalences of the injective model structure, in which every object is cofibrant. This model
structure is combinatorial, so the derived ∞-category is presentable.
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra HigherToposTheory
open HigherAlgebra.DGCategory HigherAlgebra.ModelCategory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial ZeroObject

universe w v u t

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- The differential graded nerve `D(A)` of the fibrant complexes of the injective model structure
is the localization of the nerve of the category of chain complexes at the quasi-isomorphisms, by a
functor that does not change the homology of a complex up to isomorphism. -/
theorem exists_isLocalizationAt_quasiIso_homology {Q : ObjectProperty (ChainComplex A ℤ)}
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel) :
    ∃ L : nerve (ChainComplex A ℤ) ⟶ M.toSSet,
      (have := M.quasicategory
       IsLocalizationAt (fun _ _ e ↦ QuasiIso
        (ComposableArrows.hom (C := ChainComplex A ℤ) (n := 1) e.edge)) L) ∧
      ∀ (K : ChainComplex A ℤ) (k : ℤ), Nonempty
        ((M.vertex (L.app (.op ⦋0⦌) (ComposableArrows.mk₀ K))).obj.homology k ≅ K.homology k) := by
  have := M.quasicategory
  let M' := (chainComplexDGCategory A).nerveModel
  have := M'.quasicategory
  obtain ⟨φ, hφ, -⟩ := M'.exists_nerve_iso_strictSubcomplex
    (chainComplexUnderlyingCategory A).equiv (chainComplexUnderlyingCategory A).equiv_id
    fun _ _ _ => (chainComplexUnderlyingCategory A).equiv_comp
  obtain ⟨j, L, hj, -, hj', hL⟩ := exists_derivedLocalization.{w, v, u} hQ M M'
  let g := φ.hom ≫ M'.strictSubcomplex.ι
  refine ⟨g ≫ L, isLocalizationAt_quasiIso_nerve_comp_leftAdjoint.{w} hQ hj hj' hL hφ,
    fun K k ↦ ?_⟩
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  obtain ⟨ff⟩ := hj'.ordinary
  have := ff.full
  have := ff.faithful
  let x := g.app (.op ⦋0⦌) (ComposableArrows.mk₀ K)
  obtain ⟨E, hE⟩ := exists_edge_of_homotopyCategory_hom (adj.unit.app (mk x))
  have hx : M'.vertex x = K := congrArg (fun y => y.1 0) (hφ 0 (ComposableArrows.mk₀ K))
  have hv (d : M.toSSet _⦋0⦌) : M'.vertex (j.app (.op ⦋0⦌) d) = (M.vertex d).obj :=
    congrArg (fun y => y.1 0) (hj 0 d)
  have hq : QuasiIso (M'.edgeEquivChainMap _ _ E) := by
    refine (isIso_homMk_map_iff_quasiIso.{w} hQ hj hj' hL E).1 ?_
    have h : homMk (E.map L) = (SSet.mapHomotopyCategory L).map (adj.unit.app (mk x)) :=
      congrArg (SSet.mapHomotopyCategory L).map hE
    rw [h]
    have ht := adj.left_triangle_components (mk x)
    have hc : IsIso (adj.counit.app ((SSet.mapHomotopyCategory L).obj (mk x))) :=
      NatIso.isIso_app_of_isIso adj.counit _
    exact @isIso_of_comp_hom_eq_id _ _ _ _ _ hc _ ht
  exact ⟨eqToIso (congrArg (HomologicalComplex.homology · k) (hv _)).symm ≪≫
    (asIso (HomologicalComplex.homologyMap (M'.edgeEquivChainMap _ _ E) k)).symm ≪≫
      eqToIso (congrArg (HomologicalComplex.homology · k) hx)⟩

/-- Every universe lift of the differential graded nerve of the fibrant complexes of the injective
model structure is presentable. -/
theorem isPresentableQuasicategory_ulift_of_fibrant {Q : ObjectProperty (ChainComplex A ℤ)}
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel) :
    IsPresentableQuasicategory.{w} ((SSet.uliftFunctor.{t, max u v}).obj M.toSSet) := by
  have := M.quasicategory
  obtain ⟨L, hL, -⟩ := exists_isLocalizationAt_quasiIso_homology.{w} hQ M
  obtain ⟨MC, hcof, hweq, -, -, hcomb⟩ :=
    exists_injectiveModelStructure.{w} A (c := .down ℤ) (fun n => ⟨n + 1, by simp⟩)
  let := MC
  refine isPresentableQuasicategory_ulift_of_isLocalizationAt.{w, v, max u v, t} hcomb
    (isLocalizationAt_cofibrantObject_of_forall_isCofibrant (fun X ↦ ?_) (L := L) ?_)
  · rw [isCofibrant_iff, cofibration_iff, hcof]
    exact ((initialIsInitial (C := ChainComplex A ℤ)).isZero).mono _
  · have h : (fun (x y : nerve (ChainComplex A ℤ) _⦋0⦌) (e : SSet.Edge x y) ↦ WeakEquivalence
        (ComposableArrows.hom (C := ChainComplex A ℤ) (n := 1) e.edge)) =
        fun x y e ↦ QuasiIso (ComposableArrows.hom (C := ChainComplex A ℤ) (n := 1) e.edge) :=
      funext₃ fun _ _ _ ↦ by rw [weakEquivalence_iff, hweq]; rfl
    exact h ▸ hL

/-- The differential graded nerve of the fibrant complexes of the injective model structure is a
presentable ∞-category. -/
theorem isPresentableQuasicategory_of_fibrant {Q : ObjectProperty (ChainComplex A ℤ)}
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel) :
    IsPresentableQuasicategory.{w, max u v} M.toSSet :=
  have := M.quasicategory
  Presentable.isPresentableQuasicategory_of_uliftFunctor.{w, 0}
    (isPresentableQuasicategory_ulift_of_fibrant hQ M)

end HigherAlgebra.GrothendieckAbelian
