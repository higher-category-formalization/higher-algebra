module

public import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
public import HigherAlgebra.Homology.BoundedChainComplex
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import HigherAlgebra.DGCategory.ChainComplexCylinder
import HigherAlgebra.DGCategory.Nerve.HomotopyEquivalenceLocalization
import HigherAlgebra.DGCategory.Nerve.ProjectiveCoreflection
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.Localization.Composition
import HigherAlgebra.Localization.HomotopySections
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints

/-!
# Derived categories as localizations at quasi-isomorphisms

Let `A` be an abelian category with enough projective objects. The nerve of the ordinary category of
bounded below chain complexes in `A` maps to its differential graded nerve, and this is the
localization at the chain homotopy equivalences. The inclusion of the bounded below complexes of
projective objects in this differential graded nerve has a right adjoint, and this is the
localization at the quasi-isomorphisms. The composite of the two maps is the localization of the
ordinary category of bounded below complexes at the quasi-isomorphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherAlgebra.DGNerve HigherAlgebra.Homology HigherAlgebra.Localization
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The bounded below complexes in `A` have bounded below cylinders. -/
private theorem exists_cylinder_boundedBelow (X : ChainComplex A ℤ) (hX : boundedBelow A X) :
    ∃ Z, boundedBelow A Z ∧ Nonempty ((chainComplexDGCategory A).Cylinder X Z) := by
  obtain ⟨Z, e, c⟩ := exists_cylinder_chainComplex X
  obtain ⟨a, ha⟩ := (boundedBelow_iff X).1 hX
  refine ⟨Z, (boundedBelow_iff Z).2 ⟨a, fun n hn => ?_⟩, c⟩
  refine IsZero.of_iso ?_ (e n).some
  exact biprod_isZero_iff _ _ |>.2 ⟨biprod_isZero_iff _ _ |>.2 ⟨ha n hn, ha n hn⟩,
    ha _ (by lia)⟩

private theorem map_XIsoOfEq (K : ChainComplex (isProjective A).FullSubcategory ℤ) {n m : ℤ}
    (h : n = m) : (K.XIsoOfEq h).hom.hom =
      ((((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj K).XIsoOfEq h).hom := by
  subst h
  simp

/-- A family of maps between complexes of projective objects, as a family for complexes in `A`. -/
private def includeFamily {n : ℕ}
    (hJ : ∀ K : (boundedBelow (isProjective A).FullSubcategory).FullSubcategory,
      boundedBelow A (((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj K.obj))
    (x : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).Family n) :
    (fullChainComplexDGCategory (boundedBelow A)).Family n :=
  ⟨fun i => ⟨_, hJ (x.1 i)⟩, (mapComplexFamily (isProjective A).ι (ofInduced x)).2⟩

private theorem ofComposableArrows_includeFamily {n : ℕ}
    (F : ComposableArrows (boundedBelow (isProjective A).FullSubcategory).FullSubcategory n)
    (hJ : ∀ K : (boundedBelow (isProjective A).FullSubcategory).FullSubcategory,
      boundedBelow A (((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj K.obj)) :
    ofComposableArrows (D := fullChainComplexDGCategory (boundedBelow A))
      fullChainMapEquivZeroCycles (F ⋙ (boundedBelow A).lift ((boundedBelow _).ι ⋙
        (isProjective A).ι.mapHomologicalComplex (.down ℤ)) hJ) =
      includeFamily hJ (ofComposableArrows fullChainMapEquivZeroCycles F) := by
  refine (ofComposableArrows_fullChainMapEquivZeroCycles _).trans (Eq.trans ?_
    (congrArg (includeFamily hJ) (ofComposableArrows_fullChainMapEquivZeroCycles F)).symm)
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext I a b m h k
  by_cases hI : I.card = 2
  · refine (dite_eq_left hI).trans (Eq.trans ?_
      (congrArg (isProjective A).ι.map (dite_eq_left hI)).symm)
    refine Eq.trans ?_ ((isProjective A).ι.map_comp _ _).symm
    exact congrArg _ (map_XIsoOfEq _ _).symm
  · exact (dite_eq_right hI).trans ((congrArg (isProjective A).ι.map (dite_eq_right hI)).trans
      ((isProjective A).ι.map_zero _ _)).symm

variable [EnoughProjectives A]

/-- Let `A` have enough projective objects, and consider the inclusion of the bounded below
complexes of projective objects in all bounded below complexes. There is a localization `L` of the
nerve of the bounded below complexes at the quasi-isomorphisms, with values in the differential
graded nerve of the bounded below complexes of projective objects, such that the restriction of `L`
along this inclusion is homotopic to the strict inclusion. -/
theorem exists_isLocalizationAt_quasiIso
    (N : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel)
    (hJ : ∀ K : (boundedBelow (isProjective A).FullSubcategory).FullSubcategory,
      boundedBelow A (((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj K.obj)) :
    ∃ (i : CategoryTheory.nerve (boundedBelow (isProjective A).FullSubcategory).FullSubcategory ⟶
        N.toSSet)
      (L : CategoryTheory.nerve (boundedBelow A).FullSubcategory ⟶ N.toSSet),
      (∀ (n : ℕ) (F : ComposableArrows _ n),
        (N.equiv n (i.app (op ⦋n⦌) F)).1 = ofComposableArrows fullChainMapEquivZeroCycles F) ∧
      IsLocalizationAt (fun _ _ e ↦ QuasiIso ((e.edge :
        ComposableArrows (boundedBelow A).FullSubcategory 1).map
          (homOfLE (Fin.zero_le 1))).hom) L ∧
      AreHomotopic (nerveMap ((boundedBelow A).lift ((boundedBelow _).ι ⋙
        (isProjective A).ι.mapHomologicalComplex (.down ℤ)) hJ) ≫ L) i := by
  let M := (fullChainComplexDGCategory (boundedBelow A)).nerveModel
  let J := (boundedBelow A).lift ((boundedBelow _).ι ⋙
    (isProjective A).ι.mapHomologicalComplex (.down ℤ)) hJ
  have := M.quasicategory
  have := N.quasicategory
  obtain ⟨φ, hφ, -⟩ := N.exists_nerve_iso_strictSubcomplex
    (fullChainComplexUnderlyingCategory _).equiv (fullChainComplexUnderlyingCategory _).equiv_id
    fun _ _ _ => (fullChainComplexUnderlyingCategory _).equiv_comp
  obtain ⟨ψ, hψ, hψ'⟩ := M.exists_nerve_iso_strictSubcomplex
    (fullChainComplexUnderlyingCategory _).equiv (fullChainComplexUnderlyingCategory _).equiv_id
    fun _ _ _ => (fullChainComplexUnderlyingCategory _).equiv_comp
  let i := φ.hom ≫ N.strictSubcomplex.ι
  let θ := ψ.hom ≫ M.strictSubcomplex.ι
  obtain ⟨j, -, hj, -⟩ := exists_mono_nerve_of_fullSubcategory
    (fun K => (boundedBelow_isProjective_iff K).1) N M
  obtain ⟨⟨G, hG⟩, h⟩ := exists_rightAdjoint_and_isLocalizationAt_quasiIso hj
  have hGj : AreHomotopic (j ≫ G) (𝟙 _) :=
    hG.isFullyFaithful_iff_areHomotopic_id.1 (isFullyFaithful_projectiveInclusion hj)
  have hθ := isLocalizationAt_homotopyEquiv (M := M) exists_cylinder_boundedBelow (θ := θ) hψ
  have hs : nerveMap J ≫ θ = i ≫ j := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun F => ?_
    refine (M.equiv Δ.unop.len).injective (Subtype.ext ?_)
    refine ((hψ Δ.unop.len ((nerveMap J).app Δ F)).trans ?_).trans (hj _ (i.app Δ F)).symm
    exact (ofComposableArrows_includeFamily F hJ).trans
      (congrArg (includeFamily hJ) (hφ Δ.unop.len F)).symm
  let P (v : ComposableArrows (boundedBelow A).FullSubcategory 1) : Prop :=
    QuasiIso (v.map (homOfLE (Fin.zero_le 1))).hom
  have hq {x y} (e : (CategoryTheory.nerve (boundedBelow A).FullSubcategory).Edge x y) :
      QuasiIso (M.edgeEquivFullChainMap _ _ (e.map θ)).hom ↔ P e.edge := by
    let v := ComposableArrows.mk₁ (M.edgeEquivFullChainMap _ _ (e.map θ))
    have hv : v = e.edge := (hψ' 1 le_rfl).1 ((M.equiv 1).injective (Subtype.ext
      ((hψ 1 v).trans (equiv_edge_eq_ofComposableArrows_fullChainMap (e.map θ)).symm)))
    exact iff_of_eq (congrArg P hv)
  refine ⟨i, θ ≫ G, hφ, isLocalizationAt_comp hθ (h G hG).2.1 ?_ (fun x y e he => (hq e).2 he) ?_,
    ?_⟩
  · rintro x y e ⟨f, hf⟩
    rw [← hf]
    infer_instance
  · intro x y e he
    obtain ⟨v, hv⟩ := (hψ' 1 le_rfl).2 e.edge
    let e' := SSet.Edge.mk' v
    refine ⟨_, _, e', (hq e').1 ?_, hv⟩
    exact (exists_quasiIso_iff_edgeEquivFullChainMap (e'.map θ) hv).1
      ((exists_quasiIso_iff_edgeEquivFullChainMap e rfl).2 he)
  · rw [← Category.assoc, hs, Category.assoc]
    exact hGj.comp_left i

end HigherAlgebra.DGCategory.NerveModel
