module

public import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
import HigherAlgebra.Quasicategories.HomotopyComponents
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherToposTheory.Chapter5.KappaCofinalUndercategoryMap
import HigherToposTheory.Chapter6.PresheafToposCotensors
-- The map of `simplicialHomotopyOfCylinder` has no public description, so its definition is
-- unfolded.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Lifting of transformations along a restriction

Let `R` be a property of the functors from `K` to `C`, and suppose that restriction along
`f : K' ⟶ K` is a trivial Kan fibration from the functors with the property `R` to all functors on
`K'`. Then every transformation between the restrictions of two such functors is the restriction of
a transformation between them. The restriction is equal to the given transformation, and not only
equivalent to it. If the given transformation is an equivalence, then so is the new one.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Quasicategories
open HigherToposTheory.FiniteLimitColimit (functorSubcategory)
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {K K' C : SSet.{u}} {R : (K ⟶ C) → Prop} {f : K' ⟶ K}

private theorem mem_iff (x : ((ihom K).obj C) _⦋0⦌) :
    x ∈ (functorSubcategory K C R).obj (op ⦋0⦌) ↔ R ((functionSpaceVertexEquiv _ C).symm x) :=
  mem_fullSubcategory_obj_zero _ _

/-- Every transformation between the restrictions of two functors with the property `R` is the
restriction of a transformation, if restriction of these functors is a trivial Kan fibration. The
new transformation is an equivalence if the given one is. -/
theorem exists_homotopy_whiskerRight_eq [C.Quasicategory]
    (h : trivialKanFibrations ((functorSubcategory K C R).ι ≫ (pre f).app C)) {F G : K ⟶ C}
    (hF : R F) (hG : R G) (H₀ : SSet.Homotopy (f ≫ F) (f ≫ G)) :
    ∃ H : SSet.Homotopy F G, f ▷ Δ[1] ≫ H.h = H₀.h ∧
      (IsIso (natTransHom H₀) → IsIso (natTransHom H)) := by
  let x (E : K ⟶ C) (hE : R E) : (functorSubcategory K C R : SSet.{u}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ C E, (mem_iff _).2 (by rwa [Equiv.symm_apply_apply])⟩
  have hx (E : K ⟶ C) (hE : R E) (j : (Δ[1] : SSet.{u}) _⦋0⦌)
      (hj : lift (𝟙 _) (SSet.const j) ≫ H₀.h = f ≫ E) : (curry H₀.h).app _ j =
        ((functorSubcategory K C R).ι ≫ (pre f).app C).app _ (x E hE) := by
    rw [curry_app_vertex, hj]
    exact (functionSpaceVertexEquiv_pre _ _).symm
  obtain ⟨e, he⟩ := exists_edge_eq (curry H₀.h)
  obtain ⟨d, hd⟩ := exists_edge_lift_of_trivialKanFibrations h (x F hF) (x G hG)
    (e.ofEq (hx F hF _ H₀.h₀) (hx G hG _ H₀.h₁))
  let k := yonedaEquiv.symm d.edge
  have hk (E : K ⟶ C) (hE : R E) (j : (Δ[1] : SSet.{u}) _⦋0⦌) (hj : k.app _ j = x E hE) :
      lift (𝟙 K) (SSet.const j) ≫ uncurry (k ≫ (functorSubcategory K C R).ι) = E := by
    apply (functionSpaceVertexEquiv K C).injective
    rw [← curry_app_vertex, curry_uncurry]
    exact congrArg Subtype.val hj
  have hd' : k ≫ (functorSubcategory K C R).ι ≫ (pre f).app C = curry H₀.h :=
    (yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm hd).trans he)
  let H := simplicialHomotopyOfCylinder (uncurry (k ≫ (functorSubcategory K C R).ι))
    (hk F hF _ (edge_app_zero d)) (hk G hG _ (edge_app_one d))
  have hH : H.h = uncurry (k ≫ (functorSubcategory K C R).ι) := rfl
  refine ⟨H, ?_, fun hi ↦ ?_⟩
  · rw [hH, ← uncurry_pre_app, Category.assoc, hd', uncurry_curry]
  · have : (functorSubcategory K C R : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    let q := (functorSubcategory K C R).ι ≫ (pre f).app C
    have := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms
        (by simpa only [trivialKanFibrations_eq_rlp_monomorphisms] using h))
    have h₁ : IsIso ((mapHomotopyCategory q).map (HomotopyCategory.homMk d)) := by
      rw [mapHomotopyCategory_map_homMk]
      exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (curry H₀.h))) _
        (hd.trans (yonedaEquiv.symm_apply_eq.1 he)).symm ((isIso_natTransHom_iff H₀).1 hi)
    have h₂ : IsIso (HomotopyCategory.homMk d) := isIso_of_reflects_iso _ (mapHomotopyCategory q)
    refine (isIso_natTransHom_iff _).2 ?_
    rw [hH, curry_uncurry, IsEquivalenceEdge]
    refine isIso_homMk_of_edge_eq (d.map (functorSubcategory K C R).ι) _
      (yonedaEquiv.symm_apply_eq.1
      (yonedaEquiv_symm_comp d.edge (functorSubcategory K C R).ι).symm) ?_
    rw [← mapHomotopyCategory_map_homMk]
    exact ((mapHomotopyCategory _).mapIso (asIso (HomotopyCategory.homMk d))).isIso_hom

end HigherAlgebra.Limits
