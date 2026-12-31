module

public import HASpec.Ch01.S03.S04.I005
import HigherAlgebra.DGCategory.ChainComplexCylinder
import HigherAlgebra.DGCategory.Nerve.HomotopyEquivalenceLocalization
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.Localization.InvertingEdgeClasses

public section

universe v u

open CategoryTheory CategoryTheory.Limits Finset HigherToposTheory HigherAlgebra
open HigherAlgebra.DGCategory HigherAlgebra.Localization
open scoped Simplicial

namespace HABook

/-- Higher Algebra, Proposition 1.3.4.5: the differential graded nerve of a full subcategory of
chain complexes that is closed under cylinders is obtained from the ordinary nerve by inverting the
chain homotopy equivalences. -/
theorem dgNerveInvertsHomotopyEquivalences :
    HASpec.dgNerveInvertsHomotopyEquivalences.{v, u} := by
  intro A _ _ _ Q _ Map d comp IsSub Fam Eqn op NerveData strict cyl Inverts W hQ N e
    IsStrictInclusion
  let M : (fullChainComplexDGCategory Q).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  have : N.Quasicategory := M.quasicategory
  have hcyl (X : ChainComplex A ℤ) (hX : Q X) :
      ∃ Z, Q Z ∧ Nonempty ((chainComplexDGCategory A).Cylinder X Z) := by
    obtain ⟨Z, hZ, ⟨φ⟩⟩ := hQ X hX
    let ε (n : ℤ) := (HomologicalComplex.eval A _ n).mapIso φ
    refine ⟨Z, hZ, nonempty_cylinder_of_biprodIso ε fun n => ?_⟩
    refine (φ.inv.comm n (n - 1)).trans (congrArg (· ≫ (ε (n - 1)).inv) ?_)
    refine (dite_eq_left (by simp : (ComplexShape.down ℤ).Rel n (n - 1))).trans ?_
    simp
  have hstrict (θ : nerve Q.FullSubcategory ⟶ N) (hθ : IsStrictInclusion θ) (n : ℕ)
      (F : ComposableArrows Q.FullSubcategory n) : (M.equiv n (θ.app (.op ⦋n⦌) F)).1 =
        ofComposableArrows fullChainMapEquivZeroCycles F :=
    (hθ n F).trans (ofComposableArrows_fullChainMapEquivZeroCycles F).symm
  refine ⟨?_, fun θ hθ => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := M.exists_nerve_iso_strictSubcomplex
      (fullChainComplexUnderlyingCategory Q).equiv (fullChainComplexUnderlyingCategory Q).equiv_id
      fun _ _ _ => (fullChainComplexUnderlyingCategory Q).equiv_comp
    exact ⟨φ.hom ≫ M.strictSubcomplex.ι, fun n F =>
      (hφ n F).trans (ofComposableArrows_fullChainMapEquivZeroCycles F)⟩
  · have hL := NerveModel.isLocalizationAt_homotopyEquiv hcyl (hstrict θ hθ)
    have hW : (fun ⦃x y : (nerve Q.FullSubcategory) _⦋0⦌⦄ (E : SSet.Edge x y) =>
        SSet.yonedaEquiv.symm E.edge ∈ W) = fun x y E => ∃ h : HomotopyEquiv _ _,
          h.hom = ((E.edge : ComposableArrows Q.FullSubcategory 1).map
            (homOfLE (Fin.zero_le 1))).hom := by
      funext x y E
      exact congrArg (fun v : ComposableArrows Q.FullSubcategory 1 => ∃ h : HomotopyEquiv _ _,
        h.hom = (v.map (homOfLE (Fin.zero_le 1))).hom) (SSet.yonedaEquiv.apply_symm_apply E.edge)
    rw [← hW] at hL
    refine ⟨isLocalizationAt_mem_iff.1 hL, fun D _ q hq => ?_⟩
    have hq' := isLocalizationAt_mem_iff.2 hq
    obtain ⟨k, hk⟩ := exists_areHomotopic_comp_of_isLocalizationAt hq' hL.1
    exact ⟨k, categoricalEquivalences_of_isLocalizationAt hq' hL hk, hk⟩

end HABook
