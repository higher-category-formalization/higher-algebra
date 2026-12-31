module

public import HigherAlgebra.DGCategory.Nerve.DegreeZeroInclusion
public import HigherAlgebra.Stable.ExtVanishing
public import HigherAlgebra.Stable.FiberSequences
import HigherAlgebra.DGCategory.Nerve.DegreeZeroGenerators
import HigherAlgebra.DGCategory.Nerve.DerivedShift
import HigherAlgebra.Stable.Towers
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Projective cells in the derived quasicategory

Let `A` be an abelian category with enough projective objects and let `M` be the nerve of the
bounded below complexes of projective objects of `A`. The inclusion `j` of the projective objects in
degree zero sends a projective object to a complex that is concentrated in degree zero. We call the
values of `j` projective cells.

There are no nonzero maps from a projective cell to an object in degrees at least `1`. So all
extensions of positive degree of a projective cell by a connective object vanish.

A connective object can be replaced by a complex that vanishes in negative degrees. The inclusion of
its term in degree zero is a map from a projective cell that is surjective on homology in degree
zero, so its cofiber is in degrees at least `1`.

## Main results

* `HigherAlgebra.DGCategory.NerveModel.IsDegreeZeroInclusion.extVanishes`
* `HigherAlgebra.DGCategory.NerveModel.IsDegreeZeroInclusion.exists_hasFiberSequence`
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherAlgebra.Homology HigherAlgebra.Pointed HigherAlgebra.Stable
open HomologicalComplex (homologyMap)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (Edge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}

/-- Let `f` be a map of complexes that is an isomorphism in degree zero, and suppose that both
complexes vanish in degree `-1`. Then `f` is surjective on homology in degree zero. -/
private theorem epi_homologyMap {K L : ChainComplex A ℤ} (f : K ⟶ L) [IsIso (f.f 0)]
    (hK : IsZero (K.X (-1))) (hL : IsZero (L.X (-1))) : Epi (homologyMap f 0) := by
  have := K.isIso_iCycles 0 (-1) (by simp) (hK.eq_of_tgt _ _)
  have := L.isIso_iCycles 0 (-1) (by simp) (hL.eq_of_tgt _ _)
  have : IsIso (HomologicalComplex.cyclesMap f 0) := by
    have h := HomologicalComplex.cyclesMap_i f 0
    have : IsIso (HomologicalComplex.cyclesMap f 0 ≫ L.iCycles 0) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (L.iCycles 0)
  have : Epi (K.homologyπ 0 ≫ homologyMap f 0) := by
    rw [HomologicalComplex.homologyπ_naturality]
    infer_instance
  exact epi_of_epi (K.homologyπ 0) _

/-- Let `p` be a complex that vanishes in degree `-1`. The complex that is concentrated in degree
zero, where it agrees with `p`, has a map to `p` that is an isomorphism in degree zero. -/
private theorem exists_complex_hom {x p : M.toSSet _⦋0⦌}
    (hx : M.vertex x = (degreeZeroComplex A).obj ((M.vertex p).obj.X 0))
    (hp : IsZero ((M.vertex p).obj.X (-1))) :
    (∀ n ≠ 0, IsZero ((M.complex x).X n)) ∧ ∃ φ : M.complex x ⟶ M.complex p, IsIso (φ.f 0) := by
  rw [complex, hx]
  let φ : ((degreeZeroComplex A).obj ((M.vertex p).obj.X 0)).obj ⟶ (M.vertex p).obj :=
    HomologicalComplex.mkHomFromSingle (𝟙 _) fun n hn ↦ by
      obtain rfl : n = -1 := by simpa [eq_neg_iff_add_eq_zero] using hn
      exact hp.eq_of_tgt _ _
  have : IsIso (φ.f 0) := by
    rw [HomologicalComplex.mkHomFromSingle_f, Category.comp_id]
    exact Iso.isIso_hom _
  exact ⟨fun n hn ↦ (isProjective A).ι.map_isZero
    (HomologicalComplex.isZero_single_obj_X (.down ℤ) 0 _ n hn),
    ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).map φ,
    inferInstanceAs (IsIso ((isProjective A).ι.map (φ.f 0)))⟩

variable [EnoughProjectives A]
  {j : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶ M.toSSet}

namespace IsDegreeZeroInclusion

/-- The extensions of positive degree of a projective cell by a connective object vanish. -/
theorem extVanishes (hj : M.IsDegreeZeroInclusion j)
    (x : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) _⦋0⦌)
    {Y : M.toSSet.HomotopyCategory} (hY : M.connective Y) {n : ℤ} (hn : 0 < n) :
    haveI := M.quasicategory
    ExtVanishes (C := M.toSSet) n (SSet.HomotopyCategory.mk (j.app _ x)) Y := by
  have := M.quasicategory
  have hC := M.isStable_of_projective
  have hT := M.isTStructure_of_projective
  obtain ⟨s, hs, hs₀⟩ := hC.exists_isSuspensionFamily (j.app _ x) 0
  obtain ⟨t, ht, ht₀⟩ := hC.exists_isSuspensionFamily (SSet.HomotopyCategory.objEquiv Y) 0
  obtain rfl : SSet.HomotopyCategory.mk (t 0) = Y := congrArg _ ht₀
  rw [← hs₀, extVanishes_iff hC hs ht ⟨Iso.refl _⟩ ⟨Iso.refl _⟩, hs₀]
  exact hj.subsingleton_hom x _ (hT.shift_le_shift hC (show 1 ≤ n by lia) _
    ((ht.shift_iff hC hT.1 0 n).2 hY))

/-- Every connective object `x` has a map from a projective cell whose cofiber is in degrees at
least `1`. -/
theorem exists_hasFiberSequence (hj : M.IsDegreeZeroInclusion j) {x : M.toSSet _⦋0⦌}
    (hx : M.connective (SSet.HomotopyCategory.mk x)) :
    ∃ (k : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) _⦋0⦌)
      (z : M.toSSet _⦋0⦌) (f : M.toSSet.Edge (j.app _ k) x) (g : M.toSSet.Edge x z),
      HasFiberSequence (C := M.toSSet) f g ∧
        shift M.connective 1 (SSet.HomotopyCategory.mk z) := by
  have := M.quasicategory
  have hC := M.isStable_of_projective
  rw [connective_mk_iff] at hx
  -- We may replace `x` by a complex that vanishes in negative degrees.
  obtain ⟨p, hp, ⟨i⟩⟩ := exists_iso_of_isZero_homology hx
  let k : CategoryTheory.nerve (isProjective A).FullSubcategory _⦋0⦌ :=
    ComposableArrows.mk₀ ((M.vertex p).obj.X 0)
  obtain ⟨hk, φ, hφ⟩ := exists_complex_hom (hj.vertex_eq k) (hp (-1) (by simp))
  have hφ := epi_homologyMap φ (hk _ (by simp))
    ((isProjective A).ι.map_isZero (hp (-1) (by simp)))
  obtain ⟨E, rfl⟩ := M.exists_edge_complexMap_eq φ
  obtain ⟨f, hf⟩ : ∃ f : M.toSSet.Edge (j.app _ k) x, homMk f = homMk E ≫ i.hom :=
    exists_edge_of_homotopyCategory_hom (homMk E ≫ i.hom)
  have hf₀ : Epi (homologyMap (complexMap f) 0) := by
    obtain ⟨G, -, hG⟩ := M.exists_homologyFunctor 0
    have key {y : M.toSSet _⦋0⦌} (e : M.toSSet.Edge (j.app _ k) y) :=
      (MorphismProperty.epimorphisms A).arrow_mk_iso_iff (eqToIso (hG _ _ e))
    have : Epi (G.map (homMk E)) := (key E).2 hφ
    refine (key f).1 ?_
    rw [hf, G.map_comp]
    exact epi_comp _ _
  obtain ⟨z, g, hfg⟩ := hC.exists_hasFiberSequence_right f
  refine ⟨k, z, f, g, hfg, shift_connective_mk_iff.2 fun n hn ↦ ?_⟩
  obtain ⟨σ, o, a, b, hσ, hs⟩ := hfg
  obtain ⟨p, δ, w, w', w'', h₁, h₂, h₃⟩ := exists_homology_exact
    ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ) (E := f)
    ((Equiv.symm_apply_eq _).1 hs.left).symm hs.corners.2.2.2
  refine (h₂ n).isZero_of_both_zeros ?_
    ((ShortComplex.isZero_homology_of_isZero_X₂ _ (hk _ (by lia))).eq_of_tgt _ _)
  obtain rfl | hn := eq_or_ne n 0
  · exact (cancel_epi (homologyMap (complexMap f) 0)).1 ((w 0).trans comp_zero.symm)
  · exact (hx n (by lia)).eq_of_src _ _

end IsDegreeZeroInclusion

end HigherAlgebra.DGCategory.NerveModel
