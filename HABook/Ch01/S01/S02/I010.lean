module

public import HASpec.Ch01.S01.S02.I010
import HigherAlgebra.Pointed.SquareHomotopies
import HigherAlgebra.Pointed.SuspensionGroup
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Pointed.nullTriangles
open LeanFormalizations.Quasicategories (IsZero cylinderMappingFiber cylinderMappingFiberHomEquiv
  cylinderMappingFiberInclusion)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing (triangle10 triangle01)
open scoped Simplicial

universe u

namespace HABook

private theorem triangle10_eq : triangle10.{u} =
    MarkedSSet.squareTriangle ⟨![(0, 0), (1, 0), (1, 1)], by decide⟩ := by
  refine (Equiv.eq_symm_apply _).2 ((Equiv.eq_symm_apply _).2 (OrderHom.ext _ _
    (funext fun i => ?_)))
  fin_cases i <;> rfl

private theorem triangle01_eq : triangle01.{u} =
    MarkedSSet.squareTriangle ⟨![(0, 0), (0, 1), (1, 1)], by decide⟩ := by
  refine (Equiv.eq_symm_apply _).2 ((Equiv.eq_symm_apply _).2 (OrderHom.ext _ _
    (funext fun i => ?_)))
  fin_cases i <;> rfl

/-- Higher Algebra, Lemma 1.1.2.10. The loop of the transposed square runs through the two halves in
the opposite order, so it is the inverse of the loop of the square. -/
theorem transposedSquareNegative : HASpec.transposedSquareNegative.{u} := by
  intro C _ X S Y Square ZeroSquare Map arrow NullPath first second σ hσ hpush Classifies
  have hz {B : C _⦋0⦌} {τ : Square} (h : ZeroSquare B τ) :
      IsZeroSquare X B (SSet.functionSpaceVertexEquiv _ C τ) := by
    obtain ⟨h₀₀, h₁₁, h₁₀, h₀₁⟩ := h
    constructor <;> rwa [evalAtVertex_app_functionSpaceVertexEquiv]
  have hz' {B : C _⦋0⦌} {τ : Square} (h : IsZeroSquare X B (SSet.functionSpaceVertexEquiv _ C τ)) :
      ZeroSquare B τ := by
    obtain ⟨h₀₀, h₁₁, h₁₀, h₀₁⟩ := h
    rw [evalAtVertex_app_functionSpaceVertexEquiv] at h₀₀ h₁₁ h₁₀ h₀₁
    exact ⟨h₀₀, h₁₁, h₁₀, h₀₁⟩
  have hs : IsSuspensionSquare X S (SSet.functionSpaceVertexEquiv _ C σ) :=
    ⟨hz hσ, by rwa [Equiv.symm_apply_apply]⟩
  have hc (τ θ) : Classifies τ θ ↔ _ := hasSquareMap_iff_exists_homotopy.symm
  simp only [hc]
  refine ⟨fun τ hτ => hs.existsUnique (hz hτ) (𝟙 _), fun θ => ?_, hs.group Y, fun o T hT ho => ?_,
    fun τ θ hτ h => ?_⟩
  · obtain ⟨q, hq, h⟩ := hs.exists_hasSquareMap θ
    obtain ⟨τ, rfl⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective q
    exact ⟨τ, hz' hq, h⟩
  · obtain ⟨t, ht, rfl⟩ := exists_nullTriangle hT ho
    refine ⟨hs.loopMulEquiv t, fun τ θ hτ h => ?_⟩
    obtain ⟨a, b, hab⟩ := (hz hτ).exists_isHalves
    have ha : triangle.app _ a = SSet.functionSpaceVertexEquiv _ C (first τ) := by
      rw [hab.first, SSet.functionSpaceVertexEquiv_pre, triangle10_eq]
    have hb : triangle.app _ b = SSet.functionSpaceVertexEquiv _ C (second τ) := by
      rw [hab.second, SSet.functionSpaceVertexEquiv_pre, triangle01_eq]
    have key := loop_hom_comp_path t (hz hτ) hab
    rw [← (hs.loopMulEquiv_eq_loop_iff t (hz hτ)).2 h] at key
    have pb {d} (hd : longEdge.app _ b = d) : NullPath T (second τ)
        (path t b ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hd)) := by
      subst hd
      exact (eq_path_iff_exists_homotopy ht hb).1 (Category.comp_id _)
    refine ⟨⟨_, _, _, (eq_path_iff_exists_homotopy ht ha).1 rfl, pb hab.longEdge.symm⟩, ?_⟩
    rintro d p₀ p₁ ⟨P, e, h₀, h₁, hP, he⟩ ⟨P', e', h₀', h₁', hP', he'⟩
    obtain rfl := longEdge_eq_of_homotopy (h₁ ▸ ha) hP
    have hb' := longEdge_eq_of_homotopy (h₁' ▸ hb) hP'
    have w {d} (hd : longEdge.app _ b = d) {p : SSet.HomotopyCategory.mk _ ⟶ _}
        (hp : NullPath T (second τ) p) :
        p = path t b ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hd) := by
      subst hd
      exact ((eq_path_iff_exists_homotopy ht hb).2 hp).trans (Category.comp_id _).symm
    rw [(eq_path_iff_exists_homotopy ht ha).2 ⟨P, e, h₀, h₁, hP, he⟩,
      w hb' ⟨P', e', h₀', h₁', hP', he'⟩, reassoc_of% key]
    simp
  · have := hs.hasSquareMap_swap (hz hτ) h
    rwa [SSet.functionSpaceVertexEquiv_pre] at this

end HABook
