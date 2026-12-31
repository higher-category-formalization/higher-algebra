module

public import HASpec.Ch02.S02.S06.I004
import HigherAlgebra.Operad.TrivialOperadAlgebras
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts

namespace HABook

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

private abbrev Triv := nerve (WideSubcategory FinitePointed.inert.{u})

private noncomputable abbrev one : Triv.{u} _⦋0⦌ := nerveVertex ⟨FinitePointed.obj 1⟩

/-- Choose a trivial-operad algebra with the prescribed unary value. -/
private theorem exists_trivialOperadMap {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve}
    (h : IsInfinityOperad r) (X : O _⦋0⦌) (hX : r.app (op ⦋0⦌) X = nerveVertex (FinitePointed.obj 1)) :
    ∃ f : Triv ⟶ O, IsOperadMap trivialOperad r f ∧ f.app (op ⦋0⦌) one = X := by
  obtain ⟨R, hR, hRt⟩ := h.exists_trivialKanFibrations_trivialAlgebras
  obtain ⟨x, hx⟩ := trivialKanFibrations_surjective_app hRt (op ⦋0⦌)
    (strictFiberVertex r X hX)
  refine ⟨(overMappingSpaceVertexEquiv _ _ x.val).left, ?_, ?_⟩
  · exact (mem_fullSubcategory_obj_zero _ _).1 x.property
  · have h₁ := ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) x
    change (pullback.fst r _).app (op ⦋0⦌) (R.app (op ⦋0⦌) x) =
      (evalAtVertex one O).app (op ⦋0⦌) ((mapsOverInclusion _ _ _).app (op ⦋0⦌) x) at h₁
    rw [hx] at h₁
    have hf := functionSpaceVertexEquiv_symm_mapsOverInclusion
      (Q := IsOperadMap trivialOperad r) x
    rw [← hf]
    have h₂ := strictFiberVertex_fst r X hX
    change _ = X at h₂
    refine Eq.trans ?_ (h₁.symm.trans h₂)
    let v := (mapsOverInclusion trivialOperad r (IsOperadMap trivialOperad r)).app (op ⦋0⦌) x
    have h := comp_evalAtVertex one (SSet.yonedaEquiv.symm v)
    have hu := HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app
        (SSet.yonedaEquiv.symm v) (stdSimplex.obj₀Equiv.symm 0)
    have hv : (SSet.yonedaEquiv.symm v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.const_app]
      change ((ihom Triv).obj O).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
      rw [SimplexCategory.Hom.ext_zero_left (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _) rfl]
      simp
    rw [hv] at hu
    rw [hu]
    have he := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at he
    rw [he]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end HABook
