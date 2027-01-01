module

public import HASpec.Ch02.S03.S04.I009
import HigherAlgebra.Operad.Generalized.FamilyFreeAlgebras

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Operad Opposite SSet
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 2.3.4.9, p. 279. -/
public theorem HABook.familyFreeAlgebras : HASpec.familyFreeAlgebras.{u} := by
  unfold HASpec.familyFreeAlgebras
  intro inert ρ one fiber mapOver isInf inertEdge isOperadMap Alg forgetOne isFam
    S O C _ _ _ p q hFam hq _
  have hLifts : HasFiberwiseInertLifts p := by
    intro c₀ M N α hα x hx₁ hx₂
    obtain ⟨y, e, he, hcoc⟩ := hFam.2.1 c₀ M N α hα x (Prod.ext hx₁ hx₂)
    refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, ?_, ?_, hcoc⟩
    · rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · rw [SSet.yonedaEquiv_symm_comp]
      change SSet.yonedaEquiv.symm (p.app (op ⦋1⦌) e.edge).1 = SSet.const c₀
      rw [he]
      change SSet.yonedaEquiv.symm (S.σ 0 c₀) = SSet.const c₀
      rw [← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    · rw [SSet.yonedaEquiv_symm_comp]
      change SSet.yonedaEquiv.symm (p.app (op ⦋1⦌) e.edge).2 = _
      rw [he]
      rfl
  exact familyFreeAlgebras_of_hasFiberwiseInertLifts p q hFam.1 hLifts hq
