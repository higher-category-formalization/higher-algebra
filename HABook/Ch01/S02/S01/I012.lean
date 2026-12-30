module

public import HASpec.Ch01.S02.S01.I012
import HigherAlgebra.Stable.HeartAbelian
import HigherAlgebra.Stable.HeartNerve
import HigherAlgebra.Stable.TruncatedMappingSpaces

/-! # Proof of Higher Algebra, Remark 1.2.1.12 -/

public section

open CategoryTheory HigherAlgebra.Stable HigherToposTheory

universe u

/-- Higher Algebra, Remark 1.2.1.12. The mapping spaces of the heart of a t-structure have trivial
homotopy groups in positive degrees. The heart is equivalent to the nerve of its homotopy category,
and this homotopy category is abelian. -/
theorem HABook.heartAbelian : HASpec.heartAbelian.{u} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) heart
  refine ⟨fun x hx y hy n hn => ?_, h.categoricalEquivalences_nerveAdjunction_unit hC,
    h.nonempty_abelian_heart hC⟩
  have hx' := (mem_fullSubcategory_obj_zero _ _).1 hx
  have hy' := (mem_fullSubcategory_obj_zero _ _).1 hy
  have key (s : ℤ → C.obj (.op (.mk 0))) (hs : IsSuspensionFamily s) (h₀ : s 0 = x) :
      Subsingleton (SSet.HomotopyCategory.mk (s n) ⟶ SSet.HomotopyCategory.mk y) := by
    subst h₀
    exact h.subsingleton_hom_of_pos hC hs hx'.1 hy'.2 (by exact_mod_cast hn)
  refine ⟨fun o => ?_, key⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x 0
  have := key s hs rfl
  rw [Nat.cast_succ] at this
  obtain ⟨e⟩ := hs.nonempty_equiv_homotopyGroup hC y m o
  exact e.symm.subsingleton
