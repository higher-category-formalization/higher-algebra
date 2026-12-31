module

public import HigherToposTheory.Chapter1.FullSubcategory
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Maps out of a jointly surjective family of simplicial sets

Let `a i : A i ⟶ B` be a family of maps of simplicial sets such that each simplex of `B` is the
image of a simplex of some `A i`. We show that maps `F i : A i ⟶ C` come from a map `B ⟶ C` if they
agree on all pairs of simplices with the same image in `B`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

/-- Compatible maps on the members of a jointly surjective family `a i : A i ⟶ B` come from a map
on `B`. -/
theorem exists_desc_of_cover {ι : Type*} {B C : SSet.{u}} {A : ι → SSet.{u}}
    (a : ∀ i, A i ⟶ B) (F : ∀ i, A i ⟶ C)
    (cover : ∀ (n : ℕ) (x : Δ[n] ⟶ B), ∃ (i : ι) (y : Δ[n] ⟶ A i), y ≫ a i = x)
    (compat : ∀ (n : ℕ) (i j : ι) (x : Δ[n] ⟶ A i) (y : Δ[n] ⟶ A j),
      x ≫ a i = y ≫ a j → x ≫ F i = y ≫ F j) :
    ∃ H : B ⟶ C, ∀ i, a i ≫ H = F i := by
  choose i y hy using cover
  let H : B ⟶ C :=
    { app := fun d ↦ ↾fun x ↦ SSet.yonedaEquiv
        (y d.unop.len (SSet.yonedaEquiv.symm x) ≫ F (i d.unop.len (SSet.yonedaEquiv.symm x)))
      naturality := by
        rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ ⟨f⟩
        ext x
        change SSet.yonedaEquiv (y n _ ≫ F _) = C.map f.op (SSet.yonedaEquiv (y m _ ≫ F _))
        rw [SSet.yonedaEquiv_naturality]
        congr 1
        rw [← Category.assoc]
        refine compat _ _ _ _ _ ?_
        rw [hy, Category.assoc, hy]
        apply SSet.yonedaEquiv.injective
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl }
  have hH (n : ℕ) (x : Δ[n] ⟶ B) : x ≫ H = y n x ≫ F (i n x) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (y n (SSet.yonedaEquiv.symm (SSet.yonedaEquiv x)) ≫ _) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨H, fun j ↦ ?_⟩
  ext ⟨⟨n⟩⟩ s
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.surjective s
  have h : x ≫ a j ≫ H = x ≫ F j := by
    rw [← Category.assoc, hH]
    exact compat _ _ _ _ _ (hy _ _)
  have := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at this

end HigherAlgebra.SimplicialSet
