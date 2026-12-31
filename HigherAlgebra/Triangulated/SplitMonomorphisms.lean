module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Split monomorphisms in triangulated categories

In a pretriangulated category every split monomorphism has a cokernel
(`hasCokernel_of_isSplitMono`): complete it to a distinguished triangle. Then the third map of the
triangle is zero, so the second map is an epimorphism.

If a pretriangulated category is abelian, then for every map `f` there is a map `g` in the other
direction with `f ≫ g ≫ f = f` (`exists_comp_comp_eq_self`). For this, factor `f` through its image
and use that all monomorphisms and epimorphisms split.
-/

public section

open CategoryTheory Limits Pretriangulated

namespace HigherAlgebra.Triangulated

variable {D : Type*} [Category* D] [HasShift D ℤ]

/-- Every split monomorphism of a pretriangulated category has a cokernel. -/
theorem hasCokernel_of_isSplitMono [HasZeroObject D] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {X Y : D} (s : X ⟶ Y)
    [IsSplitMono s] : HasCokernel s := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle s
  have hh : h = 0 := Triangle.mor₃_eq_zero_of_mono₁ _ hT (inferInstanceAs (Mono s))
  have : Epi g := Triangle.epi₂ _ hT hh
  have w : s ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  refine ⟨⟨⟨CokernelCofork.ofπ g w, CokernelCofork.IsColimit.ofπ' g w fun k hk ↦ ?_⟩⟩⟩
  have hk' := Triangle.yoneda_exact₂ _ hT k hk
  exact ⟨hk'.choose, hk'.choose_spec.symm⟩

/-- In an abelian category with a triangulated structure every map `f` has a map `g` with
`f ≫ g ≫ f = f`. -/
theorem exists_comp_comp_eq_self [Abelian D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] {X Y : D} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  suffices h : ∀ {I : D} (e : X ⟶ I) (m : I ⟶ Y) [Epi e] [Mono m], e ≫ m = f →
      ∃ g : Y ⟶ X, f ≫ g ≫ f = f from h _ _ (Abelian.image.fac f)
  rintro I e m _ _ rfl
  have := isSplitEpi_of_epi e
  have := isSplitMono_of_mono m
  exact ⟨retraction m ≫ section_ e, by simp⟩

end HigherAlgebra.Triangulated
