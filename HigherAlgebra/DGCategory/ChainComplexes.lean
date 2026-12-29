module

public import HigherAlgebra.DGCategory.Basic
public import HigherAlgebra.Homology.MappingComplexComposition

/-!
# The differential graded category of chain complexes

Let `A` be a preadditive category. The chain complexes in `A`, indexed by the integers, are the
objects of a differential graded category `chainComplexDGCategory A` over `ℤ`. The elements of
degree `p` of its complex of morphisms from `M` to `N` are the families of morphisms
`M.X n ⟶ N.X (n + p)`. The differential, the composition and the identities are those of
`HigherAlgebra.MappingComplex`. The cycles of degree `0` are the chain maps, by
`MappingComplex.ofHom`.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace HigherAlgebra

variable {A : Type u} [Category.{v} A] [Preadditive A]

open MappingComplex

/-- The differential graded category of chain complexes in a preadditive category. -/
def chainComplexDGCategory (A : Type u) [Category.{v} A] [Preadditive A] :
    DGCategory.{max u v, v} ℤ (ChainComplex A ℤ) where
  Map := moduleComplex
  comp h := LinearMap.mk₂ ℤ (fun g f => compose h g f) (compose_add_left h)
    (fun c g f => DFunLike.congr_fun (map_zsmul (composeHom h) c g) f) (compose_add_right h)
    (fun c g f => map_zsmul (composeHom h g) c f)
  one := identity
  leibniz h g f := by
    refine (moduleComplex_d_apply (sub_add_cancel _ 1) _).trans ?_
    refine (differential_compose h (sub_add_cancel _ 1) (sub_add_cancel _ 1) _ g f).trans ?_
    exact (congrArg₂ (fun a b => compose _ a f + _ • compose _ g b)
      (moduleComplex_d_apply (sub_add_cancel _ 1) g)
      (moduleComplex_d_apply (sub_add_cancel _ 1) f)).symm
  comp_one g := family_ext fun i j h =>
    (entry_compose (add_zero _) _ _ i j h).trans (entry_comp_identity g i j h)
  one_comp f := family_ext fun i j h =>
    (entry_compose (zero_add _) _ _ i j h).trans (entry_identity_comp f i j h)
  assoc h₁ h₂ h₃ h₄ f g h := compose_assoc h₁ h₂ h₃ h₄ f g h

end HigherAlgebra
