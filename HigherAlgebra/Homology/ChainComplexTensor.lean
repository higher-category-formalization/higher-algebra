module

public import HigherAlgebra.Homology.BifunctorTotalMathlib
public import Mathlib.Algebra.Homology.Monoidal

/-!
# The tensor product of nonnegatively graded chain complexes

Let `A` be an additive monoidal category whose tensor product is additive in both variables. Mathlib
defines a monoidal structure on the chain complexes in `A`. This file states its description in the
form that we use for biadditive functors.

* `ChainComplex.tensorTotalData` is the decomposition of the terms of `K ⊗ L` into the summands
  `K.X p ⊗ L.X q`, with the formulas for the differential and for the tensor product of chain maps.
* The associativity isomorphism of complexes is that of `A` on each summand.
* The unit complex is the unit of `A` in degree `0`. The left and right unit isomorphisms are those
  of `A` on the only summand that is not zero.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex

universe v u

namespace ChainComplex

open HigherAlgebra

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [Preadditive A]
  [MonoidalPreadditive A] [HasFiniteBiproducts A] [HasZeroObject A]

/-- The tensor product as a bifunctor and as a functor on pairs. -/
private def curriedTensorIso : Functor.uncurry.obj (curriedTensor A) ≅ tensor A :=
  NatIso.ofComponents (fun X => Iso.refl (X.1 ⊗ X.2)) fun {X Y} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (tensorHom_def f.1 f.2).symm

/-- The tensor product of complexes as a total complex and as a functor on pairs. -/
private noncomputable def chainComplexTensorIso :
    Functor.uncurry.obj ((curriedTensor A).map₂HomologicalComplex (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ)) ≅ tensor (ChainComplex A ℕ) :=
  NatIso.ofComponents (fun X => Iso.refl (X.1 ⊗ X.2)) fun {X Y} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (tensorHom_def (C := ChainComplex A ℕ) f.1 f.2).symm

/-- The decomposition of the tensor product of nonnegatively graded chain complexes. -/
noncomputable def tensorTotalData : BifunctorTotalData (tensor A) (tensor (ChainComplex A ℕ)) :=
  ((BifunctorTotalData.ofMapBifunctor (curriedTensor A)).ofIsoLeft (curriedTensorIso A)).ofIso
    (chainComplexTensorIso A)

variable {A}

/-- The inclusions of the summands are those of Mathlib. -/
theorem tensorTotalData_ι (K L : ChainComplex A ℕ) (p q m : ℕ) (h : p + q = m) :
    (tensorTotalData A).ι K L p q m h = ιTensorObj K L p q m h := by
  rw [tensorTotalData, BifunctorTotalData.ofIso_ι, BifunctorTotalData.ofIsoLeft_ι,
    BifunctorTotalData.ofMapBifunctor_ι]
  exact (Category.comp_id _).trans (Category.id_comp _)

/-- The associativity isomorphism of complexes is that of `A` on each summand. -/
theorem isAssociator_tensor (K L M : ChainComplex A ℕ) :
    (tensorTotalData A).IsAssociator (tensorTotalData A) (tensorTotalData A) (tensorTotalData A)
      (tensorAssociator A) (α_ K L M).hom := by
  intro p q r d e m h₁ h₂ h₃ h₄
  rw [map₂_tensor_id_right, map₂_tensor_id_left, tensorTotalData_ι, tensorTotalData_ι,
    tensorTotalData_ι, tensorTotalData_ι]
  exact BifunctorTotalData.ι_mapBifunctorAssociator_hom_f (curriedAssociatorNatIso A) K L M
    p q r d e m h₁ h₂ h₃ h₄

variable (A) in
/-- The unit complex is the unit of `A` in degree `0`. -/
@[expose]
noncomputable def tensorUnitXIso : 𝟙_ A ≅ (𝟙_ (ChainComplex A ℕ)).X 0 :=
  (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ A)).symm

variable (A) in
/-- The unit complex is zero in positive degrees. -/
theorem isZero_tensorUnit_X_succ (m : ℕ) : IsZero ((𝟙_ (ChainComplex A ℕ)).X (m + 1)) :=
  isZero_single_obj_X _ _ _ _ (by simp)

/-- The inverse of the left unit isomorphism in each degree. -/
theorem leftUnitor_inv_f (K : ChainComplex A ℕ) (m : ℕ) :
    (λ_ K).inv.f m = (λ_ (K.X m)).inv ≫ (tensorUnitXIso A).hom ▷ K.X m ≫
      (tensorTotalData A).ι (𝟙_ _) K 0 m m (zero_add m) := by
  rw [tensorTotalData_ι]
  exact leftUnitor'_inv K m

/-- The inverse of the right unit isomorphism in each degree. -/
theorem rightUnitor_inv_f (K : ChainComplex A ℕ) (m : ℕ) :
    (ρ_ K).inv.f m = (ρ_ (K.X m)).inv ≫ K.X m ◁ (tensorUnitXIso A).hom ≫
      (tensorTotalData A).ι K (𝟙_ _) m 0 m (add_zero m) := by
  rw [tensorTotalData_ι]
  exact rightUnitor'_inv K m

/-- The left unit isomorphism on the summand that belongs to the unit. -/
theorem ι_leftUnitor_hom_f (K : ChainComplex A ℕ) (m : ℕ) :
    (tensorUnitXIso A).hom ▷ K.X m ≫ (tensorTotalData A).ι (𝟙_ _) K 0 m m (zero_add m) ≫
      (λ_ K).hom.f m = (λ_ (K.X m)).hom := by
  have h : (λ_ K).inv.f m ≫ (λ_ K).hom.f m = 𝟙 _ := congr_hom (λ_ K).inv_hom_id m
  rw [leftUnitor_inv_f, Category.assoc, Category.assoc, Iso.inv_comp_eq, Category.comp_id] at h
  exact h

/-- The right unit isomorphism on the summand that belongs to the unit. -/
theorem ι_rightUnitor_hom_f (K : ChainComplex A ℕ) (m : ℕ) :
    K.X m ◁ (tensorUnitXIso A).hom ≫ (tensorTotalData A).ι K (𝟙_ _) m 0 m (add_zero m) ≫
      (ρ_ K).hom.f m = (ρ_ (K.X m)).hom := by
  have h : (ρ_ K).inv.f m ≫ (ρ_ K).hom.f m = 𝟙 _ := congr_hom (ρ_ K).inv_hom_id m
  rw [rightUnitor_inv_f, Category.assoc, Category.assoc, Iso.inv_comp_eq, Category.comp_id] at h
  exact h

end ChainComplex
