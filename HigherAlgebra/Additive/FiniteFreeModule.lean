module

public import HigherAlgebra.Additive.FreeOnObject
public import HigherToposTheory.Chapter5.FlatModuleIndCompletion
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The additive category of finitely generated free modules

Let `R` be a commutative ring. The finitely generated free `R`-modules form an additive category
that is closed under the tensor product, and each of them is a finite direct sum of copies of `R`.
Over a principal ideal domain a direct summand of a finitely generated free module is free. So the
idempotent endomorphisms split in this category.

For `R = ℤ` every endomorphism of `R` is the multiplication by a unique integer. So the category of
finitely generated free abelian groups is free on `ℤ` as an additive category.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.FlatModuleIndCompletion (isFiniteFree)

universe u

namespace HigherAlgebra

section Ring

variable (R : Type u) [CommRing R]

variable {R} in
/-- A module is free and finitely generated exactly when it is isomorphic to `R^n` for some `n`. -/
theorem isFiniteFree_iff [Nontrivial R] (M : ModuleCat.{u} R) :
    isFiniteFree R M ↔ ∃ n : ℕ, Nonempty (M ≃ₗ[R] (Fin n → R)) := by
  constructor
  · rintro ⟨_, _⟩
    exact ⟨_, ⟨(Module.finBasis R M).equivFun⟩⟩
  · rintro ⟨n, ⟨f⟩⟩
    exact ⟨Module.Free.of_equiv f.symm, Module.Finite.equiv f.symm⟩

/-- The ring `R` and the tensor product of two finitely generated free modules are finitely
generated free modules. -/
instance : (isFiniteFree R).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Module.Free R R), inferInstanceAs (Module.Finite R R)⟩
  prop_tensor M N := by
    rintro ⟨_, _⟩ ⟨_, _⟩
    exact ⟨inferInstanceAs (Module.Free R (TensorProduct R M N)),
      inferInstanceAs (Module.Finite R (TensorProduct R M N))⟩

/-- A module that is isomorphic to a finitely generated free module is one. -/
instance : (isFiniteFree R).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨_, _⟩
    exact ⟨.of_equiv e.toLinearEquiv, .equiv e.toLinearEquiv⟩

/-- A finite product of finitely generated free modules is a finitely generated free module. -/
instance : (isFiniteFree R).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨p⟩
    let F (j : J) := p.diag.obj ⟨j⟩
    have (j : J) : Module.Free R (F j) := (p.prop_diag_obj ⟨j⟩).1
    have (j : J) : Module.Finite R (F j) := (p.prop_diag_obj ⟨j⟩).2
    have h : isFiniteFree R (ModuleCat.of R (∀ j, F j)) :=
      ⟨inferInstanceAs (Module.Free R (∀ j, F j)), inferInstanceAs (Module.Finite R (∀ j, F j))⟩
    exact (isFiniteFree R).prop_of_iso (IsLimit.conePointsIsoOfNatIso p.isLimit
      (ModuleCat.HasLimit.productLimitCone F).isLimit Discrete.natIsoFunctor).symm h⟩

/-- The finitely generated free modules form an additive category. -/
instance : HasFiniteBiproducts (isFiniteFree R).FullSubcategory :=
  .of_hasFiniteProducts

/-- The module `R^n` with the coordinate inclusions and projections. -/
@[expose]
def finiteFreeBicone (n : ℕ) (h : isFiniteFree R (ModuleCat.of R (Fin n → R))) :
    Bicone fun _ : Fin n => 𝟙_ (isFiniteFree R).FullSubcategory where
  pt := ⟨ModuleCat.of R (Fin n → R), h⟩
  π i := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.proj i))
  ι i := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.single R (fun _ => R) i))
  ι_π i j := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    change (Pi.single i (1 : R) : Fin n → R) j = _
    split_ifs with h
    · subst h
      exact Pi.single_eq_same _ _
    · exact Pi.single_eq_of_ne (Ne.symm h) _

/-- The module `R^n` is the direct sum of `n` copies of `R`. -/
def isBilimitFiniteFreeBicone (n : ℕ) (h : isFiniteFree R (ModuleCat.of R (Fin n → R))) :
    (finiteFreeBicone R n h).IsBilimit :=
  isBilimitOfTotal _ (by
    refine ObjectProperty.hom_ext _ (((isFiniteFree R).ι.map_sum _ _).trans ?_)
    refine ModuleCat.hom_ext ((ModuleCat.hom_sum _ _).trans (LinearMap.ext fun x => ?_))
    refine (LinearMap.sum_apply _ _ _).trans ?_
    exact Finset.univ_sum_single (x : Fin n → R))

variable {R} in
/-- Every finitely generated free module is a direct sum of copies of `R`. -/
theorem exists_iso_biproduct_of_isFiniteFree [Nontrivial R] (M : (isFiniteFree R).FullSubcategory) :
    ∃ n : ℕ, Nonempty (M ≅ ⨁ fun _ : Fin n => 𝟙_ (isFiniteFree R).FullSubcategory) := by
  obtain ⟨n, ⟨f⟩⟩ := (isFiniteFree_iff _).1 M.property
  have hn : isFiniteFree R (ModuleCat.of R (Fin n → R)) := (isFiniteFree_iff _).2 ⟨n, ⟨.refl R _⟩⟩
  exact ⟨n, ⟨((isFiniteFree R).isoMk f.toModuleIso : M ≅ (finiteFreeBicone R n hn).pt) ≪≫
    biproduct.uniqueUpToIso _ (isBilimitFiniteFreeBicone R n hn)⟩⟩

end Ring

section PrincipalIdealRing

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Over a principal ideal domain a direct summand of a finitely generated free module is free. -/
instance : (isFiniteFree R).IsStableUnderRetracts where
  of_retract {M N} h := by
    rintro ⟨_, _⟩
    have hi : Function.LeftInverse h.r.hom h.i.hom := fun x => congr($h.retract x)
    exact ⟨.of_equiv (LinearEquiv.ofInjective h.i.hom hi.injective).symm,
      Module.Finite.of_surjective h.r.hom hi.surjective⟩

/-- Over a principal ideal domain every idempotent endomorphism of a finitely generated free module
splits in the category of these modules. -/
instance : IsIdempotentComplete (isFiniteFree R).FullSubcategory where
  idempotents_split X p hp := by
    obtain ⟨Y, i, e, h, h'⟩ := IsIdempotentComplete.idempotents_split X.obj p.hom
      (congrArg (fun f : X ⟶ X => f.hom) hp)
    exact ⟨⟨Y, (isFiniteFree R).prop_of_retract ⟨i, e, h⟩ X.property⟩, ObjectProperty.homMk i,
      ObjectProperty.homMk e, ObjectProperty.hom_ext _ h, ObjectProperty.hom_ext _ h'⟩

end PrincipalIdealRing

/-- The category of finitely generated free abelian groups is free on `ℤ` as an additive
category. -/
theorem isFreeAdditiveOn_isFiniteFree_int :
    IsFreeAdditiveOn (𝟙_ (isFiniteFree ℤ).FullSubcategory) where
  bijective_zsmul := by
    have h (n : ℤ) : (n • 𝟙 (𝟙_ (isFiniteFree ℤ).FullSubcategory)).hom.hom (1 : ℤ) = n := mul_one n
    refine ⟨fun m n hmn => ?_, fun f => ⟨f.hom.hom (1 : ℤ), ?_⟩⟩
    · rw [← h m, ← h n]
      exact congrArg (fun f => f.hom.hom (1 : ℤ)) hmn
    · exact ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring (h _)))
  exists_iso_biproduct := exists_iso_biproduct_of_isFiniteFree

end HigherAlgebra
