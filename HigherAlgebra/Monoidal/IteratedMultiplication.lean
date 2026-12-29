module

public import HigherAlgebra.Monoidal.ListTensorMap
public import Mathlib.CategoryTheory.Monoidal.CommMon_
import HigherAlgebra.Monoidal.LaxListTensor

/-!
# Iterated multiplication

Let `M` be an object of a monoidal category with maps `e : 𝟙_ C ⟶ M` and `m : M ⊗ M ⟶ M`. The
iterated multiplication `iteratedMul e m l` goes from the tensor product of copies of `M` along a
list `l` to `M`.

If `e` and `m` are the unit and the multiplication of a commutative monoid object in a symmetric
monoidal category, the iterated multiplication does not depend on the order of the factors and is
compatible with joining blocks. These facts are the case of a constant functor in the results on lax
symmetric monoidal functors. A map of commutative monoid objects commutes with the iterated
multiplications.

Conversely, a right unit law and the invariance of the product of three factors under an exchange of
the first two factors are enough for a commutative monoid object (`commMonOfExchange`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonObj

universe w v u

namespace HigherAlgebra

namespace ListTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {I J : Type w}

/-- The iterated multiplication along a list. For the empty list it is `e`. -/
def iteratedMul {M : C} (e : 𝟙_ C ⟶ M) (m : M ⊗ M ⟶ M) :
    ∀ l : List I, listTensor (fun _ ↦ M) l ⟶ M
  | [] => e
  | _ :: l => M ◁ iteratedMul e m l ≫ m

/-- The iterated multiplication for one factor is the right unitor. -/
lemma iteratedMul_singleton {M : C} {e : 𝟙_ C ⟶ M} {m : M ⊗ M ⟶ M} (h : M ◁ e ≫ m = (ρ_ M).hom)
    (i : I) : iteratedMul e m [i] = (ρ_ M).hom := h

/-- A map that is compatible with units and multiplications is compatible with iterated
multiplications. -/
@[reassoc]
lemma listTensorMap_iteratedMul {M N : C} {e : 𝟙_ C ⟶ M} {m : M ⊗ M ⟶ M} {e' : 𝟙_ C ⟶ N}
    {m' : N ⊗ N ⟶ N} (f : M ⟶ N) (h : e ≫ f = e') (h' : m ≫ f = (f ⊗ₘ f) ≫ m') (l : List I) :
    listTensorMap (fun _ ↦ f) l ≫ iteratedMul e' m' l = iteratedMul e m l ≫ f := by
  induction l with
  | nil => exact (Category.id_comp _).trans h.symm
  | cons i l ih =>
    change (f ⊗ₘ listTensorMap (fun _ ↦ f) l) ≫ N ◁ iteratedMul e' m' l ≫ m' =
      (M ◁ iteratedMul e m l ≫ m) ≫ f
    rw [tensorHom_comp_whiskerLeft_assoc, ih, Category.assoc, h', whiskerLeft_comp_tensorHom_assoc]

variable [SymmetricCategory C]

private instance : SymmetricCategory (Discrete PUnit.{1}) where
  symmetry _ _ := Subsingleton.elim _ _

/-- The lax symmetric monoidal structure on the constant functor of a commutative monoid object. -/
private abbrev constLaxBraided (M : CommMon C) :
    (CommMon.EquivLaxBraidedFunctorPUnit.commMonToLaxBraidedObj M :
      Discrete PUnit.{1} ⥤ C).LaxBraided :=
  inferInstance

/-- The iterated multiplication is the canonical map of a constant lax monoidal functor. -/
private lemma iteratedMul_eq_laxMap (M : CommMon C) (l : List I) :
    iteratedMul η[M.X] μ[M.X] l =
      laxMap (constLaxBraided M).toLaxMonoidal (fun _ : I ↦ ⟨⟨⟩⟩) l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (M.X ◁ · ≫ μ[M.X]) ih

/-- The iterated multiplication of a commutative monoid object does not depend on the order of the
factors. -/
@[reassoc]
lemma permute_iteratedMul (M : CommMon C) {l l' : List I} (h : l.Perm l') (h' : l'.Nodup) :
    permute (fun _ ↦ M.X) l l' h h' ≫ iteratedMul η[M.X] μ[M.X] l' =
      iteratedMul η[M.X] μ[M.X] l := by
  rw [iteratedMul_eq_laxMap, iteratedMul_eq_laxMap]
  exact (laxMap_permute (constLaxBraided M) (fun _ : I ↦ ⟨⟨⟩⟩) h h').trans (Category.comp_id _)

/-- The iterated multiplication of a commutative monoid object can be computed in blocks. -/
@[reassoc]
lemma join_iteratedMul (M : CommMon C) (l : J → List I) (n : List J) :
    join (fun _ ↦ M.X) (fun j ↦ iteratedMul η[M.X] μ[M.X] (l j)) n ≫
      iteratedMul η[M.X] μ[M.X] n = iteratedMul η[M.X] μ[M.X] (n.flatMap l) := by
  simp only [iteratedMul_eq_laxMap]
  have h := laxMap_join (constLaxBraided M).toLaxMonoidal (fun _ : I ↦ ⟨⟨⟩⟩)
    (Y := fun _ : J ↦ ⟨⟨⟩⟩) (p := l) (fun _ ↦ Discrete.eqToHom' rfl) n
  refine Eq.trans ?_ (h.trans (Category.comp_id _))
  exact congrArg (join (fun _ ↦ M.X) · n ≫ _) (funext fun _ ↦ (Category.comp_id _).symm)

/-! ### Commutative monoid objects from an exchange law -/

section Exchange

variable {M : C} (e : 𝟙_ C ⟶ M) (m : M ⊗ M ⟶ M) (he : M ◁ e ≫ m = (ρ_ M).hom)
  (hm : exchange M M M ≫ M ◁ m ≫ m = M ◁ m ≫ m)

include he hm

private lemma braiding_comp_of_exchange : (β_ M M).hom ≫ m = m := by
  have h := exchange_naturality (𝟙 M) (𝟙 M) e
  simp only [id_tensorHom] at h
  have h' : exchange M M (𝟙_ C) ≫ M ◁ (ρ_ M).hom ≫ m = M ◁ (ρ_ M).hom ≫ m := by
    rw [← he, MonoidalCategory.whiskerLeft_comp_assoc, ← reassoc_of% h, hm]
  have h'' : exchange M M (𝟙_ C) ≫ M ◁ (ρ_ M).hom = M ◁ (ρ_ M).hom ≫ (β_ M M).hom := by
    simp [exchange]
  rw [reassoc_of% h''] at h'
  exact (cancel_epi _).1 h'

private lemma whiskerRight_comp_of_exchange : e ▷ M ≫ m = (λ_ M).hom := by
  rw [← braiding_comp_of_exchange e m he hm, BraidedCategory.braiding_naturality_left_assoc, he]
  simp

private lemma assoc_of_exchange : m ▷ M ≫ m = (α_ M M M).hom ≫ M ◁ m ≫ m := by
  have hb := braiding_comp_of_exchange e m he hm
  have h : (β_ (M ⊗ M) M).hom = (α_ M M M).hom ≫ M ◁ (β_ M M).hom ≫ exchange M M M := by
    simp [exchange]
  nth_rw 2 [← hb]
  rw [BraidedCategory.braiding_naturality_left_assoc, h, Category.assoc, Category.assoc, hm,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hb]

/-- An object with a right unit for a multiplication `m` is a commutative monoid object if the
product of three factors does not change under an exchange of the first two factors. -/
@[simps X]
def commMonOfExchange : CommMon C :=
  letI : MonObj M :=
    { one := e
      mul := m
      one_mul := by exact whiskerRight_comp_of_exchange e m he hm
      mul_one := he
      mul_assoc := by exact assoc_of_exchange e m he hm }
  { X := M
    comm := ⟨by exact braiding_comp_of_exchange e m he hm⟩ }

end Exchange

end ListTensor

end HigherAlgebra
