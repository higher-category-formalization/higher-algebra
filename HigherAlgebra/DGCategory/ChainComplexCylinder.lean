module

public import HigherAlgebra.DGCategory.ChainComplexes
public import HigherAlgebra.DGCategory.Cylinder
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import HigherAlgebra.Homology.MappingComplexChainMaps

/-!
# Cylinders of chain complexes

Let `M` and `Z` be chain complexes in a preadditive category. Suppose that `Z.X n` is the coproduct
of two copies of `M.X n` and of `M.X (n - 1)`, that the inclusions of the first two summands are
chain maps `i₀` and `i₁`, and that the differential of an element `x` of the third summand is
`i₀ x - i₁ x - d x`. Then `Z` is a cylinder of `M` in the differential graded category of chain
complexes. If the category has binary biproducts, then every chain complex has such a cylinder.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HigherAlgebra

open MappingComplex DGCategory

variable {A : Type u} [Category.{v} A] [Preadditive A] {M Z : ChainComplex A ℤ}

/-- The family of degree `1` that is given by maps from `M.X (n - 1)` to `Z.X n`. -/
private def familyOfShift (j : ∀ n : ℤ, M.X (n - 1) ⟶ Z.X n) : Family M Z 1 := fun n =>
  (M.XIsoOfEq (add_sub_cancel_right n 1).symm).hom ≫ j (n + 1)

private theorem entry_familyOfShift (j : ∀ n : ℤ, M.X (n - 1) ⟶ Z.X n) (n : ℤ) :
    entry (familyOfShift j) (n - 1) n (sub_add_cancel n 1) = j n := by
  have h {a b : ℤ} (e : a = b) :
      (M.XIsoOfEq (congrArg (· - 1) e)).hom ≫ j b ≫ (Z.XIsoOfEq e.symm).hom = j a := by
    subst e
    simp
  rw [entry, familyOfShift, Category.assoc]
  exact h (sub_add_cancel n 1).symm

/-- A chain complex whose terms are coproducts of two copies of `M.X n` and of `M.X (n - 1)`, with
the differential of the cylinder of `M`, is a cylinder of `M` in the differential graded category of
chain complexes. -/
theorem nonempty_cylinder_chainComplex (i₀ i₁ : M ⟶ Z) (j : ∀ n : ℤ, M.X (n - 1) ⟶ Z.X n)
    (hj : ∀ n, j n ≫ Z.d n (n - 1) =
      i₀.f (n - 1) - i₁.f (n - 1) - M.d (n - 1) (n - 1 - 1) ≫ j (n - 1))
    (hZ : ∀ (n : ℤ) {T : A} (x y : M.X n ⟶ T) (z : M.X (n - 1) ⟶ T),
      ∃! w : Z.X n ⟶ T, i₀.f n ≫ w = x ∧ i₁.f n ≫ w = y ∧ j n ≫ w = z) :
    Nonempty ((chainComplexDGCategory A).Cylinder M Z) := by
  let h := familyOfShift j
  -- Composites with the family of `j` in terms of components.
  have hh {T : ChainComplex A ℤ} {p r : ℤ} (hr : p + 1 = r) (z : Family Z T p) (n k : ℤ)
      (hk : n + p = k) : entry (compose hr z h) (n - 1) k (by lia) = j n ≫ entry z n k hk := by
    rw [entry_compose, entry_comp _ _ _ _ n _ (sub_add_cancel n 1), entry_familyOfShift]
  have hcycle (i : M ⟶ Z) : (moduleComplex M Z).d 0 (-1) (ofHom i) = 0 :=
    (moduleComplex_d_apply (neg_add_cancel 1) _).trans
      ((differential_eq_zero_iff_exists_ofHom _ _).2 ⟨i, rfl⟩)
  -- An element is zero if its composites with the three inclusions are zero.
  have ext (Y : ChainComplex A ℤ) (p : ℤ) (z : Family Z Y p)
      (h₀ : compose (add_zero p) z (ofHom i₀) = 0) (h₁ : compose (add_zero p) z (ofHom i₁) = 0)
      (h₂ : compose (rfl : p + 1 = p + 1) z h = 0) : z = 0 := by
    funext n
    refine (hZ n 0 0 0).unique ⟨?_, ?_, ?_⟩ ⟨comp_zero, comp_zero, comp_zero⟩
    · exact (compose_ofHom z i₀ n).symm.trans (congrFun h₀ n)
    · exact (compose_ofHom z i₁ n).symm.trans (congrFun h₁ n)
    · rw [← entry_rfl z, ← hh rfl z n (n + p) rfl, h₂, entry_zero]
  choose r₀ hr₀ using fun n => (hZ n (𝟙 (M.X n)) 0 0).exists
  choose r₁ hr₁ using fun n => (hZ n 0 (𝟙 (M.X n)) 0).exists
  let ρ (r : ∀ n, Z.X n ⟶ M.X n) : Family Z M 0 := fun n =>
    r n ≫ (M.XIsoOfEq (add_zero n).symm).hom
  have hρ (r : ∀ n, Z.X n ⟶ M.X n) (i : M ⟶ Z) (n : ℤ) : compose (add_zero 0) (ρ r) (ofHom i) n =
      (i.f n ≫ r n) ≫ (M.XIsoOfEq (add_zero n).symm).hom :=
    (compose_ofHom (ρ r) i n).trans (Category.assoc _ _ _).symm
  have hρ' (r : ∀ n, Z.X n ⟶ M.X n) (hr : ∀ n, j n ≫ r n = 0) :
      compose (zero_add 1) (ρ r) h = 0 := by
    refine family_ext fun a b hab => ?_
    obtain rfl : a = b - 1 := by lia
    rw [hh (zero_add 1) (ρ r) b b (add_zero b), entry_zero, entry, Category.assoc,
      reassoc_of% hr b, zero_comp]
  refine nonempty_cylinder (D := chainComplexDGCategory A) (ofHom i₀) (ofHom i₁) h (ρ r₀) (ρ r₁)
    (hcycle i₀) (hcycle i₁) ?_ ?_ ?_ (hρ' r₀ fun n => (hr₀ n).2.2) ?_ ?_
    (hρ' r₁ fun n => (hr₁ n).2.2) ext
  · refine (moduleComplex_d_apply (zero_add 1) h).trans (Eq.trans ?_ (map_sub ofHom i₀ i₁))
    refine family_ext fun a b hab => ?_
    obtain rfl : a = b := by lia
    obtain ⟨a, rfl⟩ : ∃ n, a = n - 1 := ⟨a + 1, by lia⟩
    rw [entry_differential _ h (a - 1) (a - 1) a (a - 1 - 1) _ (by lia) rfl,
      entry_familyOfShift, entry_familyOfShift, hj, Int.negOnePow_one, Units.neg_smul, one_smul,
      sub_neg_eq_add, sub_add_cancel]
    simp [entry, ofHom_apply]
  · funext n
    refine (hρ r₀ i₀ n).trans ?_
    rw [(hr₀ n).1, Category.id_comp]
    rfl
  · funext n
    refine (hρ r₀ i₁ n).trans ?_
    rw [(hr₀ n).2.1, zero_comp]
    rfl
  · funext n
    refine (hρ r₁ i₀ n).trans ?_
    rw [(hr₁ n).1, zero_comp]
    rfl
  · funext n
    refine (hρ r₁ i₁ n).trans ?_
    rw [(hr₁ n).2.1, Category.id_comp]
    rfl

/-- Suppose that the terms of `Z` are isomorphic to `(M.X n ⊞ M.X n) ⊞ M.X (n - 1)`, and that the
differential corresponds to that of `M` on the first two summands and sends an element `x` of the
third summand to `(-x, x) - d x`. Then `Z` is a cylinder of `M`. -/
theorem nonempty_cylinder_of_biprodIso [HasBinaryBiproducts A]
    (e : ∀ n, Z.X n ≅ (M.X n ⊞ M.X n) ⊞ M.X (n - 1))
    (he : ∀ n, (e n).inv ≫ Z.d n (n - 1) = biprod.desc
      (biprod.desc (M.d n (n - 1) ≫ biprod.inl ≫ biprod.inl)
        (M.d n (n - 1) ≫ biprod.inr ≫ biprod.inl))
      ((biprod.inr - biprod.inl) ≫ biprod.inl - M.d (n - 1) (n - 1 - 1) ≫ biprod.inr) ≫
        (e (n - 1)).inv) :
    Nonempty ((chainComplexDGCategory A).Cylinder M Z) := by
  have h₁ (n m : ℤ) (h : n - 1 = m) : (biprod.inl ≫ biprod.inl ≫ (e n).inv) ≫ Z.d n m =
      M.d n m ≫ biprod.inl ≫ biprod.inl ≫ (e m).inv := by
    subst h
    simp [he]
  have h₂ (n m : ℤ) (h : n - 1 = m) : (biprod.inr ≫ biprod.inl ≫ (e n).inv) ≫ Z.d n m =
      M.d n m ≫ biprod.inr ≫ biprod.inl ≫ (e m).inv := by
    subst h
    simp [he]
  refine nonempty_cylinder_chainComplex
    { f n := biprod.inr ≫ biprod.inl ≫ (e n).inv
      comm' n m h := h₂ n m (by simp only [ComplexShape.down_Rel] at h; lia) }
    { f n := biprod.inl ≫ biprod.inl ≫ (e n).inv
      comm' n m h := h₁ n m (by simp only [ComplexShape.down_Rel] at h; lia) }
    (fun n => biprod.inr ≫ (e n).inv) (fun n => ?_) fun n T x y z => ?_
  · simp [he, Preadditive.sub_comp]
  · refine ⟨(e n).hom ≫ biprod.desc (biprod.desc y x) z, by simp, fun w hw => ?_⟩
    rw [← Iso.inv_comp_eq]
    ext
    · simpa using hw.2.1
    · simpa using hw.1
    · simpa using hw.2.2

/-- The differential of the cylinder, from degree `n` to degree `m = n - 1`. -/
private noncomputable def cylinderD [HasBinaryBiproducts A] (M : ChainComplex A ℤ) {n m : ℤ}
    (h : n - 1 = m) : (M.X n ⊞ M.X n) ⊞ M.X (n - 1) ⟶ (M.X m ⊞ M.X m) ⊞ M.X (m - 1) :=
  biprod.desc (biprod.desc (M.d n m ≫ biprod.inl ≫ biprod.inl)
    (M.d n m ≫ biprod.inr ≫ biprod.inl))
      ((M.XIsoOfEq h).hom ≫ (biprod.inr - biprod.inl) ≫ biprod.inl -
        M.d (n - 1) (m - 1) ≫ biprod.inr)

/-- Every chain complex `M` has a cylinder with terms `(M.X n ⊞ M.X n) ⊞ M.X (n - 1)`. -/
theorem exists_cylinder_chainComplex [HasBinaryBiproducts A] (M : ChainComplex A ℤ) :
    ∃ Z : ChainComplex A ℤ, (∀ n, Nonempty (Z.X n ≅ (M.X n ⊞ M.X n) ⊞ M.X (n - 1))) ∧
      Nonempty ((chainComplexDGCategory A).Cylinder M Z) := by
  have hr {n m : ℤ} (h : (ComplexShape.down ℤ).Rel n m) : n - 1 = m := by
    simp only [ComplexShape.down_Rel] at h
    lia
  let Z : ChainComplex A ℤ :=
    { X n := (M.X n ⊞ M.X n) ⊞ M.X (n - 1)
      d n m := if h : (ComplexShape.down ℤ).Rel n m then cylinderD M (hr h) else 0
      shape n m h := dite_eq_right h
      d_comp_d' n m l h h' := by
        rw [dite_eq_left h, dite_eq_left h']
        obtain rfl := hr h
        obtain rfl := hr h'
        ext <;> simp [cylinderD, Preadditive.sub_comp, Preadditive.comp_sub] }
  refine ⟨Z, fun n => ⟨Iso.refl _⟩,
    nonempty_cylinder_of_biprodIso (fun n => Iso.refl _) fun n => ?_⟩
  refine (Category.id_comp _).trans ((dite_eq_left (by simp)).trans ?_)
  exact (by simp [cylinderD] : cylinderD M (rfl : n - 1 = n - 1) = _).trans
    (Category.comp_id _).symm

end HigherAlgebra
