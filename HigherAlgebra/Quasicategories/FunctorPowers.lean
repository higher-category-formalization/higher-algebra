module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# Integer powers of an invertible endofunctor

Let `F` and `G` be endofunctors of a quasicategory which are inverse to one another up to homotopy.
The integer powers of `F` are the powers of `F` for nonnegative integers and the powers of `G` for
negative integers. Up to homotopy they satisfy the usual rules. The proof is a computation in the
monoid of homotopy classes of endofunctors, where the class of `F` is a unit.
-/

public section

open CategoryTheory HigherToposTheory
open SSet (mapHomotopyCategory)

universe u

namespace HigherAlgebra.Quasicategories

variable {C : SSet.{u}}

/-- The `n`th power of an endofunctor. -/
@[expose] def functorPow (F : C ⟶ C) (n : ℕ) : C ⟶ C :=
  (fun G => G ≫ F)^[n] (𝟙 C)

/-- The integer powers of an endofunctor `F` with inverse `G`: powers of `F` for `0 ≤ n` and powers
of `G` for `n < 0`. -/
@[expose] def functorZPow (F G : C ⟶ C) (n : ℤ) : C ⟶ C :=
  if 0 ≤ n then functorPow F n.toNat else functorPow G (-n).toNat

/-- The power with exponent `0` is the identity. -/
theorem functorZPow_zero (F G : C ⟶ C) : functorZPow F G 0 = 𝟙 C := rfl

/-- The power with exponent `1` is `F`. -/
theorem functorZPow_one (F G : C ⟶ C) : functorZPow F G 1 = F := Category.id_comp F

/-- The power with exponent `-1` is `G`. -/
theorem functorZPow_neg_one (F G : C ⟶ C) : functorZPow F G (-1) = G := Category.id_comp G

private def homotopySetoid (C : SSet.{u}) : Setoid (C ⟶ C) where
  r := AreHomotopic
  iseqv := ⟨.refl, .symm, .trans⟩

/-- The monoid of homotopy classes of endofunctors. -/
private def EndClass (C : SSet.{u}) : Type u := Quotient (homotopySetoid C)

private def cl (F : C ⟶ C) : EndClass C := Quotient.mk (homotopySetoid C) F

private theorem cl_eq_iff {F G : C ⟶ C} : cl F = cl G ↔ AreHomotopic F G :=
  Quotient.eq (r := homotopySetoid C)

private instance : Monoid (EndClass C) where
  mul := Quotient.map₂ (sa := homotopySetoid C) (sb := homotopySetoid C) (sc := homotopySetoid C)
    (· ≫ ·) fun _ F' h G _ k => (AreHomotopic.comp_right G h).trans (AreHomotopic.comp_left F' k)
  one := cl (𝟙 C)
  mul_assoc := by
    rintro ⟨F⟩ ⟨G⟩ ⟨H⟩
    exact congrArg cl (Category.assoc F G H)
  one_mul := by
    rintro ⟨F⟩
    exact congrArg cl (Category.id_comp F)
  mul_one := by
    rintro ⟨F⟩
    exact congrArg cl (Category.comp_id F)

private theorem cl_functorPow (F : C ⟶ C) (n : ℕ) : cl (functorPow F n) = cl F ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ← ih, functorPow, Function.iterate_succ_apply']
    rfl

/-- Homotopic endofunctors have homotopic integer powers. -/
theorem areHomotopic_functorZPow {F F' G G' : C ⟶ C} (h : AreHomotopic F F')
    (h' : AreHomotopic G G') (n : ℤ) :
    AreHomotopic (functorZPow F G n) (functorZPow F' G' n) := by
  rw [← cl_eq_iff] at h h' ⊢
  unfold functorZPow
  split_ifs
  · rw [cl_functorPow, cl_functorPow, h]
  · rw [cl_functorPow, cl_functorPow, h']

variable {F G : C ⟶ C}

/-- The integer powers of an invertible endofunctor add up. -/
theorem areHomotopic_functorZPow_add (h : AreHomotopic (F ≫ G) (𝟙 C))
    (h' : AreHomotopic (G ≫ F) (𝟙 C)) (m n : ℤ) :
    AreHomotopic (functorZPow F G m ≫ functorZPow F G n) (functorZPow F G (m + n)) := by
  let U : (EndClass C)ˣ := ⟨cl F, cl G, cl_eq_iff.2 h, cl_eq_iff.2 h'⟩
  have key (n : ℤ) : cl (functorZPow F G n) = ((U ^ n : (EndClass C)ˣ) : EndClass C) := by
    unfold functorZPow
    split_ifs with hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [Int.toNat_natCast, cl_functorPow, zpow_natCast, Units.val_pow_eq_pow_val]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      obtain rfl : n = -(k : ℤ) := by omega
      rw [hk, Int.toNat_natCast, cl_functorPow, zpow_neg, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val]
      rfl
  rw [← cl_eq_iff]
  change cl _ * cl _ = _
  rw [key, key, key, zpow_add, Units.val_mul]

/-- The powers with exponents `n` and `-n` are inverse to one another. -/
theorem areHomotopic_functorZPow_neg (h : AreHomotopic (F ≫ G) (𝟙 C))
    (h' : AreHomotopic (G ≫ F) (𝟙 C)) (n : ℤ) :
    AreHomotopic (functorZPow F G n ≫ functorZPow F G (-n)) (𝟙 C) := by
  have := areHomotopic_functorZPow_add h h' n (-n)
  rwa [add_neg_cancel, functorZPow_zero] at this

variable [C.Quasicategory]

/-- On the homotopy category, the integer powers of an invertible endofunctor add up. -/
theorem nonempty_mapHomotopyCategory_functorZPow_iso (h : AreHomotopic (F ≫ G) (𝟙 C))
    (h' : AreHomotopic (G ≫ F) (𝟙 C)) (m n : ℤ) :
    Nonempty (mapHomotopyCategory (functorZPow F G m) ⋙ mapHomotopyCategory (functorZPow F G n) ≅
      mapHomotopyCategory (functorZPow F G (m + n))) := by
  obtain ⟨e⟩ := (areHomotopic_functorZPow_add h h' m n).nonempty_mapHomotopyCategory_iso
  exact ⟨(IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm ≪≫ e⟩

/-- The integer powers of an invertible endofunctor induce equivalences on the homotopy category. -/
theorem isEquivalence_mapHomotopyCategory_functorZPow (h : AreHomotopic (F ≫ G) (𝟙 C))
    (h' : AreHomotopic (G ≫ F) (𝟙 C)) (n : ℤ) :
    (mapHomotopyCategory (functorZPow F G n)).IsEquivalence := by
  have e₀ : mapHomotopyCategory (functorZPow F G 0) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id C)
  obtain ⟨e⟩ := nonempty_mapHomotopyCategory_functorZPow_iso h h' n (-n)
  obtain ⟨e'⟩ := nonempty_mapHomotopyCategory_functorZPow_iso h h' (-n) n
  rw [add_neg_cancel, e₀] at e
  rw [neg_add_cancel, e₀] at e'
  exact (CategoryTheory.Equivalence.mk _ _ e.symm e').isEquivalence_functor

end HigherAlgebra.Quasicategories
