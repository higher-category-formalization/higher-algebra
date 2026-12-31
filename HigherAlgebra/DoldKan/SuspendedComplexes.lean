module

public import HigherAlgebra.Homology.ShiftedDifferentials
public import HigherAlgebra.Pointed.SuspensionGridMaps
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Chain complexes from maps to a suspension

Let `T` and `L` be endofunctors of a category with an isomorphism `η : 𝟭 ≅ T ⋙ L`. The main example
is given by the suspension and the loop functor on the homotopy category of a stable quasicategory.
Objects `Y n` with morphisms `δ n : Y (n + 1) ⟶ T (Y n)` give a chain complex `K'` with the objects
`L^n (Y n)` if the composites `δ (n + 1) ≫ T (δ n)` are zero.

Let `K` be another chain complex, and let `κ n : Y n ⟶ T^n (K_n)` be morphisms that relate `δ n` to
the differential of `K` with the sign `(-1)^(n + 1)`. Then the morphisms from `L^n (Y n)` to `K_n`
are compatible with the differentials up to the same sign (`d_comp_desuspend_eq`). We multiply them
by the sign `(-1)^(n (n + 1) / 2)` and get a morphism of chain complexes. If all `κ n` are
isomorphisms, then this is an isomorphism (`exists_iso_of_d_comp_eq`).
-/

public section

open CategoryTheory HigherAlgebra.Homology HigherAlgebra.Pointed

namespace HigherAlgebra.DoldKan

variable {E : Type*} [Category* E]

variable {T L : E ⥤ E} (η : 𝟭 E ≅ T ⋙ L)

/-- The morphism `L^n (T^n A) ⟶ A` given by the inverse of `η`. -/
@[expose] def powerCounit (n : ℕ) (A : E) :
    (endofunctorPow L n).obj ((functorPower T n).obj A) ⟶ A :=
  Nat.rec (motive := fun n ↦ (endofunctorPow L n).obj ((functorPower T n).obj A) ⟶ A) (𝟙 A)
    (fun n f ↦ (endofunctorPow L n).map (η.inv.app ((functorPower T n).obj A)) ≫ f) n

/-- The morphism `L^n (T^n A) ⟶ A` is natural. -/
theorem map_map_comp_powerCounit (n : ℕ) {A B : E} (f : A ⟶ B) :
    (endofunctorPow L n).map ((functorPower T n).map f) ≫ powerCounit η n B =
      powerCounit η n A ≫ f := by
  induction n with
  | zero => exact (Category.comp_id f).trans (Category.id_comp f).symm
  | succ n ih =>
    have h : L.map (T.map ((functorPower T n).map f)) ≫ η.inv.app ((functorPower T n).obj B) =
      η.inv.app ((functorPower T n).obj A) ≫ (functorPower T n).map f := η.inv.naturality _
    change (endofunctorPow L n).map (L.map (T.map ((functorPower T n).map f))) ≫
        (endofunctorPow L n).map (η.inv.app _) ≫ powerCounit η n B =
      ((endofunctorPow L n).map (η.inv.app _) ≫ powerCounit η n A) ≫ f
    rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, ih, Category.assoc]

instance (n : ℕ) (A : E) : IsIso (powerCounit η n A) := by
  induction n with
  | zero => exact inferInstanceAs (IsIso (𝟙 A))
  | succ n ih =>
    exact inferInstanceAs (IsIso ((endofunctorPow L n).map (η.inv.app ((functorPower T n).obj A)) ≫
      powerCounit η n A))

/-- The morphism `L^n Y ⟶ A` that corresponds to a morphism `Y ⟶ T^n A`. -/
@[expose] def desuspend {n : ℕ} {Y A : E} (κ : Y ⟶ (functorPower T n).obj A) :
    (endofunctorPow L n).obj Y ⟶ A :=
  (endofunctorPow L n).map κ ≫ powerCounit η n A

instance {n : ℕ} {Y A : E} (κ : Y ⟶ (functorPower T n).obj A) [IsIso κ] :
    IsIso (desuspend η κ) :=
  inferInstanceAs (IsIso ((endofunctorPow L n).map κ ≫ powerCounit η n A))

/-- A square of morphisms to suspensions gives a square of the corresponding morphisms. -/
theorem map_comp_map_comp_desuspend {n : ℕ} {Y Y' A A' : E} {δ : Y' ⟶ T.obj Y}
    {κ : Y ⟶ (functorPower T n).obj A} {κ' : Y' ⟶ (functorPower T (n + 1)).obj A'} {d : A' ⟶ A}
    (h : δ ≫ T.map κ = κ' ≫ (functorPower T (n + 1)).map d) :
    ((endofunctorPow L (n + 1)).map δ ≫ (endofunctorPow L n).map (η.inv.app Y)) ≫
      desuspend η κ = desuspend η κ' ≫ d := by
  have h₁ : L.map (T.map κ) ≫ η.inv.app ((functorPower T n).obj A) = η.inv.app Y ≫ κ :=
    η.inv.naturality _
  have h₂ : ((endofunctorPow L (n + 1)).map δ ≫ (endofunctorPow L n).map (η.inv.app Y)) ≫
      (endofunctorPow L n).map κ = (endofunctorPow L (n + 1)).map (δ ≫ T.map κ) ≫
        (endofunctorPow L n).map (η.inv.app ((functorPower T n).obj A)) := by
    change ((endofunctorPow L n).map (L.map δ) ≫ (endofunctorPow L n).map (η.inv.app Y)) ≫ _ =
      (endofunctorPow L n).map (L.map (δ ≫ T.map κ)) ≫ _
    rw [Category.assoc, ← Functor.map_comp, ← h₁, ← Functor.map_comp, ← Functor.map_comp,
      L.map_comp, Category.assoc]
  calc _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ powerCounit η n A) h₂).trans (Category.assoc _ _ _))
    _ = ((endofunctorPow L (n + 1)).map κ' ≫
          (endofunctorPow L (n + 1)).map ((functorPower T (n + 1)).map d)) ≫
            powerCounit η (n + 1) A :=
        congrArg (· ≫ powerCounit η (n + 1) A)
          ((congrArg (endofunctorPow L (n + 1)).map h).trans (Functor.map_comp _ _ _))
    _ = _ := (Category.assoc _ _ _).trans ((congrArg ((endofunctorPow L (n + 1)).map κ' ≫ ·)
        (map_map_comp_powerCounit η (n + 1) d)).trans (Category.assoc _ _ _).symm)

section Preadditive

variable [Preadditive E]

/-- Let `θ n` be isomorphisms from `K'_n` to `K_n` that are compatible with the differentials up to
the sign `(-1)^(n + 1)`. Then the morphisms `(-1)^(n (n + 1) / 2) • θ n` are an isomorphism of chain
complexes. -/
theorem exists_iso_of_d_comp_eq {K' K : ChainComplex E ℕ} (θ : ∀ n, K'.X n ⟶ K.X n)
    [∀ n, IsIso (θ n)]
    (h : ∀ n, K'.d (n + 1) n ≫ θ n = (-1 : ℤ) ^ (n + 1) • θ (n + 1) ≫ K.d (n + 1) n) :
    ∃ ζ : K' ≅ K, ∀ n, ζ.hom.f n = (-1 : ℤ) ^ (n * (n + 1) / 2) • θ n := by
  have hs (m : ℕ) : (-1 : ℤ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have ht (n : ℕ) : (-1 : ℤ) ^ (n * (n + 1) / 2) * (-1) ^ (n + 1) =
      (-1) ^ ((n + 1) * (n + 1 + 1) / 2) := by
    rw [← pow_add, show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ two_pos]
  let c (n : ℕ) : K'.X n ≅ K.X n :=
    { hom := (-1 : ℤ) ^ (n * (n + 1) / 2) • θ n
      inv := (-1 : ℤ) ^ (n * (n + 1) / 2) • inv (θ n)
      hom_inv_id := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hs, one_smul,
          IsIso.hom_inv_id]
      inv_hom_id := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hs, one_smul,
          IsIso.inv_hom_id] }
  refine ⟨HomologicalComplex.Hom.isoOfComponents c ?_, fun n ↦ rfl⟩
  rintro _ n rfl
  change ((-1 : ℤ) ^ ((n + 1) * (n + 1 + 1) / 2) • θ (n + 1)) ≫ K.d (n + 1) n =
    K'.d (n + 1) n ≫ ((-1 : ℤ) ^ (n * (n + 1) / 2) • θ n)
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, h, ← ht, mul_smul]

/-- Let the differentials of `K'` be given by the morphisms `δ n : Y (n + 1) ⟶ T (Y n)`, and let
`κ n : Y n ⟶ T^n (K_n)` be compatible with `δ n` and the differential of `K` up to the sign
`(-1)^(n + 1)`. Then the morphisms from `K'_n` to `K_n` given by `κ n` are compatible with the
differentials up to the same sign. -/
theorem d_comp_desuspend_eq {K' K : ChainComplex E ℕ} {Y : ℕ → E}
    {δ : ∀ n, Y (n + 1) ⟶ T.obj (Y n)} {κ : ∀ n, Y n ⟶ (functorPower T n).obj (K.X n)}
    (e : ∀ n, K'.X n ≅ (endofunctorPow L n).obj (Y n))
    (he : ∀ n, K'.d (n + 1) n ≫ (e n).hom = (e (n + 1)).hom ≫
      (endofunctorPow L (n + 1)).map (δ n) ≫ (endofunctorPow L n).map (η.inv.app (Y n)))
    {n : ℕ} (h : δ n ≫ T.map (κ n) =
      κ (n + 1) ≫ (functorPower T (n + 1)).map ((-1 : ℤ) ^ (n + 1) • K.d (n + 1) n)) :
    K'.d (n + 1) n ≫ (e n).hom ≫ desuspend η (κ n) =
      (-1 : ℤ) ^ (n + 1) • ((e (n + 1)).hom ≫ desuspend η (κ (n + 1))) ≫ K.d (n + 1) n := by
  calc _ = (e (n + 1)).hom ≫ ((endofunctorPow L (n + 1)).map (δ n) ≫
          (endofunctorPow L n).map (η.inv.app (Y n))) ≫ desuspend η (κ n) := by
        rw [← Category.assoc, he, Category.assoc]
    _ = _ := by
        rw [map_comp_map_comp_desuspend η h, ← Category.assoc, Preadditive.comp_zsmul]

end Preadditive

end HigherAlgebra.DoldKan
