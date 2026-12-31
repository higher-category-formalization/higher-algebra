module

public import HigherAlgebra.DoldKan.Normalization
public import HigherAlgebra.Pointed.SuspensionGridMaps
public import Mathlib.AlgebraicTopology.MooreComplex
public import Mathlib.CategoryTheory.Shift.Basic
import HigherAlgebra.DoldKan.MooreComplex
import HigherAlgebra.DoldKan.NormalizationFunctors

/-!
# Suspensions of the terms of a normalized complex

Let `D` be an additive category with a shift, let `T` be a functor isomorphic to the shift by one,
and let `G` be an additive functor from `D` to an abelian category. Let `K` be a normalization of a
simplicial object `X` of `D`. Suppose that `L p` is a sequence of objects with `L p ≅ T^p (K p)` and
with maps `d p` from `L (p + 1)` to `T (L p)`, which correspond to the face map `d₀` of `X` up to
the sign `(-1)^(p + 1)`.

Then `G` of the shift of `L p` by `-(p + q)` is isomorphic to the term of degree `p` of the
normalized Moore complex of `G(X[-q])`, and the isomorphisms can be chosen such that the maps `d p`
correspond exactly to the differentials (`exists_iso_normalizedMooreComplex`). The isomorphism in
degree `p` contains the sign `(-1)^(p(p + 1)/2)`, which removes the signs of the maps `d p`.

The isomorphisms `desuspension` and `iteratedDesuspension` cancel one suspension and `p` suspensions
against the shift.
-/

public section

open CategoryTheory AlgebraicTopology HigherAlgebra.DoldKan
open HigherAlgebra.Pointed (functorPower)
open scoped Simplicial

namespace HigherAlgebra.Homology

variable {D A : Type*} [Category* D] [HasShift D ℤ] [Category* A] {T : D ⥤ D}
  (ι : shiftFunctor D (1 : ℤ) ≅ T) (G : D ⥤ A)

/-- The isomorphism from `G` of the shift by `-n` of `T X` to `G` of the shift by `-(n - 1)` of `X`,
where `T` is a functor isomorphic to the shift by one. -/
@[expose] def desuspension {n n' : ℤ} (h : n' = n - 1) :
    T ⋙ shiftFunctor D (-n) ⋙ G ≅ shiftFunctor D (-n') ⋙ G :=
  NatIso.ofComponents (fun X ↦ (shiftFunctor D (-n) ⋙ G).mapIso (ι.symm.app X) ≪≫
    G.mapIso ((shiftFunctorAdd' D (1 : ℤ) (-n) (-n') (by lia)).symm.app X)) fun {X Y} f ↦ by
      have h₁ := (shiftFunctorAdd' D (1 : ℤ) (-n) (-n') (by lia)).inv.naturality f
      have h₂ := ι.inv.naturality f
      dsimp at h₁ h₂ ⊢
      simp only [Category.assoc, ← G.map_comp]
      rw [← h₁, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h₂]

/-- The isomorphism from `G` of the shift by `-(p + q)` of `T^p X` to `G` of the shift by `-q` of
`X`. -/
@[expose] def iteratedDesuspension (q : ℤ) (p : ℕ) :
    functorPower T p ⋙ shiftFunctor D (-(p + q)) ⋙ G ≅ shiftFunctor D (-q) ⋙ G :=
  match p with
  | 0 => eqToIso (by rw [Nat.cast_zero, zero_add]; rfl)
  | p + 1 => Functor.isoWhiskerLeft (functorPower T p)
      (desuspension ι G (n := (p + 1 : ℕ) + q) (n' := p + q) (by lia)) ≪≫
        iteratedDesuspension q p

variable [Preadditive D] [Abelian A] [G.Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]

private theorem exists_iso_hom_eq_smul {X Y : A} (e : X ≅ Y) (n : ℕ) :
    ∃ e' : X ≅ Y, e'.hom = (-1 : ℤ) ^ n • e.hom := by
  have h : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  exact ⟨⟨(-1 : ℤ) ^ n • e.hom, (-1 : ℤ) ^ n • e.inv, by simp [smul_smul, h],
    by simp [smul_smul, h]⟩, rfl⟩

private theorem sign_succ (p : ℕ) : (-1 : ℤ) ^ ((p + 1) * (p + 1 + 1) / 2) =
    (-1) ^ (p * (p + 1) / 2) * (-1) ^ (p + 1) := by
  rw [← pow_add]
  congr 1
  rw [show (p + 1) * (p + 1 + 1) = p * (p + 1) + (p + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ two_pos]

/-- Let `K` be a normalization of a simplicial object `X`, and let `L` be a sequence of objects with
maps `d p` from `L (p + 1)` to `T (L p)`. Suppose that `l p` is an isomorphism from `L p` to `T^p (K
p)`, followed by the inclusion to `T^p (X p)`, and that the maps `d p` are compatible with the face
map `d₀` up to the sign `(-1)^(p + 1)`. Then the objects `G ((L p)[-(p + q)])` with the maps given
by `d p` are isomorphic to the normalized Moore complex of `G (X[-q])`. The isomorphisms are given
by the maps `l p` up to the sign `(-1)^(p(p + 1)/2)`. -/
theorem exists_iso_normalizedMooreComplex (q : ℤ) {X : SimplicialObject D} {K : ChainComplex D ℕ}
    (s : Normalization X K) {L : ℕ → D} {d : ∀ p, L (p + 1) ⟶ T.obj (L p)}
    {l : ∀ p, L p ⟶ (functorPower T p).obj (X _⦋p⦌)}
    (hl : ∀ p, ∃ k : L p ≅ (functorPower T p).obj (K.X p),
      l p = k.hom ≫ (functorPower T p).map (s.i.f p))
    (hd : ∀ p, d p ≫ T.map (l p) =
      (-1 : ℤ) ^ (p + 1) • l (p + 1) ≫ (functorPower T (p + 1)).map (X.δ 0)) :
    ∃ Θ : ∀ p : ℕ, (shiftFunctor D (-(p + q)) ⋙ G).obj (L p) ≅
        ((normalizedMooreComplex A).obj (X ⋙ shiftFunctor D (-q) ⋙ G)).X p,
      (∀ p, (Θ p).hom ≫ (NormalizedMooreComplex.objX (X ⋙ shiftFunctor D (-q) ⋙ G) p).arrow =
        (-1 : ℤ) ^ (p * (p + 1) / 2) • (shiftFunctor D (-(p + q)) ⋙ G).map (l p) ≫
          (iteratedDesuspension ι G q p).hom.app _) ∧
      ∀ p, (shiftFunctor D (-((p + 1 : ℕ) + q)) ⋙ G).map (d p) ≫
          (desuspension ι G (by lia)).hom.app (L p) ≫ (Θ p).hom =
        (Θ (p + 1)).hom ≫
          ((normalizedMooreComplex A).obj (X ⋙ shiftFunctor D (-q) ⋙ G)).d (p + 1) p := by
  choose k hk using hl
  obtain ⟨t, ht⟩ := s.exists_map_functor (shiftFunctor D (-q) ⋙ G)
  let m := Normalization.moore (X ⋙ shiftFunctor D (-q) ⋙ G)
  have hm (p : ℕ) : m.i.f p =
    (NormalizedMooreComplex.objX (X ⋙ shiftFunctor D (-q) ⋙ G) p).arrow :=
      Normalization.moore_i_f _ p
  let e (p : ℕ) : (shiftFunctor D (-(p + q)) ⋙ G).obj (L p) ≅
      ((normalizedMooreComplex A).obj (X ⋙ shiftFunctor D (-q) ⋙ G)).X p :=
    (shiftFunctor D (-(p + q)) ⋙ G).mapIso (k p) ≪≫
      (iteratedDesuspension ι G q p).app (K.X p) ≪≫ HomologicalComplex.Hom.isoApp (t.iso m) p
  have he (p : ℕ) : (e p).hom ≫ m.i.f p = (shiftFunctor D (-(p + q)) ⋙ G).map (l p) ≫
      (iteratedDesuspension ι G q p).hom.app (X _⦋p⦌) := by
    have h₁ : (t.iso m).hom.f p ≫ m.i.f p = t.i.f p :=
      HomologicalComplex.congr_hom (t.iso_hom_i m) p
    have h₂ := (iteratedDesuspension ι G q p).hom.naturality (s.i.f p)
    rw [hk, Functor.map_comp, Category.assoc]
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ h₂.symm)
    exact congrArg (_ ≫ ·) (h₁.trans (ht p))
  choose Θ hΘ using fun p ↦ exists_iso_hom_eq_smul (e p) (p * (p + 1) / 2)
  have hΘ' (p : ℕ) : (Θ p).hom ≫ m.i.f p = (-1 : ℤ) ^ (p * (p + 1) / 2) •
      (shiftFunctor D (-(p + q)) ⋙ G).map (l p) ≫
        (iteratedDesuspension ι G q p).hom.app (X _⦋p⦌) := by
    rw [hΘ, Preadditive.zsmul_comp, he]
  refine ⟨Θ, fun p ↦ hm p ▸ hΘ' p, fun p ↦ ?_⟩
  have h₁ := (desuspension ι G (n := (p + 1 : ℕ) + q) (n' := p + q) (by lia)).hom.naturality (l p)
  have h₂ : (shiftFunctor D (-((p + 1 : ℕ) + q)) ⋙ G).map (d p) ≫
      (desuspension ι G (by lia)).hom.app (L p) ≫ (shiftFunctor D (-(p + q)) ⋙ G).map (l p) ≫
        (iteratedDesuspension ι G q p).hom.app (X _⦋p⦌) =
      (-1 : ℤ) ^ (p + 1) • (shiftFunctor D (-((p + 1 : ℕ) + q)) ⋙ G).map (l (p + 1)) ≫
        (iteratedDesuspension ι G q (p + 1)).hom.app (X _⦋p + 1⦌) ≫
          (shiftFunctor D (-q) ⋙ G).map (X.δ 0) := by
    have h₃ := (iteratedDesuspension ι G q (p + 1)).hom.naturality (X.δ (n := p) 0)
    have h₄ : (shiftFunctor D (-((p + 1 : ℕ) + q)) ⋙ G).map (d p ≫ T.map (l p)) ≫
        (iteratedDesuspension ι G q (p + 1)).hom.app (X _⦋p⦌) =
        (-1 : ℤ) ^ (p + 1) • (shiftFunctor D (-((p + 1 : ℕ) + q)) ⋙ G).map (l (p + 1)) ≫
          (iteratedDesuspension ι G q (p + 1)).hom.app (X _⦋p + 1⦌) ≫
            (shiftFunctor D (-q) ⋙ G).map (X.δ 0) := by
      refine (congrArg (· ≫ _) ((congrArg _ (hd p)).trans (Functor.map_zsmul _))).trans ?_
      rw [Preadditive.zsmul_comp, Functor.map_comp, Category.assoc]
      exact congrArg (fun z ↦ (-1 : ℤ) ^ (p + 1) • (_ ≫ z)) h₃
    refine Eq.trans ?_ h₄
    exact (congrArg (_ ≫ ·) ((reassoc_of% h₁) _).symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Functor.map_comp _ (d p) (T.map (l p))).symm))
  have h₃ := m.d_i_f p
  have := m.mono_i_f p
  refine (cancel_mono (m.i.f p)).1 ?_
  rw [Category.assoc, Category.assoc, Category.assoc, hΘ', h₃, reassoc_of% (hΘ' (p + 1)), sign_succ,
    Preadditive.comp_zsmul, Preadditive.comp_zsmul, h₂, smul_smul, Preadditive.zsmul_comp,
    Category.assoc]
  rfl

end HigherAlgebra.Homology
