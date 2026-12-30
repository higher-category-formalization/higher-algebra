module

public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import HigherAlgebra.DoldKan.FullyFaithful
import Mathlib.AlgebraicTopology.DoldKan.NCompGamma

/-!
# The Dold–Kan correspondence when split monomorphisms have cokernels

Let `A` be an additive category in which every split monomorphism has a cokernel. We prove that the
functor `Γ₀` from chain complexes in degrees `≥ 0` to simplicial objects of `A` is an equivalence
(`isEquivalence_gamma_of_hasCokernel`). We do not assume that all idempotents of `A` split.

By `full_and_faithful_gamma` it remains to find a chain complex for a simplicial object `X`. It
exists if the idempotent `PInfty` of the alternating face map complex splits in every degree. In a
fixed degree, `PInfty` is the last term of a finite sequence of idempotents `P 0 = 𝟙, P 1, …`. The
difference `P q - P (q + 1)` is the composite of a face map and a degeneracy map, restricted to the
images of `P q` in two successive degrees. So it splits if `P q` splits, and its image is a direct
summand of the image of `P q`. The complement of this summand is the image of `P (q + 1)`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open CategoryTheory.Idempotents
open scoped Simplicial DoldKan

universe v u

namespace HigherAlgebra.DoldKan

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The idempotent `e` splits. -/
private def Splits {X : A} (e : X ⟶ X) : Prop :=
  ∃ (B : A) (r : X ⟶ B) (i : B ⟶ X), r ≫ i = e ∧ i ≫ r = 𝟙 B

omit [Preadditive A] in
private theorem Splits.transfer {X Y : A} {e : X ⟶ X} {p : Y ⟶ Y} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : f ≫ g = e) (h₂ : g ≫ f = p) (he : e ≫ e = e) (hp : Splits p) : Splits e := by
  obtain ⟨B, r, i, h₃, h₄⟩ := hp
  refine ⟨B, f ≫ r, i ≫ g, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% h₃, ← h₂, Category.assoc, h₁, ← Category.assoc, h₁, he]
  · rw [Category.assoc, reassoc_of% h₂, ← h₃, Category.assoc, h₄, Category.comp_id, h₄]

/-- If the split monomorphism `s` has a cokernel, the idempotent `𝟙 - t ≫ s` splits. -/
private theorem splits_id_sub {X Y : A} (s : X ⟶ Y) (t : Y ⟶ X) (h : s ≫ t = 𝟙 X)
    [HasCokernel s] : Splits (𝟙 Y - t ≫ s) := by
  have w : s ≫ (𝟙 Y - t ≫ s) = 0 := by simp [reassoc_of% h]
  refine ⟨cokernel s, cokernel.π s, cokernel.desc s _ w, cokernel.π_desc _ _ _, ?_⟩
  rw [← cancel_epi (cokernel.π s)]
  simp

private theorem Splits.sub (hA : ∀ {X Y : A} (s : X ⟶ Y) [IsSplitMono s], HasCokernel s)
    {X : A} {p e : X ⟶ X} (hp : Splits p) (he : Splits e) (h₁ : e ≫ p = e) (h₂ : p ≫ e = e) :
    Splits (p - e) := by
  obtain ⟨Z, r, i, a₁, a₂⟩ := hp
  obtain ⟨B, r', i', b₁, b₂⟩ := he
  have hi : i' ≫ p = i' := by
    rw [← Category.id_comp (i' ≫ p), ← b₂, Category.assoc, reassoc_of% b₁, h₁, ← b₁,
      reassoc_of% b₂]
  have hst : (i' ≫ r) ≫ i ≫ r' = 𝟙 B := by
    rw [Category.assoc, reassoc_of% a₁, reassoc_of% hi, b₂]
  have : IsSplitMono (i' ≫ r) := ⟨⟨⟨_, hst⟩⟩⟩
  have := hA (i' ≫ r)
  obtain ⟨D, k, j, c₁, c₂⟩ := splits_id_sub _ _ hst
  refine ⟨D, r ≫ k, j ≫ i, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% c₁]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc, a₁]
    rw [reassoc_of% b₁, reassoc_of% a₁, h₁, h₂]
  · rw [Category.assoc, reassoc_of% a₂, c₂]

variable (X : SimplicialObject A)

private theorem splits_P (hA : ∀ {X Y : A} (s : X ⟶ Y) [IsSplitMono s], HasCokernel s)
    (q n : ℕ) : Splits ((P q).f n : X _⦋n⦌ ⟶ X _⦋n⦌) := by
  induction q generalizing n with
  | zero => exact ⟨_, 𝟙 _, 𝟙 _, Category.comp_id _, Category.comp_id _⟩
  | succ q ih =>
  cases n with
  | zero => exact ⟨_, 𝟙 _, 𝟙 _, by rw [Category.comp_id, P_f_0_eq], Category.comp_id _⟩
  | succ n =>
  have v := HigherFacesVanish.of_P (X := X) q n
  have hP : (P (q + 1) : K[X] ⟶ K[X]).f (n + 1) =
      (P q).f (n + 1) + (P q).f (n + 1) ≫ (Hσ q).f (n + 1) := by
    rw [P_succ, HomologicalComplex.comp_f, HomologicalComplex.add_f_apply,
      HomologicalComplex.id_f, Preadditive.comp_add, Category.comp_id]
  by_cases hq : n < q
  · rw [hP, v.comp_Hσ_eq_zero hq, add_zero]
    exact ih _
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hq)
  -- the difference `P q - P (q + 1)` is a face map followed by a degeneracy map
  have he : (P q : K[X] ⟶ K[X]).f (n + 1) ≫ X.δ ⟨a + 1, by omega⟩ ≫ X.σ ⟨a, by omega⟩ =
      (P q).f (n + 1) - (P (q + 1)).f (n + 1) := by
    rw [hP, v.comp_Hσ_eq ha]
    abel
  have h₁ : (P (q + 1) : K[X] ⟶ K[X]).f (n + 1) ≫ (P q).f (n + 1) = (P (q + 1)).f (n + 1) :=
    (HigherFacesVanish.of_P (q + 1) n).of_succ.comp_P_eq_self
  have h₂ : (P q : K[X] ⟶ K[X]).f (n + 1) ≫ (P (q + 1)).f (n + 1) = (P (q + 1)).f (n + 1) := by
    rw [hP, Preadditive.comp_add, P_f_idem, ← Category.assoc, P_f_idem]
  -- the face map and the degeneracy map preserve the images of `P q`
  have hδ : ((P q : K[X] ⟶ K[X]).f (n + 1) ≫ X.δ ⟨a + 1, by omega⟩) ≫ (P q).f n =
      (P q).f (n + 1) ≫ X.δ ⟨a + 1, by omega⟩ := by
    cases n with
    | zero =>
      rw [P_f_0_eq]
      exact Category.comp_id _
    | succ m =>
    refine HigherFacesVanish.comp_P_eq_self fun j hj ↦ ?_
    have h := X.δ_comp_δ (i := (⟨a + 1, by omega⟩ : Fin (m + 2))) (j := j.succ)
      (Fin.le_def.2 (by simp; omega))
    rw [Category.assoc]
    refine (congrArg ((P q).f (m + 1 + 1) ≫ ·) h.symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (v j.succ (by simp; omega))).trans zero_comp)
  have hσ : ((P q : K[X] ⟶ K[X]).f n ≫ X.σ ⟨a, by omega⟩) ≫ (P q).f (n + 1) =
      (P q).f n ≫ X.σ ⟨a, by omega⟩ := by
    refine HigherFacesVanish.comp_P_eq_self fun j hj ↦ ?_
    cases n with
    | zero => exact absurd j.2 (by omega)
    | succ m =>
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (i := j) (by rintro rfl; simp at hj; omega)
    have h := X.δ_comp_σ_of_gt (i := j.succ) (j := (⟨a, by simp at hj; omega⟩ : Fin (m + 1)))
      (Fin.lt_def.2 (by simp at hj ⊢; omega))
    rw [Category.assoc]
    refine (congrArg ((P q).f (m + 1) ≫ ·) h).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (HigherFacesVanish.of_P q m j (by simp at hj; omega))).trans zero_comp)
  have h : (P (q + 1) : K[X] ⟶ K[X]).f (n + 1) =
      (P q).f (n + 1) - ((P q).f (n + 1) - (P (q + 1)).f (n + 1)) := (sub_sub_cancel _ _).symm
  rw [h]
  refine .sub hA (ih _) (.transfer ((P q).f (n + 1) ≫ X.δ ⟨a + 1, by omega⟩)
    ((P q).f n ≫ X.σ ⟨a, by omega⟩) ?_ ?_ ?_ (ih n)) ?_ ?_
  · rw [← Category.assoc, hδ, Category.assoc, he]
  · rw [← Category.assoc, hσ, Category.assoc]
    exact (congrArg ((P q).f n ≫ ·) (X.δ_comp_σ_succ (i := (⟨a, by omega⟩ : Fin (n + 1))))).trans
      (Category.comp_id _)
  · simp only [Preadditive.sub_comp, Preadditive.comp_sub, P_f_idem, h₁, h₂, sub_self, sub_zero]
  · rw [Preadditive.sub_comp, P_f_idem, h₁]
  · rw [Preadditive.comp_sub, P_f_idem, h₂]

/-- If every split monomorphism of an additive category has a cokernel, then `Γ₀` is an equivalence
from the chain complexes in degrees `≥ 0` to the simplicial objects. -/
theorem isEquivalence_gamma_of_hasCokernel [HasFiniteCoproducts A]
    (hA : ∀ {X Y : A} (s : X ⟶ Y) [IsSplitMono s], HasCokernel s) :
    (Γ₀ : ChainComplex A ℕ ⥤ SimplicialObject A).IsEquivalence := by
  obtain ⟨hf, hf'⟩ := full_and_faithful_gamma A
  refine { essSurj := ⟨fun X ↦ ?_⟩ }
  choose B r i h₁ h₂ using fun n ↦ splits_P X hA n n
  replace h₁ (n) : r n ≫ i n = (PInfty : K[X] ⟶ _).f n := by rw [h₁, PInfty_f]
  have hr (n) : (PInfty : K[X] ⟶ _).f n ≫ r n = r n := by
    rw [← h₁, Category.assoc, h₂, Category.comp_id]
  have hi (n) : i n ≫ (PInfty : K[X] ⟶ _).f n = i n := by rw [← h₁, reassoc_of% h₂]
  have hd (a b) : (PInfty : K[X] ⟶ _).f a ≫ K[X].d a b = K[X].d a b ≫ PInfty.f b :=
    PInfty.comm a b
  -- the images of `PInfty` form a chain complex
  let K : ChainComplex A ℕ :=
    { X := B
      d m n := i m ≫ K[X].d m n ≫ r n
      shape m n h := by rw [K[X].shape _ _ h, zero_comp, comp_zero]
      d_comp_d' a b c _ _ := by
        simp only [Category.assoc]
        rw [reassoc_of% h₁ b, reassoc_of% hd b c, hr, K[X].d_comp_d_assoc, zero_comp, comp_zero] }
  let f : K[X] ⟶ K :=
    { f := r
      comm' a b _ := by
        change r a ≫ i a ≫ K[X].d a b ≫ r b = K[X].d a b ≫ r b
        rw [reassoc_of% h₁ a, reassoc_of% hd a b, hr] }
  let g : K ⟶ K[X] :=
    { f := i
      comm' a b _ := by
        change i a ≫ K[X].d a b = (i a ≫ K[X].d a b ≫ r b) ≫ i b
        rw [Category.assoc, Category.assoc, h₁, ← hd, reassoc_of% hi a] }
  have hPf : PInfty ≫ f = f := HomologicalComplex.hom_ext _ _ hr
  have hgP : g ≫ PInfty = g := HomologicalComplex.hom_ext _ _ hi
  let e : N₁.obj X ≅ (toKaroubi (ChainComplex A ℕ)).obj K :=
    { hom := ⟨f, by change PInfty ≫ f ≫ 𝟙 K = f; rw [Category.comp_id, hPf]⟩
      inv := ⟨g, by change 𝟙 K ≫ g ≫ PInfty = g; rw [Category.id_comp, hgP]⟩
      hom_inv_id := by apply Karoubi.Hom.ext; exact HomologicalComplex.hom_ext _ _ h₁
      inv_hom_id := by apply Karoubi.Hom.ext; exact HomologicalComplex.hom_ext _ _ h₂ }
  exact ⟨K, ⟨(toKaroubi (SimplicialObject A)).preimageIso
    ((((functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app Γ₀).app K).symm ≪≫
      Γ₂.mapIso e.symm ≪≫ (Γ₂N₁.app X).symm)⟩⟩

end HigherAlgebra.DoldKan
