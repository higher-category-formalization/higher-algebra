module

public import Mathlib.CategoryTheory.Abelian.Projective.Basic
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Dimension shifting

Let `A` be an abelian category with enough projective objects, and let `E` and `D` be functors from
`A` to an abelian category `B`. We say that `E` is a dimension shift of `D` if there are natural
connecting maps `E X₃ ⟶ D X₁` for the short exact sequences `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with `X₂`
projective, and if they identify `E X₃` with the kernel of `D X₁ ⟶ D X₂`. For example, the left
derived functor `Lₙ₊₁ f` is a dimension shift of `Lₙ f`.

We prove that `D` determines `E` up to isomorphism. Hence a sequence of functors that starts with
`f`, and in which each functor is a dimension shift of the one before, is unique up to isomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace HigherAlgebra.Homology

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]

/-- Natural connecting maps `E X₃ ⟶ D X₁` for the short exact sequences with projective middle term
that identify `E X₃` with the kernel of `D X₁ ⟶ D X₂`. -/
structure DimensionShift (E D : A ⥤ B) where
  /-- The connecting map. -/
  δ (S : ShortComplex A) (hS : S.ShortExact) (hp : Projective S.X₂) : E.obj S.X₃ ⟶ D.obj S.X₁
  /-- The connecting maps are natural. -/
  naturality {S S' : ShortComplex A} (hS : S.ShortExact) (hp : Projective S.X₂)
    (hS' : S'.ShortExact) (hp' : Projective S'.X₂) (φ : S ⟶ S') :
      E.map φ.τ₃ ≫ δ S' hS' hp' = δ S hS hp ≫ D.map φ.τ₁
  /-- The connecting map is a monomorphism. -/
  mono (S : ShortComplex A) (hS : S.ShortExact) (hp : Projective S.X₂) : Mono (δ S hS hp)
  /-- The connecting map becomes zero in `D X₂`. -/
  comp_eq_zero (S : ShortComplex A) (hS : S.ShortExact) (hp : Projective S.X₂) :
    δ S hS hp ≫ D.map S.f = 0
  /-- The image of the connecting map is the kernel of `D X₁ ⟶ D X₂`. -/
  exact (S : ShortComplex A) (hS : S.ShortExact) (hp : Projective S.X₂) :
    (ShortComplex.mk _ _ (comp_eq_zero S hS hp)).Exact

/-- A dimension shift of `D` is a dimension shift of each functor that is isomorphic to `D`. -/
def DimensionShift.ofIso {E D D' : A ⥤ B} (c : DimensionShift E D) (i : D ≅ D') :
    DimensionShift E D' where
  δ S hS hp := c.δ S hS hp ≫ i.hom.app S.X₁
  naturality hS hp hS' hp' φ := by
    rw [← Category.assoc, c.naturality hS hp hS' hp' φ, Category.assoc, i.hom.naturality,
      Category.assoc]
  mono S hS hp := by
    have := c.mono S hS hp
    exact mono_comp _ _
  comp_eq_zero S hS hp := by
    rw [Category.assoc, ← i.hom.naturality, ← Category.assoc, c.comp_eq_zero, zero_comp]
  exact S hS hp := by
    refine (ShortComplex.exact_iff_of_iso ?_).1 (c.exact S hS hp)
    exact ShortComplex.isoMk (Iso.refl _) (i.app _) (i.app _) (Category.id_comp _)
      (i.hom.naturality _).symm

/-- Natural isomorphisms `E X₃ ⟶ D X₁` give a dimension shift if `D` is zero on projective
objects. -/
def DimensionShift.ofIsIso {E D : A ⥤ B}
    (δ : ∀ S : ShortComplex A, S.ShortExact → Projective S.X₂ → (E.obj S.X₃ ⟶ D.obj S.X₁))
    (naturality : ∀ {S S' : ShortComplex A} (hS : S.ShortExact) (hp : Projective S.X₂)
      (hS' : S'.ShortExact) (hp' : Projective S'.X₂) (φ : S ⟶ S'),
        E.map φ.τ₃ ≫ δ S' hS' hp' = δ S hS hp ≫ D.map φ.τ₁)
    (isIso : ∀ S hS hp, IsIso (δ S hS hp)) (isZero : ∀ X, Projective X → IsZero (D.obj X)) :
    DimensionShift E D where
  δ := δ
  naturality := naturality
  mono S hS hp := (isIso S hS hp).mono_of_iso
  comp_eq_zero S hS hp := (isZero _ hp).eq_of_tgt _ _
  exact S hS hp := by
    have := isIso S hS hp
    exact (ShortComplex.exact_iff_epi _ ((isZero _ hp).eq_of_tgt _ _)).2 this.epi_of_iso

variable [EnoughProjectives A]

private theorem shortExact_kernel (a : A) :
    (ShortComplex.kernelSequence (Projective.π a)).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  epi_g := inferInstanceAs (Epi (Projective.π a))

private theorem exists_kernel_map {a b : A} (u : a ⟶ b) :
    ∃ φ : ShortComplex.kernelSequence (Projective.π a) ⟶
      ShortComplex.kernelSequence (Projective.π b), φ.τ₃ = u := by
  have h := Projective.factorThru_comp (Projective.π a ≫ u) (Projective.π b)
  exact ⟨.mk (kernel.map _ _ _ u h.symm) _ u (kernel.lift_ι _ _ _) h, rfl⟩

/-- Dimension shifts of isomorphic functors are isomorphic. -/
private theorem DimensionShift.nonempty_iso {E E' D D' : A ⥤ B} (c : DimensionShift E D)
    (c' : DimensionShift E' D') (i : D ≅ D') : Nonempty (E ≅ E') := by
  have hp (a : A) : Projective (ShortComplex.kernelSequence (Projective.π a)).X₂ :=
    inferInstanceAs (Projective (Projective.over a))
  have key (a : A) : ∃ j : E.obj (ShortComplex.kernelSequence (Projective.π a)).X₃ ≅
      E'.obj (ShortComplex.kernelSequence (Projective.π a)).X₃,
      j.hom ≫ c'.δ _ (shortExact_kernel a) (hp a) =
        c.δ _ (shortExact_kernel a) (hp a) ≫ i.hom.app _ := by
    let S := ShortComplex.kernelSequence (Projective.π a)
    have := c.mono _ (shortExact_kernel a) (hp a)
    have := c'.mono _ (shortExact_kernel a) (hp a)
    let t : parallelPair (D.map S.f) 0 ≅ parallelPair (D'.map S.f) 0 :=
      parallelPair.ext (i.app _) (i.app _) (i.hom.naturality _) (by simp)
    have h := (c.exact _ (shortExact_kernel a) (hp a)).fIsKernel
    have h' := (c'.exact _ (shortExact_kernel a) (hp a)).fIsKernel
    exact ⟨IsLimit.conePointsIsoOfNatIso h h' t,
      IsLimit.conePointsIsoOfNatIso_hom_comp h h' t .zero⟩
  choose j hj using key
  refine ⟨NatIso.ofComponents j fun {a b} u ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := exists_kernel_map u
  change E.map φ.τ₃ ≫ (j b).hom = (j a).hom ≫ E'.map φ.τ₃
  have := c'.mono _ (shortExact_kernel b) (hp b)
  have n := c.naturality (shortExact_kernel a) (hp a) (shortExact_kernel b) (hp b) φ
  have n' := c'.naturality (shortExact_kernel a) (hp a) (shortExact_kernel b) (hp b) φ
  rw [← cancel_mono (c'.δ _ (shortExact_kernel b) (hp b)), Category.assoc, Category.assoc,
    hj b, n', reassoc_of% n, reassoc_of% (hj a)]
  simp

/-- A sequence of functors that starts with `f`, and in which each functor is a dimension shift of
the one before, is unique up to isomorphism. -/
theorem nonempty_iso_of_dimensionShift {f : A ⥤ B} {G G' : ℕ → A ⥤ B} (h₀ : Nonempty (G 0 ≅ f))
    (h : ∀ n, Nonempty (DimensionShift (G (n + 1)) (G n))) (h₀' : Nonempty (G' 0 ≅ f))
    (h' : ∀ n, Nonempty (DimensionShift (G' (n + 1)) (G' n))) (n : ℕ) : Nonempty (G n ≅ G' n) := by
  induction n with
  | zero => exact ⟨h₀.some ≪≫ h₀'.some.symm⟩
  | succ n ih => exact (h n).some.nonempty_iso (h' n).some ih.some

end HigherAlgebra.Homology
