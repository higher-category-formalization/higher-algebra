module

public import HigherAlgebra.Homology.DimensionShifting
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Dimension shifting for homological functors

Let `J` be a fully faithful functor from an abelian category `A` to a pretriangulated category `D`
that sends short exact sequences to distinguished triangles. For example, `J` is the inclusion of
the heart of a t-structure. Let `E` and `G` be functors from `D` to an abelian category, where `E`
is homological and `G X` is isomorphic to `E (X⟦1⟧)`, naturally in `X`. If `E` vanishes on the
projective objects of `A`, then the restriction of `E` to `A` is a dimension shift of the
restriction of `G`. The connecting maps come from the third maps of the triangles.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HigherAlgebra.Homology

namespace HigherAlgebra.Triangulated

variable {A B D : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] [Category* D]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] (J : A ⥤ D) [J.Full] [J.Faithful]

/-- The third maps of the triangles of two short exact sequences commute with every map of short
exact sequences. -/
private theorem map_comp_eq_comp_shift_map {S S' : ShortComplex A} (hS : S.ShortExact) (φ : S ⟶ S')
    {k : J.obj S.X₃ ⟶ (J.obj S.X₁)⟦(1 : ℤ)⟧}
    (hk : Triangle.mk (J.map S.f) (J.map S.g) k ∈ distTriang D)
    {k' : J.obj S'.X₃ ⟶ (J.obj S'.X₁)⟦(1 : ℤ)⟧}
    (hk' : Triangle.mk (J.map S'.f) (J.map S'.g) k' ∈ distTriang D) :
    J.map φ.τ₃ ≫ k' = k ≫ (J.map φ.τ₁)⟦(1 : ℤ)⟧' := by
  obtain ⟨c, h₁, h₂⟩ := complete_distinguished_triangle_morphism _ _ hk hk' (J.map φ.τ₁)
    (J.map φ.τ₂) (by
      change J.map S.f ≫ J.map φ.τ₂ = J.map φ.τ₁ ≫ J.map S'.f
      rw [← J.map_comp, ← J.map_comp, φ.comm₁₂])
  obtain ⟨c, rfl⟩ := J.map_surjective c
  replace h₁ : J.map S.g ≫ J.map c = J.map φ.τ₂ ≫ J.map S'.g := h₁
  have := hS.epi_g
  obtain rfl : c = φ.τ₃ := by
    rw [← cancel_epi S.g, ← φ.comm₂₃]
    exact J.map_injective (by rw [J.map_comp, J.map_comp, h₁])
  exact h₂.symm

/-- Let `J` be a fully faithful functor from an abelian category to a pretriangulated category that
sends short exact sequences to distinguished triangles. Let `E` be a homological functor that
vanishes on the projective objects, and let `G` be the composite of the shift by one with `E`. Then
`J ⋙ E` is a dimension shift of `J ⋙ G`. -/
theorem nonempty_dimensionShift_comp
    (hJ : ∀ S : ShortComplex A, S.ShortExact →
      ∃ δ, Triangle.mk (J.map S.f) (J.map S.g) δ ∈ distTriang D)
    {E G : D ⥤ B} [E.IsHomological] (σ : shiftFunctor D (1 : ℤ) ⋙ E ≅ G)
    (hE : ∀ X, Projective X → IsZero (E.obj (J.obj X))) :
    Nonempty (DimensionShift (J ⋙ E) (J ⋙ G)) := by
  choose k hk using hJ
  have key (S : ShortComplex A) (hS : S.ShortExact) (hp : Projective S.X₂) :
      Mono (E.map (k S hS) ≫ σ.hom.app _) ∧
        ∃ w : (E.map (k S hS) ≫ σ.hom.app (J.obj S.X₁)) ≫ G.map (J.map S.f) = 0,
          (ShortComplex.mk _ _ w).Exact := by
    have h₁ := E.map_distinguished_exact _ (rot_of_distTriang _ (hk S hS))
    have h₂ := E.map_distinguished_exact _
      (rot_of_distTriang _ (rot_of_distTriang _ (hk S hS)))
    have : Mono (E.map (k S hS)) := h₁.mono_g ((hE _ hp).eq_of_src _ _)
    have h : σ.hom.app _ ≫ G.map (J.map S.f) =
        E.map (-(J.map S.f)⟦(1 : ℤ)⟧') ≫ (-σ.hom.app _) := by
      rw [E.map_neg, Preadditive.neg_comp_neg]
      exact (σ.hom.naturality (J.map S.f)).symm
    have w' : E.map (k S hS) ≫ E.map (-(J.map S.f)⟦(1 : ℤ)⟧') = 0 :=
      (E.map_comp _ _).symm.trans ((congrArg E.map (comp_distTriang_mor_zero₂₃ _
        (rot_of_distTriang _ (hk S hS)))).trans (E.map_zero _ _))
    have w : (E.map (k S hS) ≫ σ.hom.app (J.obj S.X₁)) ≫ G.map (J.map S.f) = 0 := by
      rw [Category.assoc, h, reassoc_of% w', zero_comp]
    refine ⟨mono_comp _ _, w, (ShortComplex.exact_iff_of_iso ?_).1 h₂⟩
    refine ShortComplex.isoMk (Iso.refl _) (σ.app _) (-(σ.app _)) (Category.id_comp _) h
  exact ⟨{
    δ S hS hp := E.map (k S hS) ≫ σ.hom.app _
    naturality {S S'} hS hp hS' hp' φ := by
      have h₁ := map_comp_eq_comp_shift_map J hS φ (hk S hS) (hk S' hS')
      have h₂ : E.map ((J.map φ.τ₁)⟦(1 : ℤ)⟧') ≫ σ.hom.app _ =
        σ.hom.app _ ≫ G.map (J.map φ.τ₁) := σ.hom.naturality (J.map φ.τ₁)
      change E.map (J.map φ.τ₃) ≫ E.map _ ≫ _ = (E.map _ ≫ _) ≫ G.map (J.map φ.τ₁)
      rw [← E.map_comp_assoc, h₁, E.map_comp_assoc, h₂, Category.assoc]
    mono S hS hp := (key S hS hp).1
    comp_eq_zero S hS hp := (key S hS hp).2.choose
    exact S hS hp := (key S hS hp).2.choose_spec }⟩

end HigherAlgebra.Triangulated
