module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Short exact sequences in the heart of a t-structure

Let `ι : A ⥤ D` be a fully faithful additive functor from an abelian category to a triangulated
category whose essential image is the heart of a t-structure. We show that `ι` sends every short
exact sequence to a distinguished triangle.

The third object of a triangle on a map between objects of the heart lies in degrees `-1` and `0`.
Its two truncations give the kernel and the cokernel of the map. If the map is an epimorphism, the
cokernel vanishes, and the triangle starts with the kernel.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HigherAlgebra.Triangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {t : Triangulated.TStructure D}
  {A : Type*} [Category* A] {ι : A ⥤ D}

/-- The values of `ι` lie in degree zero. -/
private theorem isLE_isGE (hι : ι.essImage = t.heart) (a : A) :
    t.IsLE (ι.obj a) 0 ∧ t.IsGE (ι.obj a) 0 :=
  (t.mem_heart_iff _).1 (hι ▸ ι.obj_mem_essImage a)

private theorem exists_iso (hι : ι.essImage = t.heart) (X : D) [t.IsLE X 0] [t.IsGE X 0] :
    ∃ a, Nonempty (ι.obj a ≅ X) :=
  show ι.essImage X from hι ▸ (t.mem_heart_iff X).2 ⟨inferInstance, inferInstance⟩

private theorem eq_zero_of_neg (hι : ι.essImage = t.heart) ⦃X Y : A⦄ ⦃n : ℤ⦄
    (f : ι.obj X ⟶ (ι.obj Y)⟦n⟧) (hn : n < 0) : f = 0 := by
  have := (isLE_isGE hι X).1
  have := (isLE_isGE hι Y).2
  have := t.isGE_shift (ι.obj Y) 0 n (-n)
  exact t.zero f 0 (-n)

/-- Every map in the heart has a kernel and a cokernel given by the truncations of its cone. -/
private theorem admissibleMorphism_eq_top [Preadditive A] (hι : ι.essImage = t.heart) :
    Triangulated.AbelianSubcategory.admissibleMorphism ι = ⊤ := by
  refine top_unique fun X₁ X₂ f _ X₃ f₂ f₃ hT ↦ ?_
  have := (isLE_isGE hι X₁).1
  have := (isLE_isGE hι X₁).2
  have := (isLE_isGE hι X₂).1
  have := (isLE_isGE hι X₂).2
  have a₁ := t.isLE_shift (ι.obj X₁) 0 1 (-1)
  have a₂ := t.isGE_shift (ι.obj X₁) 0 1 (-1)
  have b₁ : t.IsLE X₃ 0 := t.isLE₂ _ (rot_of_distTriang _ hT) 0 ‹_›
    (t.isLE_of_le ((ι.obj X₁)⟦(1 : ℤ)⟧) (-1) 0)
  have b₂ : t.IsGE X₃ (-1) := t.isGE₂ _ (rot_of_distTriang _ hT) (-1)
    (t.isGE_of_ge (ι.obj X₂) (-1) 0) a₂
  obtain ⟨K', Q', hK, hQ, α, β, γ, hT'⟩ := t.exists_triangle X₃ (-1) 0 (by lia)
  have : t.IsLE K' (-1) := ⟨hK⟩
  have : t.IsGE Q' 0 := ⟨hQ⟩
  have c₁ := t.isLE_shift K' (-1) 1 (-2)
  have c₂ := t.isGE_shift Q' 0 (-1) 1
  have d₁ : t.IsLE Q' 0 := t.isLE₂ _ (rot_of_distTriang _ hT') 0 b₁
    (t.isLE_of_le (K'⟦(1 : ℤ)⟧) (-2) 0)
  have d₂ : t.IsGE K' (-1) :=
    t.isGE₂ _ (inv_rot_of_distTriang _ hT') (-1) (t.isGE_of_ge (Q'⟦(-1 : ℤ)⟧) (-1) 1) b₂
  have := t.isLE_shift K' (-1) (-1) 0
  have := t.isGE_shift K' (-1) (-1) 0
  obtain ⟨Q, ⟨q⟩⟩ := exists_iso hι Q'
  obtain ⟨K, ⟨k⟩⟩ := exists_iso hι (K'⟦(-1 : ℤ)⟧)
  let e : (ι.obj K)⟦(1 : ℤ)⟧ ≅ K' :=
    (shiftFunctor D (1 : ℤ)).mapIso k ≪≫ (shiftEquiv D (1 : ℤ)).counitIso.app K'
  exact ⟨K, Q, e.hom ≫ α, β ≫ q.inv, q.hom ≫ γ ≫ e.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hT' _ (Triangle.isoMk _ _ e (Iso.refl _) q (by simp) (by simp)
      (by simp [← Functor.map_comp]))⟩

/-- Let `ι` be a fully faithful additive functor from an abelian category to a triangulated category
whose essential image is the heart of a t-structure. Then `ι` sends a short exact sequence to a
distinguished triangle. -/
theorem exists_distinguished_of_shortExact [IsTriangulated D] [Abelian A] [ι.Full] [ι.Faithful]
    [ι.Additive] (hι : ι.essImage = t.heart) {S : ShortComplex A} (hS : S.ShortExact) :
    ∃ δ, Triangle.mk (ι.map S.f) (ι.map S.g) δ ∈ distTriang D := by
  have := hS.epi_g
  obtain ⟨X, i, δ, hT⟩ := Triangulated.AbelianSubcategory.exists_distinguished_triangle_of_epi
    (eq_zero_of_neg hι) (admissibleMorphism_eq_top hι) S.g
  have l := Triangulated.AbelianSubcategory.isLimitKernelForkOfDistTriang (eq_zero_of_neg hι)
    i S.g δ hT
  let e := l.conePointUniqueUpToIso hS.fIsKernel
  have he : S.f = e.inv ≫ i := (Iso.eq_inv_comp e).2
    (l.conePointUniqueUpToIso_hom_comp hS.fIsKernel WalkingParallelPair.zero)
  exact ⟨δ ≫ (ι.map e.hom)⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (ι.mapIso e.symm) (Iso.refl _) (Iso.refl _)
      (by simp [he]) (by simp) (by simp [← Functor.map_comp]))⟩

end HigherAlgebra.Triangulated
