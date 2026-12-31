module

public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.Triangulated
import HigherAlgebra.Triangulated.HeartShortExact
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Homological functors on the heart of a t-structure

Let `K : D ⥤ B` be a homological functor from a triangulated category with a t-structure to an
abelian category, and let `ι : A ⥤ D` be a fully faithful additive functor from an abelian category
whose essential image is the heart. We assume that `K` vanishes in degrees below zero. Then the
functor `ι ⋙ K` is right exact.

We compare the left exactness of `ι ⋙ K` with the vanishing of `K` on the shifts `(ι a)[n]` for
`n < 0`. If `K` vanishes on them, then `ι ⋙ K` is left exact, and `K` vanishes on `X[n]` for all
`n < 0` and all bounded `X` in nonnegative degrees. Conversely, let `ι ⋙ K` be left exact and let
`K` vanish on the shifts for projective objects `a`. If `A` has enough projectives, then `K`
vanishes on the shifts for all `a`. The proof is by dimension shifting along the short exact
sequences that start a projective resolution.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HigherAlgebra.Triangulated

private theorem isZero_shift_add {D B : Type*} [Category* D] [HasShift D ℤ] [Category* B]
    {K : D ⥤ B} {X : D} {m n k : ℤ} (h : m + n = k) :
    IsZero (K.obj (X⟦k⟧)) ↔ IsZero (K.obj ((X⟦m⟧)⟦n⟧)) :=
  (K.mapIso ((shiftFunctorAdd' D m n k h).app X)).isZero_iff

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {t : Triangulated.TStructure D}
  {A B : Type*} [Category* A] [Category* B] [Abelian B] {ι : A ⥤ D} {K : D ⥤ B} [K.IsHomological]

/-- If a homological functor vanishes on the outer objects of a triangle, it vanishes on the middle
object. -/
private theorem isZero_obj₂ {T : Triangle D} (hT : T ∈ distTriang D) (h₁ : IsZero (K.obj T.obj₁))
    (h₃ : IsZero (K.obj T.obj₃)) : IsZero (K.obj T.obj₂) :=
  (K.map_distinguished_exact T hT).isZero_of_both_zeros (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

private theorem isZero_shift_obj₂ {T : Triangle D} (hT : T ∈ distTriang D) (n : ℤ)
    (h₁ : IsZero (K.obj (T.obj₁⟦n⟧))) (h₃ : IsZero (K.obj (T.obj₃⟦n⟧))) :
    IsZero (K.obj (T.obj₂⟦n⟧)) :=
  isZero_obj₂ (Triangle.shift_distinguished T hT n) h₁ h₃

/-- Suppose that `K` vanishes on `X[n]` for every object `X` in the image of the heart and every
`n < 0`. Then it vanishes on `X[n]` for all `n < 0` and all bounded objects `X` in nonnegative
degrees. -/
theorem isZero_shift_of_isGE_of_isLE (hι : ι.essImage = t.heart)
    (h : ∀ (a : A) (n : ℤ), n < 0 → IsZero (K.obj ((ι.obj a)⟦n⟧))) (X : D) [t.IsGE X 0] {m : ℤ}
    [t.IsLE X m] {n : ℤ} (hn : n < 0) : IsZero (K.obj (X⟦n⟧)) := by
  obtain hm | hm := lt_or_ge m 0
  · exact (shiftFunctor D n ⋙ K).map_isZero (t.isZero X m 0)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  induction m generalizing X with
  | zero =>
    obtain ⟨a, ⟨e⟩⟩ := show ι.essImage X from
      hι ▸ (t.mem_heart_iff X).2 ⟨inferInstanceAs (t.IsLE X (0 : ℕ)), inferInstance⟩
    exact (h a n hn).of_iso ((shiftFunctor D n ⋙ K).mapIso e.symm)
  | succ m ih =>
    obtain ⟨Y, Z, hY, hZ, f, g, δ, hT⟩ := t.exists_triangle X m (m + 1) rfl
    have : t.IsLE Y m := ⟨hY⟩
    have : t.IsGE Z (m + 1) := ⟨hZ⟩
    have hX : t.IsLE X (m + 1) := inferInstanceAs (t.IsLE X (m + 1 : ℕ))
    have := t.isGE_shift Z (m + 1) (-1) (m + 2)
    have := t.isLE_shift Y m 1 (m - 1)
    have : t.IsGE Y 0 := t.isGE₂ _ (inv_rot_of_distTriang _ hT) 0
      (t.isGE_of_ge (Z⟦(-1 : ℤ)⟧) 0 (m + 2)) ‹_›
    have : t.IsLE Z (m + 1) := t.isLE₂ _ (rot_of_distTriang _ hT) (m + 1) hX
      (t.isLE_of_le (Y⟦(1 : ℤ)⟧) (m - 1) (m + 1))
    refine isZero_shift_obj₂ hT n (ih Y (by lia)) ?_
    obtain ⟨a, ⟨e⟩⟩ := show ι.essImage (Z⟦(m + 1 : ℤ)⟧) from hι ▸ (t.mem_heart_iff _).2
      ⟨t.isLE_shift Z (m + 1) (m + 1) 0, t.isGE_shift Z (m + 1) (m + 1) 0⟩
    exact (isZero_shift_add (K := K) (show (m + 1 : ℤ) + (n - (m + 1)) = n by lia)).2
      ((h a (n - (m + 1)) (by lia)).of_iso ((shiftFunctor D _ ⋙ K).mapIso e.symm))

variable [IsTriangulated D] [Abelian A] [ι.Full] [ι.Faithful] [ι.Additive]

/-- Let `K` vanish on the objects in degrees at most `-1`. Then its restriction to the heart is
right exact. -/
theorem preservesFiniteColimits_comp_of_isHomological (hι : ι.essImage = t.heart)
    (h : ∀ X, t.le (-1) X → IsZero (K.obj X)) : PreservesFiniteColimits (ι ⋙ K) := by
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS ↦ ?_
  obtain ⟨δ, hT⟩ := exists_distinguished_of_shortExact hι hS
  refine ⟨K.map_distinguished_exact _ hT, ?_⟩
  exact (K.map_distinguished_exact _ (rot_of_distTriang _ hT)).epi_f
    ((h _ (t.le_shift 0 1 (-1) (by lia) _ (hι.le _ (ι.obj_mem_essImage _)).1)).eq_of_tgt _ _)

private theorem mono_map (hι : ι.essImage = t.heart) {S : ShortComplex A} (hS : S.ShortExact)
    (h : IsZero (K.obj ((ι.obj S.X₃)⟦(-1 : ℤ)⟧))) : Mono (K.map (ι.map S.f)) := by
  obtain ⟨δ, hT⟩ := exists_distinguished_of_shortExact hι hS
  exact (K.map_distinguished_exact _ (inv_rot_of_distTriang _ hT)).mono_g (h.eq_of_src _ _)

/-- Let `K` vanish on the shifts by `-1` of the objects of the heart. Then its restriction to the
heart is left exact. -/
theorem preservesFiniteLimits_comp_of_isHomological (hι : ι.essImage = t.heart)
    (h : ∀ a, IsZero (K.obj ((ι.obj a)⟦(-1 : ℤ)⟧))) : PreservesFiniteLimits (ι ⋙ K) := by
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun S hS ↦ ?_
  obtain ⟨δ, hT⟩ := exists_distinguished_of_shortExact hι hS
  exact ⟨K.map_distinguished_exact _ hT, mono_map hι hS (h _)⟩

/-- Let `A` have enough projectives, and let the restriction of `K` to the heart be left exact. If
`K` vanishes on the shifts `(ι P)[n]` with `n < 0` for the projective objects `P`, then it vanishes
on the shifts `(ι a)[n]` with `n < 0` for all objects `a`. -/
theorem isZero_shift_of_preservesFiniteLimits [EnoughProjectives A] (hι : ι.essImage = t.heart)
    [PreservesFiniteLimits (ι ⋙ K)]
    (hP : ∀ (P : A) (n : ℤ), Projective P → n < 0 → IsZero (K.obj ((ι.obj P)⟦n⟧)))
    (a : A) {n : ℤ} (hn : n < 0) : IsZero (K.obj ((ι.obj a)⟦n⟧)) := by
  have key (a : A) : ∃ (S : ShortComplex A) (T : Triangle D), Projective S.X₂ ∧ S.ShortExact ∧
      T ∈ distTriang D ∧ T.obj₁ = (ι.obj S.X₂)⟦(-1 : ℤ)⟧ ∧ T.obj₂ = (ι.obj a)⟦(-1 : ℤ)⟧ ∧
        T.obj₃ = ι.obj S.X₁ ∧ K.map T.mor₂ = 0 := by
    let S := ShortComplex.mk (kernel.ι (Projective.π a)) (Projective.π a) (kernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel _ }
    obtain ⟨δ, hT⟩ := exists_distinguished_of_shortExact hι hS
    have hT' := inv_rot_of_distTriang _ hT
    have : Mono (K.map (ι.map S.f)) :=
      ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).1 ‹_› S hS).2
    exact ⟨S, _, inferInstanceAs (Projective (Projective.over a)), hS, inv_rot_of_distTriang _ hT',
      rfl, rfl, rfl, zero_of_comp_mono (K.map (ι.map S.f))
        ((shortComplexOfDistTriangle _ hT').map K).zero⟩
  suffices H : ∀ m : ℕ, IsZero (K.obj ((ι.obj a)⟦(-1 - m : ℤ)⟧)) by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - n by lia)
    rw [show n = -1 - m by lia]
    exact H m
  intro m
  induction m generalizing a with
  | zero =>
    obtain ⟨S, T, hS₂, hS, hT, h₁, h₂, h₃, h₀⟩ := key a
    have : Mono (K.map T.mor₂) := (K.map_distinguished_exact _ hT).mono_g
      ((h₁ ▸ hP _ _ hS₂ (by lia) : IsZero (K.obj T.obj₁)).eq_of_src _ _)
    have h := IsZero.of_mono_eq_zero _ h₀
    rw [h₂] at h
    simpa using h
  | succ m ih =>
    obtain ⟨S, T, hS₂, hS, hT, h₁, h₂, h₃, h₀⟩ := key a
    have h := isZero_shift_obj₂ (K := K) hT (-1 - m)
      (by rw [h₁]; exact (isZero_shift_add rfl).1 (hP _ _ hS₂ (by lia))) (by rw [h₃]; exact ih _)
    rw [h₂] at h
    exact (isZero_shift_add (by push_cast; ring)).2 h

section Detection

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {s : Triangulated.TStructure C}
  {H : C ⥤ B} [H.IsHomological]

/-- Let `s` be a t-structure for which only zero objects lie in all degrees at most `n`. Let `H` be
a homological functor which vanishes in all nonzero degrees and which detects the zero objects of
the heart. Then an object `X` lies in nonnegative degrees if and only if `H` vanishes on `X[n]` for
all `n < 0`. -/
theorem ge_zero_iff_isZero_shift (hs : ∀ X, (∀ n, s.le n X) → IsZero X)
    (h₁ : ∀ X, s.le (-1) X → IsZero (H.obj X)) (h₂ : ∀ X, s.ge 1 X → IsZero (H.obj X))
    (h₀ : ∀ X, s.heart X → IsZero (H.obj X) → IsZero X) (X : C) :
    s.ge 0 X ↔ ∀ n : ℤ, n < 0 → IsZero (H.obj (X⟦n⟧)) := by
  refine ⟨fun hX n hn ↦ h₂ _ (s.ge_antitone (show 1 ≤ -n by lia) _
    (s.ge_shift 0 n (-n) (by lia) _ hX)), fun h ↦ ?_⟩
  -- An object in degrees at most zero on which `H` vanishes lies in degrees at most `-1`.
  have key (Y : C) (hY : s.le 0 Y) (hY' : IsZero (H.obj Y)) : s.le (-1) Y := by
    obtain ⟨A, Z, hA, hZ, f, g, δ, hT⟩ := s.exists_triangle Y (-1) 0 (by lia)
    have hA' := s.le_shift (-1) 1 (-2) (by lia) _ hA
    have : s.IsLE Z 0 := s.isLE₂ _ (rot_of_distTriang _ hT) 0 ⟨hY⟩
      ⟨s.le_monotone (by lia) _ hA'⟩
    have hZ₀ : IsZero Z := h₀ Z ⟨this.le, hZ⟩ (isZero_obj₂ (rot_of_distTriang _ hT) hY'
      (h₁ _ (s.le_monotone (by lia) _ hA')))
    have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ₀
    exact (s.le (-1)).prop_of_iso (asIso f) hA
  obtain ⟨A, Z, hA, hZ, f, g, δ, hT⟩ := s.exists_triangle X (-1) 0 (by lia)
  have hA' (n : ℕ) : s.le (-1 - n) A := by
    induction n with
    | zero => simpa using hA
    | succ n ih =>
      have h₃ := s.ge_shift 0 (-1) 1 (by lia) _ hZ
      have h₄ := key (A⟦(-1 - n : ℤ)⟧) (s.le_shift _ _ 0 (by lia) _ ih)
        (isZero_shift_obj₂ (inv_rot_of_distTriang _ hT) _
          (h₂ _ (s.ge_antitone (show (1 : ℤ) ≤ n + 2 by lia) _ (s.ge_shift 1 _ _ (by lia) _ h₃)))
          (h _ (by lia)))
      have : s.IsLE (A⟦(-1 - n : ℤ)⟧) (-1) := ⟨h₄⟩
      exact (s.isLE_of_shift A (-1 - (n + 1 : ℕ)) (-1 - n) (-1)).le
  have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hT).1 (hs A fun n ↦
    s.le_monotone (by lia) _ (hA' n.natAbs))
  exact (s.ge 0).prop_of_iso (asIso g).symm hZ

/-- **Criterion for left t-exactness.** Let `G` be a functor from a triangulated category in which
every object lies in degrees at most `n` for some `n` to a triangulated category in which only zero
objects lie in degrees at most `n` for all `n`. Let `G` commute with the shifts of objects. Let `H`
be a homological functor on the target which vanishes in nonzero degrees and detects the zero
objects of the heart, and let `G ⋙ H` be homological. If the heart `A` of the source has enough
projectives and `G` sends them to nonnegative degrees, then the following are equivalent: `G` is
left t-exact, `G` sends the heart to nonnegative degrees, and the functor from `A` given by `G` and
`H` is left exact. -/
theorem leftTExact_tfae [EnoughProjectives A] (hι : ι.essImage = t.heart)
    (ht : ∀ X, ∃ n, t.le n X) (hs : ∀ X, (∀ n, s.le n X) → IsZero X)
    (h₁ : ∀ X, s.le (-1) X → IsZero (H.obj X)) (h₂ : ∀ X, s.ge 1 X → IsZero (H.obj X))
    (h₀ : ∀ X, s.heart X → IsZero (H.obj X) → IsZero X) (G : D ⥤ C) [(G ⋙ H).IsHomological]
    (hG : ∀ (X : D) (n : ℤ), Nonempty (G.obj (X⟦n⟧) ≅ (G.obj X)⟦n⟧))
    (hP : ∀ P, Projective P → s.ge 0 (G.obj (ι.obj P))) :
    [∀ X, t.ge 0 X → s.ge 0 (G.obj X), ∀ a, s.ge 0 (G.obj (ι.obj a)),
      PreservesFiniteLimits (ι ⋙ G ⋙ H)].TFAE := by
  have key (X : D) : s.ge 0 (G.obj X) ↔ ∀ n : ℤ, n < 0 → IsZero ((G ⋙ H).obj (X⟦n⟧)) :=
    (ge_zero_iff_isZero_shift hs h₁ h₂ h₀ _).trans (forall₂_congr fun n _ ↦
      (H.mapIso (hG X n).some).isZero_iff.symm)
  simp_rw [key] at hP ⊢
  tfae_have 1 → 2 := fun h a ↦ h _ (hι.le _ (ι.obj_mem_essImage a)).2
  tfae_have 2 → 3 := fun h ↦
    preservesFiniteLimits_comp_of_isHomological (K := G ⋙ H) hι fun a ↦ h a _ (by lia)
  tfae_have 3 → 1 := fun h X hX n hn ↦ by
    have : PreservesFiniteLimits (ι ⋙ G ⋙ H) := h
    obtain ⟨m, hm⟩ := ht X
    have : t.IsLE X m := ⟨hm⟩
    have : t.IsGE X 0 := ⟨hX⟩
    exact isZero_shift_of_isGE_of_isLE hι (fun a _ ↦ isZero_shift_of_preservesFiniteLimits hι
      (fun P n hP' ↦ hP P hP' n) a) X (m := m) hn
  tfae_finish

end Detection

end HigherAlgebra.Triangulated
