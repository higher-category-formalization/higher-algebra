module

public import HigherAlgebra.DGCategory.QuasiEquivalence

/-!
# Coherent homotopy equivalences

A coherent homotopy equivalence in a differential graded category consists of cycles `f` from `X`
to `Y` and `g` from `Y` to `X` of degree `0`, elements `h` and `h'` of degree `1` whose boundaries
are `g f - 1` and `f g - 1`, and an element of degree `2` whose boundary is `h' f - f h`.

Every homotopy equivalence `f` is part of a coherent homotopy equivalence. Fibrations lift coherent
homotopy equivalences with a given lift of the source. In this formulation the lifted data satisfy
equations, so they are a corepresentable functor.
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace HigherAlgebra.DGCat

open DGCategory

variable {k : Type u} [CommRing k]

/-- A homotopy equivalence with a coherent choice of an inverse and of homotopies. -/
structure CoherentEquivalence (E : DGCat.{w, v} k) where
  /-- The source. -/
  src : E.carrier
  /-- The target. -/
  tgt : E.carrier
  /-- The homotopy equivalence. -/
  hom : (E.str.Map src tgt).X 0
  /-- The inverse up to homotopy. -/
  inv : (E.str.Map tgt src).X 0
  /-- The homotopy between `inv` after `hom` and the identity. -/
  left : (E.str.Map src src).X 1
  /-- The homotopy between `hom` after `inv` and the identity. -/
  right : (E.str.Map tgt tgt).X 1
  /-- The homotopy between the two homotopies after composition with `hom`. -/
  coh : (E.str.Map src tgt).X 2
  d_hom : (E.str.Map src tgt).d 0 (-1) hom = 0
  d_inv : (E.str.Map tgt src).d 0 (-1) inv = 0
  d_left : (E.str.Map src src).d 1 0 left = E.str.comp (add_zero 0) inv hom - E.str.one src
  d_right : (E.str.Map tgt tgt).d 1 0 right = E.str.comp (add_zero 0) hom inv - E.str.one tgt
  d_coh : (E.str.Map src tgt).d 2 1 coh =
    E.str.comp (add_zero 1) right hom - E.str.comp (zero_add 1) hom left

variable {D E : DGCat.{w, v} k}

/-- The image of a coherent homotopy equivalence under a differential graded functor. -/
def CoherentEquivalence.map (F : D ⟶ E) (s : D.CoherentEquivalence) : E.CoherentEquivalence where
  src := DGFunctor.obj F s.src
  tgt := DGFunctor.obj F s.tgt
  hom := DGFunctor.mapHom F s.hom
  inv := DGFunctor.mapHom F s.inv
  left := DGFunctor.mapHom F s.left
  right := DGFunctor.mapHom F s.right
  coh := DGFunctor.mapHom F s.coh
  d_hom := by rw [← DGFunctor.mapHom_d, s.d_hom, DGFunctor.mapHom_zero]
  d_inv := by rw [← DGFunctor.mapHom_d, s.d_inv, DGFunctor.mapHom_zero]
  d_left := by rw [← DGFunctor.mapHom_d, s.d_left, DGFunctor.mapHom_sub, DGFunctor.mapHom_comp,
    DGFunctor.mapHom_one]
  d_right := by rw [← DGFunctor.mapHom_d, s.d_right, DGFunctor.mapHom_sub, DGFunctor.mapHom_comp,
    DGFunctor.mapHom_one]
  d_coh := by rw [← DGFunctor.mapHom_d, s.d_coh, DGFunctor.mapHom_sub, DGFunctor.mapHom_comp,
    DGFunctor.mapHom_comp]

/-- The element `hom` of a coherent homotopy equivalence is a homotopy equivalence. -/
theorem CoherentEquivalence.isHomotopyEquivalence (s : E.CoherentEquivalence) :
    IsHomotopyEquivalence s.hom :=
  ⟨(isCycle_iff (j := -1) (by simp) _).2 s.d_hom, s.inv,
    (isCycle_iff (j := -1) (by simp) _).2 s.d_inv, ⟨1, s.left, s.d_left⟩, ⟨1, s.right, s.d_right⟩⟩

private theorem isCycle_and_d_eq {X Y : E.carrier} {f : (E.str.Map X Y).X 0} (hf : IsCycle f)
    {g : (E.str.Map Y X).X 0} (hg : (E.str.Map Y X).d 0 (-1) g = 0) {h : (E.str.Map X X).X 1}
    (hh : (E.str.Map X X).d 1 0 h = (precomp hf X).f 0 g - E.str.one X) :
    IsCycle (E.str.comp (add_zero 0) f g - E.str.one Y) ∧
      (E.str.Map X Y).d 1 0 (E.str.comp (zero_add 1) f h) =
        (precomp hf Y).f 0 (E.str.comp (add_zero 0) f g - E.str.one Y) := by
  refine ⟨(isCycle_comp _ hf ((isCycle_iff (j := -1) (by simp) _).2 hg)).sub (isCycle_one Y), ?_⟩
  rw [precomp_apply] at hh
  rw [d_comp _ (by lia : -1 + 1 = 0) (zero_add 0), hf, map_zero, LinearMap.zero_apply, zero_add,
    Int.negOnePow_zero, one_smul, hh, precomp_apply, map_sub, map_sub, LinearMap.sub_apply,
    E.str.comp_one, E.str.one_comp, E.str.assoc (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0)]

/-- Every homotopy equivalence is part of a coherent homotopy equivalence. -/
theorem exists_coherentEquivalence {X Y : E.carrier} {f : (E.str.Map X Y).X 0}
    (hf : IsHomotopyEquivalence f) :
    ∃ s : E.CoherentEquivalence, (⟨s.src, s.tgt, s.hom⟩ : E.Arrow 0) = ⟨X, Y, f⟩ := by
  have := hf.quasiIso_precomp X
  have := hf.quasiIso_precomp Y
  obtain ⟨g, h, hg, hh⟩ := exists_d_eq_of_quasiIso (precomp hf.1 X) (n := -1) (m := 0) (l := 1)
    (by simp) (by simp) 0 isCycle_zero (E.str.one X) ((E.str.d_one X).trans (map_zero _).symm)
  obtain ⟨h₁, h₂⟩ := isCycle_and_d_eq hf.1 hg hh
  obtain ⟨h', r, hh', hr⟩ := exists_d_eq_of_quasiIso (precomp hf.1 Y) (m := 1) (l := 2)
    (by simp) (by simp) _ h₁ _ h₂
  exact ⟨⟨X, Y, f, g, h, h', r, hf.1 _, hg, hh, hh', hr⟩, rfl⟩

/-- A differential graded functor is a fibration if and only if it is surjective in every degree on
all complexes of morphisms and lifts coherent homotopy equivalences with a given lift of the
source. -/
theorem isFibration_iff_coherentEquivalence (F : D ⟶ E) : DGFunctor.IsFibration F ↔
    (∀ (X Y : D.carrier) (n : ℤ), Function.Surjective ((DGFunctor.map F X Y).f n)) ∧
      ∀ (X : D.carrier) (s : E.CoherentEquivalence), DGFunctor.obj F X = s.src →
        ∃ t : D.CoherentEquivalence, t.src = X ∧ t.map F = s := by
  refine and_congr_right fun hF => ⟨fun h X s hs => ?_, fun h X Y b hb => ?_⟩
  · obtain ⟨_, Y, f, g, h₁, h₂, r, _, dg, dh₁, dh₂, dr⟩ := s
    obtain rfl : DGFunctor.obj F X = _ := hs
    obtain ⟨Y', f', hf', hY⟩ := h X Y f (CoherentEquivalence.isHomotopyEquivalence
      ⟨_, Y, f, g, h₁, h₂, r, ‹_›, dg, dh₁, dh₂, dr⟩)
    obtain rfl : DGFunctor.obj F Y' = Y := congrArg Sigma.fst hY
    obtain rfl : DGFunctor.mapHom F f' = f := eq_of_heq (Sigma.mk.inj hY).2
    have hFf := DGFunctor.isHomotopyEquivalence_mapHom F hf'
    have w (Z : D.carrier) : precomp hf'.1 Z ≫ DGFunctor.map F X Z =
        DGFunctor.map F Y' Z ≫ precomp hFf.1 (DGFunctor.obj F Z) := by
      ext n b
      exact DGFunctor.mapHom_comp F (add_zero n) b f'
    have := hf'.quasiIso_precomp X
    have := hf'.quasiIso_precomp Y'
    have := hFf.quasiIso_precomp (DGFunctor.obj F X)
    have := hFf.quasiIso_precomp (DGFunctor.obj F Y')
    obtain ⟨g', h₁', hg, hh, rfl, rfl⟩ := exists_lift_d_eq_of_quasiIso (precomp hf'.1 X)
      (precomp hFf.1 _) (DGFunctor.map F Y' X) (DGFunctor.map F X X) (w X) (hF _ _) (hF _ _)
      (n := -1) (m := 0) (l := 1) (by simp) (by simp) 0 isCycle_zero (D.str.one X)
      ((D.str.d_one X).trans (map_zero _).symm) g (dg.trans (map_zero _).symm) h₁
      (dh₁.trans (congrArg (_ - ·) (DGFunctor.mapHom_one F X).symm))
    obtain ⟨h₃, h₄⟩ := isCycle_and_d_eq hf'.1 hg hh
    obtain ⟨h₂', r', hh', hr, rfl, rfl⟩ := exists_lift_d_eq_of_quasiIso (precomp hf'.1 Y')
      (precomp hFf.1 _) (DGFunctor.map F Y' Y') (DGFunctor.map F X Y') (w Y') (hF _ _) (hF _ _)
      (m := 1) (l := 2) (by simp) (by simp) _ h₃ _ h₄ h₂ (dh₂.trans (by
        change _ = DGFunctor.mapHom F _
        rw [DGFunctor.mapHom_sub, DGFunctor.mapHom_comp, DGFunctor.mapHom_one]
        rfl)) r (dr.trans (congrArg (_ - ·) (DGFunctor.mapHom_comp F (zero_add 1) f' h₁').symm))
    exact ⟨⟨X, Y', f', g', h₁', h₂', r', hf'.1 _, hg, hh, hh', hr⟩, rfl, rfl⟩
  · obtain ⟨s, hs⟩ := exists_coherentEquivalence hb
    obtain ⟨t, rfl, rfl⟩ := h X s (congrArg Arrow.src hs).symm
    exact ⟨t.tgt, t.hom, t.isHomotopyEquivalence,
      Sigma.ext (Arrow.mk.inj hs).2.1 (Arrow.mk.inj hs).2.2⟩

end HigherAlgebra.DGCat
