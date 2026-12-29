module

public import HigherAlgebra.DGCategory.Elements
public import HigherAlgebra.Homology.CyclesAndBoundaries

/-!
# Homotopy equivalences in a differential graded category

A cycle `f` of degree `0` from `X` to `Y` is a homotopy equivalence if it has an inverse up to
boundaries. We prove that `f` is a homotopy equivalence if and only if composition with `f` is a
quasi-isomorphism from `D.Map Y Z` to `D.Map X Z` for all `Z`. So statements about homotopy
equivalences follow from the two-out-of-three property of quasi-isomorphisms.
-/

@[expose] public section

open CategoryTheory

universe w₁ w₂ v u

namespace HigherAlgebra

variable {k : Type u} [CommRing k] {C : Type w₁} {C' : Type w₂}

namespace DGCategory

variable {D : DGCategory.{w₁, v} k C} {W X Y Z : C} {p q n : ℤ}

/-- The Leibniz rule with arbitrary names for the degrees. -/
theorem d_comp {m a b : ℤ} (h : p + q = n) (ha : a + q = m) (hb : p + b = m)
    (g : (D.Map Y Z).X p) (f : (D.Map X Y).X q) :
    (D.Map X Z).d n m (D.comp h g f) = D.comp ha ((D.Map Y Z).d p a g) f +
      p.negOnePow • D.comp hb g ((D.Map X Y).d q b f) :=
  ComplexPairing.IsLeibniz.d_apply (b := fun _ _ _ h => D.comp h)
    (fun _ _ _ h g f => D.leibniz h g f) h ha hb g f

/-- The identity element is a cycle. -/
theorem isCycle_one (X : C) : IsCycle (D.one X) :=
  (isCycle_iff (j := -1) (by simp) _).2 (D.d_one X)

/-- The composite of two cycles is a cycle. -/
theorem isCycle_comp (h : p + q = n) {g : (D.Map Y Z).X p} {f : (D.Map X Y).X q}
    (hg : IsCycle g) (hf : IsCycle f) : IsCycle (D.comp h g f) := fun m => by
  rw [d_comp h (by lia : p + (m - n) + q = m) (by lia : p + (q + (m - n)) = m), hg, hf, map_zero,
    map_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- The composite of a boundary with a cycle is a boundary. -/
theorem isBoundary_comp_left (h : p + q = n) {g : (D.Map Y Z).X p} {f : (D.Map X Y).X q}
    (hg : IsBoundary g) (hf : IsCycle f) : IsBoundary (D.comp h g f) := by
  obtain ⟨y, rfl⟩ := (isBoundary_iff (j := p + 1) rfl g).1 hg
  refine ⟨n + 1, D.comp (by lia) y f, ?_⟩
  rw [d_comp _ h (by lia : p + 1 + (q - 1) = n), hf, map_zero, smul_zero, add_zero]

/-- The composite of a cycle with a boundary is a boundary. -/
theorem isBoundary_comp_right (h : p + q = n) {g : (D.Map Y Z).X p} {f : (D.Map X Y).X q}
    (hg : IsCycle g) (hf : IsBoundary f) : IsBoundary (D.comp h g f) := by
  obtain ⟨y, rfl⟩ := (isBoundary_iff (j := q + 1) rfl f).1 hf
  refine ⟨n + 1, p.negOnePow • D.comp (by lia) g y, ?_⟩
  have hs (x : (D.Map X Z).X (n + 1)) : (D.Map X Z).d (n + 1) n (p.negOnePow • x) =
      p.negOnePow • (D.Map X Z).d (n + 1) n x := map_zsmul ((D.Map X Z).d (n + 1) n).hom _ x
  rw [hs, d_comp _ (by lia : p - 1 + (q + 1) = n) h, hg, map_zero, LinearMap.zero_apply, zero_add,
    smul_smul, Int.units_mul_self, one_smul]

/-- Composition with a cycle `f` of degree `0` from `X` to `Y`, as a chain map from `D.Map Y Z` to
`D.Map X Z`. -/
def precomp {f : (D.Map X Y).X 0} (hf : IsCycle f) (Z : C) : D.Map Y Z ⟶ D.Map X Z where
  f n := ModuleCat.ofHom ((D.comp (add_zero n)).flip f)
  comm' i j _ := by
    ext g
    refine (d_comp (add_zero i) (add_zero j) (by lia : i + (j - i) = j) g f).trans ?_
    rw [hf, map_zero, smul_zero, add_zero]
    rfl

/-- The value of the chain map `precomp` on an element. -/
@[simp]
theorem precomp_apply {f : (D.Map X Y).X 0} (hf : IsCycle f) (g : (D.Map Y Z).X n) :
    (precomp hf Z).f n g = D.comp (add_zero n) g f :=
  rfl

/-- Composition with a cycle `f` of degree `0` from `X` to `Y`, as a chain map from `D.Map W X` to
`D.Map W Y`. -/
def postcomp {f : (D.Map X Y).X 0} (hf : IsCycle f) (W : C) : D.Map W X ⟶ D.Map W Y where
  f n := ModuleCat.ofHom (D.comp (zero_add n) f)
  comm' i j _ := by
    ext g
    refine (d_comp (zero_add i) (by lia : j - i + i = j) (zero_add j) f g).trans ?_
    rw [hf, map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero, one_smul]
    rfl

/-- The value of the chain map `postcomp` on an element. -/
@[simp]
theorem postcomp_apply {f : (D.Map X Y).X 0} (hf : IsCycle f) (g : (D.Map W X).X n) :
    (postcomp hf W).f n g = D.comp (zero_add n) f g :=
  rfl

/-- A cycle of degree `0` is a homotopy equivalence if it has an inverse up to boundaries. -/
def IsHomotopyEquivalence (f : (D.Map X Y).X 0) : Prop :=
  IsCycle f ∧ ∃ g : (D.Map Y X).X 0, IsCycle g ∧
    IsBoundary (D.comp (add_zero 0) g f - D.one X) ∧ IsBoundary (D.comp (add_zero 0) f g - D.one Y)

/-- The definition of a homotopy equivalence in terms of the differentials of degree `0` and
`1`. -/
theorem isHomotopyEquivalence_iff (f : (D.Map X Y).X 0) : IsHomotopyEquivalence f ↔
    (D.Map X Y).d 0 (-1) f = 0 ∧ ∃ g : (D.Map Y X).X 0, (D.Map Y X).d 0 (-1) g = 0 ∧
      (∃ z, (D.Map X X).d 1 0 z = D.comp (add_zero 0) g f - D.one X) ∧
        ∃ z, (D.Map Y Y).d 1 0 z = D.comp (add_zero 0) f g - D.one Y := by
  have h : (ComplexShape.down ℤ).Rel 0 (-1) := by simp
  have h' : (ComplexShape.down ℤ).Rel 1 0 := by simp
  simp only [IsHomotopyEquivalence, isCycle_iff h, isBoundary_iff h']

/-- Composition with a homotopy equivalence `f` from `X` to `Y` is a quasi-isomorphism from
`D.Map Y Z` to `D.Map X Z`. -/
theorem IsHomotopyEquivalence.quasiIso_precomp {f : (D.Map X Y).X 0}
    (hf : IsHomotopyEquivalence f) (Z : C) : QuasiIso (precomp hf.1 Z) := by
  obtain ⟨hf, g, hg, hgf, hfg⟩ := hf
  have key {X Y : C} {f : (D.Map X Y).X 0} {g : (D.Map Y X).X 0} (h : IsBoundary
      (D.comp (add_zero 0) f g - D.one Y)) {n : ℤ} {b : (D.Map Y Z).X n} (hb : IsCycle b) :
      IsBoundary (D.comp (add_zero n) (D.comp (add_zero n) b f) g - b) := by
    have := isBoundary_comp_right (add_zero n) hb h
    rwa [map_sub, D.comp_one, ← D.assoc (add_zero n) (add_zero 0)] at this
  refine (quasiIso_iff_isBoundary _).2 ⟨fun n b hb h => ?_, fun n b hb =>
    ⟨D.comp (add_zero n) b g, isCycle_comp _ hb hg, key hgf hb⟩⟩
  have := (isBoundary_comp_left (add_zero n) h hg).sub (key hfg hb)
  rwa [precomp_apply, sub_sub_cancel] at this

/-- Composition with a homotopy equivalence `f` from `X` to `Y` is a quasi-isomorphism from
`D.Map W X` to `D.Map W Y`. -/
theorem IsHomotopyEquivalence.quasiIso_postcomp {f : (D.Map X Y).X 0}
    (hf : IsHomotopyEquivalence f) (W : C) : QuasiIso (postcomp hf.1 W) := by
  obtain ⟨hf, g, hg, hgf, hfg⟩ := hf
  have key {X Y : C} {f : (D.Map X Y).X 0} {g : (D.Map Y X).X 0} (h : IsBoundary
      (D.comp (add_zero 0) g f - D.one X)) {n : ℤ} {b : (D.Map W X).X n} (hb : IsCycle b) :
      IsBoundary (D.comp (zero_add n) g (D.comp (zero_add n) f b) - b) := by
    have := isBoundary_comp_left (zero_add n) h hb
    rwa [map_sub, LinearMap.sub_apply, D.one_comp, D.assoc (add_zero 0) (zero_add n)
      (zero_add n) (zero_add n)] at this
  refine (quasiIso_iff_isBoundary _).2 ⟨fun n b hb h => ?_, fun n b hb =>
    ⟨D.comp (zero_add n) g b, isCycle_comp _ hg hb, key hfg hb⟩⟩
  have := (isBoundary_comp_right (zero_add n) hg h).sub (key hgf hb)
  rwa [postcomp_apply, sub_sub_cancel] at this

/-- A cycle `f` of degree `0` from `X` to `Y` is a homotopy equivalence if composition with `f` is
a quasi-isomorphism from `D.Map Y Z` to `D.Map X Z` for `Z = X` and `Z = Y`. -/
theorem isHomotopyEquivalence_of_quasiIso_precomp {f : (D.Map X Y).X 0} (hf : IsCycle f)
    (hX : QuasiIso (precomp hf X)) (hY : QuasiIso (precomp hf Y)) : IsHomotopyEquivalence f := by
  obtain ⟨g, hg, h⟩ := ((quasiIso_iff_isBoundary _).1 hX).2 0 (D.one X) (isCycle_one X)
  refine ⟨hf, g, hg, h, ((quasiIso_iff_isBoundary _).1 hY).1 0 _
    ((isCycle_comp _ hf hg).sub (isCycle_one Y)) ?_⟩
  rw [precomp_apply] at h
  have := isBoundary_comp_right (add_zero 0) hf h
  rw [map_sub, D.comp_one, ← D.assoc (add_zero 0) (add_zero 0)] at this
  rwa [precomp_apply, map_sub, LinearMap.sub_apply, D.one_comp]

/-- The identity element is a homotopy equivalence. -/
theorem isHomotopyEquivalence_one (X : C) : IsHomotopyEquivalence (D.one X) := by
  have h : IsBoundary (D.comp (add_zero 0) (D.one X) (D.one X) - D.one X) := by
    rw [D.comp_one, sub_self]
    exact isBoundary_zero
  exact ⟨isCycle_one X, _, isCycle_one X, h, h⟩

/-- The composite of two homotopy equivalences is a homotopy equivalence. -/
theorem IsHomotopyEquivalence.comp {g : (D.Map Y Z).X 0} {f : (D.Map X Y).X 0}
    (hg : IsHomotopyEquivalence g) (hf : IsHomotopyEquivalence f) :
    IsHomotopyEquivalence (D.comp (add_zero 0) g f) := by
  have h (V : C) : QuasiIso (precomp (isCycle_comp (add_zero 0) hg.1 hf.1) V) := by
    have := hg.quasiIso_precomp V
    have := hf.quasiIso_precomp V
    have h : precomp (isCycle_comp (add_zero 0) hg.1 hf.1) V = precomp hg.1 V ≫ precomp hf.1 V := by
      ext n b
      exact (D.assoc (add_zero n) (add_zero 0) (add_zero n) (add_zero n) f g b).symm
    rw [h]
    infer_instance
  exact isHomotopyEquivalence_of_quasiIso_precomp _ (h X) (h Z)

/-- A cycle that is homotopic to a homotopy equivalence is a homotopy equivalence. -/
theorem IsHomotopyEquivalence.of_isBoundary_sub {f f' : (D.Map X Y).X 0}
    (hf : IsHomotopyEquivalence f) (h : IsBoundary (f' - f)) : IsHomotopyEquivalence f' := by
  obtain ⟨hf, g, hg, hgf, hfg⟩ := hf
  refine ⟨by simpa using h.isCycle.add hf, g, hg, ?_, ?_⟩
  · simpa using (isBoundary_comp_right (add_zero 0) hg h).add hgf
  · simpa using (isBoundary_comp_left (add_zero 0) h hg).add hfg

end DGCategory

namespace DGFunctor

open DGCategory

variable {D : DGCategory.{w₁, v} k C} {E : DGCategory.{w₂, v} k C'} (F : DGFunctor D E) {X Y : C}

/-- A differential graded functor preserves cycles. -/
theorem isCycle_mapHom {n : ℤ} {f : (D.Map X Y).X n} (hf : IsCycle f) : IsCycle (F.mapHom f) :=
  hf.map (F.map X Y)

/-- A differential graded functor preserves boundaries. -/
theorem isBoundary_mapHom {n : ℤ} {f : (D.Map X Y).X n} (hf : IsBoundary f) :
    IsBoundary (F.mapHom f) :=
  hf.map (F.map X Y)

/-- A differential graded functor preserves homotopy equivalences. -/
theorem isHomotopyEquivalence_mapHom {f : (D.Map X Y).X 0} (hf : IsHomotopyEquivalence f) :
    IsHomotopyEquivalence (F.mapHom f) := by
  obtain ⟨hf, g, hg, hgf, hfg⟩ := hf
  refine ⟨F.isCycle_mapHom hf, F.mapHom g, F.isCycle_mapHom hg, ?_, ?_⟩
  · simpa using F.isBoundary_mapHom hgf
  · simpa using F.isBoundary_mapHom hfg

/-- A differential graded functor that is a quasi-isomorphism on the complexes of morphisms
reflects homotopy equivalences. -/
theorem isHomotopyEquivalence_of_mapHom (hF : ∀ X Y, QuasiIso (F.map X Y)) {f : (D.Map X Y).X 0}
    (hf : IsCycle f) (h : IsHomotopyEquivalence (F.mapHom f)) : IsHomotopyEquivalence f := by
  have key (Z : C) : QuasiIso (precomp hf Z) := by
    have h₁ := h.quasiIso_precomp (F.obj Z)
    have h₂ : precomp hf Z ≫ F.map X Z = F.map Y Z ≫ precomp h.1 (F.obj Z) := by
      ext n b
      exact F.mapHom_comp (add_zero n) b f
    have := hF X Z
    have := hF Y Z
    have : QuasiIso (precomp hf Z ≫ F.map X Z) := by
      rw [h₂]
      infer_instance
    exact quasiIso_of_comp_right _ (F.map X Z)
  exact isHomotopyEquivalence_of_quasiIso_precomp hf (key X) (key Y)

end DGFunctor

end HigherAlgebra
