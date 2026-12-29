module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Cycles, boundaries and quasi-isomorphisms of complexes of modules

We describe quasi-isomorphisms of complexes of modules by elements. An element is a cycle if all
differentials send it to zero, and a boundary if it is the image of a differential. A chain map is
a quasi-isomorphism if and only if it reflects boundaries among cycles and is surjective on cycles
up to boundaries.

For chain complexes that are indexed by the integers we prove two lifting properties. The first one
says that the cone of a quasi-isomorphism is acyclic. The second one characterizes the
quasi-isomorphisms that are surjective in every degree.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace HigherAlgebra

variable {k : Type u} [Ring k] {ι : Type*} {c : ComplexShape ι}

section

variable {K L : HomologicalComplex (ModuleCat.{v} k) c} {i : ι}

/-- An element of a complex is a cycle if all differentials send it to zero. -/
def IsCycle (x : K.X i) : Prop := ∀ j, K.d i j x = 0

/-- An element of a complex is a boundary if it is the image of an element under a differential. -/
def IsBoundary (x : K.X i) : Prop := ∃ (j : ι) (y : K.X j), K.d j i y = x

/-- Cycles are detected by the only differential that can be nonzero. -/
theorem isCycle_iff {j : ι} (h : c.Rel i j) (x : K.X i) : IsCycle x ↔ K.d i j x = 0 := by
  refine ⟨fun hx => hx j, fun hx l => ?_⟩
  by_cases hl : c.Rel i l
  · obtain rfl := c.next_eq h hl
    exact hx
  · rw [K.shape i l hl]
    rfl

/-- Boundaries come from the only differential that can be nonzero. -/
theorem isBoundary_iff {j : ι} (h : c.Rel j i) (x : K.X i) :
    IsBoundary x ↔ ∃ y : K.X j, K.d j i y = x := by
  refine ⟨fun ⟨l, y, hy⟩ => ?_, fun ⟨y, hy⟩ => ⟨j, y, hy⟩⟩
  by_cases hl : c.Rel l i
  · obtain rfl := c.prev_eq h hl
    exact ⟨y, hy⟩
  · rw [K.shape l i hl] at hy
    exact ⟨0, (map_zero _).trans hy⟩

/-- The image of an element under a differential is a boundary. -/
theorem isBoundary_d (j i : ι) (y : K.X j) : IsBoundary (K.d j i y) := ⟨j, y, rfl⟩

/-- Every boundary is a cycle. -/
theorem IsBoundary.isCycle {x : K.X i} (h : IsBoundary x) : IsCycle x := by
  obtain ⟨j, y, rfl⟩ := h
  exact fun l => congrArg (fun φ => φ.hom y) (K.d_comp_d j i l)

/-- The zero element is a cycle. -/
theorem isCycle_zero : IsCycle (0 : K.X i) := fun _ => map_zero _

/-- The zero element is a boundary. -/
theorem isBoundary_zero : IsBoundary (0 : K.X i) := ⟨i, 0, map_zero _⟩

/-- The sum of two cycles is a cycle. -/
theorem IsCycle.add {x y : K.X i} (hx : IsCycle x) (hy : IsCycle y) : IsCycle (x + y) :=
  fun j => by rw [map_add, hx, hy, add_zero]

/-- The difference of two cycles is a cycle. -/
theorem IsCycle.sub {x y : K.X i} (hx : IsCycle x) (hy : IsCycle y) : IsCycle (x - y) :=
  fun j => by rw [map_sub, hx, hy, sub_zero]

/-- The negative of a boundary is a boundary. -/
theorem IsBoundary.neg {x : K.X i} (h : IsBoundary x) : IsBoundary (-x) := by
  obtain ⟨j, y, rfl⟩ := h
  exact ⟨j, -y, map_neg _ _⟩

/-- The sum of two boundaries is a boundary. -/
theorem IsBoundary.add {x y : K.X i} (hx : IsBoundary x) (hy : IsBoundary y) :
    IsBoundary (x + y) := by
  by_cases h : ∃ j, c.Rel j i
  · obtain ⟨j, h⟩ := h
    obtain ⟨x, rfl⟩ := (isBoundary_iff h _).1 hx
    obtain ⟨y, rfl⟩ := (isBoundary_iff h _).1 hy
    exact ⟨j, x + y, map_add _ _ _⟩
  · obtain ⟨j, x, rfl⟩ := hx
    rw [K.shape j i fun hj => h ⟨j, hj⟩]
    simpa using hy

/-- The difference of two boundaries is a boundary. -/
theorem IsBoundary.sub {x y : K.X i} (hx : IsBoundary x) (hy : IsBoundary y) :
    IsBoundary (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- A chain map commutes with the differentials on elements. -/
theorem hom_d_apply (φ : K ⟶ L) (i j : ι) (x : K.X i) : φ.f j (K.d i j x) = L.d i j (φ.f i x) :=
  (congrArg (fun ψ => ψ.hom x) (φ.comm i j)).symm

/-- A chain map sends cycles to cycles. -/
theorem IsCycle.map (φ : K ⟶ L) {x : K.X i} (h : IsCycle x) : IsCycle (φ.f i x) :=
  fun j => by rw [← hom_d_apply, h, map_zero]

/-- A chain map sends boundaries to boundaries. -/
theorem IsBoundary.map (φ : K ⟶ L) {x : K.X i} (h : IsBoundary x) : IsBoundary (φ.f i x) := by
  obtain ⟨j, y, rfl⟩ := h
  exact ⟨j, φ.f j y, (hom_d_apply φ j i y).symm⟩

private theorem exists_iCycles {x : K.X i} (h : IsCycle x) : ∃ y, K.iCycles i y = x :=
  (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (K.iCycles i) (K.d i _) (by simp)) (K.cyclesIsKernel i _ rfl)) x (h _)

private theorem isCycle_iCycles (y : K.cycles i) : IsCycle (K.iCycles i y) := fun j =>
  congrArg (fun φ => φ.hom y) (K.iCycles_d i j)

private theorem homologyπ_eq_zero_iff (y : K.cycles i) :
    K.homologyπ i y = 0 ↔ IsBoundary (K.iCycles i y) := by
  constructor
  · intro hy
    obtain ⟨z, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk (K.toCycles _ i) (K.homologyπ i) (by simp))
      (K.homologyIsCokernel _ i rfl)) y hy
    exact ⟨_, z, (congrArg (fun φ => φ.hom z) (K.toCycles_i _ i)).symm⟩
  · rintro ⟨j, z, hz⟩
    obtain rfl : K.toCycles j i z = y := (ModuleCat.mono_iff_injective (K.iCycles i)).1
      inferInstance ((congrArg (fun φ => φ.hom z) (K.toCycles_i j i)).trans hz)
    exact congrArg (fun φ => φ.hom z) (K.toCycles_comp_homologyπ j i)

/-- A chain map is a quasi-isomorphism if and only if cycles are boundaries when their images are,
and every cycle of the target is the image of a cycle up to a boundary. -/
theorem quasiIso_iff_isBoundary (φ : K ⟶ L) : QuasiIso φ ↔
    (∀ (i : ι) (x : K.X i), IsCycle x → IsBoundary (φ.f i x) → IsBoundary x) ∧
      ∀ (i : ι) (y : L.X i), IsCycle y → ∃ x : K.X i, IsCycle x ∧ IsBoundary (φ.f i x - y) := by
  have hi (i : ι) (x : K.cycles i) :
      L.iCycles i (HomologicalComplex.cyclesMap φ i x) = φ.f i (K.iCycles i x) :=
    congrArg (fun ψ => ψ.hom x) (HomologicalComplex.cyclesMap_i φ i)
  have hπ (i : ι) (x : K.cycles i) : HomologicalComplex.homologyMap φ i (K.homologyπ i x) =
      L.homologyπ i (HomologicalComplex.cyclesMap φ i x) :=
    congrArg (fun ψ => ψ.hom x) (HomologicalComplex.homologyπ_naturality φ i)
  have hK (i : ι) := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance
  have hL (i : ι) := (ModuleCat.epi_iff_surjective (L.homologyπ i)).1 inferInstance
  have key : QuasiIso φ ↔
      ∀ i, Function.Bijective (HomologicalComplex.homologyMap φ i) := by
    simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap,
      ConcreteCategory.isIso_iff_bijective]
  rw [key]
  refine ⟨fun h => ⟨fun i x hx hb => ?_, fun i y hy => ?_⟩, fun ⟨h₁, h₂⟩ i =>
    ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := exists_iCycles hx
    rw [← hi, ← homologyπ_eq_zero_iff, ← hπ] at hb
    exact (homologyπ_eq_zero_iff x).1 ((h i).1 (hb.trans (map_zero _).symm))
  · obtain ⟨y, rfl⟩ := exists_iCycles hy
    obtain ⟨w, hw⟩ := (h i).2 (L.homologyπ i y)
    obtain ⟨x, rfl⟩ := hK i w
    refine ⟨_, isCycle_iCycles x, ?_⟩
    rw [← hi, ← map_sub, ← homologyπ_eq_zero_iff, map_sub, ← hπ, hw, sub_self]
  · obtain ⟨x, rfl⟩ := hK i w
    rw [hπ, homologyπ_eq_zero_iff, hi] at hw
    exact (homologyπ_eq_zero_iff x).2 (h₁ i _ (isCycle_iCycles x) hw)
  · obtain ⟨y, rfl⟩ := hL i w
    obtain ⟨x, hx, hb⟩ := h₂ i _ (isCycle_iCycles y)
    obtain ⟨x, rfl⟩ := exists_iCycles hx
    refine ⟨K.homologyπ i x, sub_eq_zero.1 ?_⟩
    rwa [hπ, ← map_sub, homologyπ_eq_zero_iff, map_sub, hi]

end

section Int

variable {K L : ChainComplex (ModuleCat.{v} k) ℤ} {n m l : ℤ}

/-- The cone of a quasi-isomorphism is acyclic. If `x` is a cycle and `y` is a chain with boundary
`φ x`, then `x` is the boundary of some `x'` such that `φ x' - y` is a boundary. -/
theorem exists_d_eq_of_quasiIso (φ : K ⟶ L) [hφ : QuasiIso φ] (hm : n + 1 = m) (hl : m + 1 = l)
    (x : K.X n) (hx : IsCycle x) (y : L.X m) (hy : L.d m n y = φ.f n x) :
    ∃ (x' : K.X m) (y' : L.X l), K.d m n x' = x ∧ L.d l m y' = φ.f m x' - y := by
  obtain ⟨h₁, h₂⟩ := (quasiIso_iff_isBoundary φ).1 hφ
  obtain ⟨a, rfl⟩ := (isBoundary_iff (j := m) hm x).1 (h₁ n x hx ⟨m, y, hy⟩)
  obtain ⟨b, hb, hby⟩ := h₂ m (φ.f m a - y) (by
    rw [isCycle_iff (j := n) hm, map_sub, hy, hom_d_apply, sub_self])
  obtain ⟨y', hy'⟩ := (isBoundary_iff (j := l) hl _).1 hby.neg
  exact ⟨a - b, y', by rw [map_sub, hb, sub_zero], by rw [hy', map_sub]; abel⟩

/-- The solutions in `exists_d_eq_of_quasiIso` can be lifted along maps that are surjective in every
degree. Here `α` and `β` form a morphism from the quasi-isomorphism `φ` to the quasi-isomorphism
`ψ`, and `a` and `b` are a solution for the image of `x` and `y`. -/
theorem exists_lift_d_eq_of_quasiIso {K' L' : ChainComplex (ModuleCat.{v} k) ℤ} (φ : K ⟶ L)
    [QuasiIso φ] (ψ : K' ⟶ L') [QuasiIso ψ] (α : K ⟶ K') (β : L ⟶ L') (w : φ ≫ β = α ≫ ψ)
    (hα : ∀ n, Function.Surjective (α.f n)) (hβ : ∀ n, Function.Surjective (β.f n))
    (hm : n + 1 = m) (hl : m + 1 = l) (x : K.X n) (hx : IsCycle x) (y : L.X m)
    (hy : L.d m n y = φ.f n x) (a : K'.X m) (ha : K'.d m n a = α.f n x) (b : L'.X l)
    (hb : L'.d l m b = ψ.f m a - β.f m y) :
    ∃ (x' : K.X m) (y' : L.X l), K.d m n x' = x ∧ L.d l m y' = φ.f m x' - y ∧
      α.f m x' = a ∧ β.f l y' = b := by
  have w' (n : ℤ) (x : K.X n) : β.f n (φ.f n x) = ψ.f n (α.f n x) :=
    congrArg (fun φ => (φ.f n).hom x) w
  obtain ⟨x₁, y₁, h₁, h₂⟩ := exists_d_eq_of_quasiIso φ hm hl x hx y hy
  obtain ⟨s, t, h₃, h₄⟩ := exists_d_eq_of_quasiIso ψ hl rfl (a - α.f m x₁)
    ((isCycle_iff (j := n) hm _).2 (by rw [map_sub, ha, ← hom_d_apply, h₁, sub_self]))
    (b - β.f l y₁) (by
      rw [map_sub, hb, ← hom_d_apply, h₂, map_sub, map_sub, w', sub_sub_sub_cancel_right])
  obtain ⟨s, rfl⟩ := hα _ s
  obtain ⟨t, rfl⟩ := hβ _ t
  have hd (z : K.X l) : K.d m n (K.d l m z) = 0 := (isBoundary_d l m z).isCycle n
  have hd' (z : L.X (l + 1)) : L.d l m (L.d _ l z) = 0 := (isBoundary_d _ l z).isCycle m
  refine ⟨x₁ + K.d l m s, y₁ + φ.f l s - L.d _ l t, ?_, ?_, ?_, ?_⟩
  · rw [map_add, h₁, hd, add_zero]
  · rw [map_sub, map_add, hd', h₂, map_add, hom_d_apply φ]
    abel
  · rw [map_add, hom_d_apply, h₃]
    abel
  · rw [map_sub, map_add, hom_d_apply, h₄, w']
    abel

/-- A quasi-isomorphism that is surjective in every degree lifts chains with prescribed
boundary. -/
theorem exists_lift_of_quasiIso_of_surjective (φ : K ⟶ L) [hφ : QuasiIso φ]
    (hs : ∀ n, Function.Surjective (φ.f n)) (hm : n + 1 = m) (x : K.X n) (hx : IsCycle x)
    (y : L.X m) (hy : L.d m n y = φ.f n x) : ∃ x' : K.X m, K.d m n x' = x ∧ φ.f m x' = y := by
  obtain ⟨x', y', h, h'⟩ := exists_d_eq_of_quasiIso φ hm rfl x hx y hy
  obtain ⟨z, rfl⟩ := hs _ y'
  refine ⟨x' - K.d _ m z, by rw [map_sub, h, (isBoundary_d _ m z).isCycle, sub_zero], ?_⟩
  rw [map_sub, hom_d_apply, h', sub_sub_cancel]

/-- The quasi-isomorphisms that are surjective in every degree are the maps that lift chains with
prescribed boundary. -/
theorem quasiIso_and_surjective_iff (φ : K ⟶ L) :
    QuasiIso φ ∧ (∀ n, Function.Surjective (φ.f n)) ↔
      ∀ (n m : ℤ), n + 1 = m → ∀ x : K.X n, IsCycle x → ∀ y : L.X m, L.d m n y = φ.f n x →
        ∃ x' : K.X m, K.d m n x' = x ∧ φ.f m x' = y := by
  refine ⟨fun ⟨_, hs⟩ n m hm => exists_lift_of_quasiIso_of_surjective φ hs hm, fun h => ?_⟩
  have hc (n : ℤ) (y : L.X n) (hy : IsCycle y) : ∃ x : K.X n, IsCycle x ∧ φ.f n x = y := by
    obtain ⟨x, hx, hxy⟩ := h (n - 1) n (by simp) 0 isCycle_zero y (by rw [hy, map_zero])
    exact ⟨x, (isCycle_iff (j := n - 1) (by simp) x).2 hx, hxy⟩
  refine ⟨(quasiIso_iff_isBoundary φ).2 ⟨fun n x hx hb => ?_, fun n y hy => ?_⟩, fun n y => ?_⟩
  · obtain ⟨y, hy⟩ := (isBoundary_iff (j := n + 1) rfl _).1 hb
    obtain ⟨x', hx', -⟩ := h n _ rfl x hx y hy
    exact ⟨_, x', hx'⟩
  · obtain ⟨x, hx, rfl⟩ := hc n y hy
    exact ⟨x, hx, by rw [sub_self]; exact isBoundary_zero⟩
  · obtain ⟨x, hx, hxy⟩ := hc (n - 1) (L.d n (n - 1) y) (isBoundary_d _ _ _).isCycle
    obtain ⟨x', -, h'⟩ := h (n - 1) n (by simp) x hx y hxy.symm
    exact ⟨x', h'⟩

end Int

end HigherAlgebra
