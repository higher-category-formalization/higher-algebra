module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Finite presentation over a left coherent ring

Assume every finitely generated left ideal is finitely presented, as in
HA Definition 7.2.4.13. We use the finite generation of kernels into the
left regular module to solve successive coordinate equations. This gives
the finite free case of HA Lemma 7.2.4.15. Pulling back along a finite
free presentation gives the general submodule and kernel statements.
-/

open LinearMap Module

universe u v w

namespace HigherAlgebra.LeftCoherent

variable {R : Type u} [Ring R]

/-- The left ideal criterion and its formulation using the intrinsic module
structure of submodules of the left regular module agree. -/
public theorem regularModule_iff :
    (∀ I : Ideal R, I.FG → FinitePresentation R I) ↔
      ∀ P : Submodule R R, Module.Finite R P → FinitePresentation R P :=
  ⟨fun h P hP => h P (Module.Finite.iff_fg.mp hP),
    fun h I hI => h I (Module.Finite.iff_fg.mpr hI)⟩

variable (hR : ∀ I : Ideal R, I.FG → FinitePresentation R I)

include hR in
/-- The simultaneous kernel of finitely many linear forms on a finitely
generated left module is finitely generated. -/
public theorem fg_ker_to_fin :
    ∀ (n : ℕ) {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
      (f : M →ₗ[R] (Fin n → R)), (ker f).FG := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ f
    have hf : ker f = ⊤ := by
      ext x
      exact iff_of_true (mem_ker.mpr (Subsingleton.elim _ _)) trivial
    rw [hf]
    exact Module.Finite.fg_top
  | succ n ih =>
    intro M _ _ _ f
    let g : M →ₗ[R] R := (LinearMap.proj 0).comp f
    have : FinitePresentation R (range g) := regularModule_iff.mp hR _ (Module.Finite.range g)
    have hg : (ker g).FG := by
      rw [← ker_rangeRestrict]
      exact FinitePresentation.fg_ker g.rangeRestrict g.surjective_rangeRestrict
    have : Module.Finite R (ker g) := Module.Finite.iff_fg.mpr hg
    let tail : ker g →ₗ[R] (Fin n → R) := LinearMap.pi fun i =>
      (LinearMap.proj i.succ).comp (f.comp (ker g).subtype)
    have eq : (ker tail).map (ker g).subtype = ker f := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        apply mem_ker.mpr
        funext i
        refine Fin.cases (mem_ker.mp y.property) (fun j => ?_) i
        exact congrFun (mem_ker.mp hy) j
      · intro hx
        have hx' : x ∈ ker g := mem_ker.mpr (congrFun (mem_ker.mp hx) 0)
        refine ⟨⟨x, hx'⟩, mem_ker.mpr ?_, rfl⟩
        funext j
        exact congrFun (mem_ker.mp hx) j.succ
    rw [← eq]
    exact (ih tail).map _

include hR in
/-- A finitely generated submodule of a finite free left module is finitely presented. -/
public theorem finitePresentation_fin (n : ℕ) (P : Submodule R (Fin n → R)) (hP : P.FG) :
    FinitePresentation R P := by
  have : Module.Finite R P := Module.Finite.iff_fg.mpr hP
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R P
  apply Module.finitePresentation_of_surjective f hf
  have h := fg_ker_to_fin hR n (P.subtype.comp f)
  rwa [LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot] at h

variable {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N]

include hR in
/-- A finitely generated submodule of a finitely presented left module is finitely
presented. Lift it to a finite free presentation and then divide by the relations. -/
public theorem finitePresentation_submodule [FinitePresentation R N]
    (P : Submodule R N) (hP : P.FG) : FinitePresentation R P := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R N
  have hker := FinitePresentation.fg_ker g hg
  have hpre : (P.comap g).FG := by
    have h := Submodule.fg_ker_comp g P.mkQ hker (P.ker_mkQ.symm ▸ hP) hg
    rwa [LinearMap.ker_comp, Submodule.ker_mkQ] at h
  have : FinitePresentation R (P.comap g) := finitePresentation_fin hR n _ hpre
  let l : P.comap g →ₗ[R] P := g.restrict fun _ hx => hx
  have hl : Function.Surjective l := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hg x
    exact ⟨⟨y, hx⟩, rfl⟩
  apply Module.finitePresentation_of_surjective l hl
  rw [← Submodule.fg_map_iff _ (P.comap g).injective_subtype]
  have eq : (ker l).map (P.comap g).subtype = ker g := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_ker.mpr (congrArg Subtype.val (mem_ker.mp hy))
    · intro hx
      have h : x ∈ P.comap g := by rw [Submodule.mem_comap, mem_ker.mp hx]; exact P.zero_mem
      exact ⟨⟨x, h⟩, mem_ker.mpr (Subtype.ext (mem_ker.mp hx)), rfl⟩
  rwa [eq]

include hR in
/-- A map from a finite module to a finitely presented module has finitely
generated kernel. The image is finitely presented by the submodule criterion. -/
public theorem fg_ker [Module.Finite R M] [FinitePresentation R N] (f : M →ₗ[R] N) :
    (ker f).FG := by
  have : FinitePresentation R (range f) :=
    finitePresentation_submodule hR _ (Module.Finite.iff_fg.mp (Module.Finite.range f))
  rw [← ker_rangeRestrict]
  exact FinitePresentation.fg_ker f.rangeRestrict f.surjective_rangeRestrict

include hR in
/-- Kernels of maps between finitely presented left modules are finitely presented. -/
public theorem finitePresentation_ker [FinitePresentation R M] [FinitePresentation R N]
    (f : M →ₗ[R] N) : FinitePresentation R (ker f) :=
  finitePresentation_submodule hR _ (fg_ker hR f)

/-- For the cokernel, a finitely generated source suffices over any ring. -/
public theorem finitePresentation_coker [Module.Finite R M] [FinitePresentation R N]
    (f : M →ₗ[R] N) : FinitePresentation R (N ⧸ range f) := by
  apply Module.finitePresentation_of_surjective _ (range f).mkQ_surjective
  rw [Submodule.ker_mkQ]
  exact Module.Finite.iff_fg.mp (Module.Finite.range f)

end HigherAlgebra.LeftCoherent
