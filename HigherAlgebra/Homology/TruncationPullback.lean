module

public import HigherAlgebra.Homology.TruncatedChainMap
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HigherToposTheory.Chapter4.DoldKanMappingFibers

/-!
# Pullbacks of truncated chain complexes

A chain map `φ : M ⟶ N` of unbounded chain complexes restricts to a chain map of the truncations of
`M` and `N` to degrees `≥ 0`. We prove that truncation preserves pullback squares. The squares are
described by elements in each degree. A square of chain complexes is a pullback if it is so in each
degree. In degree `0` the elements of the truncation are the cycles, and an element of the corner
is a cycle if its two components are cycles.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory.DoldKanMappingFibers

universe v v' u

namespace HigherAlgebra.Homology.IsTruncation

variable {k : Type u} [Ring k] {M N P Q : ChainComplex (ModuleCat.{v} k) ℤ}
  {S T U V : ChainComplex AddCommGrpCat.{v'} ℕ}
  {iM : ∀ n : ℕ, S.X n →+ M.X (n : ℤ)} {iN : ∀ n : ℕ, T.X n →+ N.X (n : ℤ)}
  {iP : ∀ n : ℕ, U.X n →+ P.X (n : ℤ)} {iQ : ∀ n : ℕ, V.X n →+ Q.X (n : ℤ)}

private theorem hom_d_apply (φ : M ⟶ N) (p q : ℤ) (x : M.X p) :
    N.d p q (φ.f p x) = φ.f q (M.d p q x) :=
  ConcreteCategory.congr_hom (φ.comm p q) x

/-- A chain map restricts to the truncations. -/
theorem exists_map (hM : IsTruncation M S iM) (hN : IsTruncation N T iN) (φ : M ⟶ N) :
    ∃ t : S ⟶ T, ∀ n x, iN n (t.f n x) = φ.f n (iM n x) :=
  hN.exists_hom (φ := fun n => (φ.f n).hom.toAddMonoidHom.comp (iM n))
    ⟨fun n z => (hom_d_apply φ _ _ _).trans (congrArg (φ.f n) (hM.map_d n z).symm), fun z =>
      (hom_d_apply φ _ _ _).trans ((congrArg (φ.f (-1)) (hM.isChainMap.2 z)).trans (map_zero _))⟩

/-- A chain map that is surjective in positive degrees is still so after truncation. -/
theorem surjective_map (hM : IsTruncation M S iM) (hN : IsTruncation N T iN) {φ : M ⟶ N}
    {t : S ⟶ T} (ht : ∀ n x, iN n (t.f n x) = φ.f n (iM n x)) {n : ℕ} (hn : 0 < n)
    (hφ : Function.Surjective (φ.f n)) : Function.Surjective (t.f n) := fun x => by
  obtain ⟨y, hy⟩ := hφ (iN n x)
  obtain ⟨z, rfl⟩ := (hM.bijective n hn).2 y
  exact ⟨z, hN.injective n ((ht n z).trans hy)⟩

/-- Truncation preserves pullback squares. The hypotheses on `φ`, `ψ`, `α` and `β` say that the
elements of `M` in each degree are the pairs of elements of `N` and `P` with the same image in
`Q`. -/
theorem isPullback (hM : IsTruncation M S iM) (hN : IsTruncation N T iN)
    (hP : IsTruncation P U iP) (hQ : IsTruncation Q V iQ)
    {φ : M ⟶ N} {ψ : M ⟶ P} {α : N ⟶ Q} {β : P ⟶ Q} (w : φ ≫ α = ψ ≫ β)
    (inj : ∀ p x y, φ.f p x = φ.f p y → ψ.f p x = ψ.f p y → x = y)
    (surj : ∀ p x y, α.f p x = β.f p y → ∃ z, φ.f p z = x ∧ ψ.f p z = y)
    {f : S ⟶ T} {g : S ⟶ U} {a : T ⟶ V} {b : U ⟶ V}
    (hf : ∀ n x, iN n (f.f n x) = φ.f n (iM n x)) (hg : ∀ n x, iP n (g.f n x) = ψ.f n (iM n x))
    (ha : ∀ n x, iQ n (a.f n x) = α.f n (iN n x)) (hb : ∀ n x, iQ n (b.f n x) = β.f n (iP n x)) :
    IsPullback f g a b := by
  have hw : f ≫ a = g ≫ b := by
    ext n x
    refine hQ.injective n ((ha n _).trans ((congrArg (α.f n) (hf n x)).trans (Eq.trans ?_
      ((hb n _).trans (congrArg (β.f n) (hg n x))).symm)))
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom w n) (iM n x)
  refine isPullback_of_f hw fun n => (addCommGrp_isPullback_iff _ _ _ _).2
    ⟨HomologicalComplex.congr_hom hw n, fun x y h₁ h₂ => hM.injective n (inj n _ _ ?_ ?_),
      fun x y h => ?_⟩
  · rw [← hf, ← hf, h₁]
  · rw [← hg, ← hg, h₂]
  · obtain ⟨z, hx, hy⟩ := surj n (iN n x) (iP n y) (by rw [← ha, ← hb, h])
    have : ∃ s, iM n s = z := by
      obtain rfl | hn := n.eq_zero_or_pos
      · refine (hM.exists_eq_iff z).2 (inj (-1) _ _ ?_ ?_)
        · rw [← hom_d_apply, hx, map_zero]; exact hN.isChainMap.2 x
        · rw [← hom_d_apply, hy, map_zero]; exact hP.isChainMap.2 y
      · exact (hM.bijective n hn).2 z
    obtain ⟨s, rfl⟩ := this
    exact ⟨s, hN.injective n ((hf n s).trans hx), hP.injective n ((hg n s).trans hy)⟩

end HigherAlgebra.Homology.IsTruncation
