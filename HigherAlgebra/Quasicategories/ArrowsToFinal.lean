module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Quasicategories.CellExtension

/-!
# Families of arrows to final vertices

Let `C` be a simplicial set with a final vertex. A family of arrows with final targets extends along
every monomorphism of parameters, if the family of the sources extends. In particular, every map
`B ⟶ C` is the family of sources of a family of arrows with final targets.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {A B C : SSet.{u}}

/-- The inclusion of `K` in the product with a simplicial set `T`, at the vertex `v` of `T`. -/
private noncomputable abbrev slice {T : SSet.{u}} (v : T _⦋0⦌) (K : SSet.{u}) : K ⟶ T ⊗ K :=
  lift (SSet.const v) (𝟙 _)

private theorem edge_cases {m : ℕ} (t : (Δ[1] : SSet.{u}) _⦋m⦌) :
    (∀ (K : SSet.{u}) (x : K _⦋m⦌),
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app _ x = t) ∨
    SSet.stdSimplex.obj₀Equiv.symm 1 =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op t := by
  by_cases h : SSet.stdSimplex.asOrderHom t (Fin.last m) = 1
  · refine .inr (SSet.stdSimplex.ext _ _ fun k => ?_)
    exact h.symm
  · refine .inl fun K x => SSet.stdSimplex.ext _ _ fun k => ?_
    have := (SSet.stdSimplex.asOrderHom t).monotone (Fin.le_last k)
    change 0 = SSet.stdSimplex.asOrderHom t k
    revert this h
    generalize SSet.stdSimplex.asOrderHom t k = r, SSet.stdSimplex.asOrderHom t (Fin.last m) = r'
    revert r r'
    decide

private theorem const_app_zero {K X : SSet.{u}} (x : X _⦋0⦌) (y : K _⦋0⦌) :
    (SSet.const x : K ⟶ X).app _ y = x := by
  simp

/-- Let `i : A ⟶ B` be a monomorphism, `f` a family of arrows over `A` with final targets, and `b`
an extension of the sources of `f` to `B`. Then `f` extends to a family of arrows over `B` with the
sources `b` and with final targets. -/
theorem exists_extension_of_isFinal {z : C _⦋0⦌} (hz : IsFinal C z) (i : A ⟶ B) [Mono i]
    (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (b : B ⟶ C)
    (h : f ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) C = i ≫ b)
    (hf : ∀ v, IsFinal C ((f ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C).app (op ⦋0⦌) v)) :
    ∃ a : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C, i ≫ a = f ∧
      a ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) C = b ∧
      ∀ v, IsFinal C ((a ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C).app (op ⦋0⦌) v) := by
  let J := Option (Option { v : B _⦋0⦌ // ∀ a, i.app (op ⦋0⦌) a ≠ v })
  let K (j : J) : SSet.{u} := match j with
    | none => (Δ[1] : SSet.{u}) ⊗ A
    | some none => B
    | some (some _) => Δ[0]
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  let l (j : J) : K j ⟶ (Δ[1] : SSet.{u}) ⊗ B := match j with
    | none => _ ◁ i
    | some none => slice v₀ B
    | some (some v) => SSet.const (v₁, v.1)
  let g (j : J) : K j ⟶ C := match j with
    | none => uncurry f
    | some none => b
    | some (some _) => SSet.const z
  have hi (m) : Function.Injective (i.app (op ⦋m⦌)) := (mono_iff_injective _).1 inferInstance
  have c₁ (m : ℕ) (x : ((Δ[1] : SSet.{u}) ⊗ A) _⦋m⦌) (y : B _⦋m⦌)
      (hxy : (_ ◁ i : _ ⟶ (Δ[1] : SSet.{u}) ⊗ B).app _ x = (slice v₀ B).app _ y) :
      (uncurry f).app _ x = b.app _ y := by
    obtain ⟨t, a⟩ := x
    obtain rfl : t = _ := congrArg Prod.fst hxy
    obtain rfl : i.app _ a = y := congrArg Prod.snd hxy
    rw [comp_evalAtVertex] at h
    exact ConcreteCategory.congr_hom (congr_app h (op ⦋m⦌)) a
  have c₂ (m : ℕ) (x : ((Δ[1] : SSet.{u}) ⊗ A) _⦋m⦌) (v : { v : B _⦋0⦌ // ∀ a, i.app _ a ≠ v })
      (y : (Δ[0] : SSet.{u}) _⦋m⦌) :
      (_ ◁ i : _ ⟶ (Δ[1] : SSet.{u}) ⊗ B).app _ x ≠ (SSet.const (v₁, v.1)).app _ y := by
    intro hxy
    let α := (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op
    refine v.2 (A.map α x.2) ?_
    have h₁ := ConcreteCategory.congr_hom
      ((SSet.const (v₁, v.1) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ B).naturality α) y
    have h₂ := ConcreteCategory.congr_hom (i.naturality α) x.2
    refine h₂.trans ((congrArg (B.map α) (congrArg Prod.snd hxy)).trans ?_)
    exact congrArg Prod.snd (h₁.symm.trans
      (const_app_zero (X := (Δ[1] : SSet.{u}) ⊗ B) (v₁, v.1) ((Δ[0] : SSet.{u}).map α y)))
  have c₃ (m : ℕ) (x : B _⦋m⦌) (v : B _⦋0⦌) (y : (Δ[0] : SSet.{u}) _⦋m⦌) :
      (slice v₀ B).app _ x ≠ (SSet.const (v₁, v)).app _ y := by
    intro hxy
    have := congrArg (fun w => SSet.stdSimplex.asOrderHom w.1 0) hxy
    exact absurd (show (0 : Fin 2) = 1 from this) (by decide)
  obtain ⟨F, hF⟩ := exists_extension_of_family l g (by
    rintro (_ | _ | v) (_ | _ | w) m x y hxy
    · have h₁ := congrArg Prod.fst hxy
      have h₂ := congrArg Prod.snd hxy
      exact congrArg _ (Prod.ext h₁ (hi m h₂))
    · exact c₁ m x y hxy
    · exact absurd hxy (c₂ m x w y)
    · exact (c₁ m y x hxy.symm).symm
    · exact congrArg _ (congrArg Prod.snd hxy)
    · exact absurd hxy (c₃ m x w.1 y)
    · exact absurd hxy.symm (c₂ m y v x)
    · exact absurd hxy.symm (c₃ m y v.1 x)
    · rfl) (by
    rintro m ⟨t, x⟩
    rcases edge_cases t with ht | ht
    · exact .inl ⟨some none, x, Prod.ext (ht B x) rfl⟩
    by_cases hv : ∃ a, i.app (op ⦋0⦌) a = B.map (SimplexCategory.const _ _ (Fin.last m)).op x
    · obtain ⟨a, ha⟩ := hv
      refine .inr (.inr ⟨none, (v₁, a), Prod.ext ht ha, ?_⟩)
      have := hf a
      rwa [comp_evalAtVertex] at this
    · exact .inr (.inr ⟨some (some ⟨_, not_exists.1 hv⟩), SSet.stdSimplex.obj₀Equiv.symm 0,
        (const_app_zero _ _).trans (Prod.ext ht rfl), (const_app_zero z _).symm ▸ hz⟩))
  refine ⟨curry F, ?_, ?_, fun v => ?_⟩
  · rw [← curry_natural_left]
    exact (congrArg curry (hF none)).trans (curry_uncurry _)
  · rw [comp_evalAtVertex, uncurry_curry]
    exact hF (some none)
  · rw [comp_evalAtVertex, uncurry_curry]
    by_cases hv : ∃ a, i.app (op ⦋0⦌) a = v
    · obtain ⟨a, rfl⟩ := hv
      have := hf a
      rw [comp_evalAtVertex, ← show _ = uncurry f from hF none] at this
      exact this
    · have := hF (some (some ⟨v, not_exists.1 hv⟩))
      have h := ConcreteCategory.congr_hom (congr_app this (op ⦋0⦌))
        (SSet.stdSimplex.obj₀Equiv.symm 0)
      have h' : F.app (op ⦋0⦌) (v₁, v) = z :=
        (congrArg (F.app (op ⦋0⦌)) (const_app_zero (v₁, v) _).symm).trans
          (h.trans (const_app_zero z _))
      have h'' : (slice v₁ B ≫ F).app (op ⦋0⦌) v = z := by
        rw [← h']
        exact congrArg (F.app (op ⦋0⦌)) (Prod.ext (const_app_zero v₁ v) rfl)
      exact h''.symm ▸ hz

end HigherAlgebra.Quasicategories
