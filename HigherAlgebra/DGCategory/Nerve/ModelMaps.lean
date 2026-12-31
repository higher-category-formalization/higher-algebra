module

public import HigherAlgebra.DGCategory.Nerve.Basic

/-!
# Maps into a differential graded nerve

A map from a simplicial set `K` to a differential graded nerve is the same as a coherent family for
each simplex of `K`, compatible with the action of monotone maps. The map is an isomorphism if every
coherent family belongs to exactly one simplex.

In particular, any two models of the differential graded nerve are isomorphic, by a unique
isomorphism that keeps the families.
-/

public section

open CategoryTheory
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C} (M : D.NerveModel)

variable {M} in
/-- Two maps into a differential graded nerve are equal if they give the same families. -/
theorem hom_ext {K : SSet.{max w v}} {f g : K ⟶ M.toSSet}
    (h : ∀ (n : ℕ) (s : K _⦋n⦌),
      M.equiv n (f.app (.op ⦋n⦌) s) = M.equiv n (g.app (.op ⦋n⦌) s)) : f = g := by
  ext ⟨⟨n⟩⟩ s
  exact (M.equiv n).injective (h n s)

variable {K : SSet.{max w v}} (T : ∀ n : ℕ, K _⦋n⦌ → D.CoherentFamily n)
  (hT : ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : K _⦋n⦌),
    (T m (K.map α.op s)).1 = D.pullback α.toOrderHom (T n s).1)

include hT

/-- Coherent families for the simplices of `K` that are compatible with monotone maps give a unique
map from `K` to the differential graded nerve. -/
theorem existsUnique_hom :
    ∃! f : K ⟶ M.toSSet, ∀ (n : ℕ) (s : K _⦋n⦌), M.equiv n (f.app (.op ⦋n⦌) s) = T n s := by
  refine ⟨{ app := fun Δ => ↾fun s => (M.equiv Δ.unop.len).symm (T Δ.unop.len s)
            naturality := ?_ }, fun n s => Equiv.apply_symm_apply _ _,
    fun g hg => hom_ext fun n s => (hg n s).trans (Equiv.apply_symm_apply _ _).symm⟩
  rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ α
  refine ConcreteCategory.hom_ext _ _ fun s => (M.equiv m).injective (Subtype.ext ?_)
  refine (congrArg Subtype.val (Equiv.apply_symm_apply (M.equiv m) _)).trans ?_
  refine Eq.trans ?_ (M.equiv_map m n α.unop _).symm
  exact (hT m n α.unop s).trans (congrArg (fun x => D.pullback α.unop.toOrderHom x.1)
    (Equiv.apply_symm_apply (M.equiv n) _).symm)

/-- If every coherent family belongs to exactly one simplex of `K`, then the map from `K` to the
differential graded nerve is an isomorphism. -/
theorem existsUnique_iso (h : ∀ n, Function.Bijective (T n)) :
    ∃! Φ : K ≅ M.toSSet, ∀ (n : ℕ) (s : K _⦋n⦌), M.equiv n (Φ.hom.app (.op ⦋n⦌) s) = T n s := by
  obtain ⟨f, hf, -⟩ := M.existsUnique_hom T hT
  have : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨⟨n⟩⟩
    refine (isIso_iff_bijective _).2 ((M.equiv n).bijective.of_comp_iff' _ |>.1 ?_)
    exact (funext (hf n) : M.equiv n ∘ f.app (.op ⦋n⦌) = T n) ▸ h n
  exact ⟨asIso f, hf, fun Φ hΦ => Iso.ext (hom_ext fun n s => (hΦ n s).trans (hf n s).symm)⟩

omit hT in
/-- Two models of the differential graded nerve are isomorphic, by a unique isomorphism that keeps
the families. -/
theorem existsUnique_iso_nerveModel (N : D.NerveModel) :
    ∃! Φ : N.toSSet ≅ M.toSSet, ∀ (n : ℕ) (s : N.toSSet _⦋n⦌),
      M.equiv n (Φ.hom.app (.op ⦋n⦌) s) = N.equiv n s :=
  M.existsUnique_iso (fun n => N.equiv n) N.equiv_map fun n => (N.equiv n).bijective

end HigherAlgebra.DGCategory.NerveModel
