module

public import HASpec.Ch01.S03.S02.I007
import HigherAlgebra.DGCategory.Nerve.AdditiveFunctor
import HigherAlgebra.DGCategory.Nerve.ModelMaps
import HigherAlgebra.DGCategory.Nerve.Quasicategory

/-! # Proof of Higher Algebra, Definition 1.3.2.7 -/

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory

universe v u

private theorem isZero_iff_isZero_obj {A : Type u} [Category.{v} A] [Preadditive A]
    {P : ObjectProperty A} (X : P.FullSubcategory) : IsZero X ↔ IsZero X.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact ⟨congrArg fun f : X ⟶ X => f.hom, ObjectProperty.hom_ext _⟩

/-- Higher Algebra, Definition 1.3.2.7. The derived ∞-category of an abelian category with enough
projective objects exists and is unique, and it is a full subcategory of the ∞-category of chain
complexes. -/
theorem HABook.derivedInfinityCategory : HASpec.derivedInfinityCategory.{v, u} := by
  intro A _ _ _ Map d comp IsSub Fam Eqn op NerveData ChMinus ChAll incl
  let model {B : Type u} [Category.{v} B] [Preadditive B] (Q : ObjectProperty (ChainComplex B ℤ))
      {N : SSet} (e : NerveData Q N) : (fullChainComplexDGCategory Q).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  let M := (fullChainComplexDGCategory ChMinus).nerveModel
  refine ⟨⟨M.toSSet, ⟨fun n => (M.equiv n).trans (Equiv.subtypeEquivRight
      isCoherent_fullChainComplexDGCategory_iff), fun m n α s => (M.equiv_map m n α s).trans
        (pullback_fullChainComplexDGCategory _ _)⟩⟩, fun N e => ⟨(model _ e).quasicategory,
    (model _ e).vertex_bijective, fun N' e' => ?_, fun N' e' => ?_⟩⟩
  · obtain ⟨Φ, h, h'⟩ := (model _ e').existsUnique_iso_nerveModel (model _ e)
    exact ⟨Φ, fun n s => Subtype.ext (Subtype.ext_iff.1 (h n s) :),
      fun Ψ hΨ => h' Ψ fun n s => Subtype.ext (Subtype.ext_iff.1 (hΨ n s) :)⟩
  · obtain ⟨j, hj, h, h'⟩ := exists_mono_nerve_of_fullSubcategory (Q := ChMinus) (Q' := ChAll)
      (fun _ _ => trivial) (model _ e) (model _ e')
    refine ⟨j, hj, h, fun n t => (h' n t).trans (forall_congr' fun i => ?_)⟩
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₂.mono fun k hk => (isZero_iff_isZero_obj _).1 hk, h₁⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₂, h₁.mono fun k hk => (isZero_iff_isZero_obj _).2 hk⟩
