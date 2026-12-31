module

public import HASpec.Ch04.S07.S02.I002
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

public section

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

namespace HABook

private theorem mono_op_nerve {A B : Type} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) [F.Faithful] (hF : Function.Injective F.obj) :
    Mono (nerveMap (AsSmall.down ⋙ F.op ⋙ (AsSmall.up : Bᵒᵖ ⥤ AsSmall.{u} Bᵒᵖ))) := by
  have : (AsSmall.down ⋙ F.op ⋙ (AsSmall.up : Bᵒᵖ ⥤ AsSmall.{u} Bᵒᵖ)).Faithful := by
    change (AsSmall.equiv.inverse ⋙ F.op ⋙ AsSmall.equiv.functor).Faithful
    infer_instance
  apply ReedyStage.mono_nerveMap_of_obj_injective
  intro a b h
  apply ULift.ext
  apply Opposite.unop_injective
  exact hF (congrArg (fun x : AsSmall.{u} Bᵒᵖ => (AsSmall.down.obj x).unop) h)

/-- The canonical simplex inclusions are monomorphisms. A split extension can be
tested up to homotopy, and exact split extensions compose with functors. -/
theorem splitSimplicialObject : HASpec.splitSimplicialObject.{u} := by
  delta HASpec.splitSimplicialObject
  intro PreservesBot hPreservesBot ΔNegInf shiftMap j₀ j NDelta NPlus NNegInf i₁ i₂
  have mono₁ : Mono i₁ :=
    mono_op_nerve AugmentedSimplexCategory.inclusion (fun _ _ h => WithInitial.of.inj h)
  have mono₂ : Mono i₂ := by
    have : j.Faithful := ⟨by
      intro a b f g h
      cases a <;> cases b
      · rename_i a b
        change @Eq (a ⟶ b) f g
        ext i
        exact Nat.succ.inj (congrArg
          (fun k : j.obj (.of a) ⟶ j.obj (.of b) => (k.hom.toOrderHom i.succ).val) h)
      · exact PEmpty.elim f
      · exact Subsingleton.elim f g
      · exact Subsingleton.elim f g⟩
    apply mono_op_nerve j
    intro a b h
    have lenEq := congrArg (fun x : ΔNegInf => x.obj.len) h
    cases a <;> cases b
    · exact congrArg WithInitial.of (SimplexCategory.ext (Nat.succ.inj lenEq))
    · exact Nat.noConfusion lenEq
    · exact Nat.noConfusion lenEq
    · rfl
  refine ⟨mono₁, mono₂, ?_⟩
  intro C _ IsSplitAug IsSplit
  refine ⟨?_, ?_, ?_⟩
  · intro U
    constructor
    · rintro ⟨V, rfl⟩
      exact ⟨V, AreHomotopic.refl _⟩
    · rintro ⟨V, h⟩
      exact LeanFormalizations.Quasicategories.exists_extension_of_functionSpaceIsoClass_eq i₂ V U
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  · intro U
    constructor
    · rintro ⟨Uplus, h₁, V, h₂⟩
      exact ⟨V, by rw [Category.assoc, h₂, h₁]⟩
    · rintro ⟨V, h⟩
      exact ⟨i₂ ≫ V, by simpa only [Category.assoc] using h, V, rfl⟩
  · intro D _ G
    constructor
    · rintro U ⟨V, h⟩
      exact ⟨V ≫ G, by rw [← Category.assoc, h]⟩
    · rintro U ⟨Uplus, h₁, V, h₂⟩
      exact ⟨Uplus ≫ G, by rw [← Category.assoc, h₁], V ≫ G, by rw [← Category.assoc, h₂]⟩

end HABook
