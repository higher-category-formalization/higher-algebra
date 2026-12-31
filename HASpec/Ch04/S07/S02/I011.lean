module

public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 4.7.2.11 (p. 682). Let `f : Cbar ⟶ C` be a right fibration of
∞-categories and let `U` be a simplicial object of `Cbar`. If `U ≫ f` is a split simplicial object
of `C`, then `U` is a split simplicial object of `Cbar`.

`Δ₋∞` (Notation 4.7.2.1) is the wide subcategory of `SimplexCategory` on maps preserving `0`,
with canonical inclusion `j : Δ₊ ⥤ Δ₋∞` sending `star ↦ ⦋0⦌`, `of ⦋n⦌ ↦ ⦋n + 1⦌`, and
`f : ⦋m⦌ ⟶ ⦋n⦌` to the map fixing `0` and acting as `f` on successors. A simplicial object
`V : N(Δᵒᵖ) ⟶ X` is split (Definition 4.7.2.2) if it extends to an augmented simplicial object
`Vplus : N(Δ₊ᵒᵖ) ⟶ X` which in turn extends to `V' : N(Δ₋∞ᵒᵖ) ⟶ X`. `IsRightFibration f` is
HTT Definition 2.0.0.3. -/
def splitSimplicialOfRightFibration : Prop :=
  let PreservesBot : MorphismProperty SimplexCategory :=
    fun _ _ f => f.toOrderHom 0 = 0
  have : PreservesBot.IsMultiplicative :=
    { id_mem := fun _ => rfl
      comp_mem := fun f g hf hg => by
        change g.toOrderHom (f.toOrderHom 0) = 0
        rw [hf, hg] }
  let ΔNegInf := WideSubcategory PreservesBot
  let shiftMap {m n : SimplexCategory} (f : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
    SimplexCategory.Hom.mk ⟨fun i => Fin.cases 0 (fun t => (f.toOrderHom t).succ) i, by
      intro a b hab
      revert hab
      refine Fin.cases (fun _ => Fin.zero_le _) (fun a' =>
        Fin.cases (fun h => absurd h (by simp))
          (fun b' h => Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)))
          b) a⟩
  let j₀ : SimplexCategory ⥤ ΔNegInf :=
    { obj := fun m => ⟨⦋m.len + 1⦌⟩
      map := fun f => ⟨shiftMap f, rfl⟩
      map_id := fun m => by
        apply InducedWideCategory.Hom.ext; ext i; refine Fin.cases rfl (fun _ => rfl) i
      map_comp := fun f g => by
        apply InducedWideCategory.Hom.ext; ext i; refine Fin.cases rfl (fun _ => rfl) i }
  let j : AugmentedSimplexCategory ⥤ ΔNegInf :=
    WithInitial.lift (Z := (⟨⦋0⦌⟩ : ΔNegInf)) j₀
      (fun m => ⟨SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩, rfl⟩)
      (fun _ _ _ => by apply InducedWideCategory.Hom.ext; ext i; rfl)
  let NDelta : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)
  let NPlus : SSet.{u} := nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ)
  let NNegInf : SSet.{u} := nerve (AsSmall.{u} ΔNegInfᵒᵖ)
  let i₁ : NDelta ⟶ NPlus :=
    nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion.op ⋙ AsSmall.up)
  let i₂ : NPlus ⟶ NNegInf :=
    nerveMap (AsSmall.down ⋙ j.op ⋙ AsSmall.up)
  let IsSplit {X : SSet.{u}} (V : NDelta ⟶ X) : Prop :=
    ∃ Vplus : NPlus ⟶ X, i₁ ≫ Vplus = V ∧ ∃ V' : NNegInf ⟶ X, i₂ ≫ V' = Vplus
  ∀ (Cbar C : SSet.{u}) [Cbar.Quasicategory] [C.Quasicategory] (f : Cbar ⟶ C),
    IsRightFibration f →
    ∀ U : NDelta ⟶ Cbar, IsSplit (U ≫ f) → IsSplit U

end HASpec
