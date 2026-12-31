module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory MonoidalClosed HigherToposTheory
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 4.7.2.13 (p. 682). Let `C` be an ∞-category, and let `X` denote the
full subcategory of `Fun(N(Δ₊ᵒᵖ), C)` spanned by the split augmented simplicial objects of `C`
(that is, the essential image of the restriction functor `Fun(N(Δ₋∞ᵒᵖ), C) ⟶ Fun(N(Δ₊ᵒᵖ), C)`).
Then `X` is stable under retracts in `Fun(N(Δ₊ᵒᵖ), C)`.

`Δ₋∞` (Notation 4.7.2.1) is the wide subcategory of `SimplexCategory` on maps preserving `0`,
with canonical inclusion `j : Δ₊ ⥤ Δ₋∞`. `i₂ : N(Δ₊ᵒᵖ) ⟶ N(Δ₋∞ᵒᵖ)` is the induced nerve map.
An object `X` of `((ihom NPlus).obj C).HomotopyCategory` belongs to the essential image of
restriction along `i₂` if there exists `U' : N(Δ₋∞ᵒᵖ) ⟶ C` with `AreHomotopic (i₂ ≫ U')` to the
augmented simplicial object corresponding to `X`. Being a retract in the ∞-category
`Fun(N(Δ₊ᵒᵖ), C)` is `Nonempty (Retract Y X)` in its homotopy category. -/
def splitAugmentedStableUnderRetracts : Prop :=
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
  let NPlus : SSet.{u} := nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ)
  let NNegInf : SSet.{u} := nerve (AsSmall.{u} ΔNegInfᵒᵖ)
  let i₂ : NPlus ⟶ NNegInf := nerveMap (AsSmall.down ⋙ j.op ⋙ AsSmall.up)
  ∀ (C : SSet.{u}) [C.Quasicategory],
    let FunPlus : SSet.{u} := (ihom NPlus).obj C
    let IsSplitAug : ObjectProperty FunPlus.HomotopyCategory := fun X =>
      ∃ U' : NNegInf ⟶ C,
        AreHomotopic (i₂ ≫ U') ((SSet.functionSpaceVertexEquiv NPlus C).symm
          (SSet.HomotopyCategory.objEquiv X))
    ∀ X Y : FunPlus.HomotopyCategory, IsSplitAug X → Nonempty (Retract Y X) → IsSplitAug Y

end HASpec
