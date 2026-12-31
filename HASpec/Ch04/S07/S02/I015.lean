module

public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory MonoidalClosed
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 4.7.2.15 (p. 683), using Remark 4.7.2.14. Let `C` be an ∞-category
and let `X` be an augmented simplicial object of `C`. Then the following conditions are equivalent:
(1) `X` is split (extends along `i₂ : N(Δ₊ᵒᵖ) ⟶ N(Δ₋∞ᵒᵖ)`).
(2) There exists a simplicial object `U : N(Δᵒᵖ) ⟶ C` such that `X` is a retract of `T U` in the
    ∞-category `Fun(N(Δ₊ᵒᵖ), C)` of augmented simplicial objects of `C`.

Here `ρ₀ : Δ₊ ⥤ Δ` is the shift functor `[n] ↦ [0] ⋆ [n] ≅ [n + 1]` (sending `star ↦ ⦋0⦌`,
`of ⦋n⦌ ↦ ⦋n + 1⦌`, and `f : ⦋m⦌ ⟶ ⦋n⦌` to the map fixing `0` and acting as `f` on successors),
which factors the endofunctor `ρ` through `Δ ⊆ Δ₊` (Remark 4.7.2.14). Thus for a simplicial object
`U : N(Δᵒᵖ) ⟶ C`, the translated augmented simplicial object `T U : N(Δ₊ᵒᵖ) ⟶ C` is precomposition
`ρMap ≫ U`. Being a retract in `Fun(N(Δ₊ᵒᵖ), C)` is `Nonempty (Retract _ _)` in its homotopy
category. -/
def splitAugmentedIffRetractOfShift : Prop :=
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
  let ρ₀ : AugmentedSimplexCategory ⥤ SimplexCategory :=
    WithInitial.lift (Z := ⦋0⦌)
      { obj := fun m => ⦋m.len + 1⦌
        map := fun f => shiftMap f
        map_id := fun m => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        map_comp := fun f g => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
      (fun m => SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩)
      (fun _ _ _ => by ext i; rfl)
  let j : AugmentedSimplexCategory ⥤ ΔNegInf :=
    { obj := fun x => ⟨ρ₀.obj x⟩
      map := fun {x y} f => ⟨ρ₀.map f, by
        cases x with
        | star => cases y <;> rfl
        | of m =>
          cases y with
          | star => exact PEmpty.elim f
          | of n => rfl⟩
      map_id := fun x => by apply InducedWideCategory.Hom.ext; exact ρ₀.map_id x
      map_comp := fun f g => by apply InducedWideCategory.Hom.ext; exact ρ₀.map_comp f g }
  let NDelta : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)
  let NPlus : SSet.{u} := nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ)
  let NNegInf : SSet.{u} := nerve (AsSmall.{u} ΔNegInfᵒᵖ)
  let i₂ : NPlus ⟶ NNegInf := nerveMap (AsSmall.down ⋙ j.op ⋙ AsSmall.up)
  let ρMap : NPlus ⟶ NDelta := nerveMap (AsSmall.down ⋙ ρ₀.op ⋙ AsSmall.up)
  ∀ (C : SSet.{u}) [C.Quasicategory] (X : NPlus ⟶ C),
    (∃ X' : NNegInf ⟶ C, i₂ ≫ X' = X) ↔
      ∃ U : NDelta ⟶ C,
        Nonempty (Retract
          (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv NPlus C X))
          (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv NPlus C (ρMap ≫ U))))

end HASpec
