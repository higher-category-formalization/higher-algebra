module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.7.2.2 (p. 677), with Notation 4.7.2.1. Let `C` be an ∞-category.
An augmented simplicial object `U : N(Δ₊)ᵒᵖ ⟶ C` is split if it extends to a functor
`N(Δ₋∞)ᵒᵖ ⟶ C`. A simplicial object `U : N(Δ)ᵒᵖ ⟶ C` is split if it extends to a split augmented
simplicial object. Given a functor `G : D ⟶ C`, an (augmented) simplicial object `U` of `D` is
`G`-split if `U ≫ G` is split in `C`.

**Notation 4.7.2.1.** The category `Δ₋∞` has objects `[n] ∪ {-∞}` for `n ≥ -1` and nondecreasing
maps preserving the least element `-∞`. Identifying `[n] ∪ {-∞}` with `⦋n + 1⦌` (where `0` stands
for `-∞` and `i.succ` for `i ∈ [n]`), `Δ₋∞` is the wide subcategory `WideSubcategory PreservesBot`
of `SimplexCategory` on maps `f` with `f.toOrderHom 0 = 0`. The inclusion `j : Δ₊ ⥤ Δ₋∞` sends
`star` (`[-1]`) to `⦋0⦌`, `of ⦋n⦌` to `⦋n + 1⦌`, and each morphism `f : ⦋m⦌ ⟶ ⦋n⦌` to the map
sending `0 ↦ 0` and `i.succ ↦ (f i).succ` (whose preimage of `0` is `{0}`).

Using `AsSmall.{u}` to place the nerves of `Δᵒᵖ`, `Δ₊ᵒᵖ`, and `Δ₋∞ᵒᵖ` in universe `u`, let
`i₁ : N(Δᵒᵖ) ⟶ N(Δ₊ᵒᵖ)` and `i₂ : N(Δ₊ᵒᵖ) ⟶ N(Δ₋∞ᵒᵖ)` be the nerve inclusions. The statement
verifies the basic properties of Definition 4.7.2.2:
1. Both `i₁` and `i₂` are monomorphisms.
2. Because `i₂` is a monomorphism and `C` is a quasicategory, an augmented simplicial object
   `U : N(Δ₊ᵒᵖ) ⟶ C` is split (strictly extends along `i₂`) if and only if it lies in the essential
   image of restriction along `i₂` (extends up to homotopy).
3. A simplicial object `U : N(Δᵒᵖ) ⟶ C` is split (extends to a split augmented simplicial object)
   if and only if it extends directly along `i₁ ≫ i₂`.
4. For any functor `G : D ⟶ C` between quasicategories, every split (augmented) simplicial object
   of `D` is `G`-split. -/
def splitSimplicialObject : Prop :=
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
  Mono i₁ ∧ Mono i₂ ∧
  ∀ (C : SSet.{u}) [C.Quasicategory],
    let IsSplitAug (U : NPlus ⟶ C) : Prop := ∃ U' : NNegInf ⟶ C, i₂ ≫ U' = U
    let IsSplit (U : NDelta ⟶ C) : Prop := ∃ Uplus : NPlus ⟶ C, i₁ ≫ Uplus = U ∧ IsSplitAug Uplus
    (∀ U : NPlus ⟶ C, IsSplitAug U ↔ ∃ U' : NNegInf ⟶ C, AreHomotopic (i₂ ≫ U') U) ∧
    (∀ U : NDelta ⟶ C, IsSplit U ↔ ∃ U' : NNegInf ⟶ C, (i₁ ≫ i₂) ≫ U' = U) ∧
    ∀ (D : SSet.{u}) [D.Quasicategory] (G : D ⟶ C),
      (∀ U : NPlus ⟶ D, (∃ U' : NNegInf ⟶ D, i₂ ≫ U' = U) → IsSplitAug (U ≫ G)) ∧
      (∀ U : NDelta ⟶ D,
        (∃ Uplus : NPlus ⟶ D, i₁ ≫ Uplus = U ∧ ∃ U' : NNegInf ⟶ D, i₂ ≫ U' = Uplus) →
        IsSplit (U ≫ G))

end HASpec
