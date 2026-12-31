module

public import HASpec.Ch04.S07.S02.I011
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Opposites

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

namespace HABook

private def PreservesBot : MorphismProperty SimplexCategory :=
  fun _ _ f => f.toOrderHom 0 = 0

private instance : PreservesBot.IsMultiplicative where
  id_mem _ := rfl
  comp_mem f g hf hg := by
    change g.toOrderHom (f.toOrderHom 0) = 0
    rw [hf, hg]

private abbrev PointedSimplex := WideSubcategory PreservesBot

/-- Extend an ordinal map by sending the new least element to zero. -/
private def extendAtBot {a b : SimplexCategory} (f : a ⟶ b) :
    (⟨⦋a.len + 1⦌⟩ : PointedSimplex) ⟶ (⟨b⟩ : PointedSimplex) :=
  ⟨SimplexCategory.Hom.mk ⟨Fin.cases 0 f.toOrderHom, by
    intro i j hij
    revert hij
    refine Fin.cases (fun _ => Fin.zero_le _) (fun i' => ?_) i
    exact Fin.cases (fun h => absurd h (by simp))
      (fun j' h => f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)) j⟩, by
    unfold PreservesBot
    rfl⟩

private def adjoinBot : SimplexCategory ⥤ PointedSimplex where
  obj a := ⟨⦋a.len + 1⦌⟩
  map f := extendAtBot (SimplexCategory.Hom.mk
    ((Fin.succOrderEmb _).toOrderHom.comp f.toOrderHom))
  map_id a := by
    apply WideSubcategory.hom_ext
    ext i
    exact Fin.cases rfl (fun _ => rfl) i
  map_comp f g := by
    apply WideSubcategory.hom_ext
    ext i
    exact Fin.cases rfl (fun _ => rfl) i

private abbrev forgetBot : PointedSimplex ⥤ SimplexCategory :=
  wideSubcategoryInclusion PreservesBot

/-- A bottom-preserving map out of an extended ordinal is determined on the old ordinal. -/
private def adjoinBotHomEquiv (a : SimplexCategory) (b : PointedSimplex) :
    (adjoinBot.obj a ⟶ b) ≃ (a ⟶ forgetBot.obj b) where
  toFun f := SimplexCategory.Hom.mk
    (f.hom.toOrderHom.comp (Fin.succOrderEmb _).toOrderHom)
  invFun f := extendAtBot f
  left_inv f := by
    apply WideSubcategory.hom_ext
    ext i
    exact Fin.cases (congrArg Fin.val f.property.symm) (fun _ => rfl) i
  right_inv f := by
    ext i
    rfl

private def adjoinBotAdjunction : adjoinBot ⊣ forgetBot :=
  Adjunction.mkOfHomEquiv
    { homEquiv := adjoinBotHomEquiv
      homEquiv_naturality_left_symm := by
        intro a' a b f g
        apply WideSubcategory.hom_ext
        ext i
        exact Fin.cases rfl (fun _ => rfl) i
      homEquiv_naturality_right := by
        intro a b b' f g
        ext i
        rfl }

private instance : adjoinBot.Faithful where
  map_injective {a b} {f g} h := by
    ext i
    exact Nat.succ.inj (congrArg
      (fun k : adjoinBot.obj a ⟶ adjoinBot.obj b => (k.hom.toOrderHom i.succ).val) h)

private abbrev adjoinBotOp : AsSmall.{u} SimplexCategoryᵒᵖ ⥤
    AsSmall.{u} PointedSimplexᵒᵖ :=
  AsSmall.down ⋙ adjoinBot.op ⋙ AsSmall.up

private theorem adjoinBotOp_cofinal_and_mono :
    IsCofinal (nerveMap adjoinBotOp.{u}) ∧ Mono (nerveMap adjoinBotOp.{u}) := by
  let e : SimplexCategoryᵒᵖ ≌ AsSmall.{u} SimplexCategoryᵒᵖ := AsSmall.equiv
  let e' : PointedSimplexᵒᵖ ≌ AsSmall.{u} PointedSimplexᵒᵖ := AsSmall.equiv
  let adj := (e'.symm.toAdjunction.comp adjoinBotAdjunction.op).comp e.toAdjunction
  have hcofinal : IsCofinal (nerveMap adjoinBotOp.{u}) :=
    (isCofinal_nerveMap_iff _).2 fun b =>
      isWeaklyContractible_nerve_of_isInitial (mkInitialOfLeftAdjoint _ adj b)
  have : adjoinBotOp.{u}.Faithful := by
    change (e.inverse ⋙ adjoinBot.op ⋙ e'.functor).Faithful
    infer_instance
  refine ⟨hcofinal, ReedyStage.mono_nerveMap_of_obj_injective _ ?_⟩
  intro a b h
  apply ULift.ext
  apply Opposite.unop_injective
  apply SimplexCategory.ext
  exact Nat.succ.inj (congrArg (fun x : AsSmall.{u} PointedSimplexᵒᵖ =>
    (AsSmall.down.obj x).unop.obj.len) h)

/-- A split simplicial object lifts to a split simplicial object along a right fibration
(HA Corollary 4.7.2.11). -/
public theorem splitSimplicialOfRightFibration : HASpec.splitSimplicialOfRightFibration.{u} := by
  unfold HASpec.splitSimplicialOfRightFibration
  intro P hP ΔNegInf shiftMap j₀ j NDelta NPlus NNegInf i₁ i₂ IsSplit Cbar C _ _ f hf U hU
  obtain ⟨Vplus, hplus, V, hV⟩ := hU
  -- The reviewed composite is the nerve of the opposite least-element inclusion.
  have hindex : i₁ ≫ i₂ = nerveMap adjoinBotOp.{u} := rfl
  have hanodyne : IsRightAnodyne (i₁ ≫ i₂) := by
    rw [hindex]
    obtain ⟨hcofinal, hmono⟩ := adjoinBotOp_cofinal_and_mono.{u}
    exact (@isCofinal_iff_isRightAnodyne_of_mono _ _ _ hmono).1 hcofinal
  have square : CommSq U (i₁ ≫ i₂) f V := ⟨by rw [Category.assoc, hV, hplus]⟩
  have := hanodyne f hf
  exact ⟨i₂ ≫ square.lift, (Category.assoc _ _ _).symm.trans square.fac_left,
    square.lift, rfl⟩

end HABook
