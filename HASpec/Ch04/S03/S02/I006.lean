module

public import HASpec.Ch04.S03.S02.I002
public import HigherToposTheory.Chapter2.SimplicialFactorizations

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (trivialKanFibrations)
open HASpec.Bimodules
open scoped Simplicial

universe u

namespace HASpec

namespace Bimodules

noncomputable section

/-- The induced forgetful functor `LMod(C_m)⊗_a ⟶ C⊗_+` over `Assoc⊗` (HA Proposition 4.3.2.6),
obtained by evaluating `LMod(C_m)⊗` at `m ∈ LM⊗` and restricting along `Assoc⊗ ↪ RM⊗`. -/
def forgetToCPlus {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    pullback (lModTensorProj q) assocPlusInclRM.{u} ⟶ pullback q assocPlusInclBM.{u} :=
  pullback.lift
    (pullback.fst (lModTensorProj q) assocPlusInclRM ≫
      lift (SSet.const (Y := LM.{u}) (nerveEquiv.symm objLM_m.{u})) (𝟙 _) ≫ lModTensorEval q)
    (pullback.snd (lModTensorProj q) assocPlusInclRM)
    (by
      rw [Category.assoc, Category.assoc, lModTensorEval_proj, ← Category.assoc]
      have hcomm :
          (pullback.fst (lModTensorProj q) assocPlusInclRM ≫
              lift (SSet.const (Y := LM.{u}) (nerveEquiv.symm objLM_m.{u})) (𝟙 _)) ≫
            (LM.{u} ◁ lModTensorProj q) =
          pullback.snd (lModTensorProj q) assocPlusInclRM ≫ assocPlusInclRM ≫
            lift (SSet.const (Y := LM.{u}) (nerveEquiv.symm objLM_m.{u})) (𝟙 RM.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            ← Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
            Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst]
          rfl
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            ← Category.assoc (lift _ _), CartesianMonoidalCategory.lift_snd, Category.id_comp,
            Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
          exact pullback.condition
      rw [← Category.assoc, hcomm, Category.assoc, Category.assoc, prMap_slice_LM]
      rfl)

end

end Bimodules

open Bimodules

/-- Higher Algebra, Proposition 4.3.2.6 (pp. 542–543). Let `q : O ⟶ BM⊗` be a fibration of
∞-operads. Then the forgetful functor `LMod(C_m)⊗ ⟶ O ×_{BM⊗} RM⊗` induced by `{m} ↪ LM⊗`
induces a trivial Kan fibration of ∞-operads `LMod(C_m)⊗_a ⟶ C⊗_+` over `Assoc⊗`. -/
def leftModuleOperadAlgebraFiber : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ BM.{u}),
    isOperadFibration bmMap q →
      trivialKanFibrations (forgetToCPlus q) ∧
      isOperadMap
        (pullback.snd (lModTensorProj q) assocPlusInclRM ≫ assocMap)
        (pullback.snd q assocPlusInclBM ≫ assocMap)
        (forgetToCPlus q)

end HASpec
