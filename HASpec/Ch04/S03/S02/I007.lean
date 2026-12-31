module

public import HASpec.Ch04.S03.S02.I002

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory (overMappingSpaceHomEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open HASpec.Bimodules
open scoped Simplicial

universe u

namespace HASpec

namespace Bimodules

noncomputable section

/-- The ∞-category `BMod(C_m) = Alg_{/BM}(O)` of bimodule objects (HA Definition 4.3.1.12). -/
abbrev BMod {O : SSet.{u}} (q : O ⟶ BM.{u}) : (FunOver (𝟙 BM.{u}) q).Subcomplex :=
  AlgOver bmMap (𝟙 BM.{u}) q

/-- The ∞-category `RMod(LMod(C_m)) = Alg_{/RM}(LMod(C_m)⊗)` of right modules in left modules. -/
abbrev RModLMod {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    (FunOver (𝟙 RM.{u}) (lModTensorProj q)).Subcomplex :=
  AlgOver rmMap (𝟙 RM.{u}) (lModTensorProj q)

/-- The canonical map `BMod(C_m) ⟶ Fun_{/RM}(RM⊗, LMod(C_m)⊗_bar)` induced by precomposition
with `Pr : LM⊗ × RM⊗ ⟶ BM⊗` and the universal property of `LMod(C_m)⊗_bar`. -/
def bimodToLModBarFun {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    (BMod q : SSet.{u}) ⟶ FunOver (𝟙 RM.{u}) (lModBarProj q) :=
  let fam : BM ⊗ (BMod q : SSet.{u}) ⟶ O :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 BM.{u})) (Over.mk q) (BMod q : SSet.{u}) (BMod q).ι).val
  have hfam : fam ≫ q = fst BM (BMod q : SSet.{u}) := by
    simpa using (overMappingSpaceHomEquiv (Over.mk (𝟙 BM.{u})) (Over.mk q)
      (BMod q : SSet.{u}) (BMod q).ι).property
  let pairFam : LM ⊗ (RM ⊗ (BMod q : SSet.{u})) ⟶ O :=
    (α_ LM RM (BMod q : SSet.{u})).inv ≫ (prMap ▷ (BMod q : SSet.{u})) ≫ fam
  have hpair : pairFam ≫ q = (LM ◁ fst RM (BMod q : SSet.{u})) ≫ prMap := by
    dsimp only [pairFam]
    rw [Category.assoc, Category.assoc, hfam, CartesianMonoidalCategory.whiskerRight_fst,
      ← Category.assoc]
    congr 1
  let adj : RM ⊗ (BMod q : SSet.{u}) ⟶ LModBar q :=
    ((lModBarHomEquiv q (fst RM (BMod q : SSet.{u}))).symm ⟨pairFam, hpair⟩).1
  have hadj : adj ≫ lModBarProj q = fst RM (BMod q : SSet.{u}) :=
    ((lModBarHomEquiv q (fst RM (BMod q : SSet.{u}))).symm ⟨pairFam, hpair⟩).2
  (overMappingSpaceHomEquiv (Over.mk (𝟙 RM.{u})) (Over.mk (lModBarProj q))
    (BMod q : SSet.{u})).symm ⟨adj, by simpa using hadj⟩

/-- Canonical monomorphism `RMod(LMod(C_m)) ↪ Fun_{/RM}(RM⊗, LMod(C_m)⊗_bar)` induced by the
inclusion `LMod(C_m)⊗ ↪ LMod(C_m)⊗_bar`. -/
def rModToBarFun {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    (RModLMod q : SSet.{u}) ⟶ FunOver (𝟙 RM.{u}) (lModBarProj q) :=
  let fam : RM ⊗ (RModLMod q : SSet.{u}) ⟶ (LModTensor q : SSet.{u}) :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 RM.{u})) (Over.mk (lModTensorProj q))
      (RModLMod q : SSet.{u}) (RModLMod q).ι).val
  have hfam : fam ≫ lModTensorProj q = fst RM (RModLMod q : SSet.{u}) := by
    simpa using (overMappingSpaceHomEquiv (Over.mk (𝟙 RM.{u})) (Over.mk (lModTensorProj q))
      (RModLMod q : SSet.{u}) (RModLMod q).ι).property
  (overMappingSpaceHomEquiv (Over.mk (𝟙 RM.{u})) (Over.mk (lModBarProj q))
    (RModLMod q : SSet.{u})).symm
    ⟨fam ≫ (LModTensor q).ι, by
      change (fam ≫ (LModTensor q).ι) ≫ lModBarProj q = fst RM (RModLMod q : SSet.{u}) ≫ 𝟙 RM
      rw [Category.assoc, Category.comp_id]
      exact hfam⟩

end

end Bimodules

open Bimodules

/-- Higher Algebra, Theorem 4.3.2.7 (p. 545). Let `q : O ⟶ BM⊗` be a fibration of ∞-operads.
Then composition with the pairing functor `Pr : LM⊗ × RM⊗ ⟶ BM⊗` induces a unique functor
`θ : BMod(C_m) ⟶ RMod(LMod(C_m))` (factoring `bimodToLModBarFun q` through the monomorphism
`rModToBarFun q`), and `θ` is an equivalence of ∞-categories. -/
def bimodulesAsRightModulesInLeftModules : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ BM.{u}),
    isOperadFibration bmMap q →
      ∃ θ : (BMod q : SSet.{u}) ⟶ (RModLMod q : SSet.{u}),
        (∀ θ' : (BMod q : SSet.{u}) ⟶ (RModLMod q : SSet.{u}),
          θ' ≫ rModToBarFun q = bimodToLModBarFun q ↔ θ' = θ) ∧
        IsCategoricalEquivalence θ

end HASpec
