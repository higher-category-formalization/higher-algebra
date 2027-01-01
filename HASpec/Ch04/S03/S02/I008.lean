module

public import HASpec.Ch04.S03.S02.I007

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory (IsCocartesianEdge nerveEdge overMappingSpaceHomEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open HASpec.Bimodules
open scoped Simplicial

universe u

namespace HASpec

namespace Bimodules

noncomputable section

/-- The ∞-category `Alg(C₋) = Alg_{Assoc₋/BM}(O)` of left-acting associative algebras. -/
abbrev AlgCMinus {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    (FunOver assocMinusInclBM.{u} q).Subcomplex :=
  AlgOver bmMap assocMinusInclBM.{u} q

/-- The ∞-category `Alg(C₊) = Alg_{Assoc₊/BM}(O)` of right-acting associative algebras. -/
abbrev AlgCPlus {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    (FunOver assocPlusInclBM.{u} q).Subcomplex :=
  AlgOver bmMap assocPlusInclBM.{u} q

/-- The ∞-category `LMod(C_m) = Alg_{LM/BM}(O)` of left modules over `C⊗₋`. -/
abbrev LModBM {O : SSet.{u}} (q : O ⟶ BM.{u}) : (FunOver lmIncl.{u} q).Subcomplex :=
  AlgOver bmMap lmIncl.{u} q

/-- Restriction of a `P`-algebra in `O` along a map `α : Q ⟶ P` over `BM⊗`. -/
def restrictAlgOver {P Q O : SSet.{u}} (a : P ⟶ BM.{u}) (b : Q ⟶ BM.{u}) (q : O ⟶ BM.{u})
    (α : Q ⟶ P) (hb : α ≫ a = b) : (AlgOver bmMap a q : SSet.{u}) ⟶ FunOver b q :=
  let AlgP := AlgOver bmMap a q
  let fam : P ⊗ (AlgP : SSet.{u}) ⟶ O :=
    (overMappingSpaceHomEquiv (Over.mk a) (Over.mk q) (AlgP : SSet.{u}) AlgP.ι).val
  (overMappingSpaceHomEquiv (Over.mk b) (Over.mk q) (AlgP : SSet.{u})).symm
    ⟨(α ▷ (AlgP : SSet.{u})) ≫ fam, by
      have hfam : fam ≫ q = fst P (AlgP : SSet.{u}) ≫ a :=
        (overMappingSpaceHomEquiv (Over.mk a) (Over.mk q) (AlgP : SSet.{u}) AlgP.ι).property
      change (α ▷ (AlgP : SSet.{u})) ≫ fam ≫ q = fst Q (AlgP : SSet.{u}) ≫ b
      rw [hfam, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, hb]⟩

/-- Restriction `BMod(C_m) ⟶ Fun_{/BM}(Assoc⊗₋, O)`. -/
def bmodToAlgMinusFun {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    (BMod q : SSet.{u}) ⟶ FunOver assocMinusInclBM.{u} q :=
  restrictAlgOver (𝟙 BM.{u}) assocMinusInclBM.{u} q assocMinusInclBM.{u} (Category.comp_id _)

/-- Restriction `BMod(C_m) ⟶ Fun_{/BM}(Assoc⊗₊, O)`. -/
def bmodToAlgPlusFun {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    (BMod q : SSet.{u}) ⟶ FunOver assocPlusInclBM.{u} q :=
  restrictAlgOver (𝟙 BM.{u}) assocPlusInclBM.{u} q assocPlusInclBM.{u} (Category.comp_id _)

/-- Restriction `BMod(C_m) ⟶ Fun_{/BM}(LM⊗, O)`. -/
def bmodToLModFun {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    (BMod q : SSet.{u}) ⟶ FunOver lmIncl.{u} q :=
  restrictAlgOver (𝟙 BM.{u}) lmIncl.{u} q lmIncl.{u} (Category.comp_id _)

/-- Restriction `LMod(C_m) ⟶ Fun_{/BM}(Assoc⊗₋, O)`. -/
def lmodBMToAlgMinusFun {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    (LModBM q : SSet.{u}) ⟶ FunOver assocMinusInclBM.{u} q :=
  restrictAlgOver lmIncl.{u} assocMinusInclBM.{u} q assocMinusInclLM.{u} rfl

end

end Bimodules

open Bimodules

/-- Higher Algebra, Corollary 4.3.2.8 (pp. 548–549). Let `M = C_m` be an ∞-category bitensored
over a pair of monoidal ∞-categories `C⊗₋` and `C⊗₊`, encoded by a coCartesian fibration of
∞-operads `q : O ⟶ BM⊗`. Let `B ∈ Alg(C₊)` be an algebra whose unit map `1 ⟶ B` is an
equivalence in `C₊` (equivalently, `B(⟨0⟩ → ⟨1⟩)` is `q`-coCartesian in `O`). Then:
1. The forgetful functor `BMod(M) ×_{Alg(C₊)} {B} ⟶ LMod(M)` is an equivalence of ∞-categories.
2. In particular, for every `A ∈ Alg(C₋)` with `A(⟨0⟩) = B(⟨0⟩)`, the forgetful functor
   `_A BMod_B(M) ⟶ LMod_A(M)` is an equivalence of ∞-categories.

Convention: `_A BMod_B(M)` is the strict fiber of `BMod(M)` over `A` and `B`. The two inclusions
of `Assoc⊗` in `BM⊗` agree at `⟨0⟩`, so the two algebras of a bimodule have the same value there,
as an equality of vertices of `O`. For other pairs `(A, B)` the strict fiber is empty, and it need
not be equivalent to `LMod_A(M)`. Hence clause 2 assumes that the two values are equal. The fiber
of `O` over `⟨0⟩` is a contractible Kan complex, so every `A` is equivalent to an algebra with the
required value. The version for arbitrary `A` and `B`, with homotopy fibers, is not stated here. -/
def bimodulesOverTrivialRightAlgebra : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ BM.{u}),
    isOperadCocartesianFibration bmMap q →
    ∀ (B : (AlgCPlus q : SSet.{u}) _⦋0⦌),
      IsCocartesianEdge q (nerveEdge unitMorAssoc ≫ overMap ((AlgCPlus q).ι.app (op ⦋0⦌) B)) →
      let BModRight : SSet.{u} :=
        pullback (bmodToAlgPlusFun q)
          (SSet.const ((AlgCPlus q).ι.app (op ⦋0⦌) B) :
            (Δ[0] : SSet.{u}) ⟶ FunOver assocPlusInclBM.{u} q)
      (∃ ψ : BModRight ⟶ (LModBM q : SSet.{u}),
        (∀ ψ' : BModRight ⟶ (LModBM q : SSet.{u}),
          ψ' ≫ (LModBM q).ι = pullback.fst _ _ ≫ bmodToLModFun q ↔ ψ' = ψ) ∧
        IsCategoricalEquivalence ψ) ∧
      (∀ (A : (AlgCMinus q : SSet.{u}) _⦋0⦌),
        (overMap ((AlgCMinus q).ι.app (op ⦋0⦌) A)).app (op ⦋0⦌) (nerveEquiv.symm objZeroA) =
          (overMap ((AlgCPlus q).ι.app (op ⦋0⦌) B)).app (op ⦋0⦌) (nerveEquiv.symm objZeroA) →
        let BModAB : SSet.{u} :=
          pullback (pullback.fst _ _ ≫ bmodToAlgMinusFun q :
              BModRight ⟶ FunOver assocMinusInclBM.{u} q)
            (SSet.const ((AlgCMinus q).ι.app (op ⦋0⦌) A) :
              (Δ[0] : SSet.{u}) ⟶ FunOver assocMinusInclBM.{u} q)
        let LModA : SSet.{u} :=
          pullback (lmodBMToAlgMinusFun q)
            (SSet.const ((AlgCMinus q).ι.app (op ⦋0⦌) A) :
              (Δ[0] : SSet.{u}) ⟶ FunOver assocMinusInclBM.{u} q)
        ∃ ψA : BModAB ⟶ LModA,
          (∀ ψA' : BModAB ⟶ LModA,
            ψA' ≫ pullback.fst _ _ ≫ (LModBM q).ι =
              pullback.fst _ _ ≫ pullback.fst _ _ ≫ bmodToLModFun q ↔ ψA' = ψA) ∧
          IsCategoricalEquivalence ψA)

end HASpec
