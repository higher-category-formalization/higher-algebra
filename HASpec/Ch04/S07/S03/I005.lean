module

public import HASpec.Ch04.S07.S03.I002
public import HASpec.Ch04.S07.S03.I004
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.AugmentedSimplicialObjects
public import Mathlib.Tactic.TFAE

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst isTerminalTensorUnit)
open HigherToposTheory (AreHomotopic IsColimitDiagram IsEquivalenceEdge
  IsQuasicategoryLeftAdjoint overMappingSpaceHomEquiv simplexCategoryNerve
  simplicialJoinInl simplicialRightCone)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HASpec

namespace BarrBeck

noncomputable section

/-- The category `Δ_{-∞}` of HA Notation 4.7.2.1 (p. 677). The object of size `n` represents
`[n - 1] ∪ {-∞}` as `Fin (n + 1)` with least element `0 = -∞` (`size = 0` is `∅ ∪ {-∞}`,
`size = n + 1` is `[n] ∪ {-∞}`). -/
@[ext]
structure NegInfSimplexCategory where
  size : ℕ

namespace NegInfSimplexCategory

/-- Morphisms in `Δ_{-∞}`: nondecreasing maps preserving the least element `0 = -∞`. -/
def Hom (a b : NegInfSimplexCategory) :=
  { f : Fin (a.size + 1) →o Fin (b.size + 1) // f 0 = 0 }

instance : SmallCategory NegInfSimplexCategory where
  Hom := Hom
  id _ := ⟨OrderHom.id, rfl⟩
  comp f g := ⟨g.val.comp f.val, by change g.val (f.val 0) = 0; rw [f.property, g.property]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The inclusion `Δ ↪ Δ_{-∞}` sending `[n] ↦ [n] ∪ {-∞}` and preserving `-∞`. -/
def inclusion : SimplexCategory ⥤ NegInfSimplexCategory where
  obj n := ⟨n.len + 1⟩
  map {m n} g :=
    ⟨{ toFun := Fin.cases 0 (fun i ↦ (g.toOrderHom i).succ)
       monotone' := fun i j ↦ by
         refine Fin.cases (fun _ ↦ Fin.zero_le _) (fun i' ↦ ?_) i
         refine Fin.cases (fun h' ↦ absurd h' (by simp)) (fun j' h' ↦ ?_) j
         exact Fin.succ_le_succ_iff.2 (g.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h')) },
     rfl⟩
  map_id n := by
    apply Subtype.ext; apply OrderHom.ext; funext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  map_comp {m n k} f g := by
    apply Subtype.ext; apply OrderHom.ext; funext i
    refine Fin.cases rfl (fun _ ↦ rfl) i

end NegInfSimplexCategory

/-- The opposite nerve `N(Δ_{-∞})ᵒᵖ` indexing split augmented simplicial objects
(HA Definition 4.7.2.2). -/
def negInfIndex : SSet.{u} :=
  (nerve (AsSmall.{u} NegInfSimplexCategory)).op

/-- The canonical inclusion `N(Δ)ᵒᵖ ↪ N(Δ_{-∞})ᵒᵖ`. -/
def negInfOrdinaryIncl : (simplexCategoryNerve.{u}).op ⟶ negInfIndex.{u} :=
  SSet.opFunctor.map (nerveMap (AsSmall.down ⋙ NegInfSimplexCategory.inclusion ⋙ AsSmall.up))

/-- Restriction of a left module section over `LM⊗` to the underlying associative algebra over
`Assoc⊗`, for an arbitrary coCartesian fibration of ∞-operads `q : O ⟶ LM⊗`. -/
def restrictToAlg {O : SSet.{u}} (q : O ⟶ LM.{u}) :
    (AlgOver lmMap (𝟙 LM.{u}) q : SSet.{u}) ⟶ FunOver assocIncl q :=
  let LModQ := AlgOver lmMap (𝟙 LM.{u}) q
  let fam : LM ⊗ (LModQ : SSet.{u}) ⟶ O :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk q) (LModQ : SSet.{u}) LModQ.ι).val
  (overMappingSpaceHomEquiv (Over.mk assocIncl) (Over.mk q) (LModQ : SSet.{u})).symm
    ⟨(assocIncl ▷ (LModQ : SSet.{u})) ≫ fam, by
      have hfam : fam ≫ q = fst LM (LModQ : SSet.{u}) := by
        simpa using (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk q)
          (LModQ : SSet.{u}) LModQ.ι).property
      change (assocIncl ▷ (LModQ : SSet.{u})) ≫ fam ≫ q =
        fst Assoc (LModQ : SSet.{u}) ≫ assocIncl
      rw [hfam, CartesianMonoidalCategory.whiskerRight_fst]⟩

/-- Forgetful functor from `LMod(O)` to the module fiber `O_m = O ×_{LM⊗} {m}` over `objM`. -/
def forgetToFiber {O : SSet.{u}} (q : O ⟶ LM.{u}) :
    (AlgOver lmMap (𝟙 LM.{u}) q : SSet.{u}) ⟶
      pullback q (SSet.const (nerveEquiv.symm objM) : (Δ[0] : SSet.{u}) ⟶ LM.{u}) :=
  let LModQ := AlgOver lmMap (𝟙 LM.{u}) q
  let fam : LM ⊗ (LModQ : SSet.{u}) ⟶ O :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk q) (LModQ : SSet.{u}) LModQ.ι).val
  let pt : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  pullback.lift
    ((λ_ (LModQ : SSet.{u})).inv ≫ (e0.inv ▷ (LModQ : SSet.{u})) ≫
      (pt ▷ (LModQ : SSet.{u})) ≫ fam)
    (SSet.stdSimplex.isTerminalObj₀.from _)
    (by
      have hfam : fam ≫ q = fst LM (LModQ : SSet.{u}) := by
        simpa using (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk q)
          (LModQ : SSet.{u}) LModQ.ι).property
      rw [Category.assoc, Category.assoc, Category.assoc, hfam]
      simp only [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
      rfl)

end

end BarrBeck

/-- Higher Algebra, Theorem 4.7.3.5 (∞-Categorical Barr–Beck Theorem, p. 685).
Let `G : D ⟶ C` be a functor between ∞-categories which admits a left adjoint `F : C ⟶ D`.
The following conditions are equivalent:
(a) `G` exhibits `D` as monadic over `C`: for an endomorphism monad `(T, Gbar)` of `G`, the
    canonical induced functor `G' : D ⟶ LMod_T(C)` is a categorical equivalence.
(b) There exists a monoidal ∞-category `E⊗` acting on the left on `C` (presented by a
    coCartesian fibration of ∞-operads `q : O ⟶ LM⊗` whose module fiber `O_m` is equivalent
    to `C`), an algebra object `A ∈ Alg(E)` (`A ∈ Alg_{Assoc/LM}(O)`), and a categorical
    equivalence `G' : D ⟶ LMod_A(O)` such that `G` is homotopic to `G'` composed with the
    forgetful functor `LMod_A(O) ⟶ O_m ≃ C`.
(c) (1) `G` is conservative: an edge `f : Δ[1] ⟶ D` is an equivalence in `D` iff `f ≫ G` is
        an equivalence in `C`;
    (2) every `G`-split simplicial object `V : N(Δ)ᵒᵖ ⟶ D` (i.e., `V ≫ G` extends along
        `N(Δ)ᵒᵖ ↪ N(Δ_{-∞})ᵒᵖ`, HA Definition 4.7.2.2) admits a colimit in `D`, and every
        colimit diagram extending `V` in `D` is preserved by `G`. -/
def barrBeckLurie : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (G : D ⟶ C) (F : C ⟶ D),
    IsQuasicategoryLeftAdjoint F G →
      let condA : Prop :=
        ∃ (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (Gbar : (LModFunOfMonad C D T) _⦋0⦌)
            (G' : D ⟶ LModObjOfMonad C T),
          IsEndomorphismMonad G
            ((pullback.fst (restrictFun C D)
              (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app
                (op ⦋0⦌) Gbar) ∧
          IsInducedModFunctor Gbar G' ∧
          IsCategoricalEquivalence G'
      let condB : Prop :=
        ∃ (O : SSet.{u}) (_ : O.Quasicategory) (q : O ⟶ LM.{u}),
          isOperadCocartesianFibration lmMap q ∧
          ∃ (eC : pullback q (SSet.const (nerveEquiv.symm objM) : (Δ[0] : SSet.{u}) ⟶ LM.{u}) ⟶ C),
            IsCategoricalEquivalence eC ∧
            ∃ (A : (AlgOver lmMap assocIncl q : SSet.{u}) _⦋0⦌),
              let LModA : SSet.{u} :=
                pullback (restrictToAlg q)
                  (SSet.const ((AlgOver lmMap assocIncl q).ι.app (op ⦋0⦌) A) : (Δ[0] : SSet.{u}) ⟶ _)
              ∃ (G' : D ⟶ LModA),
                IsCategoricalEquivalence G' ∧
                AreHomotopic G
                  (G' ≫ pullback.fst (restrictToAlg q)
                    (SSet.const ((AlgOver lmMap assocIncl q).ι.app (op ⦋0⦌) A) : (Δ[0] : SSet.{u}) ⟶ _) ≫
                    forgetToFiber q ≫ eC)
      let condC : Prop :=
        (∀ f : (Δ[1] : SSet.{u}) ⟶ D, IsEquivalenceEdge f ↔ IsEquivalenceEdge (f ≫ G)) ∧
        (∀ V : (simplexCategoryNerve.{u}).op ⟶ D,
          (∃ W : negInfIndex.{u} ⟶ C, negInfOrdinaryIncl.{u} ≫ W = V ≫ G) →
          (∃ q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ D,
            simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ q = V ∧
            IsColimitDiagram q) ∧
          (∀ q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ D,
            simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ q = V →
            IsColimitDiagram q → IsColimitDiagram (q ≫ G)))
      [condA, condB, condC].TFAE

end HASpec
