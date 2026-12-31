module

public import HASpec.Ch04.S02.S03.I004
import HigherAlgebra.Module.LimitClosedModules

/-!
# Left modules in a limit closed subcategory
-/

public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherToposTheory
open scoped Simplicial

universe u v

namespace HABook

/-- Higher Algebra, Proposition 4.2.3.4. A replete limit closed subcategory that contains the
underlying ∞-category of modules and the action of an algebra also contains the ∞-category of
modules over this algebra. -/
theorem leftModuleLimitClosedSubcategory : HASpec.leftModuleLimitClosedSubcategory.{u, v} := by
  unfold HASpec.leftModuleLimitClosedSubcategory
  intro IsLinOrd LinOrd AssocObj toFP fiber idLinOrd compLinOrd assocCat assocProj LMObj lmCat
    lmToAssoc assocToLM AssocNerve LMNerve lmMap assocInc objA objM objAM f0 f1 fAct inert ρ
    isInfinityOperad inertEdge isOperadMap isOperadCocartesianFibration Fun map AlgOver iOver
  -- The categories in the statement are the library's categories of operators.
  change ∀ (𝒜 : LimitClosedCatSubcategory.{u, v}) (X : SSet.{v}) [X.Quasicategory]
    (q : X ⟶ nerve LeftModuleOperators.{v}), _
  intro 𝒜 X _ q
    (hq : IsCocartesianFibration q ∧
      IsInfinityOperad (q ≫ nerveMap LeftModuleOperators.projection))
    ptA ptM ptAM C M XAM induced isAction LMod AlgC
  obtain ⟨evA, hA⟩ : ∃ evA : LeftModuleAlgebras q ⟶ pullback q ptA, evA ≫ pullback.fst q ptA =
      relativeAlgebraInclusion leftModuleOperad associativeInclusion q ≫
        evalAtVertex (ComposableArrows.mk₀ (⟨1⟩ : AssocObj)) X :=
    ⟨pullback.lift _ (stdSimplex.isTerminalObj₀.from _)
      ((relativeAlgebraInclusion_evalAtVertex_comp _ _ _ _).trans (SSet.comp_const _ _).symm),
      pullback.lift_fst _ _ _⟩
  refine ⟨forgetModule q, underlyingModule q, evA, forgetModule_comp_inclusion q,
    underlyingModule_fst q, hA, ?_⟩
  rintro a LModA evMA hM ⟨T, ⟨l, r, act, hl, hr, ha, FA, FM, L, ⟨HA, hFA⟩, ⟨HM, hFM⟩, ⟨HL, hL⟩,
    hT⟩, hcT⟩
  have h : LeftModuleOperators.IsActionDiagram l r act :=
    ⟨congrArg (fun f ↦ f.toFun (some LeftModuleOperators.first)) hl,
      congrArg (fun f ↦ f.toFun (some LeftModuleOperators.second)) hl,
      congrArg (fun f ↦ f.toFun (some LeftModuleOperators.first)) hr,
      congrArg (fun f ↦ f.toFun (some LeftModuleOperators.second)) hr,
      fun x ↦ congrArg (fun f ↦ f.toFun (some x)) ha⟩
  obtain ⟨hO, hf⟩ := limitClosed_leftModulesOver hq.1 hq.2 𝒜 hM h
    ⟨hFA.1, hFA.2.1, hFA.2.2.1, hFA.2.2.2⟩ ⟨hFM.1, hFM.2.1, hFM.2.2.1, hFM.2.2.2⟩
    ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2⟩ hT a (congrArg (fun f ↦ f.app (op ⦋0⦌) a) hA) hcT
  exact ⟨hO, fun N hN ↦ hf hN, (congrArg 𝒜.Mor (Category.id_comp _)).mp
    ((hf hO (𝟙 _)).1 (𝒜.mor_id hO))⟩

end HABook
