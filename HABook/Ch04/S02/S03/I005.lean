module

public import HASpec.Ch04.S02.S03.I005
import HigherAlgebra.Module.ModuleColimits

/-!
# Colimits of left modules over a fixed algebra
-/

public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory HigherToposTheory
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Corollary 4.2.3.5. If the actions of the objects of the algebra color preserve
the colimit of the underlying diagram, then colimits of modules over a fixed algebra are computed on
underlying modules. -/
theorem leftModuleColimits : HASpec.leftModuleColimits.{u} := by
  unfold HASpec.leftModuleColimits
  intro IsLinOrd LinOrd AssocObj toFP fiber idLinOrd compLinOrd assocCat assocProj LMObj lmCat
    lmToAssoc assocToLM AssocNerve LMNerve lmMap assocInc objA objM objAM f0 f1 fAct inert ρ
    isInfinityOperad inertEdge isOperadMap isOperadCocartesianFibration Fun map AlgOver iOver
  -- The categories in the statement are the library's categories of operators.
  change ∀ (X K : SSet.{u}) [X.Quasicategory] (q : X ⟶ nerve LeftModuleOperators.{u}), _
  intro X K _ q
    (hq : IsCocartesianFibration q ∧
      IsInfinityOperad (q ≫ nerveMap LeftModuleOperators.projection))
    ptA ptM ptAM C M XAM induced isAction LMod AlgC
  refine ⟨forgetModule q, underlyingModule q, forgetModule_comp_inclusion q,
    underlyingModule_fst q, ?_⟩
  rintro a LModA evMA p ⟨p₀, hp, hp₀, T, ⟨l, r, act, hl, hr, ha, FA, FM, L, ⟨HA, hFA⟩, ⟨HM, hFM⟩,
    ⟨HL, hL⟩, hT⟩, hpT⟩
  have h : LeftModuleOperators.IsActionDiagram l r act :=
    ⟨congrArg (fun f ↦ f.toFun (some LeftModuleOperators.first)) hl,
      congrArg (fun f ↦ f.toFun (some LeftModuleOperators.second)) hl,
      congrArg (fun f ↦ f.toFun (some LeftModuleOperators.first)) hr,
      congrArg (fun f ↦ f.toFun (some LeftModuleOperators.second)) hr,
      fun x ↦ congrArg (fun f ↦ f.toFun (some x)) ha⟩
  have hFA' : IsEdgeTransport q (LeftModuleOperators.operatorEdge l) FA HA :=
    ⟨hFA.1, hFA.2.1, hFA.2.2.1, hFA.2.2.2⟩
  have hFM' : IsEdgeTransport q (LeftModuleOperators.operatorEdge r) FM HM :=
    ⟨hFM.1, hFM.2.1, hFM.2.2.1, hFM.2.2.2⟩
  have hL' : IsEdgeTransport q (LeftModuleOperators.operatorEdge act) L HL :=
    ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2⟩
  constructor
  · obtain ⟨c, hc, hc', -⟩ :=
      exists_isColimitDiagram_leftModulesOver h hFA' hFM' hL' hT hq.1 hq.2 p hp hp₀ hpT
    exact ⟨c, hc, hc'⟩
  · rintro c rfl
    exact isColimitDiagram_leftModulesOver_iff h hFA' hFM' hL' hT hq.1 hq.2 c
      (hp.trans (Category.assoc _ _ _)) hp₀ hpT

end HABook
