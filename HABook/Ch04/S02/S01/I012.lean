module

public import HASpec.Ch04.S02.S01.I012
import HABook.Ch04.S01.S01.I003
import HABook.Ch04.S02.S01.I007
import HigherAlgebra.Operad.NaturalPreoperad
import HigherAlgebra.Operad.OperadFibration
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HABook

private theorem weakEnrichment_pullbackQuasicategory {X Y Z : SSet.{u}} [Y.Quasicategory]
    {p : X ⟶ Z} (b : Y ⟶ Z) (hp : IsCategoricalFibration p) :
    (pullback p b).Quasicategory := by
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration (pullback.snd p b) :=
    ⟨innerFibrations.pullback_snd p b (mem_innerFibrations p)⟩
  exact quasicategory_of_innerFibration (pullback.snd p b)

private theorem weakEnrichment_pastePullbacks {X Y Z P : SSet.{u}}
    (p : X ⟶ Z) (b : Y ⟶ Z) {v : P ⟶ Y} {w : P ⟶ Z} (h : v ≫ b = w) :
    IsPullback (pullback.fst (pullback.snd p b) v ≫ pullback.fst p b)
      (pullback.snd (pullback.snd p b) v) p w :=
  h ▸ (IsPullback.of_hasPullback (pullback.snd p b) v).paste_horiz (IsPullback.of_hasPullback p b)

private theorem weakEnrichment_pullbackSection {X Y Z : SSet.{u}}
    (p : X ⟶ Z) (r : Y ⟶ Z) (b : Z ⟶ Y) (h : b ≫ r = 𝟙 Z) :
    ∃ e : pullback (pullback.snd p r) b ≅ X, e.hom ≫ p = pullback.snd _ b := by
  have sq := weakEnrichment_pastePullbacks p r h
  refine ⟨sq.isoPullback ≪≫ asIso (pullback.fst p (𝟙 Z)), ?_⟩
  calc
    _ = sq.isoPullback.hom ≫ pullback.snd p (𝟙 Z) := by
      rw [Iso.trans_hom, asIso_hom, Category.assoc, pullback.condition, Category.comp_id]
    _ = _ := sq.isoPullback_hom_snd

section MarkedModel

variable [ModelCategory (MarkedOver inertEdges.{u})]

private theorem weakEnrichment_operadPullback {X Y Z T : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {r : Y ⟶ FinitePointed.nerve.{u}}
    {s : Z ⟶ FinitePointed.nerve.{u}} {f : X ⟶ Z} {b : Y ⟶ Z}
    {k : T ⟶ X} {t : T ⟶ Y} (sq : IsPullback k t f b)
    (hp : IsInfinityOperad p) (hr : IsInfinityOperad r) (hs : IsInfinityOperad s)
    (hf : IsOperadFibration p s f) (hb : IsOperadMap r s b)
    (hFibration : ∀ ⦃A B : MarkedOver inertEdges.{u}⦄ (F : A ⟶ B), IsMarkedOperad B →
      (Fibration F ↔ IsMarkedOperad A ∧ IsCategoricalFibration F.hom.left.hom)) :
    ∃ _ : T.Quasicategory, IsInfinityOperad (t ≫ r) ∧ IsOperadFibration (t ≫ r) r t := by
  let P := naturalPreoperad p
  let R := naturalPreoperad r
  let F := naturalPreoperadMap hf.1
  let B := naturalPreoperadMap hb
  have w : k ≫ p = t ≫ r := by
    rw [← hf.1.1, ← hb.1, ← Category.assoc, ← Category.assoc, sq.w]
  -- An edge in the marked pullback is marked exactly when both projections are marked.
  let W : MarkedOver inertEdges.{u} :=
    ⟨MarkedSSetOver.mk
      { obj := T
        marked := {e | e ≫ k ∈ P.obj.left.marked ∧ e ≫ t ∈ R.obj.left.marked}
        const_mem := fun x ↦ ⟨SSet.const_comp x k ▸ MarkedSSet.const_mem _ _,
          SSet.const_comp x t ▸ MarkedSSet.const_mem _ _⟩ } (t ≫ r),
      fun e he ↦ (congrArg (· ∈ inertEdges.{u}) (Category.assoc e t r)).mp (R.property _ he.2)⟩
  let K : W ⟶ P := ObjectProperty.homMk (Over.homMk ⟨k, fun he ↦ he.1⟩ (MarkedSSet.hom_ext w))
  let U : W ⟶ R := ObjectProperty.homMk (Over.homMk ⟨t, fun he ↦ he.2⟩ (MarkedSSet.hom_ext rfl))
  have sq' : IsPullback K U F B := by
    apply IsPullback.of_map_of_faithful ((markedEdgesIn inertEdges.{u}).ι ⋙ Over.forget _)
    exact MarkedSSet.isPullback_of_marked_iff sq fun _ ↦ Iff.rfl
  have hF : Fibration F := (hFibration F (isMarkedOperad_naturalPreoperad hs)).2
    ⟨isMarkedOperad_naturalPreoperad hp, hf.2⟩
  have hU : Fibration U :=
    (fibration_iff _).2 ((fibrations _).of_isPullback sq' ((fibration_iff _).1 hF))
  obtain ⟨⟨hT, hInf, hm⟩, hCat⟩ := (hFibration U (isMarkedOperad_naturalPreoperad hr)).1 hU
  refine ⟨hT, hInf, ⟨⟨rfl, fun e he ↦ ?_⟩, hCat⟩⟩
  have hmark : e ∈ W.obj.left.marked := Set.ext_iff.1 hm e |>.mpr he
  exact Set.ext_iff.1 (marked_naturalPreoperad r) _ |>.mp hmark.2

end MarkedModel

/-- Higher Algebra, Definition 4.2.1.12, Notation 4.2.1.11 and Example 4.2.1.16. -/
public theorem weakEnrichment : HASpec.weakEnrichment.{u} := by
  unfold HASpec.weakEnrichment
  intro IsLinOrd LinOrd fiber compRel hasLift compLinOrd AssocObj toFP assocCat assocProj
    AssocNerve assocMap LMObj objA objM isLMMor lmCat lmToAssoc lmProj assocToLM LMNerve lmMap
    lmToAssocMap assocInc inert ρ isInfinityOperad inertEdge isOperadMap isOperadFibration
    IsWeakEnrichment
  obtain ⟨-, hLMQuasi, hLM, -, hForget, hInc, -⟩ :=
    (show _ ∧ _ from HABook.leftModuleOperad.{u})
  obtain ⟨-, -, hAssocQuasi, hAssoc, -⟩ :=
    (show _ ∧ _ from HABook.associativeOperad.{u})
  let : LMNerve.Quasicategory := hLMQuasi
  let : AssocNerve.Quasicategory := hAssocQuasi
  have hAssoc : IsInfinityOperad assocMap := hAssoc
  have hLM : IsInfinityOperad lmMap := hLM
  have hForget : IsOperadFibration lmMap assocMap lmToAssocMap := hForget
  have hInc : IsOperadMap assocMap lmMap assocInc := hInc
  have hRet : assocInc ≫ lmToAssocMap = 𝟙 AssocNerve := by
    ext n σ
    rfl
  let one : (Δ[0] : SSet.{u}) ⟶ AssocNerve := SSet.const (ComposableArrows.mk₀ (⟨1⟩ : AssocObj))
  let a : (Δ[0] : SSet.{u}) ⟶ LMNerve := SSet.const (ComposableArrows.mk₀ objA)
  let m : (Δ[0] : SSet.{u}) ⟶ LMNerve := SSet.const (ComposableArrows.mk₀ objM)
  have ha : one ≫ assocInc = a :=
    (SSet.const_comp (ComposableArrows.mk₀ (⟨1⟩ : AssocObj)) assocInc).trans
      (congrArg (fun x : LMNerve _⦋0⦌ ↦ SSet.const x) (nerveMap_app_mk₀ assocToLM ⟨1⟩))
  have hm : m ≫ lmToAssocMap = one :=
    (SSet.const_comp (ComposableArrows.mk₀ objM) lmToAssocMap).trans
      (congrArg (fun x : AssocNerve _⦋0⦌ ↦ SSet.const x) (nerveMap_app_mk₀ lmToAssoc objM))
  obtain ⟨M, -, -, -, -, -, -, hFibration⟩ := exists_modelCategory.{u}
  let := M
  constructor
  · intro O _ q hO hq Oa qa Oa1 Om
    -- Restrict the operad fibration along Assoc and identify its underlying category at `a`.
    obtain ⟨hOa, hOaInf, hQa⟩ := weakEnrichment_operadPullback
      (IsPullback.of_hasPullback q assocInc) hO hAssoc hLM hq hInc hFibration
    exact ⟨hOa, hOaInf, hQa, weakEnrichment_pullbackQuasicategory a hq.2,
      weakEnrichment_pullbackQuasicategory m hq.2,
      ⟨(weakEnrichment_pastePullbacks q assocInc ha).isoPullback.symm⟩,
      hO, hq, ⟨Iso.refl _, Category.id_comp _⟩, ⟨Iso.refl _⟩⟩
  · intro C _ p hC hp O q C1
    -- Forgetting the labels sends `m` to the unary Assoc object and retracts `assocInc`.
    obtain ⟨hO, hOInf, hQ⟩ := weakEnrichment_operadPullback
      (IsPullback.of_hasPullback p lmToAssocMap) hC hLM hAssoc hp hForget.1 hFibration
    exact ⟨hO, hOInf, hQ, weakEnrichment_pullbackSection p lmToAssocMap assocInc hRet,
      ⟨(weakEnrichment_pastePullbacks p lmToAssocMap hm).isoPullback⟩⟩

end HABook
