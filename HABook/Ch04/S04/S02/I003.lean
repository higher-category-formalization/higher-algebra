module

public import HASpec.Ch04.S04.S02.I003
import HABook.Ch03.S01.S01.I010
-- The private theorem `indexedConcat_exact` compares the two forms of a strict concatenation.
import all HABook.Ch03.S02.S01.I008
import HigherAlgebra.Monoidal.RelativeTensorFunctor.ConcatenationColimits
import HigherAlgebra.Monoidal.RelativeTensorFunctor.WeakColimitComparison
import HigherAlgebra.Operad.OperadFibration
import HigherAlgebra.Operad.RelativeTensorCriterion.RelativeTensorUniqueness
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherAlgebra.Monoidal.RelativeTensorFunctor
open HigherAlgebra.Operad (IsInfinityOperad IsOperadFibration)
open HigherAlgebra.Operad.RelativeTensorCriterion
open HigherToposTheory (simplicialOvercategory simplicialOvercategoryHomEquiv)
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinBifunctor simplicialJoinInl)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

/-- Higher Algebra 3.1.1.10 in terms of the library predicates. -/
private theorem concatenatesContractibleColimits {O C : SSet.{u}} [O.Quasicategory]
    [C.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} (hr : IsInfinityOperad r)
    (hp : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q) :
    ConcatenatesContractibleColimits r q := by
  have : InnerFibration q :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  let pt : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
    SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
  intro n K c hK h₁ hc G hG
  refine (operadicColimitContractibleRelative O C r q hr hp hq n K
    (fun i ↦ c i ≫ (activeSubcomplexIso (q ≫ r)).hom) (fun i ↦ ?_) h₁ hK).2 G ?_
  · obtain ⟨F, hF⟩ := Operad.StrictConcatenation.exists_isConcat hp 2
    refine ⟨F, ?_, fun y ↦ ?_⟩
    · exact (indexedConcat_exact 2 (q ≫ r) F).2 hF
    · refine (trivialKanFibrations_underAlongComparison_iff_isWeakOperadicColimit ?_ ?_ ?_ ?_ ?_ _
        ?_ rfl rfl rfl rfl).2 ((hc i).isWeakOperadicColimit_concat hp hF y)
      · exact (activeSubcomplex_eq_actSub _).symm
      · exact (activeSubcomplex_eq_actSub _).symm
      · exact Subcomplex.lift_ι _ _
      · have h : pullback.lift (pullback.fst (q ≫ r) pt ≫ q) (pullback.snd _ _)
            (by rw [Category.assoc, pullback.condition]) ≫ pullback.fst r pt =
          pullback.fst (q ≫ r) pt ≫ q := pullback.lift_fst _ _ _
        exact (cancel_mono (Subcomplex.ι _)).1 h
      · intro T t
        constructor
        · rintro ⟨c, rfl⟩
          exact congrArg (c ≫ ·) (pullback.condition (f := q ≫ r) (g := pt))
        · intro h
          have hl := (Category.assoc _ _ _).trans h
          exact ⟨pullback.lift _ (stdSimplex.isTerminalObj₀.from T) hl,
            (cancel_mono (Subcomplex.ι _)).1 (pullback.lift_fst (f := q ≫ r) (g := pt) _ _ hl)⟩
      · rfl
  · exact (indexedConcat_exact n (q ≫ r) G).2 hG

/-- The three ordered pairs of elements of `Fin 2`. -/
private theorem cases_of_le : ∀ {a b : Fin 2}, a ≤ b →
    a = 0 ∧ b = 0 ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 1 := by
  decide

set_option maxHeartbeats 800000 in
-- The local definitions of the specification are unfolded many times for each cone.
/-- Higher Algebra 4.4.2.3. The cones of each tuple are relative colimit diagrams by Higher Algebra
3.1.1.10. Hence the functor is a relative left Kan extension of its restriction to degree two. -/
public theorem relativeTensorProduct : HASpec.relativeTensorProduct.{u} := by
  delta HASpec.relativeTensorProduct
  intro nerveEdge' inert' active' ρ' ι₁' ι₂' addActive' isFiberwiseOrder' TensObj' tensHomProp'
    TensHom' isInfinityOperad' inertEdge' isOperadMap' isOperadFibration' activeSubcomplex'
    activeMap' fiberOneSubcomplex' underEv' isWeakOperadicColimit' isAddRightFunctor'
    isOperadicColimit' mkTensOneObj' d1Map' Tens _ eObj eHom hid hcomp tensProjFin tensProjDelta
    tens tensToFin deltaOpU tensToDelta d1Edge tensSucc tensSuccToTens tensSuccToDelta1
    tensSuccToFin delta1Vertex tensFiber tensFiberIncl isTensSuccInert isGenOperadMapToOperad
    tensOneVertex exhibitsRelativeTensor O C _ _ r q hr hp hq f F hFq hF hF₀
  obtain ⟨hends, huniq⟩ := restriction_invariance_uniqueness (hid := hid) (hcomp := hcomp) hp
    ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq.2)
    (concatenatesContractibleColimits hr hp hq) hFq hF
  have colimit_iff {K : SSet.{u}} (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶
      (activeSubcomplex (q ≫ r) : SSet.{u})) :
      isOperadicColimit' r q c ↔ isOperadicColimit r q c := Iff.rfl
  -- The value of the local definition is not needed below. Its removal keeps unification short.
  clear_value isOperadicColimit'
  have cone_iff (G : tensSucc ⟶ C) (hG : G ≫ q ≫ r = tensSuccToFin) :
      exhibitsRelativeTensor r q G hG ↔
        ∀ B : (activeSubcomplex tensSuccToFin : SSet.{u}) _⦋0⦌,
          (B.1 = tensOneVertex 0 0 (by decide) ∨ B.1 = tensOneVertex 0 1 (by decide) ∨
            B.1 = tensOneVertex 1 1 (by decide)) →
          tensSuccToFin.app (op ⦋0⦌) B.1 = ComposableArrows.mk₀ (FinitePointed.obj 1) →
          isOperadicColimit r q (coneAt Tens eObj eHom hid hcomp B G hG) := by
    have key (B : (activeSubcomplex' tensSuccToFin : SSet.{u}) _⦋0⦌) :
        let U := simplicialOvercategory (SSet.const B : (Δ[0] : SSet.{u}) ⟶ _)
        let c : simplicialJoin U (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex' tensSuccToFin : SSet.{u}) :=
          (simplicialOvercategoryHomEquiv (SSet.const B) U (𝟙 U)).val
        let i := activeMap' (pX := tensFiberIncl 0 ≫ tensSuccToFin) (tensFiberIncl 0) rfl
        isOperadicColimit' r q (simplicialJoinBifunctor.map
          (pullback.fst (simplicialJoinInl U (Δ[0] : SSet.{u}) ≫ c) i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            c ≫ activeMap' G hG) ↔
          isOperadicColimit r q (coneAt Tens eObj eHom hid hcomp B G hG) := by
      intro U c i
      let i' := activeMap (pX := tensFiberIncl 0 ≫ tensSuccToFin)
        (endInclusion Tens eObj eHom hid hcomp 0) rfl
      have h₁ : simplicialJoinBifunctor.map (pullback.fst (simplicialJoinInl U (Δ[0] : SSet.{u}) ≫
          c) i ×ₘ 𝟙 (Δ[0] : SSet.{u})) = simplicialJoinBifunctor.map (pullback.fst
            (simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ overCone Tens eObj eHom hid hcomp B) i' ×ₘ
              𝟙 (Δ[0] : SSet.{u})) := rfl
      have h₂ : c ≫ activeMap' G hG = overCone Tens eObj eHom hid hcomp B ≫ activeMap G hG := rfl
      rw [← colimit_iff]
      exact iff_of_eq (congrArg (isOperadicColimit' r q) (congrArg₂ (fun x y ↦ x ≫ y) h₁ h₂))
    constructor
    · intro h B hB hB₁
      exact (key B).1 (h B.1 hB hB₁)
    · intro h B hB hB₁
      exact (key _).2 (h ⟨B, _⟩ hB hB₁)
  have unary (G : tensSucc ⟶ C) (hG : isGenOperadMapToOperad (q ≫ r) G)
      (h : exhibitsRelativeTensor r q G hG.1) (c₀ c₁ : Fin 2) (hc : c₀ ≤ c₁) :
      isOperadicColimit r q (coneAt Tens eObj eHom hid hcomp
        (unaryVertex Tens eObj eHom hid hcomp c₀ c₁ hc) G hG.1) := by
    refine (cone_iff G hG.1).1 h _ ?_ (toFinitePointed_unaryVertex c₀ c₁ hc)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := cases_of_le hc
    · exact Or.inl (unaryVertex_val _ _ _ _)
    · exact Or.inr (Or.inl (unaryVertex_val _ _ _ _))
    · exact Or.inr (Or.inr (unaryVertex_val _ _ _ _))
  refine ⟨hends 0, hends 1, fun F' hF'q hF' h ↦ ?_, fun F' hF'q hF' hres h h' ↦
    (huniq F' hF'q hF').2 hres (unary F hF h) (unary F' hF' h')⟩
  refine (cone_iff F hF.1).trans (Iff.trans ?_ (cone_iff F' hF'.1).symm)
  exact forall_congr' fun B ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ (huniq F' hF'q hF').1 h B

end HABook
