module

public import HASpec.Ch03.S01.S01.I006
import all HABook.Ch03.S01.S01.I015
import all HigherAlgebra.Operad.StrictConcatenation
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import all HigherToposTheory.Chapter6.FilteredToposEvaluation

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory HigherToposTheory Limits SSet
open HigherAlgebra.Operad MonoidalCategory Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

section
set_option backward.isDefEq.respectTransparency false

-- Transport the point criterion along the chosen identification of the indexing set.
private theorem pointRelative {X Y K : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (q : X ⟶ Y) [InnerFibration q] (e : K ≅ Δ[0]) (d : simplicialRightCone K ⟶ X)
    (h : IsEquivalenceEdge ((simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map e.inv ≫ d)) : IsRelativeColimitDiagram q d := by
  have hc := (isRelativeColimitDiagram_pointCone_iff_isCocartesianEdge q
    (simplicialRightConeFunctor.map e.inv ≫ d)).2
      ((isCocartesianEdge_iff_shared _ _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct q _
          ((isIso_homMk_iff_nonempty_invStruct _).1 h)))
  have hd : IsRelativeColimitDiagram q (simplicialRightConeFunctor.map e.hom ≫
      simplicialRightConeFunctor.map e.inv ≫ d) :=
    isRelativeColimitDiagram_of_precomp_iso_join q e _ hc
  have cancel : simplicialRightConeFunctor.map e.hom ≫
      simplicialRightConeFunctor.map e.inv ≫ d = d :=
    (simplicialRightConeFunctor.mapIso e).hom_inv_id_assoc d
  exact (congrArg (IsRelativeColimitDiagram q) cancel).mp hd

private theorem pointTargets {C O V W K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) [InnerFibration q]
    (A : C.Subcomplex) (B : O.Subcomplex) (hA : A = activeSub (q ≫ r)) (hB : B = activeSub r)
    (qA : (A : SSet.{u}) ⟶ (B : SSet.{u})) (hqA : qA ≫ B.ι = A.ι ≫ q)
    (v : V ⟶ (A : SSet.{u})) (w : W ⟶ (B : SSet.{u})) (m : V ⟶ W)
    (hm : m ≫ w = v ≫ qA) (e : K ≅ Δ[0]) (d : simplicialRightCone K ⟶ (A : SSet.{u}))
    (h : IsEquivalenceEdge ((simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map e.inv ≫ d ≫ A.ι))
    (T : (A : SSet.{u}) ⟶ (A : SSet.{u})) :
    let i := simplicialRightConeDiagram.app K
    trivialKanFibrations (pullback.lift (restrictTargets v i (d ≫ T)) (postTargets m hm (d ≫ T))
      (targets_square m hm i (d ≫ T))) := by
  subst A B
  let : InnerFibration (activeSub (q ≫ r)).ι := innerFibration_activeSub _
  let : InnerFibration (activeSub r).ι := innerFibration_activeSub _
  let : (activeSub (q ≫ r) : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSub (q ≫ r)).ι
  let : (activeSub r : SSet.{u}).Quasicategory := quasicategory_of_innerFibration (activeSub r).ι
  let : InnerFibration qA := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (isPullback_activeSub r q qA hqA) (mem_innerFibrations q))
  have he := isEquivalenceEdge_activeSub (q ≫ r)
    ((simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map e.inv ≫ d)
    (by simpa only [Category.assoc] using h)
  have hT : IsEquivalenceEdge (((simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map e.inv ≫ d) ≫ T) :=
    UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor he T
  have hc := pointRelative qA e (d ≫ T) (by simpa only [Category.assoc] using hT)
  exact (trivialKanFibrations_targets_iff m hm _ _).2
    (trivialKanFibrations.of_isPullback (isPullback_overPullbackMap _ _ v) hc)

end

set_option maxHeartbeats 1200000 in
/-- Higher Algebra, Example 3.1.1.6 (p. 319). -/
public theorem operadicColimitPointCone : HASpec.operadicColimitPointCone.{u} := by
  unfold HASpec.operadicColimitPointCone
  intro inert active ρ isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration
    actSub fiberOne fiberOneToAct underOneAct finConcatObj finConcatMap finProj finConcatFunctor
    finConcatHomotopy mkFinArrows finConcatNerve finProjNerve IsConcat IsWeakOperadicColimit
    IsOperadicColimit O C _ _ r q _ hC hq K e d h
  let p := q ≫ r
  have base (n : ℕ) : finConcatNerve n = StrictConcatenation.finConcatNerve n ∧
      ∀ i, finProjNerve n i = StrictConcatenation.finProjNerve n i := by
    have hm {M N : Fin n → FinitePointed.{u}} (f : ∀ j, M j ⟶ N j) :
        finConcatMap f = StrictConcatenation.finConcatMap f := by
      apply Pointed.Hom.ext
      funext x
      rcases x with _ | x
      · rfl
      · let t : Σ j, Fin (M j).arity := finSigmaFinEquiv.symm x.down
        cases h : (f t.1).toFun (some ⟨t.2⟩) with
        | none => rfl
        | some z => obtain ⟨z⟩ := z; rfl
    have hc : finConcatFunctor n = StrictConcatenation.finConcatFunctor n := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
      change finConcatMap f = 𝟙 _ ≫ StrictConcatenation.finConcatMap f ≫ 𝟙 _
      simpa only [Category.id_comp, Category.comp_id] using hm f
    have hpoint (i : Fin n) (M : Fin n → FinitePointed.{u}) : finProj i M = StrictConcatenation.orderedBlockProjection M i := by
      apply Pointed.Hom.ext
      funext x
      rcases x with _ | x
      · rfl
      · let β : (Σ j : Fin n, Fin (M j).arity) ≃ Fin (∑ j, (M j).arity) := finSigmaFinEquiv
        let t := β.symm x.down
        change (if h : t.1 = i then some (ULift.up (h ▸ t.2)) else none) =
          (if h : t.1 = i then some (ULift.up (h ▸ t.2)) else none)
        rfl
    have hh (i : Fin n) : finConcatHomotopy n i = StrictConcatenation.finConcatHomotopy n i := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
      rcases x with ⟨M, ⟨j⟩⟩
      rcases y with ⟨N, ⟨k⟩⟩
      fin_cases j <;> fin_cases k
      · change finConcatMap f.1 = 𝟙 _ ≫ StrictConcatenation.finConcatMap f.1 ≫ 𝟙 _
        simpa only [Category.id_comp, Category.comp_id] using hm f.1
      · change finProj i M ≫ f.1 i = 𝟙 _ ≫ (StrictConcatenation.orderedBlockProjection M i ≫ f.1 i) ≫ 𝟙 _
        rw [hpoint, Category.id_comp, Category.comp_id]
      · exact (show False from Nat.not_succ_le_zero 0 f.2.down.down).elim
      · change f.1 i = 𝟙 _ ≫ f.1 i ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
    have hconcat : finConcatNerve n = StrictConcatenation.finConcatNerve n := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      change mkFinArrows _ ⋙ finConcatFunctor n = CategoryTheory.Functor.pi' _ ⋙ StrictConcatenation.finConcatFunctor n
      rw [hc]
      rfl
    have hproj (i : Fin n) : finProjNerve n i = StrictConcatenation.finProjNerve n i := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      change (mkFinArrows _).prod' _ ⋙ finConcatHomotopy n i = (CategoryTheory.Functor.pi' _).prod' _ ⋙ StrictConcatenation.finConcatHomotopy n i
      rw [hh]
      rfl
    exact ⟨hconcat, hproj⟩
  have existence : ∀ n, ∃ F, IsConcat n p F := by
    intro n
    obtain ⟨hconcat, hproj⟩ := base n
    obtain ⟨F, hF, hlegs⟩ := StrictConcatenation.exists_isConcat (show HigherAlgebra.Operad.IsInfinityOperad p from hC) n
    refine ⟨F, ?_, fun i ↦ ?_⟩
    · change F ≫ (StrictConcatenation.actSub p).ι ≫ p =
        Limits.Pi.map (fun _ : Fin n ↦ (StrictConcatenation.actSub p).ι ≫ p) ≫ finConcatNerve n
      rw [hconcat]
      exact hF
    · obtain ⟨H, h₀, h₁, hHp, hco⟩ := hlegs i
      refine ⟨H, h₀, h₁, ?_, hco⟩
      change H ≫ p =
        (Limits.Pi.map (fun _ : Fin n ↦ (StrictConcatenation.actSub p).ι ≫ p) ⊗ₘ 𝟙 _) ≫ finProjNerve n i
      rw [hproj]
      exact hHp
  obtain ⟨F, hF⟩ := existence 2
  let : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  refine ⟨F, hF, fun c ↦ ?_⟩
  let A := actSub (q ≫ r)
  let B := actSub r
  have act_eq {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
      actSub p = activeSub p := by
    ext n s
    exact (mem_activeSub_iff p s).symm
  let qA : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
    SSet.Subcomplex.lift (A.ι ≫ q) (by
      intro n s hs α
      obtain ⟨⟨t, ht⟩, rfl⟩ := hs
      obtain ⟨M, N, f, hf, hact⟩ := ht α
      refine ⟨M, N, f, ?_, hact⟩
      rw [← hf]
      apply SSet.yonedaEquiv.injective
      simp [SSet.yonedaEquiv_comp])
  have hqA : qA ≫ B.ι = A.ι ≫ q := SSet.Subcomplex.lift_ι _ _
  let qOne : fiberOne (q ≫ r) ⟶ fiberOne r :=
    pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  let v := fiberOneToAct (q ≫ r)
  let w := fiberOneToAct r
  have hqOne : qOne ≫ w = v ≫ qA := by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, Category.assoc, hqA, ← Category.assoc v]
    change qOne ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q
    exact pullback.lift_fst _ _ _
  exact pointTargets r q A B (act_eq _) (act_eq _) qA hqA v w qOne hqOne e d h
    (Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const c) ≫ F)

end HABook
