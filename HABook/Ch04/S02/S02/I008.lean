module

public import HASpec.Ch04.S02.S02.I008
import HigherToposTheory.Chapter4.NerveProductComparison
import all HABook.Ch04.S01.S02.I011
import all HABook.Ch04.S02.S02.I020
import all HABook.Ch04.S02.S02.I017
import HASpec.Ch04.S08.S04.I010
import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter2.NerveSimplices
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Operad.InfinityOperad

/-!
# The left cut approximation

Use the replete replacement from 4.1.2.11 for the functor on the product of
the opposite simplex category with the interval. Each object comes with a
choice of label in the module operad. The comparison of strict and weak
fiber orders from 4.2.2.20 lets us apply the Cut calculation to each side.

* At the module endpoint append a last vertex. Sorting an active map into
  blocks puts the marked input last in the final block. The endpoint and
  mixed cases of unique factorization then descend from ordinary Cut.
* Over a singleton there are two colors. For each projection the selected
  input determines the color, so an arrow starting at the fixed object is
  unique even though the target fiber is not a singleton.
-/

open CategoryTheory HigherAlgebra HigherToposTheory Opposite SSet
open HASpec.Ch04S05S01
open Ch04S08S04I001Helpers (AssocOperators)
open Ch04S08S04I010Helpers (DeltaOp cutMapFun cutMapFun_eq_some cutInGap deltaObj deltaHom)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u

noncomputable section

namespace HABook.GammaProof

private abbrev underlying (X : LMOperad.{u}) := AssocOperators.of X.obj

private abbrev U {X Y : LMOperad.{u}} (f : X ⟶ Y) : underlying X ⟶ underlying Y :=
  ⟨((LMHom.toAssoc f).toFinStar, ModuleFamilyProof.weakOrder (LMHom.toAssoc f)),
    ModuleFamilyProof.fiberOrder (LMHom.toAssoc f)⟩

private theorem U_comp {X Y Z : LMOperad.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    U (f ≫ g) = U f ≫ U g :=
  AssocOperators.hom_ext rfl (ModuleFamilyProof.weakOrder_comp (LMHom.toAssoc f) (LMHom.toAssoc g))

private abbrev ΓSource : Type u := DeltaOp.{u} × ULift.{u} (Fin 2)

private def Γ : ΓSource.{u} ⥤ LMOperad.{u} where
  obj x := γObj (deltaObj x.1).len x.2.down
  map f := γHom (deltaHom f.1) (ULift.orderIso.monotone f.2.le)
  map_id _ := γHom_id _ _
  map_comp _ _ := (γHom_comp _ _ _ _).symm

private abbrev P := replacementProjection Γ.{u} ⋙ lmToAssoc ⋙ assocForget

private theorem U_inj {X Y : LMOperad.{u}} {f g : X ⟶ Y} (h : U f = U g) : f = g := by
  refine LMHom.ext (AssocHom.ext (congrArg (fun k ↦ k.1.1) h) ?_)
  intro x y
  have w : ModuleFamilyProof.weakOrder (LMHom.toAssoc f) x y ↔
      ModuleFamilyProof.weakOrder (LMHom.toAssoc g) x y :=
    Iff.of_eq (congrArg (fun k ↦ k.1.2 x y) h)
  by_cases he : x = y
  · subst y
    simp only [(LMHom.toAssoc f).irrefl, (LMHom.toAssoc g).irrefl]
  simpa only [ModuleFamilyProof.weakOrder, he, false_and, or_false] using w

/-- The two presentations use the largest lower cut and consecutive intervals,
respectively. Both select exactly the same gap. -/
private theorem cutGap {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin n) (j : Fin m) :
    cutFun a i = some j ↔ cutInGap a i.val j := by
  have aux : cutFun a i = some j ↔ lcutFun a i.castSucc = some j.castSucc := by
    unfold cutFun
    cases lcutFun a i.castSucc with
    | none => simp
    | some k =>
      refine Fin.lastCases ?_ (fun t ↦ ?_) k
      · simp [thetaFin_last, ne_of_gt (Fin.castSucc_lt_last j)]
      · simp [thetaFin_castSucc]
  rw [aux, lcutFun_eq_some_iff]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨hl, Nat.lt_of_not_ge fun h ↦
      (Nat.not_succ_le_self j.val) (hu j.succ h)⟩
  · rintro ⟨hl, hu⟩
    refine ⟨hl, fun r hr ↦ le_of_not_gt fun h ↦ ?_⟩
    exact Nat.not_le_of_lt hu ((a.toOrderHom.monotone
      (show j.succ ≤ r from h)).trans hr)

private theorem U11 {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) :
    U (γHom.{u} a (le_refl 1)) = cutOperator a := by
  have eq : (AssocHom.toFinStar (cutHom.{u} a)) = cutMapFun a := by
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some i =>
      change (cutFun a i.down).map ULift.up = _
      have test (j : ULift.{u} (Fin m)) :
          (cutFun a i.down).map ULift.up = some j ↔
            (cutMapFun a).toFun (some i) = some j := by
        rw [cutMapFun_eq_some, ← cutGap, Option.map_eq_some_iff]
        exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨_, h, rfl⟩⟩
      cases h : (cutMapFun a).toFun (some i) with
      | some j => exact (test j).2 h
      | none =>
        cases k : (cutFun a i.down).map ULift.up with
        | none => rfl
        | some j => have ho := (test j).1 k; rw [h] at ho; contradiction
  refine AssocOperators.hom_ext eq ?_
  intro x y
  change ModuleFamilyProof.weakOrder (cutHom a) x y ↔
    (∃ j, (cutMapFun a).toFun (some x) = some j ∧ (cutMapFun a).toFun (some y) = some j) ∧
      x.down.val ≤ y.down.val
  rw [← eq]
  constructor
  · rintro (hlt | ⟨rfl, j, hj⟩)
    · exact ⟨AssocHom.same_fiber (cutHom a) hlt, hlt.1.le⟩
    · exact ⟨⟨j, hj, hj⟩, le_rfl⟩
  · rintro ⟨⟨j, hx, hy⟩, h⟩
    rcases lt_or_eq_of_le h with hlt | he
    · left
      change (cutFun a x.down).map ULift.up = some j at hx
      change (cutFun a y.down).map ULift.up = some j at hy
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨t, ht, htk⟩ := Option.map_eq_some_iff.mp hy
      cases htk
      exact ⟨hlt, k, hk, ht⟩
    · exact .inr ⟨ULift.ext (Fin.ext he), j, hx⟩

private theorem U00 {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) :
    U (γHom.{u} a (le_refl 0)) = cutOperator (joinLast a) := by
  rw [← U11]
  exact congrArg (fun f ↦ (⟨(AssocHom.toFinStar f, ModuleFamilyProof.weakOrder f),
    ModuleFamilyProof.fiberOrder f⟩ : ordinalOperators.{u} (n + 1) ⟶ ordinalOperators (m + 1)))
    (cutHom_joinLast.{u} a).symm

private theorem U01 {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) :
    U (γHom.{u} a (show (0 : Fin 2) ≤ 1 by decide)) = cutOperator (a ≫ castSuccHom n) := by
  rw [← U11]
  have he : cutHom.{u} (a ≫ castSuccHom n) =
      LMHom.toAssoc (lcutHom.{u} a ≫ thetaLMHom.{u} m) := by
    rw [cutHom_comp, cutHom_castSuccHom]
    exact (congrArg LMHom.toAssoc (lcutHom_comp_thetaLMHom.{u} a)).symm
  exact congrArg (fun f ↦ (⟨(AssocHom.toFinStar f, ModuleFamilyProof.weakOrder f),
    ModuleFamilyProof.fiberOrder f⟩ : ordinalOperators.{u} (n + 1) ⟶ ordinalOperators m)) he.symm

/-! ## Factorization through consecutive blocks -/

private theorem factorCastSucc {n m : ℕ} (A : ⦋n⦌ ⟶ ⦋m + 1⦌)
    (hA : (A.toOrderHom (Fin.last n)).val ≤ m) :
    ∃ b : ⦋n⦌ ⟶ ⦋m⦌, b ≫ castSuccHom m = A := by
  have h (i : Fin (n + 1)) : (A.toOrderHom i).val ≤ m :=
    le_trans (A.toOrderHom.monotone (Fin.le_last i)) hA
  let b : ⦋n⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨(A.toOrderHom i).val, Nat.lt_succ_of_le (h i)⟩,
      fun _ _ hij ↦ A.toOrderHom.monotone hij⟩
  exact ⟨b, by ext i; rfl⟩

private theorem factorJoinLast {n m : ℕ} (A : ⦋n + 1⦌ ⟶ ⦋m + 1⦌)
    (hlast : A.toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1))
    (hpen : (A.toOrderHom (Fin.last n).castSucc).val ≤ m) :
    ∃ b : ⦋n⦌ ⟶ ⦋m⦌, joinLast b = A := by
  obtain ⟨b, hb⟩ := factorCastSucc (castSuccHom n ≫ A) hpen
  refine ⟨b, ?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [joinLast_last, hlast]
  · rw [joinLast_castSucc]
    exact congrArg (fun f : ⦋n⦌ ⟶ ⦋m + 1⦌ ↦ (f.toOrderHom j).val) hb

private theorem factorCastSucc_inj {n m : ℕ} {a b : ⦋n⦌ ⟶ ⦋m⦌}
    (h : a ≫ castSuccHom m = b ≫ castSuccHom m) : a = b := by
  ext i
  exact congrArg (fun f : ⦋n⦌ ⟶ ⦋m + 1⦌ ↦ (f.toOrderHom i).val) h

private theorem factorJoinLast_inj {n m : ℕ} {a b : ⦋n⦌ ⟶ ⦋m⦌}
    (h : joinLast a = joinLast b) : a = b := by
  apply factorCastSucc_inj
  rw [← castSuccHom_comp_joinLast, ← castSuccHom_comp_joinLast, h]

/-- At the module endpoint the last marked input must go into the last cut.
This forces the preceding endpoint to lie strictly below the extra vertex. -/
private theorem factorMarked {m l : ℕ} (A : ⦋m + 1⦌ ⟶ ⦋l + 1⦌)
    (g : γObj.{u} l 0 ⟶ γObj m 0) (hg : cutOperator A = U g) :
    (A.toOrderHom (Fin.last m).castSucc).val ≤ l := by
  obtain ⟨s, ⟨hs, hgs⟩, _⟩ := LMHom.unique_marked g (t := ⟨Fin.last m⟩) rfl
  change s = ULift.up (Fin.last l) at hs
  subst s
  have he : (cutMapFun.{u} A).toFun (some ⟨Fin.last l⟩) = some ⟨Fin.last m⟩ := by
    have h := congrArg (fun f : ordinalOperators l.succ ⟶ ordinalOperators m.succ ↦
      f.1.1.toFun (some ⟨Fin.last l⟩)) hg
    exact h.trans hgs
  exact ((cutMapFun_eq_some A _ _).1 he).1

private theorem factorGamma {m n l : ℕ} {i j : Fin 2} (hij : i ≤ j)
    (a : ⦋n⦌ ⟶ ⦋m⦌) (h : ⦋n⦌ ⟶ ⦋l⦌)
    (h0 : a.toOrderHom 0 = 0) (h1 : j = 1 → a.toOrderHom (Fin.last n) = Fin.last m)
    (g : γObj.{u} l i ⟶ γObj m j) (hg : g ≫ γHom a (le_refl j) = γHom h hij) :
    ∃! b : ⦋m⦌ ⟶ ⦋l⦌, a ≫ b = h ∧ γHom b hij = g := by
  have hu := congrArg U hg
  rw [U_comp] at hu
  fin_cases i <;> fin_cases j
  · rw [U00, U00] at hu
    have h0' : (joinLast a).toOrderHom 0 = 0 := by
      change (joinLast a).toOrderHom (0 : Fin (n + 1)).castSucc = 0
      rw [joinLast_castSucc, h0]
      rfl
    obtain ⟨A, ⟨ha, hA⟩, huq⟩ := factorThroughActiveCut (joinLast a) (joinLast h)
      h0' (joinLast_last a) (U g) hu
    have hlast : A.toOrderHom (Fin.last (m + 1)) = Fin.last (l + 1) := by
      rw [← joinLast_last a]
      exact (congrArg (fun f : ⦋n + 1⦌ ⟶ ⦋l + 1⦌ ↦
        f.toOrderHom (Fin.last (n + 1))) ha).trans (joinLast_last h)
    obtain ⟨b, rfl⟩ := factorJoinLast A hlast (factorMarked A g hA)
    refine ⟨b, ⟨factorJoinLast_inj ((joinLast_comp a b).trans ha), U_inj ?_⟩, ?_⟩
    · rw [U00, hA]
    · rintro d ⟨hd, hd'⟩
      apply factorJoinLast_inj
      apply huq
      exact ⟨(joinLast_comp a d).symm.trans (congrArg joinLast hd),
        (U00 d).symm.trans (congrArg U hd')⟩
  · rw [U11, U01] at hu
    obtain ⟨A, ⟨ha, hA⟩, huq⟩ := factorThroughActiveCut a (h ≫ castSuccHom l)
      h0 (h1 rfl) (U g) hu
    have hlast : (A.toOrderHom (Fin.last m)).val ≤ l := by
      rw [← h1 rfl]
      have he := congrArg (fun f : ⦋n⦌ ⟶ ⦋l + 1⦌ ↦ f.toOrderHom (Fin.last n)) ha
      change A.toOrderHom (a.toOrderHom (Fin.last n)) =
        (h.toOrderHom (Fin.last n)).castSucc at he
      rw [he]
      exact Nat.le_of_lt_succ (h.toOrderHom (Fin.last n)).isLt
    obtain ⟨b, rfl⟩ := factorCastSucc A hlast
    refine ⟨b, ⟨factorCastSucc_inj ((Category.assoc a b _).trans ha), U_inj ?_⟩, ?_⟩
    · rw [U01, hA]
    · rintro d ⟨hd, hd'⟩
      apply factorCastSucc_inj
      apply huq
      exact ⟨by rw [← Category.assoc, hd], (U01 d).symm.trans (congrArg U hd')⟩
  · exact absurd hij (by decide)
  · rw [U11, U11] at hu
    obtain ⟨b, ⟨ha, hb⟩, huq⟩ := factorThroughActiveCut a h h0 (h1 rfl) (U g) hu
    refine ⟨b, ⟨ha, U_inj ((U11 b).trans hb)⟩, ?_⟩
    rintro d ⟨hd, hd'⟩
    exact huq d ⟨hd, (U11 d).symm.trans (congrArg U hd')⟩

/-! ## Incoming active maps -/

/-- The fibers of a permutation are singletons, so the strict order is empty. -/
private def permutationMap {X Y : LMOperad.{u}} (e : underlying X ≅ underlying Y)
    (he : ∀ x y, e.hom.1.1.toFun (some x) = some y → (x ∈ X.marked ↔ y ∈ Y.marked)) :
    LMHom X Y := by
  let p := AssocOperators.projection.mapIso e
  have inj : Function.Injective e.hom.1.1.toFun := (pointedIsoAsEquiv p).injective
  have uniq {x y j} (hx : e.hom.1.1.toFun (some x) = some j)
      (hy : e.hom.1.1.toFun (some y) = some j) : x = y :=
    Option.some.inj (inj (hx.trans hy.symm))
  refine ⟨⟨e.hom.1.1, fun _ _ ↦ False, fun h ↦ h.elim, fun _ h ↦ h, fun h _ ↦ h,
    fun hx hy hne ↦ (hne (uniq hx hy)).elim⟩, fun hs hst ↦ (he _ _ hst).1 hs, ?_,
    fun _ _ hs hx hne ↦ (hne (uniq hx hs)).elim⟩
  intro t ht
  obtain ⟨f, hf⟩ := (FinitePointed.active_iff_exists _ _ p.inv).1
    (FinitePointed.active_iso _ _ p.symm)
  have h : e.hom.1.1.toFun (some (f t)) = some t :=
    (congrArg p.hom.toFun (hf t).symm).trans ((pointedIsoAsEquiv p).apply_symm_apply (some t))
  exact ⟨f t, ⟨(he _ _ h).2 ht, h⟩, fun y hy ↦ uniq hy.2 h⟩

private theorem liftPermutation {X Y : LMOperad.{u}} (e : underlying X ≅ underlying Y)
    (he : ∀ x y, e.hom.1.1.toFun (some x) = some y → (x ∈ X.marked ↔ y ∈ Y.marked)) :
    ∃ l : X ≅ Y, U l.hom = e.hom := by
  let p := AssocOperators.projection.mapIso e
  have hsymm : ∀ y x, e.inv.1.1.toFun (some y) = some x → (y ∈ Y.marked ↔ x ∈ X.marked) :=
    fun y x h ↦ (he x y ((congrArg p.hom.toFun h.symm).trans
      ((pointedIsoAsEquiv p).apply_symm_apply (some y)))).symm
  let l : X ≅ Y :=
    { hom := permutationMap e he
      inv := permutationMap e.symm hsymm
      hom_inv_id := by
        refine LMHom.ext (AssocHom.ext p.hom_inv_id fun x y ↦ ?_)
        exact ⟨fun ⟨_, _, _, _, h⟩ ↦ h.elim id fun h' ↦ h'.2.2, False.elim⟩
      inv_hom_id := by
        refine LMHom.ext (AssocHom.ext p.inv_hom_id fun x y ↦ ?_)
        exact ⟨fun ⟨_, _, _, _, h⟩ ↦ h.elim id fun h' ↦ h'.2.2, False.elim⟩ }
  refine ⟨l, AssocOperators.hom_ext rfl fun x y ↦ ?_⟩
  change (False ∨ (x = y ∧ ∃ j, e.hom.1.1.toFun (some x) = some j)) ↔ _
  constructor
  · rintro (h | ⟨rfl, j, hj⟩)
    · exact h.elim
    exact e.hom.2.2.1 x j hj
  · intro h
    obtain ⟨j, hx, hy⟩ := e.hom.2.1 _ _ h
    exact .inr ⟨Option.some.inj ((pointedIsoAsEquiv p).injective (hx.trans hy.symm)), j, hx⟩

/-- An active map into a marked ordinal has one marked input. After sorting the
fibers, it is last, since its image is last and it is maximal in that fiber. -/
private theorem sortedMark {n m : ℕ} {M : Set (ULift.{u} (Fin (m + 1)))}
    (β : (⟨.obj (m + 1), M⟩ : LMOperad.{u}) ⟶ γObj n 0)
    (hβ : (LMHom.toAssoc β).toFinStar.toFun ⁻¹' {none} = {none})
    (A : ⦋n + 1⦌ ⟶ ⦋m + 1⦌) (e : ordinalOperators.{u} (m + 1) ≅ ordinalOperators (m + 1))
    (ha : e.hom ≫ U β = cutOperator A)
    (hlast : A.toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1)) :
    (A.toOrderHom (Fin.last n).castSucc).val ≤ m ∧
    ∀ x y, e.hom.1.1.toFun (some x) = some y → (x = ULift.up (Fin.last m) ↔ y ∈ M) := by
  let j : ULift.{u} (Fin (n + 1)) := ⟨Fin.last n⟩
  have hj : j ∈ (γObj.{u} n 0).marked := rfl
  obtain ⟨t, ⟨ht, htj⟩, hu⟩ := LMHom.unique_marked β hj
  let p := AssocOperators.projection.mapIso e
  obtain ⟨f, hf⟩ := (FinitePointed.active_iff_exists _ _ p.inv).1
    (FinitePointed.active_iso _ _ p.symm)
  let y := f t
  have hy : e.hom.1.1.toFun (some y) = some t :=
    (congrArg p.hom.toFun (hf t).symm).trans ((pointedIsoAsEquiv p).apply_symm_apply (some t))
  have hcut (x : ULift.{u} (Fin (m + 1))) : (cutMapFun A).toFun (some x) =
      (LMHom.toAssoc β).toFinStar.toFun (e.hom.1.1.toFun (some x)) :=
    congrArg (fun g : ordinalOperators.{u} (m + 1) ⟶ ordinalOperators (n + 1) ↦
      g.1.1.toFun (some x)) ha.symm
  have hgap := (cutMapFun_eq_some A y j).1 ((hcut y).trans
    ((congrArg (LMHom.toAssoc β).toFinStar.toFun hy).trans htj))
  have hpen : (A.toOrderHom (Fin.last n).castSucc).val ≤ m := hgap.1.trans (Fin.le_last y.down)
  let s : ULift.{u} (Fin (m + 1)) := ⟨Fin.last m⟩
  have hs : (cutMapFun A).toFun (some s) = some j := by
    apply (cutMapFun_eq_some A s j).2
    refine ⟨hpen, ?_⟩
    change m < (A.toOrderHom (Fin.last (n + 1))).val
    rw [hlast]
    exact Nat.lt_succ_self _
  obtain ⟨b, hb⟩ := (FinitePointed.active_iff_exists _ _ p.hom).1
    (FinitePointed.active_iso _ _ p)
  have hsj : (LMHom.toAssoc β).toFinStar.toFun (some (b s)) = some j :=
    (congrArg (LMHom.toAssoc β).toFinStar.toFun (hb s).symm).trans
      ((hcut s).symm.trans hs)
  have hst : b s = t := by
    by_contra hne
    have hlt := LMHom.marked_is_max β ht hj htj hsj hne
    have hle : (e.hom ≫ U β).1.2 s y :=
      ⟨_, _, hb s, hy, Or.inl hlt, fun he ↦ (hne he).elim⟩
    rw [ha] at hle
    have hsy : s = y := ULift.ext (le_antisymm hle.2 (Fin.le_last _))
    exact hne (Option.some.inj ((hb s).symm.trans (hsy.symm ▸ hy)))
  refine ⟨hpen, fun x z hx ↦ ?_⟩
  have hst' : e.hom.1.1.toFun (some s) = some t := (hb s).trans (congrArg some hst)
  constructor
  · intro h
    have hzt := Option.some.inj (hx.symm.trans ((congrArg e.hom.1.1.toFun
      (congrArg some (show x = s from h))).trans hst'))
    exact hzt.symm ▸ ht
  · intro hz
    obtain ⟨a, ha'⟩ := (FinitePointed.active_iff_exists _ _ _).1 hβ
    have haj : a z = j := LMHom.maps_marked β hz (ha' z)
    have hzt := hu z ⟨hz, (ha' z).trans (congrArg some haj)⟩
    exact Option.some.inj ((pointedIsoAsEquiv p).injective
      (hx.trans ((congrArg some hzt).trans hst'.symm)))

/-- Order the inputs of the active map in consecutive blocks, retaining the color.
For a module, the additional point of the ordinary cut is the final marked point. -/
private theorem orderedGamma {X : LMOperad.{u}} {n : ℕ} {i : Fin 2}
    (β : X ⟶ γObj n i) (hβ : (LMHom.toAssoc β).toFinStar.toFun ⁻¹' {none} = {none}) :
    ∃ (m : ℕ) (a : ⦋n⦌ ⟶ ⦋m⦌) (e : γObj m i ≅ X),
      e.hom ≫ β = γHom a (le_refl i) ∧ a.toOrderHom 0 = 0 ∧
      (i = 1 → a.toOrderHom (Fin.last n) = Fin.last m) := by
  fin_cases i
  · rcases X with ⟨⟨_ | m⟩, M⟩
    · obtain ⟨t, _, _⟩ := LMHom.unique_marked β
        (show (ULift.up (Fin.last n)) ∈ (γObj.{u} n 0).marked from rfl)
      exact Fin.elim0 t.down
    obtain ⟨A, e, ha, hzero, hlast⟩ := orderedActive (n := n + 1) (U β) hβ
    obtain ⟨hpen, hmark⟩ := sortedMark (M := M) β hβ A e ha hlast
    obtain ⟨a, rfl⟩ := factorJoinLast A hlast hpen
    obtain ⟨l, hl⟩ := liftPermutation (X := γObj.{u} m 0)
      (Y := (⟨.obj (m + 1), M⟩ : LMOperad.{u})) e hmark
    refine ⟨m, a, l, U_inj ?_, ?_, fun h ↦ absurd h (by decide)⟩
    · rw [U_comp, hl, U00]
      exact ha
    · exact Fin.castSucc_injective _
        ((joinLast_castSucc a 0).symm.trans hzero)
  · obtain ⟨a, e, ha, hzero, hlast⟩ := orderedActive (n := n) (U β) hβ
    obtain ⟨l, hl⟩ := liftPermutation (X := γObj.{u} X.obj.arity 1) (Y := X) e (by
      intro x y _
      refine ⟨False.elim, fun hy ↦ ?_⟩
      obtain ⟨b, hb⟩ := (FinitePointed.active_iff_exists _ _ _).1 hβ
      exact LMHom.maps_marked β hy (hb y))
    refine ⟨_, a, l, U_inj ?_, hzero, fun _ ↦ hlast⟩
    rw [U_comp, hl, U11]
    exact ha

private abbrev Q := replacementProjection Γ.{u}

private abbrev point (n : ℕ) (i : Fin 2) : ΓSource.{u} := (standardSimplex n, ⟨i⟩)

private def over {n m : ℕ} {i j : Fin 2} (a : ⦋n⦌ ⟶ ⦋m⦌) (h : i ≤ j) :
    point.{u} m i ⟶ point n j :=
  (AsSmall.up.map a.op, homOfLE h)

/-- Remove the two labels before testing a factorization, so that the remaining
equation is about the actual map of ordered cuts. -/
private theorem over_iff {x y : Replacement Γ.{u}} (f : x ⟶ y) (g : x.target ⟶ y.target) :
    Q.map f = g ↔ Γ.map (show x.source ⟶ y.source from f) = x.label.hom ≫ g ≫ y.label.inv := by
  change x.label.inv ≫ Γ.map _ ≫ y.label.hom = _ ↔ _
  constructor
  · rintro rfl
    simp
  · intro h
    rw [h]
    simp

private theorem activeLift {X : LMOperad.{u}} (c : Replacement Γ.{u}) (β : X ⟶ c.target)
    (hβ : (LMHom.toAssoc β).toFinStar.toFun ⁻¹' {none} = {none}) :
    ∃ (b : Replacement Γ.{u}) (hx : b.target = X) (e : b ⟶ c),
      Q.map e = eqToHom hx ≫ β ∧ Q.IsStronglyCartesian (Q.map e) e := by
  rcases c with ⟨⟨c, ⟨j⟩⟩, Y, lc⟩
  obtain ⟨n, rfl⟩ : ∃ n, standardSimplex n = c := ⟨_, standardSimplex_eq c⟩
  change X ⟶ Y at β
  change γObj n j ≅ Y at lc
  let v : X ⟶ γObj n j := β ≫ lc.inv
  have hv : (LMHom.toAssoc v).toFinStar.toFun ⁻¹' {none} = {none} :=
    FinitePointed.active_comp _ _ _ (LMHom.toAssoc β).toFinStar
      (LMHom.toAssoc lc.inv).toFinStar hβ
      (FinitePointed.active_iso _ _ ((lmToAssoc ⋙ assocForget).mapIso lc.symm))
  obtain ⟨m, a, la, ha, h0, h1⟩ := orderedGamma (n := n) (i := j) v hv
  let b : Replacement Γ.{u} := ⟨point m j, X, la⟩
  let t : Replacement Γ.{u} := ⟨point n j, Y, lc⟩
  let e : b ⟶ t := over a (le_refl j)
  have he : Q.map e = β := (over_iff e β).2 ha.symm
  refine ⟨b, rfl, e, he.trans (Category.id_comp _).symm, ⟨?_⟩⟩
  intro z g ψ hψ
  rcases z with ⟨⟨z, ⟨i⟩⟩, Z, lz⟩
  obtain ⟨k, rfl⟩ : ∃ k, standardSimplex k = z := ⟨_, standardSimplex_eq z⟩
  change Z ⟶ X at g
  change γObj k i ≅ Z at lz
  let s : Replacement Γ.{u} := ⟨point k i, Z, lz⟩
  let w : point.{u} k i ⟶ point n j := ψ
  let h : ⦋n⦌ ⟶ ⦋k⦌ := deltaHom w.1
  have hij : i ≤ j := ULift.orderIso.monotone w.2.le
  let g' : γObj k i ⟶ γObj m j := lz.hom ≫ g ≫ la.inv
  have hg : g' ≫ γHom a (le_refl j) = γHom h hij := by
    have hw : Q.map (show s ⟶ t from ψ) = g ≫ Q.map e :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ Q s t _ ψ hψ).symm
    have hv' := (over_iff (show s ⟶ t from ψ) _).1 hw
    rw [he] at hv'
    change γHom h hij = lz.hom ≫ (g ≫ β) ≫ lc.inv at hv'
    rw [← ha, hv']
    simp [g', v]
  obtain ⟨d, ⟨hd, hd'⟩, hu⟩ := factorGamma hij a h h0 h1 g' hg
  let χ : s ⟶ b := over d hij
  have hχ : Q.map χ = g := (over_iff χ g).2 hd'
  refine ⟨χ, ⟨hχ.symm ▸ IsHomLift.map (p := Q) χ, ?_⟩, ?_⟩
  · change (over.{u} d hij ≫ over a (le_refl j)) = w
    apply Prod.ext
    · exact congrArg (fun r : ⦋n⦌ ⟶ ⦋k⦌ ↦ AsSmall.up.map r.op) hd
    · exact Subsingleton.elim _ _
  · intro r hr
    let r' : point.{u} k i ⟶ point m j := r
    have hr' : Q.map (show s ⟶ b from r) = g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ Q s _ _ r hr.1).symm
    have hd'' : deltaHom r'.1 = d := hu _ ⟨congrArg
      (fun f : point.{u} k i ⟶ point n j ↦ deltaHom f.1) hr.2,
      (over_iff (show s ⟶ b from r) g).1 hr'⟩
    change r' = over d hij
    exact Prod.ext (congrArg (fun r : ⦋m⦌ ⟶ ⦋k⦌ ↦ AsSmall.up.map r.op) hd'')
      (Subsingleton.elim _ _)

/-! ## Lifts of the inert projections -/

open Limits NerveSimplices in
/-- Test local coCartesianity at the given arrow. The fiber at its target
can contain other objects, provided no other lift starts at the given source. -/
private theorem nerveLocal {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) {a b : C} (f : a ⟶ b)
    (hEnd : ∀ k : b ⟶ b, F.map k = 𝟙 _ → k = 𝟙 b)
    (hLift : ∀ {z : C} (g : a ⟶ z), Arrow.mk (F.map g) = Arrow.mk (F.map f) →
      Arrow.mk g = Arrow.mk f) :
    IsLocallyCocartesianEdge (nerveMap F) (nerveEdge f) := by
  let G : ULift.{u} (Fin 2) ⥤ D :=
    ULift.orderIso.monotone.functor ⋙ ComposableArrows.mk₁ (F.map f)
  let ι : (ULift.up 0 : ULift.{u} (Fin 2)) ⟶ ULift.up 1 :=
    homOfLE (show (0 : Fin 2) ≤ 1 by decide)
  let Q := pullback F.toCatHom G.toCatHom
  let L : Q ⥤ C := (pullback.fst F.toCatHom G.toCatHom).toFunctor
  let R : Q ⥤ ULift.{u} (Fin 2) := (pullback.snd F.toCatHom G.toCatHom).toFunctor
  have pb := IsPullback.of_hasPullback F.toCatHom G.toCatHom
  have npb : IsPullback (nerveMap L) (nerveMap R) (nerveMap F) (nerveMap G) :=
    pb.map nerveFunctor
  have square : edge f ≫ nerveMap F = edge ι ≫ nerveMap G := by
    rw [edge_map, edge_map]
    rfl
  obtain ⟨x, y, φ, hφ⟩ := edge_exists (npb.lift _ _ square)
  have hl : Arrow.mk (L.map φ) = Arrow.mk f := by
    apply arrow_eq_of_edge_eq
    rw [← edge_map, hφ, npb.lift_fst]
  have hr : Arrow.mk (R.map φ) = Arrow.mk ι := by
    apply arrow_eq_of_edge_eq
    rw [← edge_map, hφ, npb.lift_snd]
  have hw : L ⋙ F = R ⋙ G := congrArg Cat.Hom.toFunctor pb.w
  have mapEq {i j k : Q} (p : i ⟶ j) (q : i ⟶ k) (h : R.obj j = R.obj k) :
      Arrow.mk (F.map (L.map p)) = Arrow.mk (F.map (L.map q)) := by
    have he : Arrow.mk (R.map p) = Arrow.mk (R.map q) :=
      (Arrow.mk_eq_mk_iff _ _).2 ⟨rfl, h, Subsingleton.elim _ _⟩
    change (L ⋙ F).mapArrow.obj (Arrow.mk p) = (L ⋙ F).mapArrow.obj (Arrow.mk q)
    rw [hw]
    exact congrArg G.mapArrow.obj he
  have lifts {i j : C} (g : i ⟶ j) (h : i = a)
      (hg : Arrow.mk (F.map g) = Arrow.mk (F.map f)) : Arrow.mk g = Arrow.mk f := by
    subst i
    exact hLift g hg
  have rigid {i : C} (g : i ⟶ i) (h : i = b) (hg : F.map g = 𝟙 _) : g = 𝟙 i := by
    subst i
    exact hEnd g hg
  have strong : R.IsStronglyCocartesian (R.map φ) φ := by
    constructor
    intro z g ψ _
    have hy : (R.obj y).down = 1 := congrArg ULift.down (congrArg Arrow.right hr)
    have hzy : R.obj z = R.obj y := by
      apply ULift.ext
      apply le_antisymm _ (show (R.obj y).down ≤ (R.obj z).down from show R.obj y ≤ R.obj z from leOfHom g)
      rw [hy]
      exact Fin.le_last _
    have he : Arrow.mk (L.map ψ) = Arrow.mk (L.map φ) :=
      (lifts _ (congrArg Arrow.left hl)
        ((mapEq ψ φ hzy).trans (congrArg F.mapArrow.obj hl))).trans hl.symm
    have hz : z = y := Types.ext_of_isPullback (pb.map Cat.objects)
      (congrArg Arrow.right he) hzy
    subst z
    have hψ : ψ = φ := LeanFormalizations.Quasicategories.hom_ext_of_isPullback_cat pb
      ((Arrow.mk_inj _ _).1 he) (Subsingleton.elim (α := R.obj x ⟶ R.obj y) _ _)
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    refine ⟨𝟙 y, ⟨by infer_instance, (Category.comp_id _).trans hψ.symm⟩, fun k _ ↦ ?_⟩
    apply LeanFormalizations.Quasicategories.hom_ext_of_isPullback_cat pb
    · have h := (Arrow.mk_inj _ _).1 (mapEq k (𝟙 y) rfl)
      exact (rigid _ (congrArg Arrow.right hl) (h.trans ((L ⋙ F).map_id y))).trans
        (L.map_id _).symm
    · exact Subsingleton.elim (α := R.obj y ⟶ R.obj y) _ _
  have hc := (HigherAlgebra.Quasicategory.isCocartesianEdge_nerveMap R φ).isLocallyCocartesianEdge
  have hlift := (isLocallyCocartesianEdge_iff_of_isPullback npb (edge φ)).1 hc
  rw [hφ, npb.lift_fst] at hlift
  exact hlift

private abbrev inertBase := lmToAssoc.{u} ⋙ assocForget
private abbrev inertM := (replacementInclusion Γ.{u}).obj (standardSimplex 0, ⟨0⟩)
private abbrev inertA := (replacementInclusion Γ.{u}).obj (standardSimplex 1, ⟨1⟩)

/-- No choice of label remains at arity one. -/
private theorem inertLabel {X Y : LMOperad.{u}} (e : X ≅ Y)
    (hx : X.obj = FinitePointed.obj 1) (hy : Y.obj = FinitePointed.obj 1) :
    (⟨Y, e⟩ : Σ Z, X ≅ Z) = ⟨X, Iso.refl X⟩ := by
  rcases X with ⟨X, m⟩
  rcases Y with ⟨Y, n⟩
  change X = _ at hx
  change Y = _ at hy
  subst X Y
  have hid (d : (FinitePointed.obj 1 : FinitePointed.{u}) ≅ FinitePointed.obj 1) :
      d.hom = 𝟙 _ := by
    obtain ⟨f, hf⟩ := (FinitePointed.active_iff_exists _ _ d.hom).1
      (FinitePointed.active_iso _ _ d)
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => exact d.hom.map_point
    | some x => exact (hf x).trans (congrArg some (Subsingleton.elim (f x) x))
  have h₁ := hid (inertBase.mapIso e)
  have h₂ := hid (inertBase.mapIso e.symm)
  have hs : m = n := by
    ext i
    exact ⟨fun hi ↦ (LMHom.maps_marked e.hom) hi
      (congrArg (fun f : FinitePointed.obj 1 ⟶ FinitePointed.obj 1 ↦ f.toFun (some i)) h₁),
      fun hi ↦ (LMHom.maps_marked e.inv) hi
      (congrArg (fun f : FinitePointed.obj 1 ⟶ FinitePointed.obj 1 ↦ f.toFun (some i)) h₂)⟩
  subst n
  have he : e = Iso.refl _ := by
    refine Iso.ext (LMHom.ext (AssocHom.ext h₁ ?_))
    intro x y
    have h : x = y := Subsingleton.elim _ _
    subst y
    exact iff_of_false ((LMHom.toAssoc e.hom).irrefl x)
      ((LMHom.toAssoc (LMHom.id ⟨FinitePointed.obj 1, m⟩)).irrefl x)
  cases he
  rfl

/-- The two colors over the pointed singleton survive replacement separately. -/
private theorem inertTarget (z : Replacement Γ.{u}) (h : P.obj z = FinitePointed.obj 1) :
    z = inertM ∨ z = inertA := by
  rcases z with ⟨⟨v, ⟨i⟩⟩, Z, l⟩
  obtain ⟨n, rfl⟩ : ∃ n, standardSimplex n = v := ⟨_, standardSimplex_eq v⟩
  change Z.obj = FinitePointed.obj 1 at h
  have hn := pointedIso_arity (inertBase.mapIso l)
  rw [show inertBase.obj Z = FinitePointed.obj 1 from h] at hn
  have h₁ : (Γ.obj (standardSimplex n, ⟨i⟩)).obj = FinitePointed.obj 1 :=
    congrArg FinitePointed.obj hn
  have he := congrArg (fun e : Σ Y, Γ.obj (standardSimplex n, ⟨i⟩) ≅ Y ↦
    (⟨(standardSimplex n, ⟨i⟩), e.1, e.2⟩ : Replacement Γ)) (inertLabel l h₁ h)
  fin_cases i
  · change n + 1 = 1 at hn
    have : n = 0 := Nat.succ.inj hn
    subst n
    exact .inl he
  · change n = 1 at hn
    subst n
    exact .inr he

private theorem inertRelabel {M N : FinitePointed.{u}} (p : M ≅ N)
    (i : ULift.{u} (Fin N.arity)) :
    ∃ j : ULift.{u} (Fin M.arity), p.inv ≫ finStarRho M j = finStarRho N i := by
  obtain ⟨k, hk⟩ := (FinitePointed.active_iff_exists _ _ p.inv).1 (FinitePointed.active_iso _ _ p.symm)
  refine ⟨k i, Pointed.Hom.ext (funext fun x ↦ ?_)⟩
  have hx : p.inv.toFun x = some (k i) ↔ x = some i :=
    ⟨fun h ↦ (pointedIsoAsEquiv p).symm.injective (h.trans (hk i).symm),
     fun h ↦ h.symm ▸ hk i⟩
  change (finStarRho M (k i)).toFun (p.inv.toFun x) = (finStarRho N i).toFun x
  exact if_congr hx rfl rfl

/-- Uniqueness includes the target of the lift over a specified projection. -/
private def InertChoice (a : Replacement Γ.{u}) (d : P.obj a ⟶ FinitePointed.obj 1) : Prop :=
  ∃ (b : Replacement Γ.{u}) (f : a ⟶ b), Arrow.mk (P.map f) = Arrow.mk d ∧
    ∀ {z : Replacement Γ.{u}} (g : a ⟶ z), Arrow.mk (P.map g) = Arrow.mk d → Arrow.mk g = Arrow.mk f

private theorem inertProj {a : Replacement Γ.{u}} {s : ΓSource.{u}}
    (f : a ⟶ (replacementInclusion Γ).obj s) :
    P.map f = (inertBase.mapIso a.label).inv ≫ inertBase.map
      (Γ.map (show a.source ⟶ s from f)) := by
  change (inertBase.mapIso a.label).inv ≫ inertBase.map (Γ.map _) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

private theorem inertArrowEq {a b : Replacement Γ.{u}} {f g : a ⟶ b}
    (h : deltaHom (show a.source ⟶ b.source from f).1 =
      deltaHom (show a.source ⟶ b.source from g).1) :
    Arrow.mk f = Arrow.mk g := by
  refine congrArg Arrow.mk ?_
  change (show a.source ⟶ b.source from f) = (show a.source ⟶ b.source from g)
  apply Prod.ext
  · exact congrArg (fun δ ↦ AsSmall.up.map (Quiver.Hom.op δ)) h
  · exact Subsingleton.elim _ _

private theorem inertAlgebra (n : ℕ) {Y : LMOperad.{u}} (l : Γ.obj (point n 1) ≅ Y)
    (j : Fin n) :
    InertChoice ⟨point n 1, Y, l⟩
      ((inertBase.mapIso l).inv ≫ finStarRho (FinitePointed.obj n) ⟨j⟩) := by
  let a : Replacement Γ := ⟨point n 1, Y, l⟩
  let f : a ⟶ inertA := (AsSmall.up.map (adjacent j).op, 𝟙 _)
  have h (g : a ⟶ inertA) :
      P.map g = (inertBase.mapIso l).inv ≫ cutMapFun
        (deltaHom (show a.source ⟶ inertA.source from g).1) := by
    rw [inertProj]
    exact congrArg ((inertBase.mapIso l).inv ≫ ·)
      (congrArg AssocOperators.projection.map (U11 _))
  refine ⟨inertA, f, congrArg Arrow.mk ((h f).trans
    (congrArg ((inertBase.mapIso l).inv ≫ ·) (cutAdjacent j))), ?_⟩
  intro z g hg
  rcases inertTarget z (congrArg Arrow.right hg) with rfl | rfl
  · exact absurd (leOfHom (show a.source ⟶ inertM.source from g).2)
      (show ¬ (ULift.up (1 : Fin 2) : ULift.{u} (Fin 2)) ≤ ⟨0⟩ by decide)
  · have h' := (Arrow.mk_inj _ _).1 hg
    exact inertArrowEq (eq_adjacent_of_cut_eq j _
      ((cancel_epi (inertBase.mapIso l).inv).1 ((h g).symm.trans h')))

private def inertLast (n : ℕ) : ⦋0⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk (OrderHom.const _ (Fin.last n))

private theorem inertJoin (n : ℕ) : joinLast (inertLast n) = adjacent (Fin.last n) := by
  apply SimplexCategory.Hom.ext
  ext k
  change Fin 2 at k
  fin_cases k <;> rfl

private theorem inertCast {n : ℕ} (j : Fin n) :
    adjacent j ≫ castSuccHom n = adjacent j.castSucc := by
  apply SimplexCategory.Hom.ext
  ext k
  rfl

/-- At the module endpoint, only the final adjacent interval can arise from
`joinLast`. All earlier intervals factor uniquely through `castSuccHom`. -/
private theorem inertModule (n : ℕ) {Y : LMOperad.{u}} (l : Γ.obj (point n 0) ≅ Y)
    (i : Fin (n + 1)) :
    InertChoice ⟨point n 0, Y, l⟩
      ((inertBase.mapIso l).inv ≫ finStarRho (FinitePointed.obj (n + 1)) ⟨i⟩) := by
  let a : Replacement Γ := ⟨point n 0, Y, l⟩
  have hM (g : a ⟶ inertM) :
      P.map g = (inertBase.mapIso l).inv ≫ cutMapFun
        (joinLast (deltaHom (show a.source ⟶ inertM.source from g).1)) := by
    rw [inertProj]
    exact congrArg ((inertBase.mapIso l).inv ≫ ·)
      (congrArg AssocOperators.projection.map (U00 _))
  have hA (g : a ⟶ inertA) :
      P.map g = (inertBase.mapIso l).inv ≫ cutMapFun
        (deltaHom (show a.source ⟶ inertA.source from g).1 ≫ castSuccHom n) := by
    rw [inertProj]
    exact congrArg ((inertBase.mapIso l).inv ≫ ·)
      (congrArg AssocOperators.projection.map (U01 _))
  have hM' (g : a ⟶ inertM) (j : Fin (n + 1))
      (hg : P.map g = (inertBase.mapIso l).inv ≫ finStarRho (FinitePointed.obj (n + 1)) ⟨j⟩) :
      joinLast (deltaHom (show a.source ⟶ inertM.source from g).1) = adjacent j :=
    eq_adjacent_of_cut_eq j _ ((cancel_epi (inertBase.mapIso l).inv).1 ((hM g).symm.trans hg))
  have hA' (g : a ⟶ inertA) (j : Fin (n + 1))
      (hg : P.map g = (inertBase.mapIso l).inv ≫ finStarRho (FinitePointed.obj (n + 1)) ⟨j⟩) :
      deltaHom (show a.source ⟶ inertA.source from g).1 ≫ castSuccHom n = adjacent j :=
    eq_adjacent_of_cut_eq j _ ((cancel_epi (inertBase.mapIso l).inv).1 ((hA g).symm.trans hg))
  induction i using Fin.lastCases with
  | last =>
    let f : a ⟶ inertM := (AsSmall.up.map (inertLast n).op, 𝟙 _)
    have hf : P.map f = (inertBase.mapIso l).inv ≫ finStarRho (FinitePointed.obj (n + 1))
        ⟨Fin.last n⟩ := by
      rw [hM]
      change _ ≫ cutMapFun (joinLast (inertLast n)) = _
      rw [inertJoin, cutAdjacent]
      rfl
    refine ⟨inertM, f, congrArg Arrow.mk hf, ?_⟩
    intro z g hg
    rcases inertTarget z (congrArg Arrow.right hg) with rfl | rfl
    · have he := (hM' g _ ((Arrow.mk_inj _ _).1 hg)).trans (inertJoin n).symm
      apply inertArrowEq
      apply SimplexCategory.Hom.ext
      ext k
      have ht := congrArg (fun α : ⦋1⦌ ⟶ ⦋n + 1⦌ ↦ α.toOrderHom k.castSucc) he
      erw [joinLast_castSucc, joinLast_castSucc] at ht
      exact congrArg (fun x : Fin (n + 2) ↦ x.val) ht
    · have he := hA' g _ ((Arrow.mk_inj _ _).1 hg)
      have ht := congrArg (fun α : ⦋1⦌ ⟶ ⦋n + 1⦌ ↦ (α.toOrderHom 1).val) he
      let δ := deltaHom (show a.source ⟶ inertA.source from g).1
      exact False.elim ((Nat.ne_of_lt (δ.toOrderHom 1).isLt) ht)
  | cast j =>
    let f : a ⟶ inertA := (AsSmall.up.map (adjacent j).op,
      homOfLE (show (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)) ≤ ⟨1⟩ by decide))
    have hf : P.map f = (inertBase.mapIso l).inv ≫ finStarRho (FinitePointed.obj (n + 1))
        ⟨j.castSucc⟩ := by
      rw [hA]
      change _ ≫ cutMapFun (adjacent j ≫ castSuccHom n) = _
      rw [inertCast, cutAdjacent]
      rfl
    refine ⟨inertA, f, congrArg Arrow.mk hf, ?_⟩
    intro z g hg
    rcases inertTarget z (congrArg Arrow.right hg) with rfl | rfl
    · have he := hM' g _ ((Arrow.mk_inj _ _).1 hg)
      have ht := congrArg (fun α : ⦋1⦌ ⟶ ⦋n + 1⦌ ↦ α.toOrderHom (Fin.last 1)) he
      erw [joinLast_last] at ht
      exact False.elim ((Nat.ne_of_lt (Nat.succ_lt_succ j.isLt)) (congrArg Fin.val ht.symm))
    · have he := (hA' g _ ((Arrow.mk_inj _ _).1 hg)).trans (inertCast j).symm
      apply inertArrowEq
      apply SimplexCategory.Hom.ext
      ext k
      exact congrArg (fun α : ⦋1⦌ ⟶ ⦋n + 1⦌ ↦ (α.toOrderHom k).val) he

private theorem inertChoice (a : Replacement Γ.{u}) (j : ULift.{u} (Fin a.target.obj.arity)) :
    InertChoice a (finStarRho a.target.obj j) := by
  rcases a with ⟨⟨v, ⟨i⟩⟩, Y, l⟩
  obtain ⟨n, rfl⟩ : ∃ n, standardSimplex n = v := ⟨_, standardSimplex_eq v⟩
  obtain ⟨k, hk⟩ := inertRelabel (inertBase.mapIso l) j
  erw [← hk]
  fin_cases i
  · exact inertModule n l k.down
  · exact inertAlgebra n l k.down

/-- Lift each projection using its adjacent pair. At the selected one-point
target the same uniqueness forces every vertical endomorphism to be the identity. -/
private theorem inertLift (a : Replacement Γ.{u}) (j : ULift.{u} (Fin a.target.obj.arity)) :
    ∃ (b : Replacement Γ.{u}) (f : a ⟶ b),
      Arrow.mk (P.map f) = Arrow.mk (finStarRho a.target.obj j) ∧
      IsLocallyCocartesianEdge (nerveMap P) (nerveEdge f) := by
  obtain ⟨b, f, hf, hu⟩ := inertChoice a j
  refine ⟨b, f, hf, nerveLocal P f ?_ (fun g hg ↦ hu g (hg.trans hf))⟩
  intro k hk
  have hi : ∃ i, Arrow.mk (𝟙 (P.obj b)) = Arrow.mk (finStarRho (P.obj b) i) := by
    have h : P.obj b = FinitePointed.obj 1 := congrArg Arrow.right hf
    rw [h]
    exact ⟨⟨0⟩, congrArg Arrow.mk rhoOne.symm⟩
  obtain ⟨i, hi⟩ := hi
  obtain ⟨_, _, _, hu'⟩ := inertChoice b i
  exact (Arrow.mk_inj _ _).1 ((hu' k ((congrArg Arrow.mk hk).trans hi)).trans
    (hu' (𝟙 b) ((congrArg Arrow.mk (P.map_id b)).trans hi)).symm)

open MonoidalCategory

private abbrev compareSource : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ nerve ΓSource.{u} :=
  (nerve DeltaOp.{u} ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫
    nerveProdComparison DeltaOp (ULift.{u} (Fin 2))

private theorem inertRho {M N : FinitePointed.{u}} (f : M ⟶ N)
    (i : ULift.{u} (Fin M.arity)) (hf : Arrow.mk f = Arrow.mk (finStarRho M i)) :
    ComposableArrows.mk₁ f = ComposableArrows.mk₁ (finStarRho M i) ∧
      FinitePointed.IsInert f := by
  have eq : N = FinitePointed.obj 1 := congrArg Arrow.right hf
  subst N
  rw [(Arrow.mk_inj _ _).1 hf]
  exact ⟨rfl, FinitePointed.isInert_ρ _ i⟩

end HABook.GammaProof

open HABook.GammaProof MonoidalCategory NerveSimplices
open CartesianMonoidalCategory (lift lift_whiskerRight)

namespace HABook

/-- Higher Algebra, Remark 4.2.2.8, p. 515. The forgotten cut is the final,
marked input. Relabeling the inputs gives the required fibration replacement. -/
public theorem gammaIsApproximation : HASpec.gammaIsApproximation.{u} := by
  unfold HASpec.gammaIsApproximation
  intro γ p active
  refine ⟨?_, ?_, deltaOpInclOne_comp_γMap, ?_⟩
  · intro n
    refine ⟨rfl, ?_, ?_, ?_⟩
    · change (thetaFin (Fin.last n)).map ULift.up = none
      rw [thetaFin_last]; rfl
    · intro j
      change (thetaFin j.castSucc).map ULift.up = some _
      rw [thetaFin_castSucc]; rfl
    · have h := gammaOverOrdinal.{u} n
      rw [← Category.assoc] at h
      change (lift _ _ ≫ _ ▷ _) ≫ _ = _ at h
      rw [lift_whiskerRight, SSet.comp_const] at h
      exact h
  · intro m n α
    apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
    change _ = ComposableArrows.mk₁ (lcutHom.{u} α)
    refine ComposableArrows.ext₁ rfl rfl ?_
    change lcutHom.{u} α = 𝟙 _ ≫ lcutHom.{u} α ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  refine ⟨nerve (Replacement Γ.{u}), inferInstance,
    compareSource ≫ nerveMap (replacementInclusion Γ), nerveMap Q, ?_, ?_,
    replacementProjection_nerveFibration Γ, ?_, ?_⟩
  · rw [Category.assoc, nerveComposition]
    unfold Q
    rw [replacementInclusion_comp_projection]
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    simp only [compareSource, NatTrans.comp_app, ConcreteCategory.comp_apply,
      nerveProdComparison_app]
    rfl
  · have hi : IsIso compareSource.{u} := by unfold compareSource; infer_instance
    exact (IsCategoricalEquivalence.of_categoricalEquivalences _
      (SSet.categoricalEquivalences.of_isIso _)).comp
        (replacementInclusion_nerveEquivalence Γ)
  · intro c N hN j
    obtain ⟨a, rfl⟩ := (nerveEquiv (C := Replacement Γ.{u})).symm.surjective c
    have he : a.target.obj = N := congrArg (fun k : ComposableArrows FinitePointed 0 ↦ k.obj 0) hN
    subst N
    obtain ⟨b, f, hf, hl⟩ := inertLift a j
    obtain ⟨h₁, h₂⟩ := inertRho (P.map f) j hf
    refine ⟨nerveEquiv.symm b, nerve.edgeMk f, ?_, hl, ?_⟩
    · change (nerveMap P).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = _
      exact (nerveMap_app_mk₁ P f).trans h₁
    · change isInertEdge lmProj (NerveSimplices.edge f ≫ nerveMap Q)
      rw [edge_map]
      exact ModuleFamilyProof.inertOperator (Q.map f) h₂
  · intro c x α hα
    obtain ⟨a, rfl⟩ := (nerveEquiv (C := Replacement Γ.{u})).symm.surjective c
    obtain ⟨X, rfl⟩ := (nerveEquiv (C := LMOperad.{u})).symm.surjective x
    let α₀ : (nerve LMOperad.{u}).Edge (nerveEquiv.symm X) (nerveEquiv.symm a.target) :=
      Edge.mk α.edge α.src_eq (α.tgt_eq.trans (nerveMap_app_mk₀ Q a))
    let β := nerve.homEquiv α₀
    have hα₀ : ComposableArrows.mk₁ β = α.edge :=
      (nerve.mk₁_homEquiv_apply α₀).trans (ComposableArrows.mk₁_hom _)
    obtain ⟨B, C, g, hg, hAg⟩ := hα
    have hβ : NerveSimplices.edge (inertBase.map β) = NerveSimplices.edge g :=
      ((edge_map inertBase β).symm.trans
        (congrArg (fun e ↦ e ≫ p) (congrArg SSet.yonedaEquiv.symm hα₀))).trans hg
    obtain ⟨b, _, e, he, hs⟩ := activeLift a β (active_of_same_nerve_edge _ _ hβ hAg)
    refine ⟨nerveEquiv.symm b, nerve.edgeMk e, ?_,
      (isCartesianEdge_nerveMap_iff_isStronglyCartesian Q e).2 hs⟩
    change (nerveMap Q).app (op ⦋1⦌) (ComposableArrows.mk₁ e) = α.edge
    rw [nerveMap_app_mk₁, he]
    exact (ComposableArrows.mk₁_eqToHom_comp _ _).trans hα₀

end HABook
