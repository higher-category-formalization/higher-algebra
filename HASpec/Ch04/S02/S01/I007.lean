module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge fullSubcategory nerveEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.2.1.7 (p. 506), together with Notation 4.2.1.6 and Remarks
4.2.1.8, 4.2.1.9, and 4.2.1.10. Applying Construction 2.1.1.7 to the colored operad `LM` of
Definition 4.2.1.1 produces the category `LM^⊗` of Notation 4.2.1.6: its objects are pairs
`(⟨n⟩, S)` with `S ⊆ ⟨n⟩°`, and a morphism `(⟨n⟩, S) → (⟨n'⟩, S')` is a morphism `α : ⟨n⟩ → ⟨n'⟩`
in `Assoc^⊗` carrying `S ∪ {∗}` into `S' ∪ {∗}` such that for each `s' ∈ S'`, `α⁻¹{s'}` contains
a unique element of `S`, which is maximal with respect to the linear ordering of `α⁻¹{s'}`. Its
nerve `LM^⊗ = N(LM^⊗) ⟶ N(Fin∗)` is the left-module ∞-operad (Example 2.1.1.21).

`nerveOfOperators` follows Construction 2.1.1.7 and Example 2.1.1.21; `isInfinityOperad`,
`inertEdge`, `isOperadMap`, and `isOperadFibration` follow Definitions 2.1.1.10, 2.1.2.3, 2.1.2.7,
and 2.1.2.10.

The five clauses state:
1. The nerve of Construction 2.1.1.7 applied to `LM` is isomorphic over `N(Fin∗)` to `LMNerve`.
2. `LMNerve` is a quasicategory and `lmMap : LMNerve ⟶ N(Fin∗)` is an ∞-operad.
3. The underlying ∞-category of `LM^⊗` (fiber of `lmMap` over `⟨1⟩`) is isomorphic to `Δ[0] ⨿ Δ[0]`
   (Remark 4.2.1.8).
4. The forgetful functor `lmToAssocMap : LM^⊗ ⟶ Assoc^⊗` is a fibration of ∞-operads (Remark
   4.2.1.9).
5. The inclusion `assocInc : Assoc^⊗ ⟶ LM^⊗` is a map of ∞-operads identifying `Assoc^⊗` with the
   full subcategory of `LM^⊗` spanned by objects `(⟨n⟩, ∅)` (Remark 4.2.1.10). -/
def leftModuleOperad : Prop :=
  let IsLinOrd {I : Type u} (r : I → I → Prop) : Prop :=
    (∀ a, r a a) ∧
    (∀ a b c, r a b → r b c → r a c) ∧
    (∀ a b, r a b → r b a → a = b) ∧
    (∀ a b, r a b ∨ r b a)
  let LinOrd (I : Type u) : Type u := { r : I → I → Prop // IsLinOrd r }
  let assocOne (_ : PUnit.{u + 1}) : LinOrd PUnit.{u + 1} :=
    ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial,
      fun _ _ _ _ ↦ rfl, fun _ _ ↦ Or.inl trivial⟩⟩
  let assocComp {I J : Type u} [Finite I] [Finite J] {F : J → Type u} [∀ j, Finite (F j)]
      (e : (Σ j, F j) ≃ I) {X : I → PUnit.{u + 1}} {W : ∀ j, F j → PUnit.{u + 1}}
      {Y : J → PUnit.{u + 1}} {Z : PUnit.{u + 1}} (_ : ∀ j a, W j a = X (e ⟨j, a⟩))
      (φ : ∀ j, LinOrd (F j)) (ψ : LinOrd J) : LinOrd I :=
    ⟨fun a b ↦
        ψ.1 (e.symm a).1 (e.symm b).1 ∧
          ∀ h : (e.symm a).1 = (e.symm b).1, (φ (e.symm b).1).1 (h ▸ (e.symm a).2) (e.symm b).2,
      ⟨fun a ↦ ⟨ψ.2.1 _, fun _ ↦ (φ _).2.1 _⟩,
       fun a b c ⟨h1, h1'⟩ ⟨h2, h2'⟩ ↦ ⟨ψ.2.2.1 _ _ _ h1 h2, fun hac ↦ by
         have hjb : (e.symm b).1 = (e.symm c).1 := ψ.2.2.2.1 _ _ h2 (hac ▸ h1)
         generalize e.symm a = pa at h1 h1' hac ⊢
         generalize e.symm b = pb at h1 h1' h2 h2' hjb
         generalize e.symm c = pc at h2 h2' hac hjb ⊢
         rcases pa with ⟨ja, xa⟩; rcases pb with ⟨jb, xb⟩; rcases pc with ⟨jc, xc⟩
         dsimp at h1' h2' hac hjb ⊢
         subst hac; subst hjb
         exact (φ _).2.2.1 _ _ _ (h1' rfl) (h2' rfl)⟩,
       fun a b ⟨h1, h1'⟩ ⟨h2, h2'⟩ ↦ by
         apply e.symm.injective
         generalize e.symm a = pa at h1 h1' h2 h2' ⊢
         generalize e.symm b = pb at h1 h1' h2 h2' ⊢
         rcases pa with ⟨ja, xa⟩; rcases pb with ⟨jb, xb⟩
         dsimp at h1 h1' h2 h2' ⊢
         have hjb : ja = jb := ψ.2.2.2.1 _ _ h1 h2
         subst hjb
         exact congrArg (Sigma.mk ja) ((φ ja).2.2.2.1 _ _ (h1' rfl) (h2' rfl)),
       fun a b ↦ by
         dsimp only
         generalize e.symm a = pa
         generalize e.symm b = pb
         rcases pa with ⟨ja, xa⟩; rcases pb with ⟨jb, xb⟩
         dsimp only
         rcases ψ.2.2.2.2 ja jb with h1 | h2
         · by_cases h12 : ja = jb
           · subst h12
             rcases (φ ja).2.2.2.2 xa xb with hxa | hxb
             · exact Or.inl ⟨h1, fun _ ↦ hxa⟩
             · exact Or.inr ⟨h1, fun _ ↦ hxb⟩
           · exact Or.inl ⟨h1, fun h ↦ False.elim (h12 h)⟩
         · by_cases h21 : jb = ja
           · subst h21
             rcases (φ jb).2.2.2.2 xb xa with hxb | hxa
             · exact Or.inr ⟨h2, fun _ ↦ hxb⟩
             · exact Or.inl ⟨h2, fun _ ↦ hxa⟩
           · exact Or.inr ⟨h2, fun h ↦ False.elim (h21 h)⟩⟩⟩
  let LMColor : Type u := ULift.{u} Bool
  let colA : LMColor := ⟨false⟩
  let colM : LMColor := ⟨true⟩
  let lmMul (I : Type u) [Finite I] (X : I → LMColor) (Y : LMColor) : Type u :=
    { r : LinOrd I //
      (Y = colA → ∀ i, X i = colA) ∧
      (Y = colM → ∃ m : I, X m = colM ∧ (∀ i, i ≠ m → X i = colA) ∧ ∀ i, r.1 i m) }
  let lmOne (X : LMColor) : lmMul PUnit.{u + 1} (fun _ ↦ X) X :=
    ⟨assocOne ⟨⟩,
      ⟨fun h _ ↦ h,
       fun h ↦ ⟨⟨⟩, h, fun i hi ↦ False.elim (hi rfl), fun _ ↦ trivial⟩⟩⟩
  let lmComp {I J : Type u} [Finite I] [Finite J] {F : J → Type u} [∀ j, Finite (F j)]
      (e : (Σ j, F j) ≃ I) {X : I → LMColor} {W : ∀ j, F j → LMColor}
      {Y : J → LMColor} {Z : LMColor} (hW : ∀ j a, W j a = X (e ⟨j, a⟩))
      (φ : ∀ j, lmMul (F j) (W j) (Y j)) (ψ : lmMul J Y Z) : lmMul I X Z :=
    ⟨assocComp e (X := fun _ ↦ ⟨⟩) (W := fun _ _ ↦ ⟨⟩) (Y := fun _ ↦ ⟨⟩) (Z := ⟨⟩)
      (fun _ _ ↦ rfl) (fun j ↦ (φ j).1) ψ.1,
      ⟨fun hZ i ↦ by
        have hY : Y (e.symm i).1 = colA := ψ.2.1 hZ (e.symm i).1
        have h1 : W (e.symm i).1 (e.symm i).2 = colA := (φ (e.symm i).1).2.1 hY (e.symm i).2
        have h2 := hW (e.symm i).1 (e.symm i).2
        rw [e.apply_symm_apply] at h2
        exact h2.symm.trans h1,
       fun hZ ↦ by
        obtain ⟨jm, hYjm, hYother, hjmMax⟩ := ψ.2.2 hZ
        obtain ⟨am, hWam, hWother, hamMax⟩ := (φ jm).2.2 hYjm
        refine ⟨e ⟨jm, am⟩, (hW jm am).symm.trans hWam, ?_, ?_⟩
        · intro i hi
          have hi' : e.symm i ≠ ⟨jm, am⟩ := fun h ↦ hi (by rw [← e.apply_symm_apply i, h])
          have h2 : W (e.symm i).1 (e.symm i).2 = X i := by
            have := hW (e.symm i).1 (e.symm i).2
            rwa [e.apply_symm_apply] at this
          rw [← h2]
          generalize e.symm i = p at hi' ⊢
          rcases p with ⟨j, a⟩
          dsimp at hi' ⊢
          by_cases hj : j = jm
          · subst hj
            exact hWother a fun ha ↦ hi' (congrArg (Sigma.mk j) ha)
          · exact (φ j).2.1 (hYother j hj) a
        · intro i
          refine ⟨by rw [e.symm_apply_apply]; exact hjmMax (e.symm i).1, fun h ↦ ?_⟩
          have heq : e.symm (e ⟨jm, am⟩) = ⟨jm, am⟩ := e.symm_apply_apply _
          generalize e.symm i = p at h ⊢
          generalize e.symm (e ⟨jm, am⟩) = q at heq h ⊢
          subst heq
          rcases p with ⟨j, a⟩
          dsimp at h ⊢
          subst h
          exact hamMax a⟩⟩
  let fiber {S T : FinitePointed.{u}} (α : S ⟶ T) (j : ULift.{u} (Fin T.arity)) : Type u :=
    { i : ULift.{u} (Fin S.arity) // α.toFun (some i) = some j }
  let split {S T U : FinitePointed.{u}} (α : S ⟶ T) (β : T ⟶ U)
      (k : ULift.{u} (Fin U.arity)) : (Σ j : fiber β k, fiber α j.1) ≃ fiber (α ≫ β) k :=
    Equiv.ofBijective (fun p ↦ ⟨p.2.1, (congrArg β.toFun p.2.2).trans p.1.2⟩) (by
      constructor
      · rintro ⟨⟨j, hj⟩, i, hi⟩ ⟨⟨j', hj'⟩, i', hi'⟩ h
        obtain rfl : i = i' := congrArg Subtype.val h
        obtain rfl : j = j' := Option.some.inj (hi.symm.trans hi')
        rfl
      · rintro ⟨i, hi⟩
        change β.toFun (α.toFun (some i)) = some k at hi
        cases hj : α.toFun (some i) with
        | none => rw [hj, β.map_point] at hi; cases hi
        | some j => exact ⟨⟨⟨j, hj ▸ hi⟩, i, hj⟩, rfl⟩)
  let compRel {S T U : FinitePointed.{u}} (α : S ⟶ T) (β : T ⟶ U)
      (r : ∀ j, LinOrd (fiber α j)) (s : ∀ k, LinOrd (fiber β k))
      (k : ULift.{u} (Fin U.arity)) (a b : fiber (α ≫ β) k) : Prop :=
    ∀ (ja jb : fiber β k) (ha : α.toFun (some a.1) = some ja.1)
      (hb : α.toFun (some b.1) = some jb.1),
      (s k).1 ja jb ∧ ∀ h : ja = jb, (r jb.1).1 ⟨a.1, h ▸ ha⟩ ⟨b.1, hb⟩
  let hasLift {S T U : FinitePointed.{u}} (α : S ⟶ T) (β : T ⟶ U)
      {k : ULift.{u} (Fin U.arity)} (a : fiber (α ≫ β) k) :
      ∃ j : fiber β k, α.toFun (some a.1) = some j.1 := by
    have ha := a.2
    change β.toFun (α.toFun (some a.1)) = some k at ha
    cases hj : α.toFun (some a.1) with
    | none => rw [hj, β.map_point] at ha; cases ha
    | some j => exact ⟨⟨j, hj ▸ ha⟩, rfl⟩
  let compLinOrd {S T U : FinitePointed.{u}} (α : S ⟶ T) (β : T ⟶ U)
      (r : ∀ j, LinOrd (fiber α j)) (s : ∀ k, LinOrd (fiber β k))
      (k : ULift.{u} (Fin U.arity)) : LinOrd (fiber (α ≫ β) k) :=
    ⟨compRel α β r s k,
      ⟨fun a ja jb ha hb ↦ by
        obtain rfl : ja = jb := Subtype.ext (Option.some.inj (ha.symm.trans hb))
        exact ⟨(s k).2.1 _, fun _ ↦ (r _).2.1 _⟩,
       fun a b c hab hbc ja jc ha hc ↦ by
         obtain ⟨jb, hb⟩ := hasLift α β b
         obtain ⟨hs1, hr1⟩ := hab ja jb ha hb
         obtain ⟨hs2, hr2⟩ := hbc jb jc hb hc
         refine ⟨(s k).2.2.1 _ _ _ hs1 hs2, fun hj ↦ ?_⟩
         subst hj
         have hjb : jb = _ := (s k).2.2.2.1 _ _ hs2 hs1
         subst hjb
         exact (r _).2.2.1 _ _ _ (hr1 rfl) (hr2 rfl),
       fun a b hab hba ↦ by
         obtain ⟨ja, ha⟩ := hasLift α β a
         obtain ⟨jb, hb⟩ := hasLift α β b
         obtain ⟨hs1, hr1⟩ := hab ja jb ha hb
         obtain ⟨hs2, hr2⟩ := hba jb ja hb ha
         obtain rfl : ja = jb := (s k).2.2.2.1 _ _ hs1 hs2
         exact Subtype.ext (Subtype.mk.inj ((r ja.1).2.2.2.1 _ _ (hr1 rfl) (hr2 rfl))),
       fun a b ↦ by
         obtain ⟨ja, ha⟩ := hasLift α β a
         obtain ⟨jb, hb⟩ := hasLift α β b
         have uniq : ∀ {x : fiber (α ≫ β) k} {j₁ j₂ : fiber β k},
             α.toFun (some x.1) = some j₁.1 → α.toFun (some x.1) = some j₂.1 → j₁ = j₂ :=
           fun h₁ h₂ ↦ Subtype.ext (Option.some.inj (h₁.symm.trans h₂))
         rcases (s k).2.2.2.2 ja jb with hs | hs
         · by_cases hEq : ja = jb
           · subst hEq
             rcases (r ja.1).2.2.2.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩ with hr | hr
             · exact Or.inl fun ja' jb' ha' hb' ↦ by
                 obtain rfl := uniq ha ha'; obtain rfl := uniq hb hb'
                 exact ⟨hs, fun _ ↦ hr⟩
             · exact Or.inr fun jb' ja' hb' ha' ↦ by
                 obtain rfl := uniq ha ha'; obtain rfl := uniq hb hb'
                 exact ⟨hs, fun _ ↦ hr⟩
           · exact Or.inl fun ja' jb' ha' hb' ↦ by
               obtain rfl := uniq ha ha'; obtain rfl := uniq hb hb'
               exact ⟨hs, fun h ↦ False.elim (hEq h)⟩
         · by_cases hEq : jb = ja
           · subst hEq
             rcases (r jb.1).2.2.2.2 ⟨b.1, hb⟩ ⟨a.1, ha⟩ with hr | hr
             · exact Or.inr fun jb' ja' hb' ha' ↦ by
                 obtain rfl := uniq ha ha'; obtain rfl := uniq hb hb'
                 exact ⟨hs, fun _ ↦ hr⟩
             · exact Or.inl fun ja' jb' ha' hb' ↦ by
                 obtain rfl := uniq ha ha'; obtain rfl := uniq hb hb'
                 exact ⟨hs, fun _ ↦ hr⟩
           · exact Or.inr fun jb' ja' hb' ha' ↦ by
               obtain rfl := uniq ha ha'; obtain rfl := uniq hb hb'
               exact ⟨hs, fun h ↦ False.elim (hEq h)⟩⟩⟩
  let AssocObj : Type u := ULift.{u} ℕ
  let toFP (n : AssocObj) : FinitePointed.{u} := FinitePointed.obj n.down
  let assocCat : Category.{u} AssocObj :=
    { Hom S T := Σ α : toFP S ⟶ toFP T, ∀ j, LinOrd (fiber α j)
      id S := ⟨𝟙 (toFP S), fun j ↦ ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial,
        fun a b _ _ ↦ Subtype.ext (Option.some.inj (a.2.trans b.2.symm)),
        fun _ _ ↦ Or.inl trivial⟩⟩⟩
      comp {S T U} f g := ⟨f.1 ≫ g.1, compLinOrd f.1 g.1 f.2 g.2⟩
      id_comp {S T} f := by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext j; apply Subtype.ext; funext a b; apply propext
        constructor
        · intro h
          exact (h a b rfl rfl).1
        · intro h ja jb ha hb
          obtain rfl : ja = a := Subtype.ext (Option.some.inj ha.symm)
          obtain rfl : jb = b := Subtype.ext (Option.some.inj hb.symm)
          exact ⟨h, fun _ ↦ trivial⟩
      comp_id {S T} f := by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext j; apply Subtype.ext; funext a b; apply propext
        constructor
        · intro h
          exact (h ⟨j, rfl⟩ ⟨j, rfl⟩ a.2 b.2).2 rfl
        · intro h ja jb ha hb
          obtain rfl : ja = ⟨j, rfl⟩ := Subtype.ext (Option.some.inj ja.2)
          obtain rfl : jb = ⟨j, rfl⟩ := Subtype.ext (Option.some.inj jb.2)
          exact ⟨trivial, fun _ ↦ h⟩
      assoc {S T U V} f g h := by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext l; apply Subtype.ext; funext a b; apply propext
        constructor
        · intro hL ja jb ha hb
          refine ⟨fun ka kb hka hkb ↦ ?_, fun hj ↦ ?_⟩
          · obtain ⟨h1, h2⟩ := hL ka kb (by change g.1.toFun (f.1.toFun (some a.1)) = _; rw [ha, hka])
              (by change g.1.toFun (f.1.toFun (some b.1)) = _; rw [hb, hkb])
            refine ⟨h1, fun hk ↦ ?_⟩
            subst hk
            exact (h2 rfl ⟨ja.1, hka⟩ ⟨jb.1, hkb⟩ ha hb).1
          · subst hj
            obtain ⟨k, hk⟩ := hasLift g.1 h.1 ja
            obtain ⟨_, h2⟩ := hL k k (by change g.1.toFun (f.1.toFun (some a.1)) = _; rw [ha, hk])
              (by change g.1.toFun (f.1.toFun (some b.1)) = _; rw [hb, hk])
            exact (h2 rfl ⟨ja.1, hk⟩ ⟨ja.1, hk⟩ ha hb).2 rfl
        · intro hR ka kb hka hkb
          obtain ⟨ja, ha⟩ := hasLift f.1 (g.1 ≫ h.1) a
          obtain ⟨jb, hb⟩ := hasLift f.1 (g.1 ≫ h.1) b
          have hga : g.1.toFun (some ja.1) = some ka.1 := by
            change g.1.toFun (f.1.toFun (some a.1)) = some ka.1 at hka
            rwa [ha] at hka
          have hgb : g.1.toFun (some jb.1) = some kb.1 := by
            change g.1.toFun (f.1.toFun (some b.1)) = some kb.1 at hkb
            rwa [hb] at hkb
          obtain ⟨h1, h2⟩ := hR ja jb ha hb
          obtain ⟨hh, hg⟩ := h1 ka kb hga hgb
          refine ⟨hh, fun hk ↦ ?_⟩
          subst hk
          intro ja' jb' ha' hb'
          obtain rfl : ja' = ⟨ja.1, hga⟩ := Subtype.ext (Option.some.inj (ha'.symm.trans ha))
          obtain rfl : jb' = ⟨jb.1, hgb⟩ := Subtype.ext (Option.some.inj (hb'.symm.trans hb))
          refine ⟨hg rfl, fun hj ↦ ?_⟩
          have hj' : ja = jb := Subtype.ext (Subtype.mk.inj hj)
          subst hj'
          exact h2 rfl }
  let assocProj : AssocObj ⥤ FinitePointed.{u} :=
    { obj := toFP
      map f := f.1
      map_id _ := rfl
      map_comp _ _ := rfl }
  let AssocNerve : SSet.{u} := nerve AssocObj
  let assocMap : AssocNerve ⟶ FinitePointed.nerve.{u} := nerveMap assocProj
  let LMObj : Type u := Σ n : AssocObj, ULift.{u} (Fin n.down) → Bool
  let isLMMor {A B : LMObj} (f : A.1 ⟶ B.1) : Prop :=
    (∀ i, A.2 i = true → ∀ j, f.1.toFun (some i) = some j → B.2 j = true) ∧
    (∀ j, B.2 j = true → ∃ a : fiber f.1 j, A.2 a.1 = true ∧
      (∀ b : fiber f.1 j, b ≠ a → A.2 b.1 = false) ∧
      (∀ b : fiber f.1 j, (f.2 j).1 b a))
  let lmCat : Category.{u} LMObj :=
    { Hom A B := { f : A.1 ⟶ B.1 // isLMMor f }
      id A := ⟨𝟙 A.1,
        ⟨fun i hi j hj ↦ by
          obtain rfl : i = j := Option.some.inj hj
          exact hi,
         fun j hj ↦ ⟨⟨j, rfl⟩, hj,
           fun b hne ↦ False.elim (hne (Subtype.ext (Option.some.inj b.2))),
           fun _ ↦ trivial⟩⟩⟩
      comp {A B D} f g := ⟨f.1 ≫ g.1,
        ⟨fun i hi k hk ↦ by
          change g.1.1.toFun (f.1.1.toFun (some i)) = some k at hk
          cases hj : f.1.1.toFun (some i) with
          | none => rw [hj, g.1.1.map_point] at hk; cases hk
          | some j => exact g.2.1 j (f.2.1 i hi j hj) k (hj ▸ hk),
         fun k hk ↦ by
          obtain ⟨j₀, hj₀T, hj₀U, hj₀M⟩ := g.2.2 k hk
          obtain ⟨i₀, hi₀T, hi₀U, hi₀M⟩ := f.2.2 j₀.1 hj₀T
          let a : fiber (f.1.1 ≫ g.1.1) k :=
            ⟨i₀.1, by change g.1.1.toFun (f.1.1.toFun (some i₀.1)) = some k; rw [i₀.2, j₀.2]⟩
          refine ⟨a, hi₀T, ?_, ?_⟩
          · intro b hne
            cases hbool : A.2 b.1 with
            | false => rfl
            | true =>
              exfalso
              obtain ⟨jb, hjb⟩ := hasLift f.1.1 g.1.1 b
              have hjbT : B.2 jb.1 = true := f.2.1 b.1 hbool jb.1 hjb
              have hjbEq : jb = j₀ := by
                by_contra h
                have := hj₀U jb h
                rw [hjbT] at this
                cases this
              subst hjbEq
              have hiEq : (⟨b.1, hjb⟩ : fiber f.1.1 jb.1) = i₀ := by
                by_contra h
                have := hi₀U ⟨b.1, hjb⟩ h
                dsimp at this
                rw [hbool] at this
                cases this
              exact hne (Subtype.ext (Subtype.mk.inj hiEq))
          · intro b jb ja hb ha
            have hja : ja = j₀ := Subtype.ext (Option.some.inj (ha.symm.trans i₀.2))
            subst hja
            refine ⟨hj₀M jb, fun hjb ↦ ?_⟩
            subst hjb
            exact hi₀M ⟨b.1, hb⟩⟩⟩
      id_comp f := Subtype.ext (Category.id_comp f.1)
      comp_id f := Subtype.ext (Category.comp_id f.1)
      assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let lmToAssoc : LMObj ⥤ AssocObj :=
    { obj A := A.1
      map f := f.1
      map_id _ := rfl
      map_comp _ _ := rfl }
  let lmProj : LMObj ⥤ FinitePointed.{u} := lmToAssoc ⋙ assocProj
  let assocToLM : AssocObj ⥤ LMObj :=
    { obj n := ⟨n, fun _ ↦ false⟩
      map f := ⟨f, ⟨fun _ h _ _ ↦ Bool.noConfusion h, fun _ h ↦ Bool.noConfusion h⟩⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  let LMNerve : SSet.{u} := nerve LMObj
  let lmMap : LMNerve ⟶ FinitePointed.nerve.{u} := nerveMap lmProj
  let lmToAssocMap : LMNerve ⟶ AssocNerve := nerveMap lmToAssoc
  let assocInc : AssocNerve ⟶ LMNerve := nerveMap assocToLM
  let nerveOfOperators (O : Type u)
      (Mul : ∀ (I : Type u) [Finite I], (I → O) → O → Type u)
      (one : ∀ X : O, Mul PUnit (fun _ ↦ X) X)
      (comp : ∀ {I J : Type u} [Finite I] [Finite J] {F : J → Type u}
        [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z)
      (Q : ∀ (X : SSet.{u}) [X.Quasicategory],
        (X ⟶ FinitePointed.nerve.{u}) → Prop) : Prop :=
    let Obj : Type u := Σ S : FinitePointed.{u}, ULift.{u} (Fin S.arity) → O
    let Hom (A B : Obj) : Type u :=
      Σ α : A.1 ⟶ B.1, ∀ j, Mul (fiber α j) (fun i ↦ A.2 i.1) (B.2 j)
    ∃ (_ : Category.{u} Obj) (h : ∀ A B : Obj, (A ⟶ B) ≃ Hom A B)
      (h_id : ∀ A, h A A (𝟙 A) = ⟨𝟙 A.1, fun j ↦ comp ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ ⟨⟨⟩, ⟨⟩⟩,
        fun _ ↦ rfl, fun i ↦ Subtype.ext (Option.some.inj i.2).symm⟩ (fun _ _ ↦ rfl)
        (fun _ : PUnit ↦ one (A.2 j)) (one (A.2 j))⟩)
      (h_comp : ∀ (A B D : Obj) (f : A ⟶ B) (g : B ⟶ D), h A D (f ≫ g) =
        ⟨(h A B f).1 ≫ (h B D g).1, fun k ↦ comp (split (h A B f).1 (h B D g).1 k) (fun _ _ ↦ rfl)
          (fun j ↦ (h A B f).2 j.1) ((h B D g).2 k)⟩),
      let π : Obj ⥤ FinitePointed.{u} :=
        { obj A := A.1
          map f := (h _ _ f).1
          map_id A := congrArg Sigma.fst (h_id A)
          map_comp f g := congrArg Sigma.fst (h_comp _ _ _ f g) }
      Q (nerve Obj) (nerveMap π)
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let AssocFull : LMNerve.Subcomplex :=
    fullSubcategory LMNerve fun x ↦
      ∀ i, ((HomotopyCategory.objEquiv x).obj 0).2 i = false
  nerveOfOperators LMColor lmMul lmOne lmComp
    (fun Y _ q ↦ ∃ e : Y ≅ LMNerve, e.hom ≫ lmMap = q) ∧
  LMNerve.Quasicategory ∧
  isInfinityOperad LMNerve lmMap ∧
  Nonempty (pullback lmMap
    (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) ≅ (Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})) ∧
  isOperadFibration lmMap assocMap lmToAssocMap ∧
  isOperadMap assocMap lmMap assocInc ∧
  ∃ e : AssocNerve ≅ (AssocFull : SSet.{u}), e.hom ≫ AssocFull.ι = assocInc

end HASpec
