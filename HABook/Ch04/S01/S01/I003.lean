module

public import HASpec.Ch04.S01.S01.I003
import HigherAlgebra.ColoredOperad.Associative
import HigherAlgebra.FinitePointed.Fiber
import HigherAlgebra.Operad.Associative

public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open scoped Simplicial

universe u

namespace HABook

private abbrev IsOrder {I : Type u} (r : I → I → Prop) : Prop :=
  (∀ a, r a a) ∧ (∀ a b c, r a b → r b c → r a c) ∧
    (∀ a b, r a b → r b a → a = b) ∧ (∀ a b, r a b ∨ r b a)

private abbrev OrderRel (I : Type u) := {r : I → I → Prop // IsOrder r}

private def orderRel {I : Type u} (o : LinearOrder I) : OrderRel I :=
  ⟨o.le, @le_refl I o.toPreorder, fun _ _ _ ↦ @le_trans I o.toPreorder _ _ _,
    fun _ _ ↦ @le_antisymm I o.toPartialOrder _ _, o.le_total⟩

@[instance_reducible]
private noncomputable def linearOrder {I : Type u} (r : OrderRel I) : LinearOrder I := by
  classical
  exact
    { le := r.1
      le_refl := r.2.1
      le_trans := r.2.2.1
      le_antisymm := r.2.2.2.1
      le_total := r.2.2.2.2
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }

private theorem linearOrder_orderRel {I : Type u} (o : LinearOrder I) :
    linearOrder (orderRel o) = o := by
  apply LinearOrder.ext_lt
  intro a b
  rw [@lt_iff_le_not_ge _ (linearOrder (orderRel o)).toPreorder,
    @lt_iff_le_not_ge _ o.toPreorder]
  rfl

private theorem orderRel_substitution {I J : Type u} {F : J → Type u}
    (e : (Σ j, F j) ≃ I) (φ : ∀ j, LinearOrder (F j)) (ψ : LinearOrder J) (a b : I) :
    (orderRel (ColoredOperad.substitutionOrder e φ ψ)).1 a b ↔
      ψ.le (e.symm a).1 (e.symm b).1 ∧
        ∀ h : (e.symm a).1 = (e.symm b).1, (φ (e.symm b).1).le (h ▸ (e.symm a).2) (e.symm b).2 := by
  let _ : LinearOrder J := ψ
  let _ : ∀ j, LinearOrder (F j) := φ
  change toLex (e.symm a) ≤ toLex (e.symm b) ↔ _
  rw [Sigma.Lex.le_def]
  change (e.symm a).1 < (e.symm b).1 ∨
      (∃ h : (e.symm a).1 = (e.symm b).1, (φ (e.symm b).1).le (h ▸ (e.symm a).2) (e.symm b).2) ↔ _
  constructor
  · rintro (hlt | ⟨h, hh⟩)
    · exact ⟨hlt.le, fun h ↦ (hlt.ne h).elim⟩
    · exact ⟨h.le, fun _ ↦ hh⟩
  · rintro ⟨hle, hh⟩
    exact (lt_or_eq_of_le hle).imp id fun h ↦ ⟨h, hh h⟩


open FinitePointed

private def restrictOrder {S T : FinitePointed.{u}} {α : S ⟶ T} {r : _}
    (hr : IsFiberwiseOrder α r) (j : ULift.{u} (Fin T.arity)) : OrderRel (Fiber α j) :=
  ⟨fun a b ↦ r a.1 b.1, fun a ↦ hr.2.1 _ _ a.2, fun _ _ _ ↦ hr.2.2.1 _ _ _,
    fun _ _ ha hb ↦ Subtype.ext (hr.2.2.2.1 _ _ ha hb),
    fun a b ↦ hr.2.2.2.2 _ _ _ a.2 b.2⟩

private def combineOrders {S T : FinitePointed.{u}} (α : S ⟶ T)
    (r : ∀ j, OrderRel (Fiber α j)) :
    {l // IsFiberwiseOrder α l} := by
  refine ⟨fun a b ↦ ∃ (j : ULift.{u} (Fin T.arity)) (ha : α.toFun (some a) = some j) (hb : α.toFun (some b) = some j),
    (r j).1 ⟨a, ha⟩ ⟨b, hb⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨j, ha, hb, -⟩
    exact ⟨j, ha, hb⟩
  · exact fun a j ha ↦ ⟨j, ha, ha, (r j).2.1 _⟩
  · rintro a b c ⟨j, ha, hb, hab⟩ ⟨k, hb', hc, hbc⟩
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact ⟨j, ha, hc, (r j).2.2.1 _ _ _ hab hbc⟩
  · rintro a b ⟨j, ha, hb, hab⟩ ⟨k, hb', ha', hba⟩
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact congrArg Subtype.val ((r j).2.2.2.1 _ _ hab hba)
  · intro a b j ha hb
    exact ((r j).2.2.2.2 ⟨a, ha⟩ ⟨b, hb⟩).imp
      (fun h ↦ ⟨j, ha, hb, h⟩) (fun h ↦ ⟨j, hb, ha, h⟩)

private noncomputable def orderedHomEquiv (A B : AssociativeOperators.{u}) :
    (A ⟶ B) ≃ (Σ α : A.1 ⟶ B.1, ∀ j, OrderRel (Fiber α j)) where
  toFun f := ⟨f.1.1, restrictOrder f.2⟩
  invFun f :=
    let r := combineOrders f.1 f.2
    ⟨⟨f.1, r.1⟩, r.2⟩
  left_inv f := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext a b
    apply propext
    refine ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ?_⟩
    obtain ⟨j, ha, hb⟩ := f.2.1 a b h
    exact ⟨j, ha, hb, h⟩
  right_inv f := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j
    apply Subtype.ext
    funext a b
    apply propext
    refine ⟨?_, fun h ↦ ⟨j, a.2, b.2, h⟩⟩
    rintro ⟨k, ha, _, h⟩
    obtain rfl := Option.some.inj (ha.symm.trans a.2)
    exact h

private theorem compOrderAt {A B C : AssociativeOperators.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (k : ULift.{u} (Fin C.1.arity)) (i j : Fiber g.1.1 k) (a : Fiber f.1.1 i.1)
    (b : Fiber f.1.1 j.1) :
    (f ≫ g).1.2 a.1 b.1 ↔ g.1.2 i.1 j.1 ∧ (i = j → f.1.2 a.1 b.1) := by
  change (∃ i' j', f.1.1.toFun (some a.1) = some i' ∧ f.1.1.toFun (some b.1) = some j' ∧
    g.1.2 i' j' ∧ (i' = j' → f.1.2 a.1 b.1)) ↔ _
  constructor
  · rintro ⟨i', j', ha, hb, h, h'⟩
    obtain rfl := Option.some.inj (ha.symm.trans a.2)
    obtain rfl := Option.some.inj (hb.symm.trans b.2)
    exact ⟨h, fun e ↦ h' (congrArg Subtype.val e)⟩
  · exact fun ⟨h, h'⟩ ↦ ⟨i.1, j.1, a.2, b.2, h, fun e ↦ h' (Subtype.ext e)⟩

end HABook
