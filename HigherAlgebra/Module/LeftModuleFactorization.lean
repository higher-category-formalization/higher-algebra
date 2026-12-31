module

public import HigherAlgebra.Module.LeftModuleOperad

/-!
# Operations with values in the module color

The object `actionObject` of the left module operad has two elements: the first one has color `a`
and the second one has color `m`. Its three basic morphisms are the two inert projections and the
action of the first element on the second one (`IsActionDiagram`).

Let `g : s ⟶ moduleColor` be a morphism. Its fiber contains one element of color `m`, which is the
last one. We can divide the fiber into an initial segment `W` without this element and the rest.
This factors `g` through the action (`exists_factorization`). There are two special cases:

* If `W` contains all elements of color `a`, then the second component is inert
  (`exists_factorization_isInert`).
* If `W` contains only the first element, then the first component is inert. So every property of
  morphisms to `moduleColor` that holds for inert morphisms and is stable under the action of one
  element holds for all morphisms (`operation_induction`).
-/

public section

open CategoryTheory

universe u

namespace HigherAlgebra.LeftModuleOperators

open FinitePointed (IsFiberwiseOrder IsInert)
open FiberOrderedOperators (toFinitePointed)

/-- The object `a`, the color of the algebra. -/
abbrev algebraColor : LeftModuleOperators.{u} := ofAssociative.obj ⟨1⟩

/-- The only element of the colors `a` and `m`. -/
abbrev point : ULift.{u} (Fin 1) := ⟨0⟩

/-- The first element of `actionObject`. -/
abbrev first : ULift.{u} (Fin 2) := ⟨0⟩

/-- The second element of `actionObject`. -/
abbrev second : ULift.{u} (Fin 2) := ⟨1⟩

/-- The object with a first element of color `a` and a second element of color `m`. -/
abbrev actionObject : LeftModuleOperators.{u} := ⟨⟨2⟩, {second}⟩

/-- The two inert projections from `actionObject` and the action, described by the underlying maps
of finite pointed sets. -/
structure IsActionDiagram (l : actionObject.{u} ⟶ algebraColor) (r : actionObject.{u} ⟶ moduleColor)
    (act : actionObject.{u} ⟶ moduleColor) : Prop where
  /-- The first projection keeps the first element. -/
  left_zero : (projection.map l).toFun (some first) = some point
  /-- The first projection sends the second element to the basepoint. -/
  left_one : (projection.map l).toFun (some second) = none
  /-- The second projection sends the first element to the basepoint. -/
  right_zero : (projection.map r).toFun (some first) = none
  /-- The second projection keeps the second element. -/
  right_one : (projection.map r).toFun (some second) = some point
  /-- The action keeps both elements. -/
  act_apply (x) : (projection.map act).toFun (some x) = some point

variable {s t : LeftModuleOperators.{u}}

private theorem hom_ext_rel {f g : s ⟶ t} (h : f.1.1 = g.1.1)
    (h' : ∀ a b, FiberOrderedOperators.Hom.rel f.1 a b ↔ FiberOrderedOperators.Hom.rel g.1 a b) :
    f = g :=
  Subtype.ext (FiberOrderedOperators.Hom.ext_rel h h')

private theorem rel_comp {r : LeftModuleOperators.{u}} (f : s ⟶ t) (g : t ⟶ r) (a b) :
    FiberOrderedOperators.Hom.rel (f ≫ g).1 a b ↔ ∃ i j, f.1.1.toFun (some a) = some i ∧
      f.1.1.toFun (some b) = some j ∧ FiberOrderedOperators.Hom.rel g.1 i j ∧
        (i = j → FiberOrderedOperators.Hom.rel f.1 a b) :=
  iff_of_eq (congrFun (congrFun (congrArg (fun t ↦ t.1.2)
    (FiberOrderedOperators.toAssociative_comp f.1 g.1)) a) b)

private theorem eq_zero (i : ULift.{u} (Fin 1)) : i = point :=
  ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)

private theorem eq_zero_or_one (i : ULift.{u} (Fin 2)) : i = first ∨ i = second := by
  obtain ⟨i⟩ := i
  fin_cases i
  exacts [.inl rfl, .inr rfl]

private theorem zero_ne_one : first.{u} ≠ second := fun h ↦
  Fin.zero_ne_one (congrArg ULift.down h)

/-- The fiber of a morphism to the module color contains an element of color `m`, which is the only
one and which is the last element. -/
theorem exists_mem_fiber (g : s ⟶ moduleColor) : ∃ i ∈ s.2,
    (projection.map g).toFun (some i) = some point ∧
    (∀ i' ∈ s.2, (projection.map g).toFun (some i') = some point → i' = i) ∧
      ∀ x, (projection.map g).toFun (some x) = some point →
        FiberOrderedOperators.Hom.rel g.1 x i :=
  ((isOperation_iff g.1).1 g.2).2 point trivial

/-- An initial segment `W` of the fiber of `g` without the element of color `m` gives a
factorization of `g` through the action. -/
theorem exists_factorization {l : actionObject.{u} ⟶ algebraColor}
    {r act : actionObject ⟶ moduleColor}
    (h : IsActionDiagram l r act) (g : s ⟶ moduleColor) (W : Set (ULift.{u} (Fin s.1.down)))
    (hW : ∀ i ∈ W, i ∉ s.2 ∧ (projection.map g).toFun (some i) = some point)
    (hW' : ∀ i ∈ W, ∀ j ∉ W, (projection.map g).toFun (some j) = some point →
      FiberOrderedOperators.Hom.rel g.1 i j) :
    ∃ d : s ⟶ actionObject, d ≫ act = g ∧
      (∀ i, (projection.map (d ≫ l)).toFun (some i) = some point ↔ i ∈ W) ∧
      ∀ i, (projection.map (d ≫ r)).toFun (some i) = some point ↔
        i ∉ W ∧ (projection.map g).toFun (some i) = some point := by
  classical
  let G := (projection.map g).toFun
  let f : toFinitePointed s.1 ⟶ toFinitePointed actionObject.1 :=
    ⟨fun a ↦ a.elim none fun a ↦ if a ∈ W then some first else (G (some a)).map fun _ ↦ second, rfl⟩
  have hf₀ {i} (hi : i ∈ W) : f.toFun (some i) = some first := ite_eq_left hi
  have hf₁ {i} (hi : i ∉ W) (hi' : G (some i) = some point) : f.toFun (some i) = some second :=
    (ite_eq_right hi).trans (congrArg (Option.map _) hi')
  have hf₂ {i} (hi : i ∉ W) (hi' : G (some i) = none) : f.toFun (some i) = none :=
    (ite_eq_right hi).trans (congrArg (Option.map _) hi')
  have hG (i) : G (some i) = none ∨ G (some i) = some point := by
    cases hi : G (some i) with
    | none => exact .inl rfl
    | some j => exact .inr (congrArg some (eq_zero j))
  have hf₀' {i} (hi : f.toFun (some i) = some first) : i ∈ W := by
    by_contra h'
    obtain h'' | h'' := hG i
    · exact Option.some_ne_none _ (hi.symm.trans (hf₂ h' h''))
    · exact zero_ne_one (Option.some.inj (hi.symm.trans (hf₁ h' h'')))
  have hf₁' {i} (hi : f.toFun (some i) = some second) : i ∉ W ∧ G (some i) = some point := by
    have h' : i ∉ W := fun h' ↦ zero_ne_one (Option.some.inj ((hf₀ h').symm.trans hi))
    refine ⟨h', (hG i).resolve_left fun h'' ↦ ?_⟩
    exact Option.some_ne_none _ (hi.symm.trans (hf₂ h' h''))
  have hfG {i j} (hi : f.toFun (some i) = some j) : G (some i) = some point := by
    obtain rfl | rfl := eq_zero_or_one j
    · exact (hW i (hf₀' hi)).2
    · exact (hf₁' hi).2
  obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := FiberOrderedOperators.Hom.isFiberwiseOrder_rel g.1
  let le := FiberOrderedOperators.Hom.rel g.1
  have ho : IsFiberwiseOrder f fun a b ↦ le a b ∧ (a ∈ W ↔ b ∈ W) := by
    refine ⟨fun a b ⟨hab, hab'⟩ ↦ ?_, fun a j ha ↦ ⟨o₂ a _ (hfG ha), Iff.rfl⟩,
      fun a b c h₁ h₂ ↦ ⟨o₃ a b c h₁.1 h₂.1, h₁.2.trans h₂.2⟩, fun a b h₁ h₂ ↦ o₄ a b h₁.1 h₂.1,
      fun a b j ha hb ↦ ?_⟩
    · obtain ⟨k, hka, hkb⟩ := o₁ a b hab
      obtain rfl := eq_zero k
      by_cases ha : a ∈ W
      · exact ⟨first, hf₀ ha, hf₀ (hab'.1 ha)⟩
      · exact ⟨second, hf₁ ha hka, hf₁ (fun hb ↦ ha (hab'.2 hb)) hkb⟩
    · have hab : a ∈ W ↔ b ∈ W := by
        obtain rfl | rfl := eq_zero_or_one j
        · exact iff_of_true (hf₀' ha) (hf₀' hb)
        · exact iff_of_false (hf₁' ha).1 (hf₁' hb).1
      exact (o₅ a b point (hfG ha) (hfG hb)).imp (⟨·, hab⟩) (⟨·, hab.symm⟩)
  obtain ⟨m, hm, hgm, hu, hl⟩ := exists_mem_fiber g
  have hmW : m ∉ W := fun h' ↦ (hW m h').1 hm
  have hd : IsOperation s actionObject (FiberOrderedOperators.Hom.ofRel f _ ho) := by
    refine (isOperation_iff _).2 ⟨fun i hi j hj ↦ ?_, fun j hj ↦ ?_⟩
    · obtain rfl | rfl := eq_zero_or_one j
      · exact ((hW i (hf₀' hj)).1 hi).elim
      · rfl
    · obtain rfl : j = second := hj
      refine ⟨m, hm, hf₁ hmW hgm, fun i' hi' h' ↦ hu i' hi' (hfG h'), fun x hx ↦ ?_⟩
      exact (FiberOrderedOperators.Hom.rel_ofRel ho x m).2
        ⟨hl x (hfG hx), iff_of_false (hf₁' hx).1 hmW⟩
  obtain ⟨-, -, p₃, p₄, p₅⟩ := FiberOrderedOperators.Hom.isFiberwiseOrder_rel act.1
  have hact : FiberOrderedOperators.Hom.rel act.1 first second := by
    obtain ⟨m', hm', -, -, h'⟩ := exists_mem_fiber act
    obtain rfl : m' = second := hm'
    exact h' first (h.act_apply _)
  let d : s ⟶ actionObject := ⟨_, hd⟩
  have hdf (i) : (projection.map d).toFun (some i) = f.toFun (some i) := rfl
  refine ⟨d, hom_ext_rel ?_ fun a b ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine Pointed.Hom.ext (funext fun a ↦ ?_)
    cases a with
    | none => exact (projection.map (d ≫ act)).map_point.trans (projection.map g).map_point.symm
    | some a =>
      change (projection.map act).toFun (f.toFun (some a)) = G (some a)
      by_cases ha : a ∈ W
      · exact ((congrArg _ (hf₀ ha)).trans (h.act_apply _)).trans (hW a ha).2.symm
      · obtain h' | h' := hG a
        · exact ((congrArg _ (hf₂ ha h')).trans (projection.map act).map_point).trans h'.symm
        · exact ((congrArg _ (hf₁ ha h')).trans (h.act_apply _)).trans h'.symm
  · refine (rel_comp d act a b).trans ⟨fun ⟨i, j, hi, hj, hij, hd'⟩ ↦ ?_, fun hab ↦ ?_⟩
    · by_cases h' : i = j
      · exact ((FiberOrderedOperators.Hom.rel_ofRel ho a b).1 (hd' h')).1
      · obtain rfl | rfl := eq_zero_or_one i
        · obtain rfl : j = second := (eq_zero_or_one j).resolve_left fun e ↦ h' e.symm
          exact hW' a (hf₀' hi) b (hf₁' hj).1 (hf₁' hj).2
        · obtain rfl : j = first := (eq_zero_or_one j).resolve_right fun e ↦ h' e.symm
          exact (h' (p₄ _ _ hij hact)).elim
    · obtain ⟨k, hka, hkb⟩ := o₁ a b hab
      obtain rfl := eq_zero k
      by_cases ha : a ∈ W <;> by_cases hb : b ∈ W
      · exact ⟨_, _, hf₀ ha, hf₀ hb, (FiberOrderedOperators.Hom.isFiberwiseOrder_rel act.1).2.1 _ _
          (h.act_apply _), fun _ ↦ (FiberOrderedOperators.Hom.rel_ofRel ho a b).2
            ⟨hab, iff_of_true ha hb⟩⟩
      · exact ⟨_, _, hf₀ ha, hf₁ hb hkb, hact, fun e ↦ (zero_ne_one e).elim⟩
      · obtain rfl := o₄ _ _ hab (hW' b hb a ha hka)
        exact (ha hb).elim
      · exact ⟨_, _, hf₁ ha hka, hf₁ hb hkb,
          (FiberOrderedOperators.Hom.isFiberwiseOrder_rel act.1).2.1 _ _ (h.act_apply _),
          fun _ ↦ (FiberOrderedOperators.Hom.rel_ofRel ho a b).2 ⟨hab, iff_of_false ha hb⟩⟩
  · change (projection.map l).toFun (f.toFun (some i)) = _ ↔ _
    refine ⟨fun hi ↦ ?_, fun hi ↦ (congrArg _ (hf₀ hi)).trans h.left_zero⟩
    cases h' : f.toFun (some i) with
    | none =>
      exact (Option.some_ne_none _
        (hi.symm.trans ((congrArg _ h').trans (projection.map l).map_point))).elim
    | some j =>
      obtain rfl | rfl := eq_zero_or_one j
      · exact hf₀' h'
      · exact (Option.some_ne_none _
          (hi.symm.trans ((congrArg _ h').trans h.left_one))).elim
  · change (projection.map r).toFun (f.toFun (some i)) = _ ↔ _
    refine ⟨fun hi ↦ ?_, fun hi ↦ (congrArg _ (hf₁ hi.1 hi.2)).trans h.right_one⟩
    cases h' : f.toFun (some i) with
    | none =>
      exact (Option.some_ne_none _
        (hi.symm.trans ((congrArg _ h').trans (projection.map r).map_point))).elim
    | some j =>
      obtain rfl | rfl := eq_zero_or_one j
      · exact (Option.some_ne_none _
          (hi.symm.trans ((congrArg _ h').trans h.right_zero))).elim
      · exact hf₁' h'

private theorem isInert_of_existsUnique {N : FinitePointed.{u}} (f : N ⟶ FinitePointed.obj 1)
    {i} (h : ∀ j, f.toFun (some j) = some point ↔ j = i) : IsInert f := fun k ↦ by
  obtain rfl := eq_zero k
  refine ⟨some i, (h i).2 rfl, fun y hy ↦ ?_⟩
  cases y with
  | none => exact (Option.some_ne_none _ (hy.symm.trans f.map_point)).elim
  | some j => exact congrArg some ((h j).1 hy)

/-- Every morphism to the module color factors through the action such that the second component is
inert. -/
theorem exists_factorization_isInert {l : actionObject.{u} ⟶ algebraColor}
    {r act : actionObject ⟶ moduleColor} (h : IsActionDiagram l r act) (g : s ⟶ moduleColor) :
    ∃ d : s ⟶ actionObject, d ≫ act = g ∧ IsInert (projection.map (d ≫ r)) := by
  obtain ⟨m, hm, hgm, hu, hl⟩ := exists_mem_fiber g
  obtain ⟨d, hd, -, hd'⟩ := exists_factorization h g
    {i | i ∉ s.2 ∧ (projection.map g).toFun (some i) = some point} (fun i hi ↦ hi)
    fun i hi j hj hj' ↦ by
      obtain rfl := hu j (not_not.1 fun h' ↦ hj ⟨h', hj'⟩) hj'
      exact hl i hi.2
  refine ⟨d, hd, isInert_of_existsUnique (i := m) _ fun j ↦ (hd' j).trans ⟨fun h' ↦ ?_, ?_⟩⟩
  · exact hu j (not_not.1 fun h'' ↦ h'.1 ⟨h'', h'.2⟩) h'.2
  · rintro rfl
    exact ⟨fun h' ↦ h'.1 hm, hgm⟩

/-- A property of morphisms to the module color holds for all morphisms if it holds for inert
morphisms and is stable under the action of one element of color `a`. -/
theorem operation_induction {l : actionObject.{u} ⟶ algebraColor}
    {r act : actionObject ⟶ moduleColor} (h : IsActionDiagram l r act)
    {P : (s ⟶ moduleColor) → Prop} (inert : ∀ g, IsInert (projection.map g) → P g)
    (step : ∀ d : s ⟶ actionObject, IsInert (projection.map (d ≫ l)) → P (d ≫ r) → P (d ≫ act))
    (g : s ⟶ moduleColor) : P g := by
  classical
  let n (g : s ⟶ moduleColor) : ℕ := (Finset.univ.filter
    fun i : ULift.{u} (Fin s.1.down) ↦ (projection.map g).toFun (some i) = some point).card
  induction hn : n g using Nat.strong_induction_on generalizing g with | ind k ih => ?_
  subst hn
  obtain ⟨m, hm, hgm, hu, hl⟩ := exists_mem_fiber g
  by_cases hg : ∀ i, (projection.map g).toFun (some i) = some point → i = m
  · exact inert g (isInert_of_existsUnique _ fun j ↦ ⟨hg j, fun h' ↦ h' ▸ hgm⟩)
  push Not at hg
  obtain ⟨i₀, hi₀, hi₀'⟩ := hg
  obtain ⟨-, o₂, o₃, o₄, o₅⟩ := FiberOrderedOperators.Hom.isFiberwiseOrder_rel g.1
  obtain ⟨i, hi, hmin⟩ : ∃ i, (projection.map g).toFun (some i) = some point ∧
      ∀ j, (projection.map g).toFun (some j) = some point →
        FiberOrderedOperators.Hom.rel g.1 i j := by
    have key (F : Finset (ULift.{u} (Fin s.1.down)))
        (hF : ∀ i ∈ F, (projection.map g).toFun (some i) = some point) (hF' : F.Nonempty) :
        ∃ i ∈ F, ∀ j ∈ F, FiberOrderedOperators.Hom.rel g.1 i j := by
      induction hF' using Finset.Nonempty.cons_induction with
      | singleton a =>
        have ha := Finset.mem_singleton_self a
        exact ⟨a, ha, fun j hj ↦ Finset.mem_singleton.1 hj ▸ o₂ a _ (hF a ha)⟩
      | cons a F ha _ ih =>
        obtain ⟨i, hi, hi'⟩ := ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)
        have ha' := hF a (Finset.mem_cons_self a F)
        obtain h' | h' := o₅ a i _ ha' (hF i (Finset.mem_cons_of_mem hi))
        · refine ⟨a, Finset.mem_cons_self a F, fun j hj ↦ ?_⟩
          obtain rfl | hj := Finset.mem_cons.1 hj
          · exact o₂ _ _ ha'
          · exact o₃ _ _ _ h' (hi' j hj)
        · refine ⟨i, Finset.mem_cons_of_mem hi, fun j hj ↦ ?_⟩
          obtain rfl | hj := Finset.mem_cons.1 hj
          exacts [h', hi' j hj]
    obtain ⟨i, hi, hi'⟩ := key (Finset.univ.filter
      fun i ↦ (projection.map g).toFun (some i) = some point)
      (fun i hi ↦ (Finset.mem_filter.1 hi).2) ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgm⟩⟩
    exact ⟨i, (Finset.mem_filter.1 hi).2,
      fun j hj ↦ hi' j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)⟩
  have him : i ∉ s.2 := fun h' ↦ by
    obtain rfl := hu i h' hi
    exact hi₀' (o₄ _ _ (hl i₀ hi₀) (hmin i₀ hi₀))
  obtain ⟨d, rfl, hd, hd'⟩ := exists_factorization h g {i}
    (by rintro _ rfl; exact ⟨him, hi⟩) (by rintro _ rfl j - hj; exact hmin j hj)
  refine step d (isInert_of_existsUnique _ hd) (ih _ (Finset.card_lt_card ?_) _ rfl)
  refine Finset.ssubset_iff_of_subset (fun j hj ↦ ?_) |>.2 ⟨i, ?_, fun hi' ↦ ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ((hd' j).1 (Finset.mem_filter.1 hj).2).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  · exact ((hd' i).1 (Finset.mem_filter.1 hi').2).1 rfl

end HigherAlgebra.LeftModuleOperators
