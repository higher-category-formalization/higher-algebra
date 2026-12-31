module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.1.1.3 (p. 455), together with Definition 4.1.1.1 and Remark
4.1.1.4. The associative colored operad `Assoc` has a single color, linear orderings on `I` as its
`I`-ary operations, and lexicographical composition. Applying Construction 2.1.1.7 to `Assoc`
produces the category `Assoc^⊗` over `Fin∗` described in Remark 4.1.1.4: its objects are those of
`Fin∗`, a morphism `⟨m⟩ → ⟨n⟩` is a map `α : ⟨m⟩ → ⟨n⟩` in `Fin∗` together with a linear ordering on
each fiber `α⁻¹{j}`, and composition uses the lexicographical ordering. Its nerve
`Assoc^⊗ = N(Assoc^⊗) ⟶ N(Fin∗)` is the associative ∞-operad (Example 2.1.1.21).

Linear orderings on a type `I` are represented extensionally as reflexive, transitive,
antisymmetric, total binary relations `r : I → I → Prop`, so that `LinOrd I` is the exact set of
linear orderings on `I`. `IsColoredOperad` and `nerveOfOperators` follow 2.1.1.1, 2.1.1.7 and
2.1.1.21. `isInfinityOperad` lists the three conditions of 2.1.1.10.

The four clauses state:
1. `Assoc` satisfies the axioms of a colored operad (Definition 4.1.1.1).
2. The nerve of Construction 2.1.1.7 applied to `Assoc` is isomorphic over `N(Fin∗)` to the nerve
   `AssocNerve` of the explicit category `assocCat` of Remark 4.1.1.4.
3. `AssocNerve` is a quasicategory and `assocMap : AssocNerve ⟶ N(Fin∗)` is an ∞-operad.
4. The fiber of `assocMap` over `⟨1⟩` is isomorphic as a simplicial set to `Δ[0]`. -/
def associativeOperad : Prop :=
  let IsLinOrd {I : Type u} (r : I → I → Prop) : Prop :=
    (∀ a, r a a) ∧
    (∀ a b c, r a b → r b c → r a c) ∧
    (∀ a b, r a b → r b a → a = b) ∧
    (∀ a b, r a b ∨ r b a)
  let LinOrd (I : Type u) : Type u := { r : I → I → Prop // IsLinOrd r }
  let assocMul (I : Type u) [Finite I] (_ : I → PUnit.{u + 1}) (_ : PUnit.{u + 1}) : Type u :=
    LinOrd I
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
  let IsColoredOperad (O : Type u) (Mul : ∀ (I : Type u) [Finite I], (I → O) → O → Type u)
      (one : ∀ X : O, Mul PUnit (fun _ ↦ X) X)
      (comp : ∀ {I J : Type u} [Finite I] [Finite J] {F : J → Type u} [∀ j, Finite (F j)]
        (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z) :
      Prop :=
    (∀ {I : Type u} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ φ) (one Y) = φ) ∧
    (∀ {I : Type u} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl) (fun i ↦ one (X i)) φ = φ) ∧
    ∀ {I J K : Type u} [Finite I] [Finite J] [Finite K] {G : J → Type u} {F H : K → Type u}
      [∀ j, Finite (G j)] [∀ k, Finite (F k)] [∀ k, Finite (H k)]
      (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
      (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k)
      (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
      {W : I → O} {X : J → O} {Y : K → O} {Z : O} (φ : ∀ j, Mul (G j) (fun x ↦ W (g ⟨j, x⟩)) (X j))
      (ψ : ∀ k, Mul (F k) (fun a ↦ X (f ⟨k, a⟩)) (Y k)) (χ : Mul K Y Z),
      comp h (fun _ _ ↦ rfl) (fun k ↦
        comp (r k) (fun a x ↦ congrArg W (hr k a x)) (fun a ↦ φ (f ⟨k, a⟩)) (ψ k)) χ =
      comp g (fun _ _ ↦ rfl) φ (comp f (fun _ _ ↦ rfl) ψ χ)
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
  IsColoredOperad PUnit.{u + 1} assocMul assocOne assocComp ∧
  nerveOfOperators PUnit.{u + 1} assocMul assocOne assocComp
    (fun Y _ q ↦ ∃ e : Y ≅ AssocNerve, e.hom ≫ assocMap = q) ∧
  AssocNerve.Quasicategory ∧
  isInfinityOperad AssocNerve assocMap ∧
  Nonempty (pullback assocMap
    (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) ≅ (Δ[0] : SSet.{u}))

end HASpec
