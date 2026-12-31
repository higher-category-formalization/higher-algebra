module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.2.1.12 (p. 506), together with Notation 4.2.1.11 and Example
4.2.1.16. Let `C^⊗ ⟶ Assoc^⊗` be a fibration of ∞-operads and let `M` be an ∞-category. A weak
enrichment of `M` over `C^⊗` is a fibration of ∞-operads `q : O^⊗ ⟶ LM^⊗` together with
isomorphisms `O^⊗_a ≅ C^⊗` (over `Assoc^⊗`, where `O^⊗_a = O^⊗ ×_{LM^⊗} Assoc^⊗`) and
`O_m ≅ M` (where `O_m = O^⊗ ×_{LM^⊗} {m}`).

`AssocNerve` and `LMNerve` are the ∞-operads `Assoc^⊗` and `LM^⊗` of Definitions 4.1.1.3 and
4.2.1.7, with `lmToAssocMap : LM^⊗ ⟶ Assoc^⊗` and `assocInc : Assoc^⊗ ⟶ LM^⊗` (Remarks 4.2.1.9
and 4.2.1.10). `objA = (⟨1⟩, ∅)` and `objM = (⟨1⟩, ⟨1⟩°)` are the colors `a` and `m`.

The two clauses state:
1. For every fibration of ∞-operads `q : O ⟶ LM^⊗`, the pullbacks `O_a = O ×_{LM^⊗} Assoc^⊗`,
   `O_a1 = O ×_{LM^⊗} {a}`, and `O_m = O ×_{LM^⊗} {m}` are quasicategories,
   `q_a : O_a ⟶ Assoc^⊗` is a fibration of ∞-operads whose underlying ∞-category `O_a ×_{Assoc^⊗}
   {⟨1⟩}` is isomorphic to `O_a1`, and `q` is a weak enrichment of `O_m` over `q_a`
   (Notation 4.2.1.11).
2. For every fibration of ∞-operads `p : C ⟶ Assoc^⊗`, the pullback `O = C ×_{Assoc^⊗} LM^⊗`
   along `lmToAssocMap : LM^⊗ ⟶ Assoc^⊗` is a quasicategory whose projection `O ⟶ LM^⊗` is a
   weak enrichment of the underlying ∞-category `C ×_{Assoc^⊗} {⟨1⟩}` over `p` (Example 4.2.1.16).
-/
def weakEnrichment : Prop :=
  let IsLinOrd {I : Type u} (r : I → I → Prop) : Prop :=
    (∀ a, r a a) ∧
    (∀ a b c, r a b → r b c → r a c) ∧
    (∀ a b, r a b → r b a → a = b) ∧
    (∀ a b, r a b ∨ r b a)
  let LinOrd (I : Type u) : Type u := { r : I → I → Prop // IsLinOrd r }
  let fiber {S T : FinitePointed.{u}} (α : S ⟶ T) (j : ULift.{u} (Fin T.arity)) : Type u :=
    { i : ULift.{u} (Fin S.arity) // α.toFun (some i) = some j }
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
  let objA : LMObj := ⟨⟨1⟩, fun _ ↦ false⟩
  let objM : LMObj := ⟨⟨1⟩, fun _ ↦ true⟩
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
  let IsWeakEnrichment {C : SSet.{u}} (p : C ⟶ AssocNerve) (M : SSet.{u})
      (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ LMNerve) : Prop :=
    isInfinityOperad O (q ≫ lmMap) ∧
    isOperadFibration (q ≫ lmMap) lmMap q ∧
    (∃ eA : pullback q assocInc ≅ C, eA.hom ≫ p = pullback.snd q assocInc) ∧
    Nonempty (pullback q (SSet.const (ComposableArrows.mk₀ objM) :
      (Δ[0] : SSet.{u}) ⟶ LMNerve) ≅ M)
  (∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ LMNerve),
    isInfinityOperad O (q ≫ lmMap) → isOperadFibration (q ≫ lmMap) lmMap q →
      let Oa : SSet.{u} := pullback q assocInc
      let qa : Oa ⟶ AssocNerve := pullback.snd q assocInc
      let Oa1 : SSet.{u} :=
        pullback q (SSet.const (ComposableArrows.mk₀ objA) : (Δ[0] : SSet.{u}) ⟶ LMNerve)
      let Om : SSet.{u} :=
        pullback q (SSet.const (ComposableArrows.mk₀ objM) : (Δ[0] : SSet.{u}) ⟶ LMNerve)
      ∃ (_ : Oa.Quasicategory),
        isInfinityOperad Oa (qa ≫ assocMap) ∧
        isOperadFibration (qa ≫ assocMap) assocMap qa ∧
        Oa1.Quasicategory ∧
        Om.Quasicategory ∧
        Nonempty (Oa1 ≅ pullback qa
          (SSet.const (ComposableArrows.mk₀ (⟨1⟩ : AssocObj)) :
            (Δ[0] : SSet.{u}) ⟶ AssocNerve)) ∧
        IsWeakEnrichment qa Om O q) ∧
  ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ AssocNerve),
    isInfinityOperad C (p ≫ assocMap) → isOperadFibration (p ≫ assocMap) assocMap p →
      let O : SSet.{u} := pullback p lmToAssocMap
      let q : O ⟶ LMNerve := pullback.snd p lmToAssocMap
      let C1 : SSet.{u} :=
        pullback p (SSet.const (ComposableArrows.mk₀ (⟨1⟩ : AssocObj)) :
          (Δ[0] : SSet.{u}) ⟶ AssocNerve)
      ∃ (_ : O.Quasicategory), IsWeakEnrichment p C1 O q

end HASpec
