module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge fullSubcategory nerveEdge overMappingSpace
  overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.1.1.6 (p. 456). Let `C^⊗` be an ∞-operad equipped with a fibration
of ∞-operads `q : C^⊗ ⟶ Assoc^⊗`. The ∞-category `Alg(C)` of associative algebra objects of `C` is
`Alg_{/Assoc}(C)`, the full subcategory of `Fun_{Assoc^⊗}(Assoc^⊗, C^⊗)` spanned by the ∞-operad
sections of `q`.

`AssocNerve` with `assocMap : AssocNerve ⟶ N(Fin∗)` is the associative ∞-operad `Assoc^⊗` of
Definition 4.1.1.3 and Remark 4.1.1.4. `isInfinityOperad`, `inertEdge`, `isOperadMap`,
`isOperadFibration`, `Fun`, `map`, `Alg` and `AlgOver` follow Definitions 2.1.1.10, 2.1.2.3,
2.1.2.7, 2.1.2.10 and 2.1.3.1.

For every ∞-operad `C` equipped with a fibration of ∞-operads `q : C ⟶ Assoc^⊗`, the three claims
state:
1. `Alg(C) = AlgOver assocMap (𝟙 Assoc^⊗) q` is a quasicategory.
2. The vertices of `Alg(C)` correspond bijectively via `map` to the ∞-operad sections of `q`.
3. `Alg(C)` is the strict fiber over `𝟙 Assoc^⊗` of the categorical fibration
   `π : Alg_{Assoc}(C) ⟶ Alg_{Assoc}(Assoc)` given by postcomposition with `q`. -/
def associativeAlgebras : Prop :=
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
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let Alg {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      (Fun s q).Subcomplex :=
    fullSubcategory (Fun s q) fun F ↦ isOperadMap s q (map (HomotopyCategory.objEquiv F))
  let AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (Fun α p).Subcomplex :=
    fullSubcategory (Fun α p) fun F ↦
      isOperadMap (α ≫ r) (p ≫ r) (map (HomotopyCategory.objEquiv F))
  let i {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      (Alg s q : SSet.{u}) ⟶ (ihom P).obj X :=
    (Alg s q).ι ≫ pullback.fst _ _
  let iOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (AlgOver r α p : SSet.{u}) ⟶ (ihom P).obj X :=
    (AlgOver r α p).ι ≫ pullback.fst _ _
  ∀ (C : SSet.{u}) [C.Quasicategory] (q : C ⟶ AssocNerve),
    isInfinityOperad C (q ≫ assocMap) → isOperadFibration (q ≫ assocMap) assocMap q →
      let AlgC : (Fun (𝟙 AssocNerve) q).Subcomplex := AlgOver assocMap (𝟙 AssocNerve) q
      (AlgC : SSet.{u}).Quasicategory ∧
      (∀ s : AssocNerve ⟶ C,
        (∃! A : (AlgC : SSet.{u}) _⦋0⦌, map A.1 = s) ↔
          s ≫ q = 𝟙 AssocNerve ∧ isOperadMap assocMap (q ≫ assocMap) s) ∧
      ∃ π : (Alg assocMap (q ≫ assocMap) : SSet.{u}) ⟶ (Alg assocMap assocMap : SSet.{u}),
        π ≫ i assocMap assocMap = i assocMap (q ≫ assocMap) ≫ (ihom AssocNerve).map q ∧
        IsCategoricalFibration π ∧
        ∃ a : (Alg assocMap assocMap : SSet.{u}) _⦋0⦌, map a.1 = 𝟙 AssocNerve ∧
          ∃ j : (AlgC : SSet.{u}) ⟶ (Alg assocMap (q ≫ assocMap) : SSet.{u}),
            j ≫ i assocMap (q ≫ assocMap) = iOver assocMap (𝟙 AssocNerve) q ∧
            IsPullback j (stdSimplex.isTerminalObj₀.from _) π (SSet.const a)

end HASpec
