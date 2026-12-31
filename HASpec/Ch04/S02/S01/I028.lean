module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FibrationDuality
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration
  IsQuasicategoryLeftAdjoint nerveEdge opEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse quasicategory_op
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.2.1.28 (p. 510), together with Remarks 4.2.1.29 and 4.2.1.30
(and Example 4.2.1.32). Let `q : C^⊗ ⟶ LM^⊗` be a fibration of ∞-operads exhibiting `C_m` as
pseudo-enriched over `C^⊗_a` (Definition 4.2.1.25).
- A morphism object for `M, N ∈ C_m` is an object `Mor ∈ C_a` equipped with
  `α ∈ Map_{C_m}({Mor} ⊗ M, N)` such that for every `C' ∈ C_a`, composition with `α` induces a
  homotopy equivalence `Map_{C_a}(C', Mor) ⟶ Map_{C_m}({C'} ⊗ M, N)`. `C_m` is enriched over
  `C^⊗_a` if every pair `M, N ∈ C_m` admits a morphism object.
- An exponential object for `C' ∈ C_a` and `N ∈ C_m` is an object `Exp ∈ C_m` equipped with
  `β ∈ Map_{C_m}({C'} ⊗ Exp, N)` such that for every `C'' ∈ C_a` and `M ∈ C_m`, composition with
  `β` induces a homotopy equivalence `Map_{C_m}({C''} ⊗ M, Exp) ⟶ Map_{C_m}({C', C''} ⊗ M, N)`.
  `C_m` is cotensored over `C^⊗_a` if every pair `C' ∈ C_a, N ∈ C_m` admits an exponential object.

In each universal property, fixing the identity component via the Segal comparison equivalence
`π` (`IsHomotopyInverse π σ`) and postcomposing with `α` or `β` yields the induced map of
mapping spaces directly on `rightMappingSpace` subcomplexes `mapOverLM`. Each canonical morphism
in `LM^⊗` is uniquely pinned down by its underlying pointed map and the standard linear order `≤`
on fibers (`isStdOrd`).

The three clauses state:
1. Morphism objects and exponential objects are unique up to equivalence in `hC_a` and `hC_m`
   respectively (Remark 4.2.1.29).
2. When `q` is a coCartesian fibration of ∞-operads, `β ∈ Map_{C_m}({C'} ⊗ Exp, N)` exhibits
   `Exp` as an exponential object of `N` by `C'` if and only if for every `M ∈ C_m`, composition
   with `β` induces a homotopy equivalence `Map_{C_m}(M, Exp) ⟶ Map_{C_m}({C'} ⊗ M, N)`
   (Remark 4.2.1.30).
3. When `q` is a coCartesian fibration of ∞-operads with action functor `T : C_a ⊗ C_m ⟶ C_m`,
   `C_m` is enriched over `C^⊗_a` iff each `• ⊗ M : C_a ⟶ C_m` admits a right adjoint, and
   `C_m` is cotensored over `C^⊗_a` iff each `C' ⊗ • : C_m ⟶ C_m` admits a right adjoint. -/
def enrichedAndCotensored : Prop :=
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
  let LMObj : Type u := Σ n : AssocObj, ULift.{u} (Fin n.down) → Bool
  let objA : LMObj := ⟨⟨1⟩, fun _ ↦ false⟩
  let objM : LMObj := ⟨⟨1⟩, fun _ ↦ true⟩
  let lmSeq (n : ℕ) : LMObj := ⟨⟨n + 1⟩, fun i ↦ decide (i.down.val = n)⟩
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
  let assocInc : AssocNerve ⟶ LMNerve := nerveMap assocToLM
  let isStdOrd {A B : LMObj} (f : A ⟶ B) : Prop :=
    ∀ j (a b : fiber f.1.1 j), (f.1.2 j).1 a b ↔ a.1.down ≤ b.1.down
  let isRhoSeqA (n : ℕ) (i : Fin n) (f : lmSeq n ⟶ objA) : Prop :=
    ∀ k, f.1.1.toFun (some k) = if k.down.val = i.val then some ⟨0⟩ else none
  let isRhoSeqM (n : ℕ) (f : lmSeq n ⟶ objM) : Prop :=
    ∀ k, f.1.1.toFun (some k) = if k.down.val = n then some ⟨0⟩ else none
  let isActSeq (n : ℕ) (f : lmSeq n ⟶ objM) : Prop :=
    (∀ k, f.1.1.toFun (some k) = some ⟨0⟩) ∧ isStdOrd f
  let isDropM (n : ℕ) (f : lmSeq n ⟶ assocToLM.obj ⟨n⟩) : Prop :=
    ∀ k, f.1.1.toFun (some k) = if h : k.down.val < n then some ⟨⟨k.down.val, h⟩⟩ else none
  let isMuA (n : ℕ) (f : assocToLM.obj ⟨n⟩ ⟶ objA) : Prop :=
    (∀ k, f.1.1.toFun (some k) = some ⟨0⟩) ∧ isStdOrd f
  let isTensorPrefix (n : ℕ) (f : lmSeq n ⟶ lmSeq 1) : Prop :=
    (∀ k, f.1.1.toFun (some k) = if k.down.val < n then some ⟨0⟩ else some ⟨1⟩) ∧ isStdOrd f
  let isDropFirst (f : lmSeq 2 ⟶ lmSeq 1) : Prop :=
    ∀ k, f.1.1.toFun (some k) =
      if k.down.val = 0 then none else if k.down.val = 1 then some ⟨0⟩ else some ⟨1⟩
  let isIdActR (f : lmSeq 2 ⟶ lmSeq 1) : Prop :=
    (∀ k, f.1.1.toFun (some k) = if k.down.val = 0 then some ⟨0⟩ else some ⟨1⟩) ∧ isStdOrd f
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
  let IsHomotopyInverse {A B : SSet.{u}} (f : A ⟶ B) (g : B ⟶ A) : Prop :=
    Nonempty (SSet.Homotopy (f ≫ g) (𝟙 A)) ∧ Nonempty (SSet.Homotopy (g ≫ f) (𝟙 B))
  ∃ (ρSeqA : ∀ n, Fin n → (lmSeq n ⟶ objA))
    (ρSeqM : ∀ n, lmSeq n ⟶ objM)
    (actSeq : ∀ n, lmSeq n ⟶ objM)
    (dropM : ∀ n, lmSeq n ⟶ assocToLM.obj ⟨n⟩)
    (μA : ∀ n, assocToLM.obj ⟨n⟩ ⟶ objA)
    (tensorPrefix : ∀ n, lmSeq n ⟶ lmSeq 1)
    (dropFirst : lmSeq 2 ⟶ lmSeq 1)
    (idActR : lmSeq 2 ⟶ lmSeq 1),
    (∀ n i, isRhoSeqA n i (ρSeqA n i)) ∧
    (∀ n, isRhoSeqM n (ρSeqM n)) ∧
    (∀ n, isActSeq n (actSeq n)) ∧
    (∀ n, isDropM n (dropM n)) ∧
    (∀ n, isMuA n (μA n)) ∧
    (∀ n, isTensorPrefix n (tensorPrefix n)) ∧
    isDropFirst dropFirst ∧
    isIdActR idActR ∧
    ∀ (C : SSet.{u}) [C.Quasicategory] (q : C ⟶ LMNerve),
      isInfinityOperad C (q ≫ lmMap) → isOperadFibration (q ≫ lmMap) lmMap q →
        letI : C.op.Quasicategory := quasicategory_op
        let CaOp : SSet.{u} := pullback q assocInc
        let qa : CaOp ⟶ AssocNerve := pullback.snd q assocInc
        let fiberOf (S : LMObj) : SSet.{u} :=
          pullback q (SSet.const (ComposableArrows.mk₀ S) : (Δ[0] : SSet.{u}) ⟶ LMNerve)
        let Ca : SSet.{u} := fiberOf objA
        let Cm : SSet.{u} := fiberOf objM
        let cA (c : Ca _⦋0⦌) : C _⦋0⦌ := (pullback.fst q _).app (op ⦋0⦌) c
        let cM (m : Cm _⦋0⦌) : C _⦋0⦌ := (pullback.fst q _).app (op ⦋0⦌) m
        let overLM (x : C _⦋0⦌) (S : LMObj) : Prop :=
          q.app (op ⦋0⦌) x = ComposableArrows.mk₀ S
        let edgeOverLM {x y : C _⦋0⦌} (e : Edge x y) {S T : LMObj} (f : S ⟶ T) : Prop :=
          q.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
        let cocartLM {x y : C _⦋0⦌} (e : Edge x y) : Prop :=
          IsCocartesianEdge (q ≫ lmMap) (SSet.yonedaEquiv.symm e.edge)
        let opV (x : C _⦋0⦌) : C.op _⦋0⦌ := opObjEquiv.symm x
        let mapOverOp (y x : C _⦋0⦌) {S T : LMObj} (f : S ⟶ T) :
            (rightMappingSpace (opV y) (opV x)).Subcomplex :=
          { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
              q.app (op ⦋1⦌) (opObjEquiv
                (rightMappingSpaceVertexEquiv (opV y) (opV x)
                  ((rightMappingSpace (opV y) (opV x)).map v.op s)).edge) =
                ComposableArrows.mk₁ f}
            map g s hs v := by simpa using hs (v ≫ g.unop) }
        let mapOverLM (x y : C _⦋0⦌) {S T : LMObj} (f : S ⟶ T) :
            (rightMappingSpace x y).Subcomplex :=
          { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
              edgeOverLM (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
            map g s hs v := by simpa using hs (v ≫ g.unop) }
        let mkVertex {x y : C _⦋0⦌} {S T : LMObj} {f : S ⟶ T} (e : Edge x y)
            (he : edgeOverLM e f) : (mapOverLM x y f : SSet.{u}) _⦋0⦌ :=
          ⟨(rightMappingSpaceVertexEquiv x y).symm e, fun v ↦ by
            have hv : v = 𝟙 ⦋0⦌ :=
              SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)
            subst hv
            simpa using he⟩
        let IsPseudoEnriched : Prop :=
          IsCocartesianFibration qa ∧
          ∀ (n : ℕ) (X Xa X' Cprod : C _⦋0⦌) (M N : Cm _⦋0⦌)
            (eDrop : Edge X Xa) (αa : Edge Xa Cprod) (eA' : Edge X' Cprod)
            (eM : Edge X (cM M)) (eM' : Edge X' (cM M)) (ψ : Edge X X'),
            overLM X (lmSeq n) → overLM Xa (assocToLM.obj ⟨n⟩) →
            overLM X' (lmSeq 1) → overLM Cprod objA →
            edgeOverLM eDrop (dropM n) → cocartLM eDrop →
            edgeOverLM αa (μA n) →
            (∃ ea : (Δ[1] : SSet.{u}) ⟶ CaOp,
              ea ≫ pullback.fst q assocInc = SSet.yonedaEquiv.symm αa.edge ∧
              IsCocartesianEdge qa ea) →
            edgeOverLM eA' (ρSeqA 1 0) → cocartLM eA' →
            edgeOverLM eM (ρSeqM n) → cocartLM eM →
            edgeOverLM eM' (ρSeqM 1) → cocartLM eM' →
            edgeOverLM ψ (tensorPrefix n) →
            (∃ δ : Edge X Cprod,
              Nonempty (Edge.CompStruct eDrop αa δ) ∧ Nonempty (Edge.CompStruct ψ eA' δ)) →
            Nonempty (Edge.CompStruct ψ eM' eM) →
            ∃ γ : (mapOverOp (cM N) X' (actSeq 1) : SSet.{u}) ⟶
                (mapOverOp (cM N) X (actSeq n) : SSet.{u}),
              γ ≫ (mapOverOp (cM N) X (actSeq n)).ι =
                (mapOverOp (cM N) X' (actSeq 1)).ι ≫
                  rightMappingSpacePostcompose (opV (cM N)) (opEdge ψ) ∧
              HasSimplicialHomotopyInverse γ
        let IsMorphismObject (M N : Cm _⦋0⦌) (Mor : Ca _⦋0⦌) (XMor : C _⦋0⦌)
            (eAMor : Edge XMor (cA Mor)) (eMMor : Edge XMor (cM M))
            (α : Edge XMor (cM N)) : Prop :=
          overLM XMor (lmSeq 1) ∧
          edgeOverLM eAMor (ρSeqA 1 0) ∧ cocartLM eAMor ∧
          edgeOverLM eMMor (ρSeqM 1) ∧ cocartLM eMMor ∧
          edgeOverLM α (actSeq 1) ∧
          ∀ (c : Ca _⦋0⦌) (Xc : C _⦋0⦌) (eAc : Edge Xc (cA c)) (eMc : Edge Xc (cM M))
            (heMc : edgeOverLM eMc (ρSeqM 1)),
            overLM Xc (lmSeq 1) →
            edgeOverLM eAc (ρSeqA 1 0) → cocartLM eAc → cocartLM eMc →
            ∃ (π : (mapOverLM Xc XMor (𝟙 (lmSeq 1)) : SSet.{u}) ⟶
                (mapOverLM Xc (cA Mor) (ρSeqA 1 0) : SSet.{u}) ⊗
                  (mapOverLM Xc (cM M) (ρSeqM 1) : SSet.{u}))
              (σ : (mapOverLM Xc (cA Mor) (ρSeqA 1 0) : SSet.{u}) ⊗
                  (mapOverLM Xc (cM M) (ρSeqM 1) : SSet.{u}) ⟶
                (mapOverLM Xc XMor (𝟙 (lmSeq 1)) : SSet.{u}))
              (postα : (mapOverLM Xc XMor (𝟙 (lmSeq 1)) : SSet.{u}) ⟶
                (mapOverLM Xc (cM N) (actSeq 1) : SSet.{u})),
              π ≫ fst _ _ ≫ (mapOverLM Xc (cA Mor) (ρSeqA 1 0)).ι =
                (mapOverLM Xc XMor (𝟙 (lmSeq 1))).ι ≫ rightMappingSpacePostcompose Xc eAMor ∧
              π ≫ snd _ _ ≫ (mapOverLM Xc (cM M) (ρSeqM 1)).ι =
                (mapOverLM Xc XMor (𝟙 (lmSeq 1))).ι ≫ rightMappingSpacePostcompose Xc eMMor ∧
              IsHomotopyInverse π σ ∧
              postα ≫ (mapOverLM Xc (cM N) (actSeq 1)).ι =
                (mapOverLM Xc XMor (𝟙 (lmSeq 1))).ι ≫ rightMappingSpacePostcompose Xc α ∧
              HasSimplicialHomotopyInverse
                (lift (𝟙 _) (SSet.const (mkVertex eMc heMc)) ≫ σ ≫ postα)
        let IsExponentialObject (c : Ca _⦋0⦌) (N Exp : Cm _⦋0⦌) (XExp : C _⦋0⦌)
            (eAExp : Edge XExp (cA c)) (eMExp : Edge XExp (cM Exp))
            (β : Edge XExp (cM N)) : Prop :=
          overLM XExp (lmSeq 1) ∧
          edgeOverLM eAExp (ρSeqA 1 0) ∧ cocartLM eAExp ∧
          edgeOverLM eMExp (ρSeqM 1) ∧ cocartLM eMExp ∧
          edgeOverLM β (actSeq 1) ∧
          ∀ (c' : Ca _⦋0⦌) (M : Cm _⦋0⦌) (Y₂ : C _⦋0⦌)
            (e₂c : Edge Y₂ (cA c)) (he₂c : edgeOverLM e₂c (ρSeqA 2 0))
            (e₂c' : Edge Y₂ (cA c')) (e₂M : Edge Y₂ (cM M)),
            overLM Y₂ (lmSeq 2) → cocartLM e₂c →
            edgeOverLM e₂c' (ρSeqA 2 1) → cocartLM e₂c' →
            edgeOverLM e₂M (ρSeqM 2) → cocartLM e₂M →
            ∃ (π : (mapOverLM Y₂ XExp idActR : SSet.{u}) ⟶
                (mapOverLM Y₂ (cA c) (ρSeqA 2 0) : SSet.{u}) ⊗
                  (mapOverLM Y₂ (cM Exp) (dropFirst ≫ actSeq 1) : SSet.{u}))
              (σ : (mapOverLM Y₂ (cA c) (ρSeqA 2 0) : SSet.{u}) ⊗
                  (mapOverLM Y₂ (cM Exp) (dropFirst ≫ actSeq 1) : SSet.{u}) ⟶
                (mapOverLM Y₂ XExp idActR : SSet.{u}))
              (postβ : (mapOverLM Y₂ XExp idActR : SSet.{u}) ⟶
                (mapOverLM Y₂ (cM N) (actSeq 2) : SSet.{u})),
              π ≫ fst _ _ ≫ (mapOverLM Y₂ (cA c) (ρSeqA 2 0)).ι =
                (mapOverLM Y₂ XExp idActR).ι ≫ rightMappingSpacePostcompose Y₂ eAExp ∧
              π ≫ snd _ _ ≫ (mapOverLM Y₂ (cM Exp) (dropFirst ≫ actSeq 1)).ι =
                (mapOverLM Y₂ XExp idActR).ι ≫ rightMappingSpacePostcompose Y₂ eMExp ∧
              IsHomotopyInverse π σ ∧
              postβ ≫ (mapOverLM Y₂ (cM N) (actSeq 2)).ι =
                (mapOverLM Y₂ XExp idActR).ι ≫ rightMappingSpacePostcompose Y₂ β ∧
              HasSimplicialHomotopyInverse
                (lift (SSet.const (mkVertex e₂c he₂c)) (𝟙 _) ≫ σ ≫ postβ)
        let IsUnaryExponentialObject (c : Ca _⦋0⦌) (N Exp : Cm _⦋0⦌) (XExp : C _⦋0⦌)
            (eAExp : Edge XExp (cA c)) (eMExp : Edge XExp (cM Exp))
            (β : Edge XExp (cM N)) : Prop :=
          overLM XExp (lmSeq 1) ∧
          edgeOverLM eAExp (ρSeqA 1 0) ∧ cocartLM eAExp ∧
          edgeOverLM eMExp (ρSeqM 1) ∧ cocartLM eMExp ∧
          edgeOverLM β (actSeq 1) ∧
          ∀ (M : Cm _⦋0⦌) (XM : C _⦋0⦌)
            (eAM : Edge XM (cA c)) (heAM : edgeOverLM eAM (ρSeqA 1 0)) (eMM : Edge XM (cM M)),
            overLM XM (lmSeq 1) → cocartLM eAM →
            edgeOverLM eMM (ρSeqM 1) → cocartLM eMM →
            ∃ (π : (mapOverLM XM XExp (𝟙 (lmSeq 1)) : SSet.{u}) ⟶
                (mapOverLM XM (cA c) (ρSeqA 1 0) : SSet.{u}) ⊗
                  (mapOverLM XM (cM Exp) (ρSeqM 1) : SSet.{u}))
              (σ : (mapOverLM XM (cA c) (ρSeqA 1 0) : SSet.{u}) ⊗
                  (mapOverLM XM (cM Exp) (ρSeqM 1) : SSet.{u}) ⟶
                (mapOverLM XM XExp (𝟙 (lmSeq 1)) : SSet.{u}))
              (postβ : (mapOverLM XM XExp (𝟙 (lmSeq 1)) : SSet.{u}) ⟶
                (mapOverLM XM (cM N) (actSeq 1) : SSet.{u})),
              π ≫ fst _ _ ≫ (mapOverLM XM (cA c) (ρSeqA 1 0)).ι =
                (mapOverLM XM XExp (𝟙 (lmSeq 1))).ι ≫ rightMappingSpacePostcompose XM eAExp ∧
              π ≫ snd _ _ ≫ (mapOverLM XM (cM Exp) (ρSeqM 1)).ι =
                (mapOverLM XM XExp (𝟙 (lmSeq 1))).ι ≫ rightMappingSpacePostcompose XM eMExp ∧
              IsHomotopyInverse π σ ∧
              postβ ≫ (mapOverLM XM (cM N) (actSeq 1)).ι =
                (mapOverLM XM XExp (𝟙 (lmSeq 1))).ι ≫ rightMappingSpacePostcompose XM β ∧
              HasSimplicialHomotopyInverse
                (lift (SSet.const (mkVertex eAM heAM)) (𝟙 _) ≫ σ ≫ postβ)
        let IsEnriched : Prop :=
          ∀ M N : Cm _⦋0⦌, ∃ (Mor : Ca _⦋0⦌) (XMor : C _⦋0⦌)
            (eAMor : Edge XMor (cA Mor)) (eMMor : Edge XMor (cM M)) (α : Edge XMor (cM N)),
            IsMorphismObject M N Mor XMor eAMor eMMor α
        let IsCotensored : Prop :=
          ∀ (c : Ca _⦋0⦌) (N : Cm _⦋0⦌), ∃ (Exp : Cm _⦋0⦌) (XExp : C _⦋0⦌)
            (eAExp : Edge XExp (cA c)) (eMExp : Edge XExp (cM Exp)) (β : Edge XExp (cM N)),
            IsExponentialObject c N Exp XExp eAExp eMExp β
        let induced {S T : LMObj} (f : S ⟶ T) (F : fiberOf S ⟶ fiberOf T) : Prop :=
          ∃ H : fiberOf S ⊗ Δ[1] ⟶ C,
            ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
            H ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
            ∀ c : (fiberOf S) _⦋0⦌, IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ H)
        let isActionFunctor (T : Ca ⊗ Cm ⟶ Cm) : Prop :=
          ∃ (FA : fiberOf (lmSeq 1) ⟶ Ca) (FM : fiberOf (lmSeq 1) ⟶ Cm)
            (L : fiberOf (lmSeq 1) ⟶ Cm),
            induced (ρSeqA 1 0) FA ∧ induced (ρSeqM 1) FM ∧ induced (actSeq 1) L ∧
            AreHomotopic (lift FA FM ≫ T) L
        IsPseudoEnriched →
          (∀ (M N : Cm _⦋0⦌) (Mor₁ Mor₂ : Ca _⦋0⦌) (X₁ X₂ : C _⦋0⦌)
            (eA₁ : Edge X₁ (cA Mor₁)) (eM₁ : Edge X₁ (cM M)) (α₁ : Edge X₁ (cM N))
            (eA₂ : Edge X₂ (cA Mor₂)) (eM₂ : Edge X₂ (cM M)) (α₂ : Edge X₂ (cM N)),
            IsMorphismObject M N Mor₁ X₁ eA₁ eM₁ α₁ →
            IsMorphismObject M N Mor₂ X₂ eA₂ eM₂ α₂ →
            Nonempty (HomotopyCategory.mk Mor₁ ≅ HomotopyCategory.mk Mor₂)) ∧
          (∀ (c : Ca _⦋0⦌) (N Exp₁ Exp₂ : Cm _⦋0⦌) (X₁ X₂ : C _⦋0⦌)
            (eA₁ : Edge X₁ (cA c)) (eM₁ : Edge X₁ (cM Exp₁)) (β₁ : Edge X₁ (cM N))
            (eA₂ : Edge X₂ (cA c)) (eM₂ : Edge X₂ (cM Exp₂)) (β₂ : Edge X₂ (cM N)),
            IsExponentialObject c N Exp₁ X₁ eA₁ eM₁ β₁ →
            IsExponentialObject c N Exp₂ X₂ eA₂ eM₂ β₂ →
            Nonempty (HomotopyCategory.mk Exp₁ ≅ HomotopyCategory.mk Exp₂)) ∧
          (IsCocartesianFibration q →
            (∀ (c : Ca _⦋0⦌) (N Exp : Cm _⦋0⦌) (XExp : C _⦋0⦌)
              (eAExp : Edge XExp (cA c)) (eMExp : Edge XExp (cM Exp)) (β : Edge XExp (cM N)),
              IsExponentialObject c N Exp XExp eAExp eMExp β ↔
                IsUnaryExponentialObject c N Exp XExp eAExp eMExp β) ∧
            (∃ T : Ca ⊗ Cm ⟶ Cm, isActionFunctor T) ∧
            ∀ T : Ca ⊗ Cm ⟶ Cm, isActionFunctor T →
              (IsEnriched ↔
                ∀ M : Cm _⦋0⦌, ∃ G : Cm ⟶ Ca,
                  IsQuasicategoryLeftAdjoint (lift (𝟙 Ca) (SSet.const M) ≫ T) G) ∧
              (IsCotensored ↔
                ∀ c : Ca _⦋0⦌, ∃ G : Cm ⟶ Cm,
                  IsQuasicategoryLeftAdjoint (lift (SSet.const c) (𝟙 Cm) ≫ T) G))

end HASpec
