module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  evalAtVertex fullSubcategory nerveEdge overMappingSpace overMappingSpaceVertexEquiv
  simplicialRightCone simplicialRightConeDiagram)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 4.2.3.5 (p. 528). Let `q : X ⟶ LM^⊗` be a
coCartesian fibration of ∞-operads exhibiting `M = X_m` as left-tensored over
the monoidal ∞-category `C = X_a`, let `A ∈ Alg(C)` be an algebra object, and
let `evMA : LMod_A(M) ⟶ M` be the forgetful functor. Let `p : K ⟶ LMod_A(M)` be
a diagram whose underlying diagram `p₀ = p ≫ evMA : K ⟶ M` extends to a colimit
diagram `p₀Bar : K^▷ ⟶ M` such that for every object `c ∈ C`, the composite
`K^▷ —p₀Bar→ M —(c ⊗ •)→ M` is also a colimit diagram in `M`. Then:

1. The diagram `p` extends to a colimit diagram `pBar : K^▷ ⟶ LMod_A(M)`.
2. An arbitrary extension `pBar : K^▷ ⟶ LMod_A(M)` of `p` is a colimit diagram
   if and only if `pBar ≫ evMA : K^▷ ⟶ M` is a colimit diagram in `M`. -/
def leftModuleColimits : Prop :=
  let IsLinOrd {I : Type u} (r : I → I → Prop) : Prop :=
    (∀ a, r a a) ∧
    (∀ a b c, r a b → r b c → r a c) ∧
    (∀ a b, r a b → r b a → a = b) ∧
    (∀ a b, r a b ∨ r b a)
  let LinOrd (I : Type u) : Type u := { r : I → I → Prop // IsLinOrd r }
  let AssocObj : Type u := ULift.{u} ℕ
  let toFP (n : AssocObj) : FinitePointed.{u} := FinitePointed.obj n.down
  let fiber {M N : FinitePointed.{u}} (α : M ⟶ N) (j : ULift.{u} (Fin N.arity)) : Type u :=
    { i : ULift.{u} (Fin M.arity) // α.toFun (some i) = some j }
  let idLinOrd (n : AssocObj) (j : ULift.{u} (Fin (toFP n).arity)) :
      LinOrd (fiber (𝟙 (toFP n)) j) :=
    ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial, fun a b _ _ ↦ by
      apply Subtype.ext
      exact Option.some.inj (a.2.trans b.2.symm), fun _ _ ↦ Or.inl trivial⟩⟩
  let compLinOrd {S T U : AssocObj} (α : toFP S ⟶ toFP T) (β : toFP T ⟶ toFP U)
      (rα : ∀ j, LinOrd (fiber α j)) (rβ : ∀ k, LinOrd (fiber β k))
      (k : ULift.{u} (Fin (toFP U).arity)) : LinOrd (fiber (α ≫ β) k) :=
    let hasMid (a : fiber (α ≫ β) k) : ∃ j : fiber β k, α.toFun (some a.1) = some j.1 := by
      cases h : α.toFun (some a.1) with
      | none =>
        exfalso
        have h1 : β.toFun (α.toFun (some a.1)) = some k := a.2
        rw [h, β.map_point] at h1
        cases h1
      | some j =>
        refine ⟨⟨j, ?_⟩, rfl⟩
        have h1 : β.toFun (α.toFun (some a.1)) = some k := a.2
        rw [h] at h1
        exact h1
    ⟨fun a b ↦
      ∃ (ja jb : fiber β k) (ha : α.toFun (some a.1) = some ja.1)
        (hb : α.toFun (some b.1) = some jb.1),
        (rβ k).1 ja jb ∧
        ∀ h : ja = jb,
          (rα jb.1).1 ⟨a.1, ha.trans (congrArg (fun x ↦ some x.1) h)⟩ ⟨b.1, hb⟩,
      ⟨fun a ↦ by
        obtain ⟨ja, ha⟩ := hasMid a
        exact ⟨ja, ja, ha, ha, (rβ k).2.1 ja, fun _ ↦ (rα ja.1).2.1 ⟨a.1, ha⟩⟩,
       fun a b c hab hbc ↦ by
        obtain ⟨ja, jb, ha, hb, h1, h2⟩ := hab
        obtain ⟨jb', jc, hb', hc, h3, h4⟩ := hbc
        have hjb : jb = jb' := Subtype.ext (Option.some.inj (hb.symm.trans hb'))
        subst hjb
        refine ⟨ja, jc, ha, hc, (rβ k).2.2.1 ja jb jc h1 h3, fun hj ↦ ?_⟩
        subst hj
        have hjeq : ja = jb := (rβ k).2.2.2.1 ja jb h1 h3
        subst hjeq
        exact (rα ja.1).2.2.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ ⟨c.1, hc⟩ (h2 rfl) (h4 rfl),
       fun a b hab hba ↦ by
        obtain ⟨ja, jb, ha, hb, h1, h2⟩ := hab
        obtain ⟨jb', ja', hb', ha', h3, h4⟩ := hba
        have hja : ja = ja' := Subtype.ext (Option.some.inj (ha.symm.trans ha'))
        have hjb : jb = jb' := Subtype.ext (Option.some.inj (hb.symm.trans hb'))
        subst hja hjb
        have hjeq : ja = jb := (rβ k).2.2.2.1 ja jb h1 h3
        subst hjeq
        have heq := (rα ja.1).2.2.2.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ (h2 rfl) (h4 rfl)
        exact Subtype.ext (Subtype.mk.inj heq),
       fun a b ↦ by
        obtain ⟨ja, ha⟩ := hasMid a
        obtain ⟨jb, hb⟩ := hasMid b
        rcases (rβ k).2.2.2.2 ja jb with h1 | h1
        · by_cases hjeq : ja = jb
          · subst hjeq
            rcases (rα ja.1).2.2.2.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩ with h2 | h2
            · exact Or.inl ⟨ja, ja, ha, hb, h1, fun _ ↦ h2⟩
            · exact Or.inr ⟨ja, ja, hb, ha, h1, fun _ ↦ h2⟩
          · exact Or.inl ⟨ja, jb, ha, hb, h1, fun h ↦ absurd h hjeq⟩
        · by_cases hjeq : jb = ja
          · subst hjeq
            rcases (rα jb.1).2.2.2.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩ with h2 | h2
            · exact Or.inl ⟨jb, jb, ha, hb, h1, fun _ ↦ h2⟩
            · exact Or.inr ⟨jb, jb, hb, ha, h1, fun _ ↦ h2⟩
          · exact Or.inr ⟨jb, ja, hb, ha, h1, fun h ↦ absurd h hjeq⟩⟩⟩
  let assocCat : Category.{u} AssocObj :=
    { Hom S T := Σ α : toFP S ⟶ toFP T, ∀ j, LinOrd (fiber α j)
      id S := ⟨𝟙 (toFP S), idLinOrd S⟩
      comp f g := ⟨f.1 ≫ g.1, compLinOrd f.1 g.1 f.2 g.2⟩
      id_comp {S T} f := by
        cases f with | mk α rα =>
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext k
        apply Subtype.ext
        funext a b
        apply propext
        constructor
        · rintro ⟨ja, jb, ha, hb, h1, _⟩
          have hja : ja = a := Subtype.ext (Option.some.inj ha.symm)
          have hjb : jb = b := Subtype.ext (Option.some.inj hb.symm)
          rwa [← hja, ← hjb]
        · intro h
          exact ⟨a, b, rfl, rfl, h, fun _ ↦ trivial⟩
      comp_id {S T} f := by
        cases f with | mk α rα =>
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext k
        apply Subtype.ext
        funext a b
        apply propext
        constructor
        · rintro ⟨ja, jb, ha, hb, _, h2⟩
          have hja : ja = ⟨k, rfl⟩ := Subtype.ext (Option.some.inj ja.2)
          have hjb : jb = ⟨k, rfl⟩ := Subtype.ext (Option.some.inj jb.2)
          subst hja hjb
          exact h2 rfl
        · intro h
          exact ⟨⟨k, rfl⟩, ⟨k, rfl⟩, a.2, b.2, trivial, fun _ ↦ h⟩
      assoc {S T U V} f g h := by
        cases f with | mk α rα =>
        cases g with | mk β rβ =>
        cases h with | mk γ rγ =>
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext l
        apply Subtype.ext
        funext a b
        apply propext
        constructor
        · rintro ⟨ka, kb, hka, hkb, h1, h2⟩
          cases hja : α.toFun (some a.1) with
          | none =>
            exfalso
            have h' : β.toFun (α.toFun (some a.1)) = some ka.1 := hka
            rw [hja, β.map_point] at h'
            cases h'
          | some ja =>
            cases hjb : α.toFun (some b.1) with
            | none =>
              exfalso
              have h' : β.toFun (α.toFun (some b.1)) = some kb.1 := hkb
              rw [hjb, β.map_point] at h'
              cases h'
            | some jb =>
              have hja' : β.toFun (some ja) = some ka.1 := by
                have h' : β.toFun (α.toFun (some a.1)) = some ka.1 := hka
                rwa [hja] at h'
              have hjb' : β.toFun (some jb) = some kb.1 := by
                have h' : β.toFun (α.toFun (some b.1)) = some kb.1 := hkb
                rwa [hjb] at h'
              have hjaf : (β ≫ γ).toFun (some ja) = some l := by
                change γ.toFun (β.toFun (some ja)) = some l
                rw [hja', ka.2]
              have hjbf : (β ≫ γ).toFun (some jb) = some l := by
                change γ.toFun (β.toFun (some jb)) = some l
                rw [hjb', kb.2]
              refine ⟨⟨ja, hjaf⟩, ⟨jb, hjbf⟩, hja, hjb, ⟨ka, kb, hja', hjb', h1, fun hkeq ↦ ?_⟩,
                fun hjeq ↦ ?_⟩
              · subst hkeq
                obtain ⟨ja', jb', hja1, hjb1, h3, _⟩ := h2 rfl
                have e1 : ja' = ⟨ja, hja'⟩ := Subtype.ext (Option.some.inj (hja1.symm.trans hja))
                have e2 : jb' = ⟨jb, hjb'⟩ := Subtype.ext (Option.some.inj (hjb1.symm.trans hjb))
                rwa [← e1, ← e2]
              · have hjval : ja = jb := congrArg Subtype.val hjeq
                subst hjval
                have hkeq : ka = kb := Subtype.ext (Option.some.inj (hja'.symm.trans hjb'))
                subst hkeq
                obtain ⟨ja', jb', hja1, hjb1, _, h4⟩ := h2 rfl
                have e1 : ja' = ⟨ja, hja'⟩ := Subtype.ext (Option.some.inj (hja1.symm.trans hja))
                have e2 : jb' = ⟨ja, hjb'⟩ := Subtype.ext (Option.some.inj (hjb1.symm.trans hjb))
                subst e1 e2
                exact h4 rfl
        · rintro ⟨ja, jb, hja, hjb, ⟨ka, kb, hka, hkb, h1, h2⟩, h3⟩
          have hfa : (α ≫ β).toFun (some a.1) = some ka.1 := by
            change β.toFun (α.toFun (some a.1)) = some ka.1
            rw [hja, hka]
          have hfb : (α ≫ β).toFun (some b.1) = some kb.1 := by
            change β.toFun (α.toFun (some b.1)) = some kb.1
            rw [hjb, hkb]
          refine ⟨ka, kb, hfa, hfb, h1, fun hkeq ↦ ?_⟩
          subst hkeq
          refine ⟨⟨ja.1, hka⟩, ⟨jb.1, hkb⟩, hja, hjb, h2 rfl, fun hjeq ↦ ?_⟩
          have hjval : ja = jb := Subtype.ext (Subtype.mk.inj hjeq)
          subst hjval
          exact h3 rfl }
  let assocProj : AssocObj ⥤ FinitePointed.{u} :=
    { obj := toFP
      map f := f.1
      map_id _ := rfl
      map_comp _ _ := rfl }
  let LMObj : Type u := Σ n : AssocObj, Set (ULift.{u} (Fin n.down))
  let lmCat : Category.{u} LMObj :=
    { Hom X Y :=
        { f : X.1 ⟶ Y.1 //
          (∀ i ∈ X.2, ∀ j, f.1.toFun (some i) = some j → j ∈ Y.2) ∧
          (∀ j ∈ Y.2, (∃! i : fiber f.1 j, i.1 ∈ X.2) ∧
            ∀ i : fiber f.1 j, i.1 ∈ X.2 → ∀ x : fiber f.1 j, (f.2 j).1 x i) }
      id X :=
        ⟨𝟙 X.1,
          ⟨fun i hi j hj ↦ by cases hj; exact hi,
           fun j hj ↦
            ⟨⟨⟨j, rfl⟩, hj, fun x _ ↦ Subtype.ext (Option.some.inj x.2)⟩,
             fun _ _ _ ↦ trivial⟩⟩⟩
      comp {X Y Z} f g :=
        ⟨f.1 ≫ g.1,
          ⟨fun i hi k hk ↦ by
            cases hj : f.1.1.toFun (some i) with
            | none =>
              exfalso
              have h1 : g.1.1.toFun (f.1.1.toFun (some i)) = some k := hk
              rw [hj, g.1.1.map_point] at h1
              cases h1
            | some j =>
              have hj' : g.1.1.toFun (some j) = some k := by
                have h1 : g.1.1.toFun (f.1.1.toFun (some i)) = some k := hk
                rwa [hj] at h1
              exact g.2.1 j (f.2.1 i hi j hj) k hj',
           fun k hk ↦ by
            obtain ⟨⟨j, hjY, hjUniq⟩, hjMax⟩ := g.2.2 k hk
            obtain ⟨⟨i, hiX, hiUniq⟩, hiMax⟩ := f.2.2 j.1 hjY
            have hif : (f.1.1 ≫ g.1.1).toFun (some i.1) = some k := by
              change g.1.1.toFun (f.1.1.toFun (some i.1)) = some k
              rw [i.2, j.2]
            refine ⟨⟨⟨i.1, hif⟩, hiX, fun i' hi' ↦ ?_⟩, fun i0 hi0 x ↦ ?_⟩
            · cases hj' : f.1.1.toFun (some i'.1) with
              | none =>
                exfalso
                have h1 : g.1.1.toFun (f.1.1.toFun (some i'.1)) = some k := i'.2
                rw [hj', g.1.1.map_point] at h1
                cases h1
              | some j' =>
                have hgj' : g.1.1.toFun (some j') = some k := by
                  have h1 : g.1.1.toFun (f.1.1.toFun (some i'.1)) = some k := i'.2
                  rwa [hj'] at h1
                have hj'Y : j' ∈ Y.2 := f.2.1 i'.1 hi' j' hj'
                have hjeq : (⟨j', hgj'⟩ : fiber g.1.1 k) = j := hjUniq ⟨j', hgj'⟩ hj'Y
                have hjval : j' = j.1 := congrArg (fun x : fiber g.1.1 k ↦ x.1) hjeq
                subst hjval
                have hieq : (⟨i'.1, hj'⟩ : fiber f.1.1 j.1) = i := hiUniq ⟨i'.1, hj'⟩ hi'
                exact Subtype.ext (congrArg (fun x : fiber f.1.1 j.1 ↦ x.1) hieq)
            · have hi0eq : i0 = ⟨i.1, hif⟩ := by
                cases hj' : f.1.1.toFun (some i0.1) with
                | none =>
                  exfalso
                  have h1 : g.1.1.toFun (f.1.1.toFun (some i0.1)) = some k := i0.2
                  rw [hj', g.1.1.map_point] at h1
                  cases h1
                | some j' =>
                  have hgj' : g.1.1.toFun (some j') = some k := by
                    have h1 : g.1.1.toFun (f.1.1.toFun (some i0.1)) = some k := i0.2
                    rwa [hj'] at h1
                  have hjeq : (⟨j', hgj'⟩ : fiber g.1.1 k) = j :=
                    hjUniq ⟨j', hgj'⟩ (f.2.1 i0.1 hi0 j' hj')
                  have hjval : j' = j.1 := congrArg (fun x : fiber g.1.1 k ↦ x.1) hjeq
                  subst hjval
                  have hieq : (⟨i0.1, hj'⟩ : fiber f.1.1 j.1) = i := hiUniq ⟨i0.1, hj'⟩ hi0
                  exact Subtype.ext (congrArg (fun x : fiber f.1.1 j.1 ↦ x.1) hieq)
              subst hi0eq
              cases hxj : f.1.1.toFun (some x.1) with
              | none =>
                exfalso
                have h1 : g.1.1.toFun (f.1.1.toFun (some x.1)) = some k := x.2
                rw [hxj, g.1.1.map_point] at h1
                cases h1
              | some jx =>
                have hgjx : g.1.1.toFun (some jx) = some k := by
                  have h1 : g.1.1.toFun (f.1.1.toFun (some x.1)) = some k := x.2
                  rwa [hxj] at h1
                refine ⟨⟨jx, hgjx⟩, j, hxj, i.2, hjMax j hjY ⟨jx, hgjx⟩, fun hjeq ↦ ?_⟩
                have hjval : jx = j.1 := congrArg Subtype.val hjeq
                subst hjval
                exact hiMax i hiX ⟨x.1, hxj⟩⟩⟩
      id_comp f := Subtype.ext (Category.id_comp f.1)
      comp_id f := Subtype.ext (Category.comp_id f.1)
      assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let lmToAssoc : LMObj ⥤ AssocObj :=
    { obj X := X.1
      map f := f.1
      map_id _ := rfl
      map_comp _ _ := rfl }
  let assocToLM : AssocObj ⥤ LMObj :=
    { obj n := ⟨n, ∅⟩
      map f := ⟨f, ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  let AssocNerve : SSet.{u} := nerve AssocObj
  let LMNerve : SSet.{u} := nerve LMObj
  let lmMap : LMNerve ⟶ FinitePointed.nerve.{u} := nerveMap (lmToAssoc ⋙ assocProj)
  let assocInc : AssocNerve ⟶ LMNerve := nerveMap assocToLM
  let objA : LMObj := ⟨⟨1⟩, ∅⟩
  let objM : LMObj := ⟨⟨1⟩, Set.univ⟩
  let objAM : LMObj := ⟨⟨2⟩, {ULift.up (1 : Fin 2)}⟩
  let f0 : toFP ⟨2⟩ ⟶ toFP ⟨1⟩ :=
    ⟨fun x ↦
      match x with
      | some ⟨⟨0, _⟩⟩ => some ⟨0⟩
      | _ => none, rfl⟩
  let f1 : toFP ⟨2⟩ ⟶ toFP ⟨1⟩ :=
    ⟨fun x ↦
      match x with
      | some ⟨⟨1, _⟩⟩ => some ⟨0⟩
      | _ => none, rfl⟩
  let fAct : toFP ⟨2⟩ ⟶ toFP ⟨1⟩ := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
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
      { obj n := {s | ∀ w : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map w.op s)) f}
        map g s hs w := by simpa using hs (w ≫ g.unop) }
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
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (Fun α p).Subcomplex :=
    fullSubcategory (Fun α p) fun F ↦
      isOperadMap (α ≫ r) (p ≫ r) (map (HomotopyCategory.objEquiv F))
  let iOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (AlgOver r α p : SSet.{u}) ⟶ (ihom P).obj X :=
    (AlgOver r α p).ι ≫ pullback.fst _ _
  ∀ (X K : SSet.{u}) [X.Quasicategory] (q : X ⟶ LMNerve),
    isOperadCocartesianFibration lmMap q →
    let ptA : (Δ[0] : SSet.{u}) ⟶ LMNerve := SSet.const (ComposableArrows.mk₀ objA)
    let ptM : (Δ[0] : SSet.{u}) ⟶ LMNerve := SSet.const (ComposableArrows.mk₀ objM)
    let ptAM : (Δ[0] : SSet.{u}) ⟶ LMNerve := SSet.const (ComposableArrows.mk₀ objAM)
    let C := pullback q ptA
    let M := pullback q ptM
    let XAM := pullback q ptAM
    let induced (p0 p1 : (Δ[0] : SSet.{u}) ⟶ LMNerve) (e : (Δ[1] : SSet.{u}) ⟶ LMNerve)
        (F : pullback q p0 ⟶ pullback q p1) : Prop :=
      ∃ H : pullback q p0 ⊗ (Δ[1] : SSet.{u}) ⟶ X,
        SSet.ι₀ ≫ H = pullback.fst q p0 ∧
        SSet.ι₁ ≫ H = F ≫ pullback.fst q p1 ∧
        H ≫ q = CartesianMonoidalCategory.snd _ _ ≫ e ∧
        ∀ w : (pullback q p0) _⦋0⦌,
          IsCocartesianEdge q
            (CartesianMonoidalCategory.lift (SSet.const w) (𝟙 (Δ[1] : SSet.{u})) ≫ H)
    let isAction (T : C ⊗ M ⟶ M) : Prop :=
      ∃ (ρA : objAM ⟶ objA) (ρM : objAM ⟶ objM) (actAM : objAM ⟶ objM),
        ρA.1.1 = f0 ∧ ρM.1.1 = f1 ∧ actAM.1.1 = fAct ∧
        ∃ (FA : XAM ⟶ C) (FM : XAM ⟶ M) (L : XAM ⟶ M),
          induced ptAM ptA (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ρA)) FA ∧
          induced ptAM ptM (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ρM)) FM ∧
          induced ptAM ptM (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ actAM)) L ∧
          AreHomotopic (CartesianMonoidalCategory.lift FA FM ≫ T) L
    let LMod : SSet.{u} := (AlgOver lmMap (𝟙 LMNerve) q : SSet.{u})
    let AlgC : SSet.{u} := (AlgOver lmMap assocInc q : SSet.{u})
    ∃ (θ : LMod ⟶ AlgC) (evM : LMod ⟶ M),
      θ ≫ iOver lmMap assocInc q = iOver lmMap (𝟙 LMNerve) q ≫ (pre assocInc).app X ∧
      evM ≫ pullback.fst q ptM =
        iOver lmMap (𝟙 LMNerve) q ≫ evalAtVertex (ComposableArrows.mk₀ objM) X ∧
      ∀ A : AlgC _⦋0⦌,
        let LModA := pullback θ (SSet.const A : (Δ[0] : SSet.{u}) ⟶ AlgC)
        let evMA : LModA ⟶ M := pullback.fst θ (SSet.const A) ≫ evM
        ∀ p : K ⟶ LModA,
          (∃ p₀Bar : simplicialRightCone K ⟶ M,
            simplicialRightConeDiagram.app K ≫ p₀Bar = p ≫ evMA ∧
            IsColimitDiagram p₀Bar ∧
            ∃ T : C ⊗ M ⟶ M, isAction T ∧ ∀ c : C _⦋0⦌,
              IsColimitDiagram
                (p₀Bar ≫ CartesianMonoidalCategory.lift (SSet.const c) (𝟙 M) ≫ T)) →
          (∃ pBar : simplicialRightCone K ⟶ LModA,
            simplicialRightConeDiagram.app K ≫ pBar = p ∧ IsColimitDiagram pBar) ∧
          ∀ pBar : simplicialRightCone K ⟶ LModA,
            simplicialRightConeDiagram.app K ≫ pBar = p →
            (IsColimitDiagram pBar ↔ IsColimitDiagram (pBar ≫ evMA))

end HASpec
