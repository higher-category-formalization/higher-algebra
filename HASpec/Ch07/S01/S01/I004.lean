module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration
  IsPullbackSquare IsPushoutSquare evalAtVertex fullSubcategory nerveEdge overMappingSpace
  overMappingSpaceVertexEquiv squareShapeVertex)
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge squareTopEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsPointed IsZero
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 7.1.1.4 (September 2017, p. 1200). Let `C` be a monoidal
∞-category with a left action on an ∞-category `M`. Assume that `M` is stable, and let
`R ∈ Alg(C)` be an algebra object such that the functor `M ↦ R ⊗ M` is exact. Then:
* `LMod_R(M)` is a stable ∞-category;
* for every stable ∞-category `N`, a functor `F : N ⟶ LMod_R(M)` is exact if and only if
  the composite `N ⟶ LMod_R(M) ⟶ M` is exact;
* in particular, the forgetful functor `LMod_R(M) ⟶ M` is exact.

The monoidal structure on `C` and its left action on `M` are exhibited by a coCartesian
fibration of ∞-operads `p : X ⟶ LM⊗` (Definition 4.2.1.19), where `LM⊗` is the nerve of
the category of operators of Notation 4.2.1.6 and Definition 4.2.1.7. Its objects are pairs
`(⟨n⟩, S)` with `S ⊆ ⟨n⟩°`; `a = (⟨1⟩, ∅)` and `m = (⟨1⟩, {0})` give the fibers `C` and `M`.
`Assoc⊗ ↪ LM⊗` is the full subcategory on objects `(⟨n⟩, ∅)` (Remark 4.2.1.10), so
`LMod(M) = Alg_{/LM⊗}(X)` and `Alg(C) = Alg_{Assoc⊗/LM⊗}(X)` (Definition 4.2.1.13).

The restriction map `θ : LMod(M) ⟶ Alg(C)` and evaluation `evM : LMod(M) ⟶ M` at `m` are
characterized by their composites with the canonical inclusions into `Fun(Assoc⊗, X)` and `X`,
which are monomorphisms; their existence is asserted as part of the statement. For `R ∈ Alg(C)`,
`LMod_R(M)` is the strict fiber of `θ` over `R`, and the forgetful functor `forget : LMod_R(M) ⟶ M`
is the restriction of `evM`.

The action functor `⊗ : C × M ⟶ M` is characterized up to homotopy by coCartesian transport
along the inert projections `(a, m) → a`, `(a, m) → m` and the active multiplication
`(a, m) → m` in `LM⊗`. `Stable` and `Exact` match Definitions 1.1.1.9 and 1.1.4.1. -/
def leftModulesStable : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isFiberwiseOrder {M N : FinitePointed.{u}} (α : M ⟶ N)
      (le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop) : Prop :=
    (∀ a b, le a b → ∃ j, α.toFun (some a) = some j ∧ α.toFun (some b) = some j) ∧
    (∀ a j, α.toFun (some a) = some j → le a a) ∧
    (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b → le b a → a = b) ∧
    ∀ a b j, α.toFun (some a) = some j → α.toFun (some b) = some j → le a b ∨ le b a
  let LMObj : Type u := Σ N : FinitePointed.{u}, ULift.{u} (Fin N.arity) → Prop
  let LMHom (A B : LMObj) : Type u :=
    { f : (A.1 ⟶ B.1) × (ULift.{u} (Fin A.1.arity) → ULift.{u} (Fin A.1.arity) → Prop) //
      isFiberwiseOrder f.1 f.2 ∧
      (∀ a, A.2 a → ∀ j, f.1.toFun (some a) = some j → B.2 j) ∧
      ∀ j, B.2 j →
        (∃! a, f.1.toFun (some a) = some j ∧ A.2 a) ∧
        ∀ a b, f.1.toFun (some a) = some j → f.1.toFun (some b) = some j → A.2 b → f.2 a b }
  let lmId (A : LMObj) : LMHom A A :=
    ⟨(𝟙 A.1, fun a b ↦ a = b),
      ⟨fun a _ h ↦ ⟨a, rfl, h ▸ rfl⟩, fun _ _ _ ↦ rfl, fun _ _ _ h h' ↦ h.trans h',
        fun _ _ h _ ↦ h, fun _ _ _ ha hb ↦ .inl (Option.some.inj (ha.trans hb.symm))⟩,
      fun _ ha _ hj ↦ Option.some.inj hj ▸ ha,
      fun j hj ↦ ⟨⟨j, ⟨rfl, hj⟩, fun _ h ↦ Option.some.inj h.1⟩,
        fun _ _ ha hb _ ↦ Option.some.inj (ha.trans hb.symm)⟩⟩
  let lmComp {A B C : LMObj} (f : LMHom A B) (g : LMHom B C) : LMHom A C :=
    ⟨(f.1.1 ≫ g.1.1, fun a b ↦ ∃ i j, f.1.1.toFun (some a) = some i ∧
      f.1.1.toFun (some b) = some j ∧ g.1.2 i j ∧ (i = j → f.1.2 a b)),
      by
        have lift (a k) (h : g.1.1.toFun (f.1.1.toFun (some a)) = some k) :
            ∃ i, f.1.1.toFun (some a) = some i ∧ g.1.1.toFun (some i) = some k := by
          cases hx : f.1.1.toFun (some a) with
          | none =>
            rw [hx] at h
            exact absurd (h.symm.trans g.1.1.map_point) (Option.some_ne_none k)
          | some i => exact ⟨i, rfl, hx ▸ h⟩
        obtain ⟨⟨hf1, hf2, hf3, hf4, hf5⟩, hfm1, hfm2⟩ := f.2
        obtain ⟨⟨hg1, hg2, hg3, hg4, hg5⟩, hgm1, hgm2⟩ := g.2
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rintro a b ⟨i, j, hi, hj, h, -⟩
          obtain ⟨k, hk, hk'⟩ := hg1 i j h
          exact ⟨k, (congrArg g.1.1.toFun hi).trans hk, (congrArg g.1.1.toFun hj).trans hk'⟩
        · intro a k h
          obtain ⟨i, hi, hk⟩ := lift a k h
          exact ⟨i, i, hi, hi, hg2 i k hk, fun _ ↦ hf2 a i hi⟩
        · rintro a b c ⟨i, j, hi, hj, h, h'⟩ ⟨j', l, hj', hl, k, k'⟩
          obtain rfl := Option.some.inj (hj.symm.trans hj')
          refine ⟨i, l, hi, hl, hg3 i j l h k, fun e ↦ ?_⟩
          subst e
          obtain rfl := hg4 _ _ h k
          exact hf3 a b c (h' rfl) (k' rfl)
        · rintro a b ⟨i, j, hi, hj, h, h'⟩ ⟨j', i', hj', hi', k, k'⟩
          obtain rfl := Option.some.inj (hj.symm.trans hj')
          obtain rfl := Option.some.inj (hi.symm.trans hi')
          obtain rfl := hg4 _ _ h k
          exact hf4 a b (h' rfl) (k' rfl)
        · intro a b k ha hb
          obtain ⟨i, hi, hk⟩ := lift a k ha
          obtain ⟨j, hj, hk'⟩ := lift b k hb
          by_cases e : i = j
          · subst e
            exact (hf5 a b i hi hj).imp (fun h ↦ ⟨i, i, hi, hj, hg2 i k hk, fun _ ↦ h⟩)
              fun h ↦ ⟨i, i, hj, hi, hg2 i k hk, fun _ ↦ h⟩
          · exact (hg5 i j k hk hk').imp (fun h ↦ ⟨i, j, hi, hj, h, fun h' ↦ (e h').elim⟩)
              fun h ↦ ⟨j, i, hj, hi, h, fun h' ↦ (e h'.symm).elim⟩
        · intro a ha k hk
          obtain ⟨i, hi, hgk⟩ := lift a k hk
          exact hgm1 i (hfm1 a ha i hi) k hgk
        · intro k hk
          obtain ⟨⟨i0, ⟨hgi0, hBi0⟩, hi0u⟩, hgmax⟩ := hgm2 k hk
          obtain ⟨⟨a0, ⟨hfa0, hAa0⟩, ha0u⟩, hfmax⟩ := hfm2 i0 hBi0
          refine ⟨⟨a0, ⟨(congrArg g.1.1.toFun hfa0).trans hgi0, hAa0⟩, ?_⟩, ?_⟩
          · rintro a ⟨hga, hAa⟩
            obtain ⟨i, hfi, hgi⟩ := lift a k hga
            have hi : i = i0 := hi0u i ⟨hgi, hfm1 a hAa i hfi⟩
            subst hi
            exact ha0u a ⟨hfi, hAa⟩
          · intro a b ha hb hAb
            obtain ⟨i, hfi, hgi⟩ := lift a k ha
            obtain ⟨j, hfj, hgj⟩ := lift b k hb
            have hBj : B.2 j := hfm1 b hAb j hfj
            refine ⟨i, j, hfi, hfj, hgmax i j hgi hgj hBj, fun e ↦ ?_⟩
            subst e
            have hi0 : i = i0 := hi0u i ⟨hgj, hBj⟩
            subst hi0
            exact hfmax a b hfi hfj hAb⟩
  letI LMCat : SmallCategory LMObj :=
    { Hom := LMHom
      id := lmId
      comp := lmComp
      id_comp := by
        intro A B f
        refine Subtype.ext (Prod.ext (Category.id_comp f.1.1) ?_)
        funext a b
        exact propext ⟨fun ⟨_, _, hi, hj, h, _⟩ ↦ Option.some.inj hi ▸ Option.some.inj hj ▸ h,
          fun h ↦ ⟨a, b, rfl, rfl, h, fun e ↦ e⟩⟩
      comp_id := by
        intro A B f
        refine Subtype.ext (Prod.ext (Category.comp_id f.1.1) ?_)
        funext a b
        exact propext ⟨fun ⟨_, _, _, _, h, h'⟩ ↦ h' h, fun h ↦ by
          obtain ⟨j, ha, hb⟩ := f.2.1.1 a b h
          exact ⟨j, j, ha, hb, rfl, fun _ ↦ h⟩⟩
      assoc := by
        intro A B C D f g h
        refine Subtype.ext (Prod.ext (Category.assoc f.1.1 g.1.1 h.1.1) ?_)
        funext a b
        refine propext ⟨?_, ?_⟩
        · rintro ⟨k, l, hk, hl, hh, h'⟩
          have lift (x m) (hx : g.1.1.toFun (f.1.1.toFun (some x)) = some m) :
              ∃ i, f.1.1.toFun (some x) = some i ∧ g.1.1.toFun (some i) = some m := by
            cases hfx : f.1.1.toFun (some x) with
            | none =>
              rw [hfx] at hx
              exact absurd (hx.symm.trans g.1.1.map_point) (Option.some_ne_none m)
            | some i => exact ⟨i, rfl, hfx ▸ hx⟩
          obtain ⟨i, hi, hgi⟩ := lift a k hk
          obtain ⟨j, hj, hgj⟩ := lift b l hl
          have key (e : k = l) : g.1.2 i j ∧ (i = j → f.1.2 a b) := by
            obtain ⟨i', j', hi', hj', H⟩ := h' e
            obtain rfl := Option.some.inj (hi.symm.trans hi')
            obtain rfl := Option.some.inj (hj.symm.trans hj')
            exact H
          refine ⟨i, j, hi, hj, ⟨k, l, hgi, hgj, hh, fun e ↦ (key e).1⟩, fun e ↦ ?_⟩
          subst e
          exact (key (Option.some.inj (hgi.symm.trans hgj))).2 rfl
        · rintro ⟨i, j, hi, hj, ⟨k, l, hk, hl, hh, h'⟩, h''⟩
          exact ⟨k, l, (congrArg g.1.1.toFun hi).trans hk, (congrArg g.1.1.toFun hj).trans hl, hh,
            fun e ↦ ⟨i, j, hi, hj, h' e, h''⟩⟩ }
  let lmProj : LMObj ⥤ FinitePointed.{u} :=
    { obj := fun A ↦ A.1
      map := fun f ↦ f.1.1 }
  let LMNerve : SSet.{u} := nerve LMObj
  let lmMap : LMNerve ⟶ FinitePointed.nerve.{u} := nerveMap lmProj
  let objA : LMObj := ⟨FinitePointed.obj 1, fun _ ↦ False⟩
  let objM : LMObj := ⟨FinitePointed.obj 1, fun _ ↦ True⟩
  let objAM : LMObj := ⟨FinitePointed.obj 2, fun i ↦ i.down = ⟨1, by decide⟩⟩
  let ρA : objAM ⟶ objA :=
    ⟨(ρ (FinitePointed.obj 2) ⟨⟨0, by decide⟩⟩,
      fun a b ↦ a = b ∧ a = ⟨⟨0, by decide⟩⟩),
      ⟨⟨fun a b h ↦ ⟨⟨⟨0, by decide⟩⟩, by simp [ρ, h.2], by simp [ρ, ← h.1, h.2]⟩,
        (fun a j hj ↦ by
          by_cases ha : a = ⟨⟨0, by decide⟩⟩
          · exact ⟨rfl, ha⟩
          · simp only [ρ, Option.some.injEq, ha, ↓reduceIte] at hj
            cases hj),
        fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, h.2⟩,
        fun _ _ h _ ↦ h.1,
        (fun a b j ha hb ↦ by
          by_cases ha0 : a = ⟨⟨0, by decide⟩⟩
          · by_cases hb0 : b = ⟨⟨0, by decide⟩⟩
            · exact .inl ⟨ha0.trans hb0.symm, ha0⟩
            · simp only [ρ, Option.some.injEq, hb0, ↓reduceIte] at hb
              cases hb
          · simp only [ρ, Option.some.injEq, ha0, ↓reduceIte] at ha
            cases ha)⟩,
       (fun a ha j hj ↦ by
         have hne : a ≠ ⟨⟨0, by decide⟩⟩ := fun h ↦ by
           have : (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ := ha.symm.trans (congrArg ULift.down h)
           exact absurd this (by decide)
         simp only [ρ, Option.some.injEq, hne, ↓reduceIte] at hj
         cases hj),
       fun _ hj ↦ False.elim hj⟩⟩
  let ρM : objAM ⟶ objM :=
    ⟨(ρ (FinitePointed.obj 2) ⟨⟨1, by decide⟩⟩,
      fun a b ↦ a = b ∧ a = ⟨⟨1, by decide⟩⟩),
      ⟨⟨fun a b h ↦ ⟨⟨⟨0, by decide⟩⟩, by simp [ρ, h.2], by simp [ρ, ← h.1, h.2]⟩,
        (fun a j hj ↦ by
          by_cases ha : a = ⟨⟨1, by decide⟩⟩
          · exact ⟨rfl, ha⟩
          · simp only [ρ, Option.some.injEq, ha, ↓reduceIte] at hj
            cases hj),
        fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, h.2⟩,
        fun _ _ h _ ↦ h.1,
        (fun a b j ha hb ↦ by
          by_cases ha1 : a = ⟨⟨1, by decide⟩⟩
          · by_cases hb1 : b = ⟨⟨1, by decide⟩⟩
            · exact .inl ⟨ha1.trans hb1.symm, ha1⟩
            · simp only [ρ, Option.some.injEq, hb1, ↓reduceIte] at hb
              cases hb
          · simp only [ρ, Option.some.injEq, ha1, ↓reduceIte] at ha
            cases ha)⟩,
       fun _ _ _ _ ↦ trivial,
       (fun j _ ↦ by
         have hj : j = ⟨⟨0, by decide⟩⟩ := by
           rcases j with ⟨⟨val, hlt⟩⟩
           have : val = 0 := Nat.lt_one_iff.mp hlt
           subst this
           rfl
         subst hj
         refine ⟨⟨⟨⟨1, by decide⟩⟩, ⟨by simp [ρ], rfl⟩, ?_⟩, ?_⟩
         · rintro a ⟨_, ha⟩
           exact ULift.ext ha
         · intro a b ha hb hAb
           have ha1 : a = ⟨⟨1, by decide⟩⟩ := by
             by_contra h
             simp only [ρ, Option.some.injEq, h, ↓reduceIte] at ha
             cases ha
           exact ⟨ha1.trans (ULift.ext hAb).symm, ha1⟩)⟩⟩
  let μ : objAM ⟶ objM :=
    ⟨(⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩, fun a b ↦ a.down.val ≤ b.down.val),
      ⟨⟨fun _ _ _ ↦ ⟨⟨⟨0, by decide⟩⟩, rfl, rfl⟩,
        fun _ _ _ ↦ Nat.le_refl _,
        fun _ _ _ h h' ↦ Nat.le_trans h h',
        fun a b h h' ↦ ULift.ext (Fin.ext (Nat.le_antisymm h h')),
        fun a b _ _ _ ↦ Nat.le_total a.down.val b.down.val⟩,
       fun _ _ _ _ ↦ trivial,
       fun j _ ↦ by
         have hj : j = ⟨⟨0, by decide⟩⟩ := by
           rcases j with ⟨⟨val, hlt⟩⟩
           have : val = 0 := Nat.lt_one_iff.mp hlt
           subst this
           rfl
         subst hj
         refine ⟨⟨⟨⟨1, by decide⟩⟩, ⟨rfl, rfl⟩, ?_⟩, ?_⟩
         · rintro a ⟨_, ha⟩
           exact ULift.ext ha
         · intro a b _ _ hAb
           dsimp only
           rw [hAb]
           exact Nat.lt_succ_iff.mp a.down.isLt⟩⟩
  let AssocNerve : LMNerve.Subcomplex :=
    fullSubcategory LMNerve fun x ↦ ∀ i, ¬ ((HomotopyCategory.objEquiv x).obj 0).2 i
  let vertexAInAssoc : (AssocNerve : SSet.{u}) _⦋0⦌ :=
    ⟨ComposableArrows.mk₀ objA, fun v ↦ by
      have hv : LMNerve.map v.op (ComposableArrows.mk₀ objA) = ComposableArrows.mk₀ objA := by
        have h : v = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        subst h
        simp only [op_id]
        rfl
      rw [hv]
      intro i
      exact id⟩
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
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let induced {X S : SSet.{u}} (p : X ⟶ S) {T T' : S _⦋0⦌} (g : (Δ[1] : SSet.{u}) ⟶ S)
      (F : fiber p T ⟶ fiber p T') : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p T ∧ ι₁ ≫ H = F ≫ inc p T' ∧
      H ≫ p = snd _ _ ≫ g ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let corner {D : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D) : D _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex 0 1)
  let FiberSequence {D : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D) : Prop :=
    IsZero D (corner σ) ∧ IsPullbackSquare σ
  let CofiberSequence {D : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D) : Prop :=
    IsZero D (corner σ) ∧ IsPushoutSquare σ
  let Stable (D : SSet.{u}) : Prop :=
    IsPointed D ∧
    (∀ f : Δ[1] ⟶ D, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D, IsZero D (corner σ) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Exact {D D' : SSet.{u}} (F : D ⟶ D') : Prop :=
    (∀ x : D _⦋0⦌, IsZero D x → IsZero D' (F.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D, FiberSequence σ → FiberSequence (σ ≫ F)
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ LMNerve),
    isOperadCocartesianFibration lmMap p →
    let C : SSet.{u} := fiber p (ComposableArrows.mk₀ objA)
    let M : SSet.{u} := fiber p (ComposableArrows.mk₀ objM)
    let AM : SSet.{u} := fiber p (ComposableArrows.mk₀ objAM)
    let LModM := AlgOver lmMap (𝟙 LMNerve) p
    let AlgC := AlgOver lmMap AssocNerve.ι p
    let isAction (T : C ⊗ M ⟶ M) : Prop :=
      ∃ (Fa : AM ⟶ C) (Fm : AM ⟶ M) (L : AM ⟶ M),
        induced p (nerveEdge ρA) Fa ∧ induced p (nerveEdge ρM) Fm ∧
        induced p (nerveEdge μ) L ∧ AreHomotopic (lift Fa Fm ≫ T) L
    Stable M →
    (∃ θ : (LModM : SSet.{u}) ⟶ (AlgC : SSet.{u}),
      θ ≫ iOver lmMap AssocNerve.ι p = iOver lmMap (𝟙 LMNerve) p ≫ (pre AssocNerve.ι).app X) ∧
    (∃ evM : (LModM : SSet.{u}) ⟶ M,
      evM ≫ inc p (ComposableArrows.mk₀ objM) =
        iOver lmMap (𝟙 LMNerve) p ≫ evalAtVertex (ComposableArrows.mk₀ objM) X) ∧
    ∀ (θ : (LModM : SSet.{u}) ⟶ (AlgC : SSet.{u})) (evM : (LModM : SSet.{u}) ⟶ M),
      θ ≫ iOver lmMap AssocNerve.ι p = iOver lmMap (𝟙 LMNerve) p ≫ (pre AssocNerve.ι).app X →
      evM ≫ inc p (ComposableArrows.mk₀ objM) =
        iOver lmMap (𝟙 LMNerve) p ≫ evalAtVertex (ComposableArrows.mk₀ objM) X →
      ∀ (R : (AlgC : SSet.{u}) _⦋0⦌) (cR : C _⦋0⦌),
        (inc p (ComposableArrows.mk₀ objA)).app (op ⦋0⦌) cR =
          (map R.1).app (op ⦋0⦌) vertexAInAssoc →
        (∃ T : C ⊗ M ⟶ M, isAction T ∧ Exact (lift (SSet.const cR) (𝟙 M) ≫ T)) →
        let LModR : SSet.{u} := fiber θ R
        let forget : LModR ⟶ M := inc θ R ≫ evM
        LModR.Quasicategory ∧ Stable LModR ∧
        (∀ (N : SSet.{u}) [N.Quasicategory], Stable N →
          ∀ F : N ⟶ LModR, Exact F ↔ Exact (F ≫ forget)) ∧
        Exact forget

end HASpec
