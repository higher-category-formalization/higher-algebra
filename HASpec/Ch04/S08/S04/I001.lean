module

public import HASpec.Ch04.S08.S04.I002
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.NerveCartesianFibrations
public import HigherToposTheory.Chapter3.CartesianMappingSimplexApproximation
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Higher Algebra, Theorem 4.8.4.1

Let `𝒦` be a collection of simplicial sets which includes `N(Δ)^op`, let `𝒞^⊗` be a monoidal
∞-category, and let `ℳ` be an ∞-category left-tensored over `𝒞`. Assume that `𝒞` and `ℳ` admit
`𝒦`-indexed colimits, and that the tensor product functors `𝒞 × 𝒞 → 𝒞` and `𝒞 × ℳ → ℳ` preserve
`𝒦`-indexed colimits separately in each variable. Let `A` be an algebra object of `𝒞`, and let `θ`
denote the composition
`LinFun_𝒞^𝒦(RMod_A(𝒞), ℳ) ⊆ LinFun_𝒞(RMod_A(𝒞), ℳ) → Fun(LMod_A(RMod_A(𝒞)), LMod_A(ℳ)) → LMod_A(ℳ)`
given by Remark 4.6.2.9 followed by evaluation at the `A`-bimodule given by `A`. Then `θ` is an
equivalence of ∞-categories.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open Ch04S08S04I002Helpers (IsTensorFunctor ρFin)
open HigherToposTheory.ColimitPreservingBifunctors (PreservesColimitsSeparatelyIndexedBy)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace Ch04S08S04I001Helpers

/-! ### Basic ∞-operad predicates -/

/-- A morphism in `FinitePointed` is inert if every ordinary element of the target has a unique
preimage (HA Definition 2.1.1.8). -/
def isInertFin {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i

/-- An edge of a simplicial set over `N(Fin_*)` is inert if it is coCartesian and lies over an
inert morphism (HA Definition 2.1.2.3). -/
def IsInertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ isInertFin f) ∧
    IsCocartesianEdge p e

/-- A map of ∞-operads (HA Definition 2.1.2.7). -/
def IsOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
  F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsInertEdge p e → IsInertEdge q (e ≫ F)

/-- An ∞-operad `p : X ⟶ N(Fin_*)` (HA Definition 2.1.1.10). -/
def IsInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
  let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
    p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
  let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
  let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
    IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
  let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
      (LeanFormalizations.Quasicategories.rightMappingSpace x y).Subcomplex :=
    { obj n := { s | ∀ v : ⦋0⦌ ⟶ n.unop,
        edgeOver (rightMappingSpaceVertexEquiv x y
          ((LeanFormalizations.Quasicategories.rightMappingSpace x y).map v.op s)) f }
      map g s hs v := by simpa using hs (v ≫ g.unop) }
  let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
    ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρFin N i) : SSet.{u}),
      (∀ i, φ ≫ Limits.Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρFin N i)).ι =
        (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
      HasSimplicialHomotopyInverse φ
  (∀ (M N : FinitePointed.{u}) (f : M ⟶ N), isInertFin f →
    ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e) ∧
  (∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
    over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
      (∀ i, edgeOver (e i) (ρFin N i) ∧ cocartesian (e i)) → comparison f x y z e) ∧
  (∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
    (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
      over y N ∧ ∀ i, edgeOver (e i) (ρFin N i) ∧ cocartesian (e i))

/-- A coCartesian fibration of ∞-operads `p : X ⟶ O` over `r : O ⟶ N(Fin_*)` (HA Definition
2.1.2.13). -/
def IsOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
  IsCocartesianFibration p ∧ IsInfinityOperad X (p ≫ r)

/-! ### Fiberwise linear orders and the categories `Assoc^⊗`, `LM^⊗`, `RM^⊗` -/

/-- A fiberwise linear ordering of the ordinary fibers of a morphism in `FinitePointed`. -/
def IsFiberwiseOrder {M N : FinitePointed.{u}} (α : M ⟶ N)
    (le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop) : Prop :=
  (∀ a b, le a b → ∃ j, α.toFun (some a) = some j ∧ α.toFun (some b) = some j) ∧
  (∀ a j, α.toFun (some a) = some j → le a a) ∧
  (∀ a b c, le a b → le b c → le a c) ∧
  (∀ a b, le a b → le b a → a = b) ∧
  ∀ a b j, α.toFun (some a) = some j → α.toFun (some b) = some j → le a b ∨ le b a

private theorem exists_eq_some {M N : FinitePointed.{u}} (f : M ⟶ N)
    {x : Option (ULift.{u} (Fin M.arity))} {i : ULift.{u} (Fin N.arity)}
    (h : f.toFun x = some i) : ∃ j, x = some j := by
  cases x with
  | none => exact absurd (h.symm.trans f.map_point) (Option.some_ne_none i)
  | some j => exact ⟨j, rfl⟩

theorem isFiberwiseOrder_id (M : FinitePointed.{u}) :
    IsFiberwiseOrder (𝟙 M) fun a b ↦ a = b :=
  ⟨fun a _ h ↦ ⟨a, rfl, h ▸ rfl⟩, fun _ _ _ ↦ rfl, fun _ _ _ h h' ↦ h.trans h', fun _ _ h _ ↦ h,
    fun _ _ _ ha hb ↦ .inl (Option.some.inj (ha.trans hb.symm))⟩

theorem IsFiberwiseOrder.comp {L M N : FinitePointed.{u}} {α : L ⟶ M} {β : M ⟶ N}
    {le : ULift.{u} (Fin L.arity) → ULift.{u} (Fin L.arity) → Prop}
    {le' : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop}
    (h : IsFiberwiseOrder α le) (h' : IsFiberwiseOrder β le') :
    IsFiberwiseOrder (α ≫ β) fun a b ↦ ∃ i j, α.toFun (some a) = some i ∧
      α.toFun (some b) = some j ∧ le' i j ∧ (i = j → le a b) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  obtain ⟨h₁', h₂', h₃', h₄', h₅'⟩ := h'
  have lift (a k) (hk : β.toFun (α.toFun (some a)) = some k) :
      ∃ i, α.toFun (some a) = some i ∧ β.toFun (some i) = some k := by
    obtain ⟨i, hi⟩ := exists_eq_some β hk
    exact ⟨i, hi, hi ▸ hk⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨i, j, hi, hj, h, -⟩
    obtain ⟨k, hk, hk'⟩ := h₁' i j h
    exact ⟨k, (congrArg β.toFun hi).trans hk, (congrArg β.toFun hj).trans hk'⟩
  · intro a k hk
    obtain ⟨i, hi, hk'⟩ := lift a k hk
    exact ⟨i, i, hi, hi, h₂' i k hk', fun _ ↦ h₂ a i hi⟩
  · rintro a b c ⟨i, j, hi, hj, hij, h1⟩ ⟨j', l, hj', hl, hjl, h2⟩
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    refine ⟨i, l, hi, hl, h₃' i j l hij hjl, fun e ↦ ?_⟩
    subst e
    obtain rfl := h₄' _ _ hij hjl
    exact h₃ a b c (h1 rfl) (h2 rfl)
  · rintro a b ⟨i, j, hi, hj, hij, h1⟩ ⟨j', i', hj', hi', hji, h2⟩
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    obtain rfl := Option.some.inj (hi.symm.trans hi')
    obtain rfl := h₄' _ _ hij hji
    exact h₄ a b (h1 rfl) (h2 rfl)
  · intro a b k ha hb
    obtain ⟨i, hi, hk⟩ := lift a k ha
    obtain ⟨j, hj, hk'⟩ := lift b k hb
    by_cases e : i = j
    · subst e
      exact (h₅ a b i hi hj).imp (fun h ↦ ⟨i, i, hi, hj, h₂' i k hk, fun _ ↦ h⟩)
        fun h ↦ ⟨i, i, hj, hi, h₂' i k hk, fun _ ↦ h⟩
    · exact (h₅' i j k hk hk').imp (fun h ↦ ⟨i, j, hi, hj, h, fun h' ↦ (e h').elim⟩)
        fun h ↦ ⟨j, i, hj, hi, h, fun h' ↦ (e h'.symm).elim⟩

theorem lex_id_comp {M N : FinitePointed.{u}} (_ : M ⟶ N)
    (le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop) (a b) :
    (∃ i j, (𝟙 M : M ⟶ M).toFun (some a) = some i ∧ (𝟙 M : M ⟶ M).toFun (some b) = some j ∧
      le i j ∧ (i = j → a = b)) ↔ le a b :=
  ⟨fun ⟨_, _, hi, hj, h, _⟩ ↦ Option.some.inj hi ▸ Option.some.inj hj ▸ h,
    fun h ↦ ⟨a, b, rfl, rfl, h, fun e ↦ e⟩⟩

theorem lex_comp_id {M N : FinitePointed.{u}} {α : M ⟶ N}
    {le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop}
    (hα : IsFiberwiseOrder α le) (a b) :
    (∃ i j, α.toFun (some a) = some i ∧ α.toFun (some b) = some j ∧
      i = j ∧ (i = j → le a b)) ↔ le a b :=
  ⟨fun ⟨_, _, _, _, h, h'⟩ ↦ h' h, fun h ↦ by
    obtain ⟨j, ha, hb⟩ := hα.1 a b h
    exact ⟨j, j, ha, hb, rfl, fun _ ↦ h⟩⟩

theorem lex_assoc {L M N : FinitePointed.{u}} {α : L ⟶ M} {β : M ⟶ N}
    {le₁ : ULift.{u} (Fin L.arity) → ULift.{u} (Fin L.arity) → Prop}
    {le₂ : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop}
    {le₃ : ULift.{u} (Fin N.arity) → ULift.{u} (Fin N.arity) → Prop} (a b) :
    (∃ k l, (α ≫ β).toFun (some a) = some k ∧ (α ≫ β).toFun (some b) = some l ∧ le₃ k l ∧
      (k = l → ∃ i j, α.toFun (some a) = some i ∧ α.toFun (some b) = some j ∧
        le₂ i j ∧ (i = j → le₁ a b))) ↔
    (∃ i j, α.toFun (some a) = some i ∧ α.toFun (some b) = some j ∧
      (∃ k l, β.toFun (some i) = some k ∧ β.toFun (some j) = some l ∧
        le₃ k l ∧ (k = l → le₂ i j)) ∧ (i = j → le₁ a b)) := by
  constructor
  · rintro ⟨k, l, hk, hl, hh, h'⟩
    obtain ⟨i, hi⟩ := exists_eq_some β (x := α.toFun (some a)) hk
    obtain ⟨j, hj⟩ := exists_eq_some β (x := α.toFun (some b)) hl
    have key (e : k = l) : le₂ i j ∧ (i = j → le₁ a b) := by
      obtain ⟨i', j', hi', hj', H⟩ := h' e
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      obtain rfl := Option.some.inj (hj.symm.trans hj')
      exact H
    refine ⟨i, j, hi, hj, ⟨k, l, (congrArg β.toFun hi).symm.trans hk,
      (congrArg β.toFun hj).symm.trans hl, hh, fun e ↦ (key e).1⟩, fun e ↦ ?_⟩
    subst e
    exact (key (Option.some.inj (hk.symm.trans
      ((congrArg β.toFun (hi.trans hj.symm)).trans hl)))).2 rfl
  · rintro ⟨i, j, hi, hj, ⟨k, l, hk, hl, hh, h'⟩, h''⟩
    exact ⟨k, l, (congrArg β.toFun hi).trans hk, (congrArg β.toFun hj).trans hl, hh,
      fun e ↦ ⟨i, j, hi, hj, h' e, h''⟩⟩

/-- Category of operators of the associative operad `Assoc^⊗` (HA Definition 4.1.1.3). -/
structure AssocOperators : Type u where
  of ::
  base : FinitePointed.{u}

namespace AssocOperators

abbrev Hom (A B : AssocOperators.{u}) : Type u :=
  { f : (A.base ⟶ B.base) × (ULift.{u} (Fin A.base.arity) → ULift.{u} (Fin A.base.arity) → Prop) //
    IsFiberwiseOrder f.1 f.2 }

theorem hom_ext {A B : AssocOperators.{u}} {f g : Hom A B} (h : f.1.1 = g.1.1)
    (h' : ∀ a b, f.1.2 a b ↔ g.1.2 a b) : f = g :=
  Subtype.ext (Prod.ext h (funext fun a ↦ funext fun b ↦ propext (h' a b)))

instance instSmallCategory : SmallCategory AssocOperators.{u} where
  Hom := Hom
  id A := ⟨(𝟙 A.base, fun a b ↦ a = b), isFiberwiseOrder_id A.base⟩
  comp f g := ⟨(f.1.1 ≫ g.1.1, fun a b ↦ ∃ i j, f.1.1.toFun (some a) = some i ∧
    f.1.1.toFun (some b) = some j ∧ g.1.2 i j ∧ (i = j → f.1.2 a b)), f.2.comp g.2⟩
  id_comp f := AssocOperators.hom_ext (Category.id_comp _) fun a b ↦ lex_id_comp f.1.1 f.1.2 a b
  comp_id f := AssocOperators.hom_ext (Category.comp_id _) fun a b ↦ lex_comp_id f.2 a b
  assoc _ _ _ := AssocOperators.hom_ext (Category.assoc _ _ _) fun a b ↦ lex_assoc a b

/-- Forgetful functor `Assoc^⊗ ⥤ Fin_*`. -/
def projection : AssocOperators.{u} ⥤ FinitePointed.{u} where
  obj A := A.base
  map f := f.1.1

/-- Every inert morphism in `AssocOperators` is strongly coCartesian for `projection`. -/
theorem isStronglyCocartesian_of_isInert {A B : AssocOperators.{u}} (φ : A ⟶ B)
    (hφ : isInertFin (projection.map φ)) :
    projection.IsStronglyCocartesian (projection.map φ) φ where
  universal_property' {C} g ψ hψ := by
    have hψeq : ψ.1.1 = φ.1.1 ≫ g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ projection A C (φ.1.1 ≫ g) ψ hψ).symm
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ψ.2
    rw [hψeq] at h₁ h₂ h₅
    have hex : ∀ i, ∃ a, φ.1.1.toFun (some a) = some i := fun i ↦ by
      obtain ⟨x, hx, -⟩ := hφ i
      obtain ⟨a, rfl⟩ := exists_eq_some φ.1.1 hx
      exact ⟨a, hx⟩
    choose s hs using hex
    have hs' {a i} (ha : φ.1.1.toFun (some a) = some i) : a = s i :=
      Option.some.inj ((hφ i).unique ha (hs i))
    have hg (i) : (φ.1.1 ≫ g).toFun (some (s i)) = g.toFun (some i) := congrArg g.toFun (hs i)
    have hsi {i j} (h : s i = s j) : i = j :=
      Option.some.inj ((hs i).symm.trans ((congrArg (fun t ↦ φ.1.1.toFun (some t)) h).trans (hs j)))
    let χ : B ⟶ C := ⟨(g, fun i j ↦ ψ.1.2 (s i) (s j)),
      fun i j hij ↦ by
        obtain ⟨k, hi, hj⟩ := h₁ _ _ hij
        exact ⟨k, (hg i).symm.trans hi, (hg j).symm.trans hj⟩,
      fun i j hi ↦ h₂ _ j ((hg i).trans hi), fun _ _ _ ↦ h₃ _ _ _, fun i j h h' ↦ hsi (h₄ _ _ h h'),
      fun i j k hi hj ↦ h₅ _ _ k ((hg i).trans hi) ((hg j).trans hj)⟩
    refine ⟨χ, ⟨show projection.IsHomLift g χ from IsHomLift.map (p := projection) χ,
      AssocOperators.hom_ext hψeq.symm fun a b ↦ ⟨?_, fun hab ↦ ?_⟩⟩,
      fun χ' ⟨h, h'⟩ ↦ ?_⟩
    · rintro ⟨i, j, hi, hj, hij, -⟩
      rw [hs' hi, hs' hj]
      exact hij
    · obtain ⟨k, ha, hb⟩ := h₁ _ _ hab
      obtain ⟨i, hi⟩ := exists_eq_some g (x := φ.1.1.toFun (some a)) ha
      obtain ⟨j, hj⟩ := exists_eq_some g (x := φ.1.1.toFun (some b)) hb
      refine ⟨i, j, hi, hj, ?_, ?_⟩
      · change ψ.1.2 (s i) (s j)
        rwa [← hs' hi, ← hs' hj]
      · rintro rfl
        have : a = b := Option.some.inj ((hφ i).unique hi hj)
        subst this
        exact φ.2.2.1 a i hi
    · refine AssocOperators.hom_ext
        (@IsHomLift.eq_of_isHomLift _ _ _ _ projection B C g χ' h).symm fun i j ↦ ?_
      change χ'.1.2 i j ↔ ψ.1.2 (s i) (s j)
      rw [← h']
      refine ⟨fun hij ↦ ⟨i, j, hs i, hs j, hij, ?_⟩, ?_⟩
      · rintro rfl
        exact φ.2.2.1 _ _ (hs _)
      · rintro ⟨i', j', hi, hj, hij, -⟩
        obtain rfl := Option.some.inj ((hs i).symm.trans hi)
        obtain rfl := Option.some.inj ((hs j).symm.trans hj)
        exact hij

end AssocOperators

/-- The two colors `a` (algebra) and `m` (module) of `LM^⊗` and `RM^⊗`. -/
inductive ModuleColor : Type u where
  | alg
  | mod

instance instDecidableEqModuleColor : DecidableEq ModuleColor.{u} := fun a b ↦
  match a, b with
  | .alg, .alg => isTrue rfl
  | .mod, .mod => isTrue rfl
  | .alg, .mod => isFalse fun h ↦ ModuleColor.noConfusion h
  | .mod, .alg => isFalse fun h ↦ ModuleColor.noConfusion h

/-- Objects of `LM^⊗` (HA Definition 4.2.1.7): finite pointed sets whose ordinary elements are
colored by `ModuleColor`. -/
def LMOperators : Type u :=
  Σ S : FinitePointed.{u}, ULift.{u} (Fin S.arity) → ModuleColor.{u}

namespace LMOperators

/-- Condition for `(α, le)` to be a morphism in `LM^⊗`: `le` is a fiberwise linear order, every
element over an `alg`-element has color `alg`, and every fiber over a `mod`-element has a unique
`mod`-element which is maximal in that fiber (HA Definition 4.2.1.7). -/
def IsValidHom (A B : LMOperators.{u}) (α : A.1 ⟶ B.1)
    (le : ULift.{u} (Fin A.1.arity) → ULift.{u} (Fin A.1.arity) → Prop) : Prop :=
  IsFiberwiseOrder α le ∧
    ∀ j : ULift.{u} (Fin B.1.arity),
      (B.2 j = .alg → ∀ i, α.toFun (some i) = some j → A.2 i = .alg) ∧
      (B.2 j = .mod → ∃ i₀, α.toFun (some i₀) = some j ∧ A.2 i₀ = .mod ∧
        (∀ i, α.toFun (some i) = some j → A.2 i = .mod → i = i₀) ∧
        (∀ i, α.toFun (some i) = some j → le i i₀))

abbrev Hom (A B : LMOperators.{u}) : Type u :=
  { f : (A.1 ⟶ B.1) × (ULift.{u} (Fin A.1.arity) → ULift.{u} (Fin A.1.arity) → Prop) //
    IsValidHom A B f.1 f.2 }

theorem hom_ext {A B : LMOperators.{u}} {f g : Hom A B} (h : f.1.1 = g.1.1)
    (h' : ∀ a b, f.1.2 a b ↔ g.1.2 a b) : f = g :=
  Subtype.ext (Prod.ext h (funext fun a ↦ funext fun b ↦ propext (h' a b)))

theorem isValidHom_id (A : LMOperators.{u}) :
    IsValidHom A A (𝟙 A.1) (fun a b ↦ a = b) :=
  ⟨isFiberwiseOrder_id A.1, fun j ↦
    ⟨fun hj _ hi ↦ (Option.some.inj hi) ▸ hj,
     fun hj ↦ ⟨j, rfl, hj, fun _ hi _ ↦ Option.some.inj hi, fun _ hi ↦ Option.some.inj hi⟩⟩⟩

theorem isValidHom_comp {A B C : LMOperators.{u}} (f : Hom A B) (g : Hom B C) :
    IsValidHom A C (f.1.1 ≫ g.1.1) (fun a b ↦ ∃ i j, f.1.1.toFun (some a) = some i ∧
      f.1.1.toFun (some b) = some j ∧ g.1.2 i j ∧ (i = j → f.1.2 a b)) := by
  refine ⟨f.2.1.comp g.2.1, fun k ↦ ⟨fun hk i hi ↦ ?_, fun hk ↦ ?_⟩⟩
  · obtain ⟨j, hj⟩ := exists_eq_some g.1.1 (x := f.1.1.toFun (some i)) hi
    exact (f.2.2 j).1 ((g.2.2 k).1 hk j (hj ▸ hi)) i hj
  · obtain ⟨j₀, hj₀, hcj₀, hj₀u, hj₀max⟩ := (g.2.2 k).2 hk
    obtain ⟨i₀, hi₀, hci₀, hi₀u, hi₀max⟩ := (f.2.2 j₀).2 hcj₀
    refine ⟨i₀, (congrArg g.1.1.toFun hi₀).trans hj₀, hci₀, fun i hi hci ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨j, hj⟩ := exists_eq_some g.1.1 (x := f.1.1.toFun (some i)) hi
      have hjk : g.1.1.toFun (some j) = some k := hj ▸ hi
      cases hcj : B.2 j with
      | alg =>
        have hbad := (f.2.2 j).1 hcj i hj
        rw [hci] at hbad
        cases hbad
      | mod =>
        have : j = j₀ := hj₀u j hjk hcj
        subst this
        exact hi₀u i hj hci
    · obtain ⟨j, hj⟩ := exists_eq_some g.1.1 (x := f.1.1.toFun (some i)) hi
      exact ⟨j, j₀, hj, hi₀, hj₀max j (hj ▸ hi), fun e ↦ hi₀max i (e ▸ hj)⟩

instance instSmallCategory : SmallCategory LMOperators.{u} where
  Hom := Hom
  id A := ⟨(𝟙 A.1, fun a b ↦ a = b), isValidHom_id A⟩
  comp f g := ⟨(f.1.1 ≫ g.1.1, fun a b ↦ ∃ i j, f.1.1.toFun (some a) = some i ∧
    f.1.1.toFun (some b) = some j ∧ g.1.2 i j ∧ (i = j → f.1.2 a b)), isValidHom_comp f g⟩
  id_comp f := LMOperators.hom_ext (Category.id_comp _) fun a b ↦ lex_id_comp f.1.1 f.1.2 a b
  comp_id f := LMOperators.hom_ext (Category.comp_id _) fun a b ↦ lex_comp_id f.2.1 a b
  assoc _ _ _ := LMOperators.hom_ext (Category.assoc _ _ _) fun a b ↦ lex_assoc a b

/-- Forgetful functor `LM^⊗ ⥤ Fin_*`. -/
def projection : LMOperators.{u} ⥤ FinitePointed.{u} where
  obj A := A.1
  map f := f.1.1

/-- Inclusion `Assoc^⊗ ⥤ LM^⊗` assigning color `alg` to every ordinary element. -/
def ofAssoc : AssocOperators.{u} ⥤ LMOperators.{u} where
  obj S := ⟨S.base, fun _ ↦ .alg⟩
  map f := ⟨f.1, f.2, fun _ ↦ ⟨fun _ _ _ ↦ rfl, fun h ↦ by cases h⟩⟩
  map_id _ := LMOperators.hom_ext rfl fun _ _ ↦ Iff.rfl
  map_comp _ _ := LMOperators.hom_ext rfl fun _ _ ↦ Iff.rfl

/-- Distinguished color-`alg` object `a = ⟨1⟩_a` of `LM^⊗`. -/
abbrev algObj : LMOperators.{u} := ⟨FinitePointed.obj 1, fun _ ↦ .alg⟩

/-- Distinguished color-`mod` object `m = ⟨1⟩_m` of `LM^⊗`. -/
abbrev modObj : LMOperators.{u} := ⟨FinitePointed.obj 1, fun _ ↦ .mod⟩

/-- Pair `(a, a)` of `LM^⊗`. -/
abbrev algPair : LMOperators.{u} := ⟨FinitePointed.obj 2, fun _ ↦ .alg⟩

/-- Pair `(a, m)` of `LM^⊗`. -/
abbrev actPair : LMOperators.{u} :=
  ⟨FinitePointed.obj 2, fun i ↦ if i.down.1 = 0 then .alg else .mod⟩

/-- Active binary multiplication `(a, a) → a` in `LM^⊗`. -/
def algMul : algPair.{u} ⟶ algObj.{u} :=
  ⟨(⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩, fun a b ↦ a.down.1 ≤ b.down.1),
    ⟨fun _ _ _ ↦ ⟨⟨0⟩, rfl, rfl⟩, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_trans,
      fun _ _ h1 h2 ↦ ULift.ext (Fin.ext (le_antisymm h1 h2)),
      fun a b _ _ _ ↦ le_total a.down.1 b.down.1⟩,
    fun _ ↦ ⟨fun _ _ _ ↦ rfl, fun h ↦ ModuleColor.noConfusion h⟩⟩

/-- Active binary action `(a, m) → m` in `LM^⊗` (with `m` maximal at index `1`). -/
def actMul : actPair.{u} ⟶ modObj.{u} :=
  ⟨(⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩, fun a b ↦ a.down.1 ≤ b.down.1),
    ⟨fun _ _ _ ↦ ⟨⟨0⟩, rfl, rfl⟩, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_trans,
      fun _ _ h1 h2 ↦ ULift.ext (Fin.ext (le_antisymm h1 h2)),
      fun a b _ _ _ ↦ le_total a.down.1 b.down.1⟩,
    fun _ ↦ ⟨fun h ↦ ModuleColor.noConfusion h, fun _ ↦
      ⟨ULift.up ⟨1, by decide⟩, congrArg some (ULift.ext (Subsingleton.elim _ _)), rfl,
       fun i _ hi ↦ by
        rcases i with ⟨⟨k, hk⟩⟩
        match k, hk with
        | 0, _ => exact ModuleColor.noConfusion hi
        | 1, _ => rfl,
       fun i _ ↦ Nat.le_of_lt_succ i.down.2⟩⟩⟩

/-- Inert projection `ρ^i : (a, a) → a` in `LM^⊗`. -/
def algProj (i : ULift.{u} (Fin 2)) : algPair.{u} ⟶ algObj.{u} :=
  ⟨(ρFin (FinitePointed.obj 2) i, fun a b ↦ a = i ∧ b = i),
    ⟨fun a b ⟨ha, hb⟩ ↦ ⟨⟨0⟩, by simp [ρFin, ha], by simp [ρFin, hb]⟩,
      fun a _ ha ↦ by
        have h : a = i := by
          by_contra hne
          simp [ρFin, hne] at ha
        exact ⟨h, h⟩,
      fun _ _ _ h1 h2 ↦ ⟨h1.1, h2.2⟩, fun _ _ h1 _ ↦ h1.1.trans h1.2.symm,
      fun a b _ ha hb ↦ by
        have ha' : a = i := by by_contra hne; simp [ρFin, hne] at ha
        have hb' : b = i := by by_contra hne; simp [ρFin, hne] at hb
        exact .inl ⟨ha', hb'⟩⟩,
    fun _ ↦ ⟨fun _ _ _ ↦ rfl, fun h ↦ ModuleColor.noConfusion h⟩⟩

/-- Target object of the `i`-th inert projection out of `(a, m)` in `LM^⊗`. -/
abbrev actTarget (i : ULift.{u} (Fin 2)) : LMOperators.{u} :=
  ⟨FinitePointed.obj 1, fun _ ↦ if i.down.1 = 0 then .alg else .mod⟩

/-- Inert projection `ρ^i : (a, m) → actTarget i` in `LM^⊗`. -/
def actProj (i : ULift.{u} (Fin 2)) : actPair.{u} ⟶ actTarget i :=
  ⟨(ρFin (FinitePointed.obj 2) i, fun a b ↦ a = i ∧ b = i),
    ⟨fun a b ⟨ha, hb⟩ ↦ ⟨⟨0⟩, by simp [ρFin, ha], by simp [ρFin, hb]⟩,
      fun a _ ha ↦ by
        have h : a = i := by by_contra hne; simp [ρFin, hne] at ha
        exact ⟨h, h⟩,
      fun _ _ _ h1 h2 ↦ ⟨h1.1, h2.2⟩, fun _ _ h1 _ ↦ h1.1.trans h1.2.symm,
      fun a b _ ha hb ↦ by
        have ha' : a = i := by by_contra hne; simp [ρFin, hne] at ha
        have hb' : b = i := by by_contra hne; simp [ρFin, hne] at hb
        exact .inl ⟨ha', hb'⟩⟩,
    fun _ ↦ by
      rcases i with ⟨⟨k, hk⟩⟩
      match k, hk with
      | 0, _ =>
        refine ⟨fun _ a ha ↦ ?_, fun h ↦ ModuleColor.noConfusion h⟩
        have ha' : a = ULift.up ⟨0, by decide⟩ :=
          (by simpa [ρFin] using ha : a = ULift.up ⟨0, by decide⟩ ∧ _).1
        subst ha'; rfl
      | 1, _ =>
        refine ⟨fun h ↦ ModuleColor.noConfusion h, fun _ ↦
          ⟨ULift.up ⟨1, by decide⟩,
           by simp only [ρFin, ↓reduceIte]; exact congrArg some (ULift.ext (Subsingleton.elim _ _)),
           rfl,
           fun a ha _ ↦ (by simpa [ρFin] using ha : a = ULift.up ⟨1, by decide⟩ ∧ _).1,
           fun a ha ↦ ⟨(by simpa [ρFin] using ha : a = ULift.up ⟨1, by decide⟩ ∧ _).1, rfl⟩⟩⟩⟩

end LMOperators

/-- Objects of `RM^⊗` (HA Remark 4.2.1.36): finite pointed sets whose ordinary elements are
colored by `ModuleColor`. -/
def RMOperators : Type u :=
  Σ S : FinitePointed.{u}, ULift.{u} (Fin S.arity) → ModuleColor.{u}

namespace RMOperators

/-- Condition for `(α, le)` to be a morphism in `RM^⊗`: dual to `LM^⊗`, the unique `mod`-element
over each `mod`-element is minimal in its fiber (HA Remark 4.2.1.36). -/
def IsValidHom (A B : RMOperators.{u}) (α : A.1 ⟶ B.1)
    (le : ULift.{u} (Fin A.1.arity) → ULift.{u} (Fin A.1.arity) → Prop) : Prop :=
  IsFiberwiseOrder α le ∧
    ∀ j : ULift.{u} (Fin B.1.arity),
      (B.2 j = .alg → ∀ i, α.toFun (some i) = some j → A.2 i = .alg) ∧
      (B.2 j = .mod → ∃ i₀, α.toFun (some i₀) = some j ∧ A.2 i₀ = .mod ∧
        (∀ i, α.toFun (some i) = some j → A.2 i = .mod → i = i₀) ∧
        (∀ i, α.toFun (some i) = some j → le i₀ i))

abbrev Hom (A B : RMOperators.{u}) : Type u :=
  { f : (A.1 ⟶ B.1) × (ULift.{u} (Fin A.1.arity) → ULift.{u} (Fin A.1.arity) → Prop) //
    IsValidHom A B f.1 f.2 }

theorem hom_ext {A B : RMOperators.{u}} {f g : Hom A B} (h : f.1.1 = g.1.1)
    (h' : ∀ a b, f.1.2 a b ↔ g.1.2 a b) : f = g :=
  Subtype.ext (Prod.ext h (funext fun a ↦ funext fun b ↦ propext (h' a b)))

theorem isValidHom_id (A : RMOperators.{u}) :
    IsValidHom A A (𝟙 A.1) (fun a b ↦ a = b) :=
  ⟨isFiberwiseOrder_id A.1, fun j ↦
    ⟨fun hj _ hi ↦ (Option.some.inj hi) ▸ hj,
     fun hj ↦ ⟨j, rfl, hj, fun _ hi _ ↦ Option.some.inj hi, fun _ hi ↦ (Option.some.inj hi).symm⟩⟩⟩

theorem isValidHom_comp {A B C : RMOperators.{u}} (f : Hom A B) (g : Hom B C) :
    IsValidHom A C (f.1.1 ≫ g.1.1) (fun a b ↦ ∃ i j, f.1.1.toFun (some a) = some i ∧
      f.1.1.toFun (some b) = some j ∧ g.1.2 i j ∧ (i = j → f.1.2 a b)) := by
  refine ⟨f.2.1.comp g.2.1, fun k ↦ ⟨fun hk i hi ↦ ?_, fun hk ↦ ?_⟩⟩
  · obtain ⟨j, hj⟩ := exists_eq_some g.1.1 (x := f.1.1.toFun (some i)) hi
    exact (f.2.2 j).1 ((g.2.2 k).1 hk j (hj ▸ hi)) i hj
  · obtain ⟨j₀, hj₀, hcj₀, hj₀u, hj₀min⟩ := (g.2.2 k).2 hk
    obtain ⟨i₀, hi₀, hci₀, hi₀u, hi₀min⟩ := (f.2.2 j₀).2 hcj₀
    refine ⟨i₀, (congrArg g.1.1.toFun hi₀).trans hj₀, hci₀, fun i hi hci ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨j, hj⟩ := exists_eq_some g.1.1 (x := f.1.1.toFun (some i)) hi
      have hjk : g.1.1.toFun (some j) = some k := hj ▸ hi
      cases hcj : B.2 j with
      | alg =>
        have hbad := (f.2.2 j).1 hcj i hj
        rw [hci] at hbad
        cases hbad
      | mod =>
        have : j = j₀ := hj₀u j hjk hcj
        subst this
        exact hi₀u i hj hci
    · obtain ⟨j, hj⟩ := exists_eq_some g.1.1 (x := f.1.1.toFun (some i)) hi
      exact ⟨j₀, j, hi₀, hj, hj₀min j (hj ▸ hi), fun e ↦ hi₀min i (e ▸ hj)⟩

instance instSmallCategory : SmallCategory RMOperators.{u} where
  Hom := Hom
  id A := ⟨(𝟙 A.1, fun a b ↦ a = b), isValidHom_id A⟩
  comp f g := ⟨(f.1.1 ≫ g.1.1, fun a b ↦ ∃ i j, f.1.1.toFun (some a) = some i ∧
    f.1.1.toFun (some b) = some j ∧ g.1.2 i j ∧ (i = j → f.1.2 a b)), isValidHom_comp f g⟩
  id_comp f := RMOperators.hom_ext (Category.id_comp _) fun a b ↦ lex_id_comp f.1.1 f.1.2 a b
  comp_id f := RMOperators.hom_ext (Category.comp_id _) fun a b ↦ lex_comp_id f.2.1 a b
  assoc _ _ _ := RMOperators.hom_ext (Category.assoc _ _ _) fun a b ↦ lex_assoc a b

/-- Forgetful functor `RM^⊗ ⥤ Fin_*`. -/
def projection : RMOperators.{u} ⥤ FinitePointed.{u} where
  obj A := A.1
  map f := f.1.1

/-- Inclusion `Assoc^⊗ ⥤ RM^⊗` assigning color `alg` to every ordinary element. -/
def ofAssoc : AssocOperators.{u} ⥤ RMOperators.{u} where
  obj S := ⟨S.base, fun _ ↦ .alg⟩
  map f := ⟨f.1, f.2, fun _ ↦ ⟨fun _ _ _ ↦ rfl, fun h ↦ by cases h⟩⟩
  map_id _ := RMOperators.hom_ext rfl fun _ _ ↦ Iff.rfl
  map_comp _ _ := RMOperators.hom_ext rfl fun _ _ ↦ Iff.rfl

/-- Forgetful functor `RM^⊗ ⥤ Assoc^⊗` forgetting colors. -/
def toAssoc : RMOperators.{u} ⥤ AssocOperators.{u} where
  obj A := AssocOperators.of A.1
  map f := ⟨f.1, f.2.1⟩
  map_id _ := AssocOperators.hom_ext rfl fun _ _ ↦ Iff.rfl
  map_comp _ _ := AssocOperators.hom_ext rfl fun _ _ ↦ Iff.rfl

/-- Distinguished color-`alg` object `a = ⟨1⟩_a` of `RM^⊗`. -/
abbrev algObj : RMOperators.{u} := ⟨FinitePointed.obj 1, fun _ ↦ .alg⟩

/-- Distinguished color-`mod` object `m = ⟨1⟩_m` of `RM^⊗`. -/
abbrev modObj : RMOperators.{u} := ⟨FinitePointed.obj 1, fun _ ↦ .mod⟩

end RMOperators

/-! ### The pairing `Pr_assoc : LM^⊗ × RM^⊗ ⥤ Assoc^⊗` (HA Construction 4.3.2.1) -/

/-- Ordinary elements of `Pr_assoc(A, B)`: pairs `(i, j)` where `i` or `j` has color `mod`. -/
def PrElem (A : LMOperators.{u}) (B : RMOperators.{u}) : Type u :=
  { p : ULift.{u} (Fin A.1.arity) × ULift.{u} (Fin B.1.arity) //
    A.2 p.1 = .mod ∨ B.2 p.2 = .mod }

instance instFintypePrElem (A : LMOperators.{u}) (B : RMOperators.{u}) :
    Fintype (PrElem A B) := by
  unfold PrElem
  infer_instance

/-- Arity of `Pr_assoc(A, B)`, normalized so `Pr_assoc(A, m) = A.1` and `Pr_assoc(m, B) = B.1`
strictly. -/
noncomputable def prArity (A : LMOperators.{u}) (B : RMOperators.{u}) : ℕ := by
  classical
  exact if B = RMOperators.modObj then A.1.arity
    else if A = LMOperators.modObj then B.1.arity
    else Fintype.card (PrElem A B)

/-- Equivalence between `PrElem A B` and `ULift (Fin (prArity A B))`. -/
noncomputable def prEquiv (A : LMOperators.{u}) (B : RMOperators.{u}) :
    PrElem A B ≃ ULift.{u} (Fin (prArity A B)) := by
  classical
  exact if hB : B = RMOperators.modObj then
    have hcard : prArity A B = A.1.arity := by
      simp [prArity, hB]
    have hB1 : B.1.arity = 1 := by rw [hB]
    { toFun p := ⟨Fin.cast hcard.symm p.1.1.down⟩
      invFun i := ⟨(⟨Fin.cast hcard i.down⟩, ⟨Fin.cast hB1.symm ⟨0, by decide⟩⟩),
        Or.inr (by subst hB; rfl)⟩
      left_inv p := by
        apply Subtype.ext
        apply Prod.ext
        · exact ULift.ext (Fin.ext rfl)
        · subst hB
          exact ULift.ext (Subsingleton.elim _ _)
      right_inv _ := ULift.ext (Fin.ext rfl) }
  else if hA : A = LMOperators.modObj then
    have hcard : prArity A B = B.1.arity := by
      simp [prArity, hB, hA]
    have hA1 : A.1.arity = 1 := by rw [hA]
    { toFun p := ⟨Fin.cast hcard.symm p.1.2.down⟩
      invFun j := ⟨(⟨Fin.cast hA1.symm ⟨0, by decide⟩⟩, ⟨Fin.cast hcard j.down⟩),
        Or.inl (by subst hA; rfl)⟩
      left_inv p := by
        apply Subtype.ext
        apply Prod.ext
        · subst hA
          exact ULift.ext (Subsingleton.elim _ _)
        · exact ULift.ext (Fin.ext rfl)
      right_inv _ := ULift.ext (Fin.ext rfl) }
  else
    have hcard : prArity A B = Fintype.card (PrElem A B) := by
      simp [prArity, hB, hA]
    (Fintype.equivFin (PrElem A B)).trans
      { toFun k := ⟨Fin.cast hcard.symm k⟩
        invFun k := Fin.cast hcard k.down
        left_inv _ := Fin.ext rfl
        right_inv _ := ULift.ext (Fin.ext rfl) }

theorem prMap_mem {A A' : LMOperators.{u}} {B B' : RMOperators.{u}}
    (α : A ⟶ A') (β : B ⟶ B') {p : PrElem A B}
    {i' : ULift.{u} (Fin A'.1.arity)} {j' : ULift.{u} (Fin B'.1.arity)}
    (hi : α.1.1.toFun (some p.1.1) = some i') (hj : β.1.1.toFun (some p.1.2) = some j') :
    A'.2 i' = .mod ∨ B'.2 j' = .mod := by
  rcases p.2 with hc | hd
  · cases hci' : A'.2 i' with
    | mod => exact Or.inl rfl
    | alg =>
      have hbad := (α.2.2 i').1 hci' p.1.1 hi
      rw [hc] at hbad; cases hbad
  · cases hdj' : B'.2 j' with
    | mod => exact Or.inr rfl
    | alg =>
      have hbad := (β.2.2 j').1 hdj' p.1.2 hj
      rw [hd] at hbad; cases hbad

/-- Helper evaluating `Pr_assoc(α, β)` on an element `p : PrElem A B`. -/
noncomputable def prMapFunAux {A A' : LMOperators.{u}} {B B' : RMOperators.{u}}
    (α : A ⟶ A') (β : B ⟶ B') (p : PrElem A B) :
    Option (ULift.{u} (Fin (prArity A' B'))) :=
  match hi : α.1.1.toFun (some p.1.1), hj : β.1.1.toFun (some p.1.2) with
  | some i', some j' => some (prEquiv A' B' ⟨(i', j'), prMap_mem α β hi hj⟩)
  | _, _ => none

/-- Underlying pointed map of `Pr_assoc(α, β)`. -/
noncomputable def prMapFun {A A' : LMOperators.{u}} {B B' : RMOperators.{u}}
    (α : A ⟶ A') (β : B ⟶ B') :
    FinitePointed.obj (prArity A B) ⟶ FinitePointed.obj (prArity A' B') where
  toFun
    | none => none
    | some x => prMapFunAux α β ((prEquiv A B).symm x)
  map_point := rfl

theorem prMapFunAux_eq_some {A A' : LMOperators.{u}} {B B' : RMOperators.{u}}
    (α : A ⟶ A') (β : B ⟶ B') (p : PrElem A B)
    {i' : ULift.{u} (Fin A'.1.arity)} {j' : ULift.{u} (Fin B'.1.arity)}
    (hi : α.1.1.toFun (some p.1.1) = some i') (hj : β.1.1.toFun (some p.1.2) = some j') :
    prMapFunAux α β p = some (prEquiv A' B' ⟨(i', j'), prMap_mem α β hi hj⟩) := by
  unfold prMapFunAux
  split
  · rename_i i'' j'' hi'' hj''
    cases Option.some.inj (hi.symm.trans hi'')
    cases Option.some.inj (hj.symm.trans hj'')
    rfl
  · simp_all

theorem prMapFunAux_eq_none_left {A A' : LMOperators.{u}} {B B' : RMOperators.{u}}
    (α : A ⟶ A') (β : B ⟶ B') (p : PrElem A B) (hi : α.1.1.toFun (some p.1.1) = none) :
    prMapFunAux α β p = none := by
  unfold prMapFunAux
  split <;> simp_all

theorem prMapFunAux_eq_none_right {A A' : LMOperators.{u}} {B B' : RMOperators.{u}}
    (α : A ⟶ A') (β : B ⟶ B') (p : PrElem A B) (hj : β.1.1.toFun (some p.1.2) = none) :
    prMapFunAux α β p = none := by
  unfold prMapFunAux
  split <;> simp_all

theorem prMapFunAux_eq {A A' : LMOperators.{u}} {B B' : RMOperators.{u}}
    (α : A ⟶ A') (β : B ⟶ B') (p : PrElem A B) (q : PrElem A' B') :
    prMapFunAux α β p = some (prEquiv A' B' q) ↔
      α.1.1.toFun (some p.1.1) = some q.1.1 ∧ β.1.1.toFun (some p.1.2) = some q.1.2 := by
  cases hi : α.1.1.toFun (some p.1.1) with
  | none =>
    rw [prMapFunAux_eq_none_left α β p hi]
    simp
  | some i' =>
    cases hj : β.1.1.toFun (some p.1.2) with
    | none =>
      rw [prMapFunAux_eq_none_right α β p hj]
      simp
    | some j' =>
      rw [prMapFunAux_eq_some α β p hi hj]
      simp only [Option.some.injEq]
      constructor
      · intro h
        have hq := (prEquiv A' B').injective h
        exact ⟨congrArg (fun r : PrElem A' B' ↦ r.1.1) hq,
          congrArg (fun r : PrElem A' B' ↦ r.1.2) hq⟩
      · rintro ⟨h1, h2⟩
        exact congrArg (prEquiv A' B') (Subtype.ext (Prod.ext h1 h2))

private theorem prMapFun_some_eq {A A' : LMOperators.{u}} {B B' : RMOperators.{u}}
    (α : A ⟶ A') (β : B ⟶ B') (p : PrElem A B) (q : PrElem A' B') :
    (prMapFun α β).toFun (some (prEquiv A B p)) = some (prEquiv A' B' q) ↔
      α.1.1.toFun (some p.1.1) = some q.1.1 ∧ β.1.1.toFun (some p.1.2) = some q.1.2 := by
  dsimp only [prMapFun]
  rw [Equiv.symm_apply_apply]
  exact prMapFunAux_eq α β p q

/-- Fiberwise linear order on `Pr_assoc(α, β)`: in all three cases (ii)-(iv) of HA Construction
4.3.2.1, the linear order coincides with the product order `α.le i₁ i₂ ∧ β.le j₁ j₂`. -/
noncomputable def prMapLe {A A' : LMOperators.{u}} {B B' : RMOperators.{u}}
    (α : A ⟶ A') (β : B ⟶ B')
    (x y : ULift.{u} (Fin (prArity A B))) : Prop :=
  let p := (prEquiv A B).symm x
  let q := (prEquiv A B).symm y
  α.1.2 p.1.1 q.1.1 ∧ β.1.2 p.1.2 q.1.2

theorem prMap_isFiberwiseOrder {A A' : LMOperators.{u}} {B B' : RMOperators.{u}}
    (α : A ⟶ A') (β : B ⟶ B') :
    IsFiberwiseOrder (prMapFun α β) (prMapLe α β) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y ⟨hα, hβ⟩
    obtain ⟨i', hi₁, hi₂⟩ := α.2.1.1 _ _ hα
    obtain ⟨j', hj₁, hj₂⟩ := β.2.1.1 _ _ hβ
    let q : PrElem A' B' := ⟨(i', j'), prMap_mem α β hi₁ hj₁⟩
    refine ⟨prEquiv A' B' q, ?_, ?_⟩
    · rw [← Equiv.apply_symm_apply (prEquiv A B) x]
      exact (prMapFun_some_eq α β _ q).2 ⟨hi₁, hj₁⟩
    · rw [← Equiv.apply_symm_apply (prEquiv A B) y]
      exact (prMapFun_some_eq α β _ q).2 ⟨hi₂, hj₂⟩
  · intro x z hx
    obtain ⟨q, rfl⟩ := (prEquiv A' B').surjective z
    obtain ⟨p, rfl⟩ := (prEquiv A B).surjective x
    obtain ⟨hi, hj⟩ := (prMapFun_some_eq α β p q).1 hx
    dsimp only [prMapLe]
    rw [Equiv.symm_apply_apply]
    exact ⟨α.2.1.2.1 _ _ hi, β.2.1.2.1 _ _ hj⟩
  · intro x y z ⟨hα₁, hβ₁⟩ ⟨hα₂, hβ₂⟩
    exact ⟨α.2.1.2.2.1 _ _ _ hα₁ hα₂, β.2.1.2.2.1 _ _ _ hβ₁ hβ₂⟩
  · intro x y ⟨hα₁, hβ₁⟩ ⟨hα₂, hβ₂⟩
    apply (prEquiv A B).symm.injective
    apply Subtype.ext
    exact Prod.ext (α.2.1.2.2.2.1 _ _ hα₁ hα₂) (β.2.1.2.2.2.1 _ _ hβ₁ hβ₂)
  · intro x y z hx hy
    obtain ⟨q, rfl⟩ := (prEquiv A' B').surjective z
    obtain ⟨p₁, rfl⟩ := (prEquiv A B).surjective x
    obtain ⟨p₂, rfl⟩ := (prEquiv A B).surjective y
    obtain ⟨hi₁, hj₁⟩ := (prMapFun_some_eq α β p₁ q).1 hx
    obtain ⟨hi₂, hj₂⟩ := (prMapFun_some_eq α β p₂ q).1 hy
    dsimp only [prMapLe]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases hci' : A'.2 q.1.1 with
    | alg =>
      have hdj' : B'.2 q.1.2 = .mod := by
        rcases q.2 with h | h
        · exact absurd (hci'.symm.trans h) (by decide)
        · exact h
      obtain ⟨j₀, -, -, hj₀u, -⟩ := (β.2.2 q.1.2).2 hdj'
      have hc1 : A.2 p₁.1.1 = .alg := (α.2.2 q.1.1).1 hci' _ hi₁
      have hc2 : A.2 p₂.1.1 = .alg := (α.2.2 q.1.1).1 hci' _ hi₂
      have hd1 : B.2 p₁.1.2 = .mod := p₁.2.resolve_left (by rw [hc1]; decide)
      have hd2 : B.2 p₂.1.2 = .mod := p₂.2.resolve_left (by rw [hc2]; decide)
      have hj10 : p₁.1.2 = j₀ := hj₀u _ hj₁ hd1
      have hj20 : p₂.1.2 = j₀ := hj₀u _ hj₂ hd2
      have hjj : p₁.1.2 = p₂.1.2 := hj10.trans hj20.symm
      rw [hjj]
      exact (α.2.1.2.2.2.2 _ _ _ hi₁ hi₂).imp
        (fun h ↦ ⟨h, β.2.1.2.1 _ _ hj₂⟩) (fun h ↦ ⟨h, β.2.1.2.1 _ _ hj₂⟩)
    | mod =>
      cases hdj' : B'.2 q.1.2 with
      | alg =>
        obtain ⟨i₀, -, -, hi₀u, -⟩ := (α.2.2 q.1.1).2 hci'
        have hd1 : B.2 p₁.1.2 = .alg := (β.2.2 q.1.2).1 hdj' _ hj₁
        have hd2 : B.2 p₂.1.2 = .alg := (β.2.2 q.1.2).1 hdj' _ hj₂
        have hc1 : A.2 p₁.1.1 = .mod := p₁.2.resolve_right (by rw [hd1]; decide)
        have hc2 : A.2 p₂.1.1 = .mod := p₂.2.resolve_right (by rw [hd2]; decide)
        have hii : p₁.1.1 = p₂.1.1 := (hi₀u _ hi₁ hc1).trans (hi₀u _ hi₂ hc2).symm
        rw [hii]
        exact (β.2.1.2.2.2.2 _ _ _ hj₁ hj₂).imp
          (fun h ↦ ⟨α.2.1.2.1 _ _ hi₂, h⟩) (fun h ↦ ⟨α.2.1.2.1 _ _ hi₂, h⟩)
      | mod =>
        obtain ⟨i₀, -, -, hi₀u, hi₀max⟩ := (α.2.2 q.1.1).2 hci'
        obtain ⟨j₀, -, -, hj₀u, hj₀min⟩ := (β.2.2 q.1.2).2 hdj'
        rcases p₁.2 with hc1 | hd1 <;> rcases p₂.2 with hc2 | hd2
        · have h1 : p₁.1.1 = i₀ := hi₀u _ hi₁ hc1
          have h2 : p₂.1.1 = i₀ := hi₀u _ hi₂ hc2
          rw [h1, h2]
          exact (β.2.1.2.2.2.2 _ _ _ hj₁ hj₂).imp
            (fun h ↦ ⟨α.2.1.2.1 _ _ (h1 ▸ hi₁), h⟩)
            (fun h ↦ ⟨α.2.1.2.1 _ _ (h1 ▸ hi₁), h⟩)
        · have h1 : p₁.1.1 = i₀ := hi₀u _ hi₁ hc1
          have h2 : p₂.1.2 = j₀ := hj₀u _ hj₂ hd2
          exact .inr ⟨h1 ▸ hi₀max _ hi₂, h2 ▸ hj₀min _ hj₁⟩
        · have h1 : p₁.1.2 = j₀ := hj₀u _ hj₁ hd1
          have h2 : p₂.1.1 = i₀ := hi₀u _ hi₂ hc2
          exact .inl ⟨h2 ▸ hi₀max _ hi₁, h1 ▸ hj₀min _ hj₂⟩
        · have h1 : p₁.1.2 = j₀ := hj₀u _ hj₁ hd1
          have h2 : p₂.1.2 = j₀ := hj₀u _ hj₂ hd2
          rw [h1, h2]
          exact (α.2.1.2.2.2.2 _ _ _ hi₁ hi₂).imp
            (fun h ↦ ⟨h, β.2.1.2.1 _ _ (h1 ▸ hj₁)⟩)
            (fun h ↦ ⟨h, β.2.1.2.1 _ _ (h1 ▸ hj₁)⟩)

/-- The functor `Pr_assoc : LM^⊗ × RM^⊗ ⥤ Assoc^⊗` obtained by composing HA Construction 4.3.2.1
with the forgetful functor `BM^⊗ → Assoc^⊗`. -/
noncomputable def prAssoc : LMOperators.{u} × RMOperators.{u} ⥤ AssocOperators.{u} where
  obj P := AssocOperators.of (FinitePointed.obj (prArity P.1 P.2))
  map f := ⟨(prMapFun f.1 f.2, prMapLe f.1 f.2), prMap_isFiberwiseOrder f.1 f.2⟩
  map_id P := AssocOperators.hom_ext
    (Pointed.Hom.ext (funext fun x ↦ by
      cases x with
      | none => rfl
      | some a =>
        obtain ⟨p, rfl⟩ := (prEquiv P.1 P.2).surjective a
        exact (prMapFun_some_eq (𝟙 P.1) (𝟙 P.2) p p).2 ⟨rfl, rfl⟩))
    fun a b ↦ by
      dsimp only [prMapLe]
      constructor
      · rintro ⟨h1, h2⟩
        exact (prEquiv P.1 P.2).symm.injective (Subtype.ext (Prod.ext h1 h2))
      · rintro rfl
        exact ⟨rfl, rfl⟩
  map_comp {P Q R} f g := AssocOperators.hom_ext
    (Pointed.Hom.ext (funext fun x ↦ by
      cases x with
      | none => rfl
      | some a =>
        obtain ⟨p, rfl⟩ := (prEquiv P.1 P.2).surjective a
        change prMapFunAux (f.1 ≫ g.1) (f.2 ≫ g.2) ((prEquiv P.1 P.2).symm (prEquiv P.1 P.2 p)) =
          (prMapFun g.1 g.2).toFun (prMapFunAux f.1 f.2 ((prEquiv P.1 P.2).symm (prEquiv P.1 P.2 p)))
        rw [Equiv.symm_apply_apply]
        cases hi : f.1.1.1.toFun (some p.1.1) with
        | none =>
          have hcomp : (f.1.1.1 ≫ g.1.1.1).toFun (some p.1.1) = none := by
            change g.1.1.1.toFun (f.1.1.1.toFun (some p.1.1)) = none
            rw [hi, g.1.1.1.map_point]
          rw [prMapFunAux_eq_none_left (f.1 ≫ g.1) (f.2 ≫ g.2) p hcomp,
            prMapFunAux_eq_none_left f.1 f.2 p hi]
          rfl
        | some i₁ =>
          cases hj : f.2.1.1.toFun (some p.1.2) with
          | none =>
            have hcomp : (f.2.1.1 ≫ g.2.1.1).toFun (some p.1.2) = none := by
              change g.2.1.1.toFun (f.2.1.1.toFun (some p.1.2)) = none
              rw [hj, g.2.1.1.map_point]
            rw [prMapFunAux_eq_none_right (f.1 ≫ g.1) (f.2 ≫ g.2) p hcomp,
              prMapFunAux_eq_none_right f.1 f.2 p hj]
            rfl
          | some j₁ =>
            rw [prMapFunAux_eq_some f.1 f.2 p hi hj]
            change prMapFunAux (f.1 ≫ g.1) (f.2 ≫ g.2) p =
              prMapFunAux g.1 g.2 ((prEquiv Q.1 Q.2).symm (prEquiv Q.1 Q.2 ⟨(i₁, j₁), _⟩))
            erw [Equiv.symm_apply_apply]
            have hcomp1 : (f.1.1.1 ≫ g.1.1.1).toFun (some p.1.1) = g.1.1.1.toFun (some i₁) := by
              change g.1.1.1.toFun (f.1.1.1.toFun (some p.1.1)) = _
              rw [hi]
            have hcomp2 : (f.2.1.1 ≫ g.2.1.1).toFun (some p.1.2) = g.2.1.1.toFun (some j₁) := by
              change g.2.1.1.toFun (f.2.1.1.toFun (some p.1.2)) = _
              rw [hj]
            cases hi2 : g.1.1.1.toFun (some i₁) with
            | none =>
              let q : PrElem Q.1 Q.2 := ⟨(i₁, j₁), prMap_mem f.1 f.2 hi hj⟩
              rw [prMapFunAux_eq_none_left (f.1 ≫ g.1) (f.2 ≫ g.2) p (hcomp1.trans hi2)]
              exact (prMapFunAux_eq_none_left g.1 g.2 q hi2).symm
            | some i₂ =>
              cases hj2 : g.2.1.1.toFun (some j₁) with
              | none =>
                let q : PrElem Q.1 Q.2 := ⟨(i₁, j₁), prMap_mem f.1 f.2 hi hj⟩
                rw [prMapFunAux_eq_none_right (f.1 ≫ g.1) (f.2 ≫ g.2) p (hcomp2.trans hj2)]
                exact (prMapFunAux_eq_none_right g.1 g.2 q hj2).symm
              | some j₂ =>
                let q : PrElem Q.1 Q.2 := ⟨(i₁, j₁), prMap_mem f.1 f.2 hi hj⟩
                rw [prMapFunAux_eq_some (f.1 ≫ g.1) (f.2 ≫ g.2) p (hcomp1.trans hi2)
                    (hcomp2.trans hj2)]
                exact (prMapFunAux_eq_some g.1 g.2 q hi2 hj2).symm))
    fun a b ↦ by
      obtain ⟨p₁, rfl⟩ := (prEquiv P.1 P.2).surjective a
      obtain ⟨p₂, rfl⟩ := (prEquiv P.1 P.2).surjective b
      dsimp only [prMapLe]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      constructor
      · rintro ⟨⟨i₁, i₂, hi₁, hi₂, hgi, hfi⟩, ⟨j₁, j₂, hj₁, hj₂, hgj, hfj⟩⟩
        let q₁ : PrElem Q.1 Q.2 := ⟨(i₁, j₁), prMap_mem f.1 f.2 hi₁ hj₁⟩
        let q₂ : PrElem Q.1 Q.2 := ⟨(i₂, j₂), prMap_mem f.1 f.2 hi₂ hj₂⟩
        refine ⟨prEquiv Q.1 Q.2 q₁, prEquiv Q.1 Q.2 q₂,
          (prMapFun_some_eq f.1 f.2 p₁ q₁).2 ⟨hi₁, hj₁⟩,
          (prMapFun_some_eq f.1 f.2 p₂ q₂).2 ⟨hi₂, hj₂⟩, ?_, fun hq ↦ ?_⟩
        · dsimp only [prMapLe]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact ⟨hgi, hgj⟩
        · have hqe := (prEquiv Q.1 Q.2).injective hq
          have hi : i₁ = i₂ := congrArg (fun r : PrElem Q.1 Q.2 ↦ r.1.1) hqe
          have hj : j₁ = j₂ := congrArg (fun r : PrElem Q.1 Q.2 ↦ r.1.2) hqe
          dsimp only [prMapLe]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact ⟨hfi hi, hfj hj⟩
      · rintro ⟨u₁, u₂, hu₁, hu₂, hgu, hfu⟩
        obtain ⟨q₁, rfl⟩ := (prEquiv Q.1 Q.2).surjective u₁
        obtain ⟨q₂, rfl⟩ := (prEquiv Q.1 Q.2).surjective u₂
        obtain ⟨hi₁, hj₁⟩ := (prMapFun_some_eq f.1 f.2 p₁ q₁).1 hu₁
        obtain ⟨hi₂, hj₂⟩ := (prMapFun_some_eq f.1 f.2 p₂ q₂).1 hu₂
        dsimp only [prMapLe] at hgu hfu
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hgu hfu
        refine ⟨⟨q₁.1.1, q₂.1.1, hi₁, hi₂, hgu.1, fun hi ↦ ?_⟩,
          ⟨q₁.1.2, q₂.1.2, hj₁, hj₂, hgu.2, fun hj ↦ ?_⟩⟩
        · by_cases hj : q₁.1.2 = q₂.1.2
          · exact (hfu (congrArg (prEquiv Q.1 Q.2) (Subtype.ext (Prod.ext hi hj)))).1
          · obtain ⟨k, hk₁, hk₂⟩ := g.2.2.1.1 _ _ hgu.2
            cases hck : R.2.2 k with
            | alg =>
              have hdj1 : Q.2.2 q₁.1.2 = .alg := (g.2.2.2 k).1 hck _ hk₁
              have hdj2 : Q.2.2 q₂.1.2 = .alg := (g.2.2.2 k).1 hck _ hk₂
              have hci1 : Q.1.2 q₁.1.1 = .mod := q₁.2.resolve_right (by rw [hdj1]; decide)
              obtain ⟨i₀, -, -, hi₀u, -⟩ := (f.1.2.2 q₁.1.1).2 hci1
              have hd1 : P.2.2 p₁.1.2 = .alg := (f.2.2.2 q₁.1.2).1 hdj1 _ hj₁
              have hd2 : P.2.2 p₂.1.2 = .alg := (f.2.2.2 q₂.1.2).1 hdj2 _ hj₂
              have hc1 : P.1.2 p₁.1.1 = .mod := p₁.2.resolve_right (by rw [hd1]; decide)
              have hc2 : P.1.2 p₂.1.1 = .mod := p₂.2.resolve_right (by rw [hd2]; decide)
              have h1 := hi₀u _ hi₁ hc1
              have h2 := hi₀u _ (hi ▸ hi₂) hc2
              rw [h1, h2]
              exact f.1.2.1.2.1 _ _ (h1 ▸ hi₁)
            | mod =>
              obtain ⟨j₀, -, -, hj₀u, hj₀min⟩ := (g.2.2.2 k).2 hck
              cases hdj2 : Q.2.2 q₂.1.2 with
              | mod =>
                have : q₂.1.2 = j₀ := hj₀u _ hk₂ hdj2
                subst this
                exact (hj (g.2.2.1.2.2.2.1 _ _ hgu.2 (hj₀min _ hk₁))).elim
              | alg =>
                have hci2 : Q.1.2 q₂.1.1 = .mod := q₂.2.resolve_right (by rw [hdj2]; decide)
                obtain ⟨i₀, -, -, hi₀u, hi₀max⟩ := (f.1.2.2 q₂.1.1).2 hci2
                have hd2 : P.2.2 p₂.1.2 = .alg := (f.2.2.2 q₂.1.2).1 hdj2 _ hj₂
                have hc2 : P.1.2 p₂.1.1 = .mod := p₂.2.resolve_right (by rw [hd2]; decide)
                have h2 : p₂.1.1 = i₀ := hi₀u _ hi₂ hc2
                exact h2 ▸ hi₀max _ (hi ▸ hi₁)
        · by_cases hi : q₁.1.1 = q₂.1.1
          · exact (hfu (congrArg (prEquiv Q.1 Q.2) (Subtype.ext (Prod.ext hi hj)))).2
          · obtain ⟨k, hk₁, hk₂⟩ := g.1.2.1.1 _ _ hgu.1
            cases hck : R.1.2 k with
            | alg =>
              have hci1 : Q.1.2 q₁.1.1 = .alg := (g.1.2.2 k).1 hck _ hk₁
              have hci2 : Q.1.2 q₂.1.1 = .alg := (g.1.2.2 k).1 hck _ hk₂
              have hdj1 : Q.2.2 q₁.1.2 = .mod := q₁.2.resolve_left (by rw [hci1]; decide)
              obtain ⟨j₀, -, -, hj₀u, -⟩ := (f.2.2.2 q₁.1.2).2 hdj1
              have hc1 : P.1.2 p₁.1.1 = .alg := (f.1.2.2 q₁.1.1).1 hci1 _ hi₁
              have hc2 : P.1.2 p₂.1.1 = .alg := (f.1.2.2 q₂.1.1).1 hci2 _ hi₂
              have hd1 : P.2.2 p₁.1.2 = .mod := p₁.2.resolve_left (by rw [hc1]; decide)
              have hd2 : P.2.2 p₂.1.2 = .mod := p₂.2.resolve_left (by rw [hc2]; decide)
              have h1 := hj₀u _ hj₁ hd1
              have h2 := hj₀u _ (hj ▸ hj₂) hd2
              rw [h1, h2]
              exact f.2.2.1.2.1 _ _ (h1 ▸ hj₁)
            | mod =>
              obtain ⟨i₀, -, -, hi₀u, hi₀max⟩ := (g.1.2.2 k).2 hck
              cases hci1 : Q.1.2 q₁.1.1 with
              | mod =>
                have : q₁.1.1 = i₀ := hi₀u _ hk₁ hci1
                subst this
                exact (hi (g.1.2.1.2.2.2.1 _ _ (hi₀max _ hk₂) hgu.1).symm).elim
              | alg =>
                have hdj1 : Q.2.2 q₁.1.2 = .mod := q₁.2.resolve_left (by rw [hci1]; decide)
                obtain ⟨j₀, -, -, hj₀u, hj₀min⟩ := (f.2.2.2 q₁.1.2).2 hdj1
                have hc1 : P.1.2 p₁.1.1 = .alg := (f.1.2.2 q₁.1.1).1 hci1 _ hi₁
                have hd1 : P.2.2 p₁.1.2 = .mod := p₁.2.resolve_left (by rw [hc1]; decide)
                have h1 : p₁.1.2 = j₀ := hj₀u _ hj₁ hd1
                exact h1 ▸ hj₀min _ (hj ▸ hj₂)

/-- Normalization: `prAssoc.obj (ofAssoc.obj S, RMOperators.modObj) = S`. -/
theorem prAssoc_obj_ofAssoc_modObj (S : AssocOperators.{u}) :
    prAssoc.obj (LMOperators.ofAssoc.obj S, RMOperators.modObj) = S := by
  rcases S with ⟨⟨n⟩⟩
  simp [prAssoc, prArity, LMOperators.ofAssoc]

private theorem assoc_eqToHom_toFun_some {S T : AssocOperators.{u}} (h : S = T)
    (i : ULift.{u} (Fin S.base.arity)) :
    (eqToHom h).1.1.toFun (some i) =
      some ⟨Fin.cast (congrArg (fun X : AssocOperators.{u} ↦ X.base.arity) h) i.down⟩ := by
  subst h; rfl

private theorem assoc_eqToHom_le {S T : AssocOperators.{u}} (h : S = T)
    (a b : ULift.{u} (Fin S.base.arity)) :
    (eqToHom h).1.2 a b ↔ a = b := by
  subst h; rfl

/-- Normalization on morphisms: `prAssoc.map (ofAssoc.map α, 𝟙 RMOperators.modObj)` corresponds
to `α` under `prAssoc_obj_ofAssoc_modObj`. -/
theorem prAssoc_map_ofAssoc_modObj {S T : AssocOperators.{u}} (α : S ⟶ T) :
    eqToHom (prAssoc_obj_ofAssoc_modObj S).symm ≫
      prAssoc.map (LMOperators.ofAssoc.map α, 𝟙 RMOperators.modObj) ≫
      eqToHom (prAssoc_obj_ofAssoc_modObj T) = α := by
  let hSobj := prAssoc_obj_ofAssoc_modObj S
  let hTobj := prAssoc_obj_ofAssoc_modObj T
  have hS : prArity (LMOperators.ofAssoc.obj S) RMOperators.modObj = S.base.arity :=
    congrArg (fun X : AssocOperators.{u} ↦ X.base.arity) hSobj
  have hT : prArity (LMOperators.ofAssoc.obj T) RMOperators.modObj = T.base.arity :=
    congrArg (fun X : AssocOperators.{u} ↦ X.base.arity) hTobj
  have hcastS : ∀ i : ULift.{u} (Fin S.base.arity),
      ((prEquiv (LMOperators.ofAssoc.obj S) RMOperators.modObj).symm
        ⟨Fin.cast hS.symm i.down⟩).1.1 = i := fun i ↦ by
    simp only [prEquiv, ↓reduceDIte]
    exact ULift.ext (Fin.ext rfl)
  have hcastT : ∀ p : PrElem (LMOperators.ofAssoc.obj T) RMOperators.modObj,
      Fin.cast hT ((prEquiv (LMOperators.ofAssoc.obj T) RMOperators.modObj p).down) =
        p.1.1.down := fun p ↦ by
    simp only [prEquiv, ↓reduceDIte]
    exact Fin.ext rfl
  refine AssocOperators.hom_ext (Pointed.Hom.ext (funext fun x ↦ ?_)) fun a b ↦ ?_
  · cases x with
    | none =>
      exact ((eqToHom hSobj.symm ≫ prAssoc.map (LMOperators.ofAssoc.map α, 𝟙 RMOperators.modObj) ≫
        eqToHom hTobj).1.1.map_point).trans α.1.1.map_point.symm
    | some i =>
      change (eqToHom hTobj).1.1.toFun
        ((prMapFun (LMOperators.ofAssoc.map α) (𝟙 RMOperators.modObj)).toFun
          ((eqToHom hSobj.symm).1.1.toFun (some i))) = α.1.1.toFun (some i)
      rw [assoc_eqToHom_toFun_some hSobj.symm i]
      dsimp only [prMapFun]
      have hp1 : ((prEquiv (LMOperators.ofAssoc.obj S) RMOperators.modObj).symm
          ⟨Fin.cast hS.symm i.down⟩).1.1 = i := hcastS i
      cases hi : α.1.1.toFun (some i) with
      | none =>
        have hnone : (LMOperators.ofAssoc.map α).1.1.toFun
            (some ((prEquiv (LMOperators.ofAssoc.obj S) RMOperators.modObj).symm
              ⟨Fin.cast hS.symm i.down⟩).1.1) = none := by
          change α.1.1.toFun (some _) = none; rw [hp1]; exact hi
        erw [prMapFunAux_eq_none_left (LMOperators.ofAssoc.map α) (𝟙 RMOperators.modObj) _ hnone]
        exact (eqToHom hTobj).1.1.map_point
      | some j =>
        have hsome : (LMOperators.ofAssoc.map α).1.1.toFun
            (some ((prEquiv (LMOperators.ofAssoc.obj S) RMOperators.modObj).symm
              ⟨Fin.cast hS.symm i.down⟩).1.1) = some j := by
          change α.1.1.toFun (some _) = some j; rw [hp1]; exact hi
        erw [prMapFunAux_eq_some (LMOperators.ofAssoc.map α) (𝟙 RMOperators.modObj) _ hsome rfl]
        erw [assoc_eqToHom_toFun_some hTobj]
        exact congrArg some (ULift.ext (hcastT _))
  · have hproj : ∀ p q : PrElem (LMOperators.ofAssoc.obj S) RMOperators.modObj,
        p.1.2 = q.1.2 := fun p q ↦ ULift.ext (Subsingleton.elim _ _)
    change (∃ i j, _ ∧ _ ∧ _ ∧ _) ↔ α.1.2 a b
    constructor
    · rintro ⟨i, j, hi, hj, ⟨k, l, hk, hl, hkl, hpr⟩, -⟩
      have hi' : i = ⟨Fin.cast hS.symm a.down⟩ :=
        Option.some.inj (hi.symm.trans (assoc_eqToHom_toFun_some hSobj.symm a))
      have hj' : j = ⟨Fin.cast hS.symm b.down⟩ :=
        Option.some.inj (hj.symm.trans (assoc_eqToHom_toFun_some hSobj.symm b))
      subst hi' hj'
      have hkl' : k = l := (assoc_eqToHom_le hTobj k l).1 hkl
      have h1 := (hpr hkl').1
      dsimp only [prAssoc, prMapLe] at h1
      rwa [hcastS a, hcastS b] at h1
    · intro hab
      obtain ⟨j, haj, hbj⟩ := α.2.1 a b hab
      refine ⟨⟨Fin.cast hS.symm a.down⟩, ⟨Fin.cast hS.symm b.down⟩,
        assoc_eqToHom_toFun_some hSobj.symm a, assoc_eqToHom_toFun_some hSobj.symm b, ?_, ?_⟩
      · let q : PrElem (LMOperators.ofAssoc.obj T) RMOperators.modObj :=
          ⟨(j, ⟨⟨0, by decide⟩⟩), Or.inr rfl⟩
        refine ⟨prEquiv _ _ q, prEquiv _ _ q, ?_, ?_, (assoc_eqToHom_le hTobj _ _).2 rfl, fun _ ↦ ?_⟩
        · change prMapFunAux (LMOperators.ofAssoc.map α) (𝟙 RMOperators.modObj)
            ((prEquiv _ _).symm ⟨Fin.cast hS.symm a.down⟩) = some (prEquiv _ _ q)
          exact (prMapFunAux_eq (LMOperators.ofAssoc.map α) (𝟙 RMOperators.modObj) _ q).2
            ⟨by change α.1.1.toFun (some _) = some j; rw [hcastS a]; exact haj,
             congrArg some (ULift.ext (Subsingleton.elim _ _))⟩
        · change prMapFunAux (LMOperators.ofAssoc.map α) (𝟙 RMOperators.modObj)
            ((prEquiv _ _).symm ⟨Fin.cast hS.symm b.down⟩) = some (prEquiv _ _ q)
          exact (prMapFunAux_eq (LMOperators.ofAssoc.map α) (𝟙 RMOperators.modObj) _ q).2
            ⟨by change α.1.1.toFun (some _) = some j; rw [hcastS b]; exact hbj,
             congrArg some (ULift.ext (Subsingleton.elim _ _))⟩
        · dsimp only [prAssoc, prMapLe]
          rw [hcastS a, hcastS b]
          exact ⟨hab, hproj _ _⟩
      · intro heq
        rw [assoc_eqToHom_le hSobj.symm]
        exact ULift.ext ((Fin.cast_inj hS.symm).1 (congrArg ULift.down heq))

/-- For fixed `X ∈ LM^⊗`, `prAssoc(𝟙 X, β)` is inert whenever `β` is inert in `RM^⊗`. -/
theorem isInertFin_prAssoc_right (X : LMOperators.{u}) {B B' : RMOperators.{u}} (β : B ⟶ B')
    (hβ : isInertFin β.1.1) : isInertFin (prMapFun (𝟙 X) β) := by
  intro z
  obtain ⟨q, rfl⟩ := (prEquiv X B').surjective z
  obtain ⟨y, hy, hyu⟩ := hβ q.1.2
  obtain ⟨j, rfl⟩ := exists_eq_some β.1.1 hy
  have hmem : X.2 q.1.1 = .mod ∨ B.2 j = .mod := by
    rcases q.2 with hc | hd
    · exact Or.inl hc
    · obtain ⟨j₀, hj₀, hdj₀, -, -⟩ := (β.2.2 q.1.2).2 hd
      have : j = j₀ := Option.some.inj (hyu (some j₀) hj₀).symm
      exact Or.inr (this ▸ hdj₀)
  let p : PrElem X B := ⟨(q.1.1, j), hmem⟩
  refine ⟨some (prEquiv X B p), (prMapFun_some_eq (𝟙 X) β p q).2 ⟨rfl, hy⟩, fun x hx ↦ ?_⟩
  cases x with
  | none => cases hx
  | some a =>
    obtain ⟨p', rfl⟩ := (prEquiv X B).surjective a
    obtain ⟨hi', hj'⟩ := (prMapFun_some_eq (𝟙 X) β p' q).1 hx
    have h1 : p'.1.1 = q.1.1 := Option.some.inj hi'
    have h2 : p'.1.2 = j := Option.some.inj (hyu (some p'.1.2) hj')
    exact congrArg (fun r ↦ some (prEquiv X B r)) (Subtype.ext (Prod.ext h1 h2))

/-! ### CoCartesian edges of nerves (from strongly coCartesian morphisms) -/

private theorem isStronglyCartesian_op {E C : Type u} [SmallCategory E] [SmallCategory C]
    (F : E ⥤ C) {a b : E} (φ : a ⟶ b) [F.IsStronglyCocartesian (F.map φ) φ] :
    F.op.IsStronglyCartesian (F.op.map φ.op) φ.op where
  universal_property' {a'} g φ' _ := by
    have h : g ≫ F.op.map φ.op = F.op.map φ' := IsHomLift.eq_of_isHomLift F.op _ φ'
    have h' : F.map φ ≫ g.unop = F.map φ'.unop := congrArg Quiver.Hom.unop h
    have : F.IsHomLift (F.map φ ≫ g.unop) φ'.unop := h' ▸ inferInstance
    obtain ⟨χ, ⟨hχ, w⟩, hu⟩ := Functor.IsStronglyCocartesian.universal_property' (p := F)
      (f := F.map φ) (φ := φ) g.unop φ'.unop
    have hg : g = F.op.map χ.op :=
      congrArg Quiver.Hom.op (IsHomLift.eq_of_isHomLift F g.unop χ)
    refine ⟨χ.op, ⟨hg ▸ inferInstance, congrArg Quiver.Hom.op w⟩, fun ψ ⟨hψ, w'⟩ ↦ ?_⟩
    have hg' : g.unop = F.map ψ.unop :=
      congrArg Quiver.Hom.unop (IsHomLift.eq_of_isHomLift F.op g ψ)
    exact congrArg Quiver.Hom.op (hu ψ.unop ⟨hg' ▸ inferInstance, congrArg Quiver.Hom.unop w'⟩)

theorem isCocartesianEdge_nerveMap {E C : Type u} [SmallCategory E] [SmallCategory C]
    (F : E ⥤ C) {a b : E} (φ : a ⟶ b) [F.IsStronglyCocartesian (F.map φ) φ] :
    IsCocartesianEdge (nerveMap F) (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ φ)) := by
  have sq : IsPullback (nerveOpIso E).inv (opFunctor.map (nerveMap F)) (nerveMap F.op)
      (nerveOpIso C).inv := IsPullback.of_horiz_isIso ⟨by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← nerveMap_op_comp_nerveOpIso_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]⟩
  have h := (isCartesianEdge_nerveMap_iff_isStronglyCartesian F.op φ.op).2
    (isStronglyCartesian_op F φ)
  change IsCartesianEdge (opFunctor.map (nerveMap F))
    (LeanFormalizations.Quasicategories.opEdgeMap _)
  refine isCartesianEdge_of_isPullback sq _ ?_
  convert h using 1
  have hop (f : (nerve E) _⦋1⦌) : LeanFormalizations.Quasicategories.opEdgeMap
      (SSet.yonedaEquiv.symm f) = SSet.yonedaEquiv.symm (opObjEquiv.symm f) := by
    simpa [MarkedSSet.unopEdge] using
      opEdgeMap_unopEdge (SSet.yonedaEquiv.symm (opObjEquiv.symm f : (nerve E).op _⦋1⦌))
  refine (congrArg (· ≫ (nerveOpIso E).inv) (hop _)).trans
    ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ ?_))
  exact (nerveOpIso_inv_app E (ComposableArrows.mk₁ φ)).trans
    (ComposableArrows.ext₁ rfl rfl (by change φ.op = 𝟙 _ ≫ φ.op ≫ 𝟙 _; simp))

/-! ### Nerves of `Assoc^⊗`, `LM^⊗`, `RM^⊗` and `Pr_assoc` -/

abbrev assocNerve : SSet.{u} := nerve AssocOperators.{u}
abbrev lmNerve : SSet.{u} := nerve LMOperators.{u}
abbrev rmNerve : SSet.{u} := nerve RMOperators.{u}

noncomputable abbrev assocNerveProj : assocNerve.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap AssocOperators.projection

noncomputable abbrev lmNerveProj : lmNerve.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap LMOperators.projection

noncomputable abbrev rmNerveProj : rmNerve.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap RMOperators.projection

noncomputable abbrev inclAssocLM : assocNerve.{u} ⟶ lmNerve.{u} :=
  nerveMap LMOperators.ofAssoc

noncomputable abbrev inclAssocRM : assocNerve.{u} ⟶ rmNerve.{u} :=
  nerveMap RMOperators.ofAssoc

noncomputable abbrev rmForgetNerve : rmNerve.{u} ⟶ assocNerve.{u} :=
  nerveMap RMOperators.toAssoc

/-- Simplicial map `N(LM^⊗) × N(RM^⊗) ⟶ N(Assoc^⊗)` induced by `prAssoc`. -/
noncomputable def prAssocNerve : lmNerve.{u} ⊗ rmNerve.{u} ⟶ assocNerve.{u} where
  app n := ↾fun p ↦ (Functor.prod' p.1 p.2 ⋙ prAssoc : ComposableArrows AssocOperators.{u} n.unop.len)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

private theorem prAssocNerve_ofAssoc_modObj :
    lift inclAssocLM (SSet.const (ComposableArrows.mk₀ RMOperators.modObj)) ≫ prAssocNerve =
      𝟙 assocNerve.{u} := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  cases n with | op k =>
  induction k using SimplexCategory.rec with | _ m =>
  refine ComposableArrows.ext (fun i ↦ prAssoc_obj_ofAssoc_modObj (σ.obj i)) (fun i hi ↦ ?_)
  have hmap := prAssoc_map_ofAssoc_modObj (σ.map' i (i + 1))
  let φ : (LMOperators.ofAssoc.obj (σ.obj ⟨i, Nat.lt_trans hi (Nat.lt_succ_self m)⟩),
      RMOperators.modObj) ⟶
    (LMOperators.ofAssoc.obj (σ.obj ⟨i + 1, Nat.succ_lt_succ hi⟩),
      RMOperators.modObj) :=
    (LMOperators.ofAssoc.map (σ.map' i (i + 1)), 𝟙 RMOperators.modObj)
  have hmove : prAssoc.map φ =
      eqToHom (prAssoc_obj_ofAssoc_modObj _) ≫ σ.map' i (i + 1) ≫
        eqToHom (prAssoc_obj_ofAssoc_modObj _).symm := by
    calc prAssoc.map φ
        = (eqToHom (prAssoc_obj_ofAssoc_modObj _) ≫ eqToHom (prAssoc_obj_ofAssoc_modObj _).symm) ≫
            prAssoc.map φ ≫
            (eqToHom (prAssoc_obj_ofAssoc_modObj _) ≫ eqToHom (prAssoc_obj_ofAssoc_modObj _).symm) := by
          simp
      _ = eqToHom (prAssoc_obj_ofAssoc_modObj _) ≫
            (eqToHom (prAssoc_obj_ofAssoc_modObj _).symm ≫
              prAssoc.map φ ≫
              eqToHom (prAssoc_obj_ofAssoc_modObj _)) ≫
            eqToHom (prAssoc_obj_ofAssoc_modObj _).symm := by
          simp only [Category.assoc]
      _ = eqToHom (prAssoc_obj_ofAssoc_modObj _) ≫ σ.map' i (i + 1) ≫
            eqToHom (prAssoc_obj_ofAssoc_modObj _).symm := by
          rw [hmap]
  change prAssoc.map φ = _
  exact hmove

/-! ### `RMod_A(𝒞)^⊗ → LM^⊗`, `π_a`, and the canonical `A`-bimodule `A` (HA §§4.3.2–4.3.3) -/

/-- `n`-simplex of `RMod_A(𝒞)^⊗` over `LM^⊗` (dual of HA Notation 4.3.3.6). -/
structure RModASimplex {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) (n : SimplexCategory) where
  base : (stdSimplex.obj n : SSet.{u}) ⟶ lmNerve.{u}
  map : (stdSimplex.obj n : SSet.{u}) ⊗ rmNerve.{u} ⟶ C_tens
  over_pr : map ≫ p_C = (base ⊗ₘ 𝟙 rmNerve.{u}) ≫ prAssocNerve
  restrict_alg : (𝟙 (stdSimplex.obj n : SSet.{u}) ⊗ₘ inclAssocRM) ≫ map =
    (base ⊗ₘ inclAssocRM) ≫ prAssocNerve ≫ A
  preserves_inert : ∀ (v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n)
    (e : (Δ[1] : SSet.{u}) ⟶ rmNerve.{u}), IsInertEdge rmNerveProj e →
    IsInertEdge (p_C ≫ assocNerveProj)
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ v) e ≫ map)

theorem RModASimplex.ext {C_tens : SSet.{u}} {p_C : C_tens ⟶ assocNerve.{u}}
    {A : assocNerve.{u} ⟶ C_tens} {n : SimplexCategory}
    {x y : RModASimplex p_C A n} (hb : x.base = y.base) (hm : x.map = y.map) : x = y := by
  cases x; cases y; subst hb hm; rfl

/-- The simplicial set `RMod_A(𝒞)^⊗` of right `A`-modules in `𝒞` left-tensored over `𝒞`
(dual of HA Construction 4.3.2.2 and Notation 4.3.3.6). -/
noncomputable abbrev rModAObj {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) : SSet.{u} where
  obj n := RModASimplex p_C A n.unop
  map {m n} s := ↾fun x ↦
    { base := stdSimplex.map s.unop ≫ x.base
      map := (stdSimplex.map s.unop ▷ rmNerve.{u}) ≫ x.map
      over_pr := by
        have hcomm : (stdSimplex.map s.unop ▷ rmNerve.{u}) ≫ (x.base ⊗ₘ 𝟙 rmNerve.{u}) =
            (stdSimplex.map s.unop ≫ x.base) ⊗ₘ 𝟙 rmNerve.{u} := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [Category.assoc, x.over_pr, ← Category.assoc, hcomm]
      restrict_alg := by
        have hcomm : (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ inclAssocRM) ≫
            (stdSimplex.map s.unop ▷ rmNerve.{u}) =
            (stdSimplex.map s.unop ▷ assocNerve.{u}) ≫
              (𝟙 (stdSimplex.obj m.unop : SSet.{u}) ⊗ₘ inclAssocRM) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        have hcomm2 : (stdSimplex.map s.unop ▷ assocNerve.{u}) ≫ (x.base ⊗ₘ inclAssocRM) =
            (stdSimplex.map s.unop ≫ x.base) ⊗ₘ inclAssocRM := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, hcomm, Category.assoc, x.restrict_alg, ← Category.assoc, hcomm2]
      preserves_inert := fun v e he ↦ by
        have hlift : lift (stdSimplex.isTerminalObj₀.from _ ≫ v) e ≫
            (stdSimplex.map s.unop ▷ rmNerve.{u}) =
            lift (stdSimplex.isTerminalObj₀.from _ ≫ (v ≫ stdSimplex.map s.unop)) e := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, hlift]
        exact x.preserves_inert (v ≫ stdSimplex.map s.unop) e he }
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦ RModASimplex.ext (by simp) (by simp)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x ↦
    RModASimplex.ext (by simp) (by
      change (stdSimplex.map _ ▷ rmNerve.{u}) ≫ x.map =
        (stdSimplex.map _ ▷ rmNerve.{u}) ≫ (stdSimplex.map _ ▷ rmNerve.{u}) ≫ x.map
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← Functor.map_comp]
      rfl)

/-- Structure projection `RMod_A(𝒞)^⊗ ⟶ LM^⊗`. -/
noncomputable def rModAProj {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) : rModAObj p_C A ⟶ lmNerve.{u} where
  app n := match n with | op k => ↾fun (x : RModASimplex p_C A k) ↦ SSet.yonedaEquiv x.base
  naturality m n s := by
    cases m with | op m =>
    cases n with | op n =>
    exact ConcreteCategory.hom_ext _ _ fun (x : RModASimplex p_C A m) ↦
      (SSet.yonedaEquiv_naturality _ _).symm

/-- Canonical trivial Kan fibration `π_a : RMod_A(𝒞)^⊗ ×_{LM^⊗} Assoc^⊗ ⟶ 𝒞^⊗` given by
evaluation at `m ∈ RM^⊗` (HA Proposition 4.3.2.6 and Remark 4.3.3.7). -/
noncomputable def rModAPiA {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) :
    pullback (rModAProj p_C A) inclAssocLM ⟶ C_tens where
  app n := match n with
    | op k => ↾fun p ↦
      let x : RModASimplex p_C A k := (pullback.fst (rModAProj p_C A) inclAssocLM).app (op k) p
      SSet.yonedaEquiv
        (lift (𝟙 (stdSimplex.obj k : SSet.{u}))
          (SSet.const (ComposableArrows.mk₀ RMOperators.modObj)) ≫ x.map)
  naturality m n s := by
    cases m with | op m =>
    cases n with | op n =>
    let f : n ⟶ m := s.unop
    have hs : s = f.op := rfl
    rw [hs]
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    have hnat : (pullback.fst (rModAProj p_C A) inclAssocLM).app (op n)
        ((pullback (rModAProj p_C A) inclAssocLM).map f.op p) =
        (rModAObj p_C A).map f.op ((pullback.fst (rModAProj p_C A) inclAssocLM).app (op m) p) :=
      ConcreteCategory.congr_hom
        ((pullback.fst (rModAProj p_C A) inclAssocLM).naturality f.op) p
    change SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫
      ((pullback.fst (rModAProj p_C A) inclAssocLM).app (op n)
        ((pullback (rModAProj p_C A) inclAssocLM).map f.op p)).map) =
      C_tens.map f.op (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫
        ((pullback.fst (rModAProj p_C A) inclAssocLM).app (op m) p).map))
    rw [hnat, SSet.yonedaEquiv_naturality]
    congr 1

/-- The canonical `A`-bimodule `A` as a section `LM^⊗ ⟶ RMod_A(𝒞)^⊗` induced by `Pr_assoc ≫ A`. -/
noncomputable def aBimod {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) (hAp : A ≫ p_C = 𝟙 assocNerve.{u})
    (hA : IsOperadMap assocNerveProj (p_C ≫ assocNerveProj) A) :
    lmNerve.{u} ⟶ rModAObj p_C A where
  app n := ↾fun σ ↦
    { base := SSet.yonedaEquiv.symm σ
      map := (SSet.yonedaEquiv.symm σ ⊗ₘ 𝟙 rmNerve.{u}) ≫ prAssocNerve ≫ A
      over_pr := by rw [Category.assoc, Category.assoc, hAp, Category.comp_id]
      restrict_alg := by
        have h : (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ inclAssocRM) ≫
            (SSet.yonedaEquiv.symm σ ⊗ₘ 𝟙 rmNerve.{u}) =
            SSet.yonedaEquiv.symm σ ⊗ₘ inclAssocRM := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, h]
      preserves_inert := fun v e he ↦ by
        have hassoc : lift (stdSimplex.isTerminalObj₀.from _ ≫ v) e ≫
            (SSet.yonedaEquiv.symm σ ⊗ₘ 𝟙 rmNerve.{u}) ≫ prAssocNerve ≫ A =
            (lift (stdSimplex.isTerminalObj₀.from _ ≫ v) e ≫
              (SSet.yonedaEquiv.symm σ ⊗ₘ 𝟙 rmNerve.{u}) ≫ prAssocNerve) ≫ A := by
          simp only [Category.assoc]
        rw [hassoc]
        apply hA.2
        obtain ⟨⟨M, N, f, hef, hf⟩, -⟩ := he
        let X : LMOperators.{u} :=
          ((v ≫ SSet.yonedaEquiv.symm σ).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _))).obj 0
        let τ : ComposableArrows RMOperators.{u} 1 := SSet.yonedaEquiv e
        let β : τ.obj 0 ⟶ τ.obj 1 := τ.hom
        have hτ : e = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ β) := by
          apply SSet.yonedaEquiv.injective
          erw [Equiv.apply_symm_apply]
          exact ComposableArrows.ext₁ rfl rfl (by change β = 𝟙 _ ≫ β ≫ 𝟙 _; simp)
        have hβf : isInertFin β.1.1 := by
          have h1 := congrArg SSet.yonedaEquiv hef
          rw [SSet.yonedaEquiv_comp, hτ] at h1
          erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
          have h1' : ComposableArrows.mk₁ β.1.1 = ComposableArrows.mk₁ f :=
            (show ComposableArrows.mk₁ β.1.1 = rmNerveProj.app (op ⦋1⦌) (ComposableArrows.mk₁ β) from
              ComposableArrows.ext₁ rfl rfl (by change β.1.1 = 𝟙 _ ≫ β.1.1 ≫ 𝟙 _; simp)).trans h1
          have hobj0 : (τ.obj 0).1 = M :=
            congrArg (fun c : ComposableArrows FinitePointed.{u} 1 ↦ c.obj 0) h1'
          have hobj1 : (τ.obj 1).1 = N :=
            congrArg (fun c : ComposableArrows FinitePointed.{u} 1 ↦ c.obj 1) h1'
          subst hobj0 hobj1
          have hbf : β.1.1 = f := by
            have hc := Functor.congr_hom h1' (homOfLE (by decide : (0 : Fin 2) ≤ 1))
            simpa [ComposableArrows.mk₁] using hc
          exact hbf.symm ▸ hf
        let ψ : (X, τ.obj 0) ⟶ (X, τ.obj 1) := (𝟙 X, β)
        have hpr_eq : lift (stdSimplex.isTerminalObj₀.from _ ≫ v) e ≫
            (SSet.yonedaEquiv.symm σ ⊗ₘ 𝟙 rmNerve.{u}) ≫ prAssocNerve =
            SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (prAssoc.map ψ)) := by
          have hconst : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v ≫
              SSet.yonedaEquiv.symm σ =
              SSet.const (ComposableArrows.mk₀ X : lmNerve.{u} _⦋0⦌) := by
            have hv_eq : v ≫ SSet.yonedaEquiv.symm σ =
                SSet.const (ComposableArrows.mk₀ X : lmNerve.{u} _⦋0⦌) := by
              apply SSet.yonedaEquiv.injective
              exact ComposableArrows.ext₀ rfl
            rw [hv_eq]
            exact SSet.comp_const _ _
          have hv0 : ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v ≫
              SSet.yonedaEquiv.symm σ).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))) =
              ComposableArrows.mk₁ (𝟙 X) := by
            rw [hconst]
            exact ComposableArrows.ext₁ rfl rfl (by change 𝟙 X = 𝟙 X ≫ 𝟙 X ≫ 𝟙 X; simp)
          have he1 : (e.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))) = ComposableArrows.mk₁ β := by
            change SSet.yonedaEquiv e = ComposableArrows.mk₁ β
            rw [hτ]
            erw [Equiv.apply_symm_apply]
          apply SSet.yonedaEquiv.injective
          erw [Equiv.apply_symm_apply]
          change prAssocNerve.app (op ⦋1⦌)
            (((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ v ≫ SSet.yonedaEquiv.symm σ).app
              (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))), e.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))) =
            ComposableArrows.mk₁ (prAssoc.map ψ)
          rw [hv0, he1]
          exact ComposableArrows.ext₁ rfl rfl (by change prAssoc.map ψ = 𝟙 _ ≫ prAssoc.map ψ ≫ 𝟙 _; simp)
        rw [hpr_eq]
        have hinert : isInertFin (AssocOperators.projection.map (prAssoc.map ψ)) :=
          isInertFin_prAssoc_right X β hβf
        have := AssocOperators.isStronglyCocartesian_of_isInert (prAssoc.map ψ) hinert
        refine ⟨⟨_, _, AssocOperators.projection.map (prAssoc.map ψ), ?_, hinert⟩,
          isCocartesianEdge_nerveMap AssocOperators.projection (prAssoc.map ψ)⟩
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact ComposableArrows.ext₁ rfl rfl (by
          change AssocOperators.projection.map (prAssoc.map ψ) =
            𝟙 _ ≫ AssocOperators.projection.map (prAssoc.map ψ) ≫ 𝟙 _
          simp) }
  naturality m n s := by
    cases m with | op m =>
    cases n with | op n =>
    let f : n ⟶ m := s.unop
    have hs : s = f.op := rfl
    rw [hs]
    refine ConcreteCategory.hom_ext _ _ fun σ ↦
      RModASimplex.ext
        (by
          apply SSet.yonedaEquiv.injective
          change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (lmNerve.map f.op σ)) =
            SSet.yonedaEquiv (stdSimplex.map f ≫ SSet.yonedaEquiv.symm σ)
          rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply])
        (by
          have hbase : SSet.yonedaEquiv.symm (lmNerve.map f.op σ) =
              stdSimplex.map f ≫ SSet.yonedaEquiv.symm σ := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
          change (SSet.yonedaEquiv.symm (lmNerve.map f.op σ) ⊗ₘ 𝟙 rmNerve.{u}) ≫ prAssocNerve ≫ A =
            (stdSimplex.map f ▷ rmNerve.{u}) ≫
              (SSet.yonedaEquiv.symm σ ⊗ₘ 𝟙 rmNerve.{u}) ≫ prAssocNerve ≫ A
          rw [hbase, ← Category.assoc (stdSimplex.map f ▷ rmNerve.{u})]
          congr 1)

theorem aBimod_comp_proj {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) (hAp : A ≫ p_C = 𝟙 assocNerve.{u})
    (hA : IsOperadMap assocNerveProj (p_C ≫ assocNerveProj) A) :
    aBimod p_C A hAp hA ≫ rModAProj p_C A = 𝟙 lmNerve.{u} := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  cases n with | op k =>
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ) = σ
  exact Equiv.apply_symm_apply _ _

/-- Lift of `inclAssocLM ≫ aBimod` into the pullback `RMod_A(𝒞)^⊗ ×_{LM^⊗} Assoc^⊗`. -/
noncomputable def aBimodAssoc {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) (hAp : A ≫ p_C = 𝟙 assocNerve.{u})
    (hA : IsOperadMap assocNerveProj (p_C ≫ assocNerveProj) A) :
    assocNerve.{u} ⟶ pullback (rModAProj p_C A) inclAssocLM :=
  pullback.lift (inclAssocLM ≫ aBimod p_C A hAp hA) (𝟙 assocNerve.{u})
    (by rw [Category.assoc, aBimod_comp_proj, Category.comp_id, Category.id_comp])

theorem aBimodAssoc_comp_piA {C_tens : SSet.{u}} (p_C : C_tens ⟶ assocNerve.{u})
    (A : assocNerve.{u} ⟶ C_tens) (hAp : A ≫ p_C = 𝟙 assocNerve.{u})
    (hA : IsOperadMap assocNerveProj (p_C ≫ assocNerveProj) A) :
    aBimodAssoc p_C A hAp hA ≫ rModAPiA p_C A = A := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  cases n with | op k =>
  have hfst := ConcreteCategory.congr_hom
    (congr_app (pullback.lift_fst (f := rModAProj p_C A) (g := inclAssocLM)
      (inclAssocLM ≫ aBimod p_C A hAp hA) (𝟙 assocNerve.{u})
      (by rw [Category.assoc, aBimod_comp_proj, Category.comp_id, Category.id_comp])) (op k)) σ
  change SSet.yonedaEquiv (lift (𝟙 _) (SSet.const _) ≫
    ((pullback.fst (rModAProj p_C A) inclAssocLM).app (op k)
      ((aBimodAssoc p_C A hAp hA).app (op k) σ)).map) = A.app (op k) σ
  rw [show (pullback.fst (rModAProj p_C A) inclAssocLM).app (op k)
    ((aBimodAssoc p_C A hAp hA).app (op k) σ) = (aBimod p_C A hAp hA).app (op k) (inclAssocLM.app (op k) σ)
    from hfst]
  change SSet.yonedaEquiv
    (lift (𝟙 (stdSimplex.obj k : SSet.{u}))
        (SSet.const (ComposableArrows.mk₀ RMOperators.modObj)) ≫
      (SSet.yonedaEquiv.symm (inclAssocLM.app (op k) σ) ⊗ₘ 𝟙 rmNerve.{u}) ≫ prAssocNerve ≫ A) =
    A.app (op k) σ
  have hsymm : SSet.yonedaEquiv.symm (inclAssocLM.app (op k) σ) = SSet.yonedaEquiv.symm σ ≫ inclAssocLM := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hsymm, ← Category.assoc, ← Category.assoc]
  have hfac : lift (𝟙 (stdSimplex.obj k : SSet.{u}))
      (SSet.const (ComposableArrows.mk₀ RMOperators.modObj : rmNerve.{u} _⦋0⦌)) ≫
      (SSet.yonedaEquiv.symm σ ≫ inclAssocLM ⊗ₘ 𝟙 rmNerve.{u}) =
      SSet.yonedaEquiv.symm σ ≫
        lift inclAssocLM
          (SSet.const (ComposableArrows.mk₀ RMOperators.modObj : rmNerve.{u} _⦋0⦌)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
        CartesianMonoidalCategory.lift_snd]
      exact (SSet.comp_const _ _).symm
  have hcomp : lift inclAssocLM
      (SSet.const (ComposableArrows.mk₀ RMOperators.modObj : rmNerve.{u} _⦋0⦌)) ≫
      prAssocNerve ≫ A = A := by
    rw [← Category.assoc, prAssocNerve_ofAssoc_modObj, Category.id_comp]
  have hfinal : ((SSet.yonedaEquiv.symm σ ≫
      lift inclAssocLM
        (SSet.const (ComposableArrows.mk₀ RMOperators.modObj : rmNerve.{u} _⦋0⦌))) ≫
      prAssocNerve) ≫ A = SSet.yonedaEquiv.symm σ ≫ A := by
    rw [Category.assoc, Category.assoc, hcomp]
  rw [hfac, hfinal, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-! ### `LinFun_𝒞^𝒦(RMod_A(𝒞), ℳ)`, `LMod_A(ℳ)`, and the evaluation map `θ` -/

/-- The underlying fiber functor `RMod_A(𝒞) ⟶ ℳ` induced by a map `F : RMod_A(𝒞)^⊗ ⟶ ℳ^⊗`
over `LM^⊗`. -/
noncomputable def fiberFunctorOverLM {X Y : SSet.{u}} {p : X ⟶ lmNerve.{u}} {q : Y ⟶ lmNerve.{u}}
    (F : X ⟶ Y) (hF : F ≫ q = p) :
    strictFiber p (ComposableArrows.mk₀ LMOperators.modObj) ⟶
      strictFiber q (ComposableArrows.mk₀ LMOperators.modObj) :=
  pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
    (by rw [Category.assoc, hF, pullback.condition])

/-- `n`-simplex of `LinFun_𝒞^𝒦(RMod_A(𝒞), ℳ)` (HA Definition 4.6.2.7 and Remark 4.6.2.8). -/
structure LinFunColimSimplex (𝒦 : ObjectProperty SSet.{u}) {M_tens : SSet.{u}}
    (q_M : M_tens ⟶ lmNerve.{u}) (A : assocNerve.{u} ⟶ pullback q_M inclAssocLM)
    (n : SimplexCategoryᵒᵖ) where
  hom : (stdSimplex.obj n.unop : SSet.{u}) ⊗ rModAObj (pullback.snd q_M inclAssocLM) A ⟶ M_tens
  over_lm : hom ≫ q_M = snd _ _ ≫ rModAProj (pullback.snd q_M inclAssocLM) A
  restrict_alg :
    (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ
      pullback.fst (rModAProj (pullback.snd q_M inclAssocLM) A) inclAssocLM) ≫ hom =
    snd _ _ ≫ rModAPiA (pullback.snd q_M inclAssocLM) A ≫ pullback.fst q_M inclAssocLM
  vertex_cocart : ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n.unop,
    let Fv := lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫ hom
    ∀ e : (Δ[1] : SSet.{u}) ⟶ rModAObj (pullback.snd q_M inclAssocLM) A,
      IsCocartesianEdge (rModAProj (pullback.snd q_M inclAssocLM) A) e →
      IsCocartesianEdge q_M (e ≫ Fv)
  vertex_colim : ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n.unop,
    let Fv := lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫ hom
    have hFv : Fv ≫ q_M = rModAProj (pullback.snd q_M inclAssocLM) A := by
      rw [Category.assoc, over_lm, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
    PreservesColimitsIndexedBy 𝒦 (fiberFunctorOverLM Fv hFv)

theorem LinFunColimSimplex.ext {𝒦 : ObjectProperty SSet.{u}} {M_tens : SSet.{u}}
    {q_M : M_tens ⟶ lmNerve.{u}} {A : assocNerve.{u} ⟶ pullback q_M inclAssocLM}
    {n : SimplexCategoryᵒᵖ} {x y : LinFunColimSimplex 𝒦 q_M A n} (h : x.hom = y.hom) :
    x = y := by
  cases x; cases y; subst h; rfl

/-- The ∞-category `LinFun_𝒞^𝒦(RMod_A(𝒞), ℳ)` of `𝒞`-linear functors preserving `𝒦`-indexed
colimits (HA Definition 4.6.2.7 & Remark 4.6.2.8). -/
noncomputable abbrev linFunColim (𝒦 : ObjectProperty SSet.{u}) {M_tens : SSet.{u}}
    (q_M : M_tens ⟶ lmNerve.{u}) (A : assocNerve.{u} ⟶ pullback q_M inclAssocLM) : SSet.{u} where
  obj n := LinFunColimSimplex 𝒦 q_M A n
  map {m n} s := ↾fun x ↦
    { hom := (stdSimplex.map s.unop ▷ rModAObj (pullback.snd q_M inclAssocLM) A) ≫ x.hom
      over_lm := by rw [Category.assoc, x.over_lm, CartesianMonoidalCategory.whiskerRight_snd_assoc]
      restrict_alg := by
        have hcomm : (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ
            pullback.fst (rModAProj (pullback.snd q_M inclAssocLM) A) inclAssocLM) ≫
            (stdSimplex.map s.unop ▷ rModAObj (pullback.snd q_M inclAssocLM) A) =
            (stdSimplex.map s.unop ▷ _) ≫
              (𝟙 (stdSimplex.obj m.unop : SSet.{u}) ⊗ₘ
                pullback.fst (rModAProj (pullback.snd q_M inclAssocLM) A) inclAssocLM) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, hcomm, Category.assoc, x.restrict_alg,
          CartesianMonoidalCategory.whiskerRight_snd_assoc]
      vertex_cocart := fun v e he ↦ by
        let R := rModAObj (pullback.snd q_M inclAssocLM) A
        have hlift : lift (stdSimplex.isTerminalObj₀.from R ≫ v) (𝟙 R) ≫
            (stdSimplex.map s.unop ▷ R) =
            lift (stdSimplex.isTerminalObj₀.from R ≫ (v ≫ stdSimplex.map s.unop)) (𝟙 R) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        have hFv : lift (stdSimplex.isTerminalObj₀.from R ≫ v) (𝟙 R) ≫
            (stdSimplex.map s.unop ▷ R) ≫ x.hom =
            lift (stdSimplex.isTerminalObj₀.from R ≫ (v ≫ stdSimplex.map s.unop)) (𝟙 R) ≫ x.hom := by
          rw [← Category.assoc, hlift]
        rw [hFv]
        exact x.vertex_cocart (v ≫ stdSimplex.map s.unop) e he
      vertex_colim := fun v ↦ by
        let R := rModAObj (pullback.snd q_M inclAssocLM) A
        have hlift : lift (stdSimplex.isTerminalObj₀.from R ≫ v) (𝟙 R) ≫
            (stdSimplex.map s.unop ▷ R) =
            lift (stdSimplex.isTerminalObj₀.from R ≫ (v ≫ stdSimplex.map s.unop)) (𝟙 R) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        have hFv : lift (stdSimplex.isTerminalObj₀.from R ≫ v) (𝟙 R) ≫
            (stdSimplex.map s.unop ▷ R) ≫ x.hom =
            lift (stdSimplex.isTerminalObj₀.from R ≫ (v ≫ stdSimplex.map s.unop)) (𝟙 R) ≫ x.hom := by
          rw [← Category.assoc, hlift]
        have heq : fiberFunctorOverLM
            (lift (stdSimplex.isTerminalObj₀.from R ≫ v) (𝟙 R) ≫ (stdSimplex.map s.unop ▷ R) ≫ x.hom)
            (by rw [Category.assoc, Category.assoc, x.over_lm,
              CartesianMonoidalCategory.whiskerRight_snd_assoc,
              CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]) =
            fiberFunctorOverLM
              (lift (stdSimplex.isTerminalObj₀.from R ≫ (v ≫ stdSimplex.map s.unop)) (𝟙 R) ≫ x.hom)
              (by rw [Category.assoc, x.over_lm, CartesianMonoidalCategory.lift_snd_assoc,
                Category.id_comp]) := by
          apply pullback.hom_ext <;> simp [fiberFunctorOverLM, hFv]
        show PreservesColimitsIndexedBy 𝒦 (fiberFunctorOverLM _ _)
        rw [heq]
        exact x.vertex_colim (v ≫ stdSimplex.map s.unop) }
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦ LinFunColimSimplex.ext (by simp)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦
    LinFunColimSimplex.ext (by
      change (stdSimplex.map (f ≫ g).unop ▷ rModAObj (pullback.snd q_M inclAssocLM) A) ≫ x.hom =
        (stdSimplex.map g.unop ▷ rModAObj (pullback.snd q_M inclAssocLM) A) ≫
          (stdSimplex.map f.unop ▷ rModAObj (pullback.snd q_M inclAssocLM) A) ≫ x.hom
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← Functor.map_comp]
      rfl)

/-- Ambient simplicial set of sections `LM^⊗ ⟶ ℳ^⊗` over `LM^⊗` restricting to `A` on `Assoc^⊗`. -/
structure LModAAmbientSimplex {M_tens : SSet.{u}} (q_M : M_tens ⟶ lmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocLM) (n : SimplexCategoryᵒᵖ) where
  hom : (stdSimplex.obj n.unop : SSet.{u}) ⊗ lmNerve.{u} ⟶ M_tens
  over_lm : hom ≫ q_M = snd _ _
  restrict_alg :
    (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ inclAssocLM) ≫ hom =
    snd _ _ ≫ A ≫ pullback.fst q_M inclAssocLM

theorem LModAAmbientSimplex.ext {M_tens : SSet.{u}} {q_M : M_tens ⟶ lmNerve.{u}}
    {A : assocNerve.{u} ⟶ pullback q_M inclAssocLM} {n : SimplexCategoryᵒᵖ}
    {x y : LModAAmbientSimplex q_M A n} (h : x.hom = y.hom) : x = y := by
  cases x; cases y; subst h; rfl

noncomputable abbrev lModAAmbient {M_tens : SSet.{u}} (q_M : M_tens ⟶ lmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocLM) : SSet.{u} where
  obj n := LModAAmbientSimplex q_M A n
  map {m n} s := ↾fun x ↦
    { hom := (stdSimplex.map s.unop ▷ lmNerve.{u}) ≫ x.hom
      over_lm := by rw [Category.assoc, x.over_lm, CartesianMonoidalCategory.whiskerRight_snd]
      restrict_alg := by
        have hcomm : (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ inclAssocLM) ≫
            (stdSimplex.map s.unop ▷ lmNerve.{u}) =
            (stdSimplex.map s.unop ▷ assocNerve.{u}) ≫
              (𝟙 (stdSimplex.obj m.unop : SSet.{u}) ⊗ₘ inclAssocLM) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, hcomm, Category.assoc, x.restrict_alg,
          CartesianMonoidalCategory.whiskerRight_snd_assoc] }
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦ LModAAmbientSimplex.ext (by simp)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦
    LModAAmbientSimplex.ext (by
      change (stdSimplex.map (f ≫ g).unop ▷ lmNerve.{u}) ≫ x.hom =
        (stdSimplex.map g.unop ▷ lmNerve.{u}) ≫ (stdSimplex.map f.unop ▷ lmNerve.{u}) ≫ x.hom
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← Functor.map_comp]
      rfl)

/-- The ∞-category `LMod_A(ℳ)` of left `A`-module objects of `ℳ` (HA Definition 4.2.1.13 and
Notation 4.2.1.14), realized as the full simplicial subset of `lModAAmbient` spanned by maps of
∞-operads `LM^⊗ ⟶ ℳ^⊗`. -/
noncomputable def lModASubcomplex {M_tens : SSet.{u}} (q_M : M_tens ⟶ lmNerve.{u})
    (A : assocNerve.{u} ⟶ pullback q_M inclAssocLM) : (lModAAmbient q_M A).Subcomplex where
  obj n := { x | ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n.unop,
    IsOperadMap lmNerveProj (q_M ≫ lmNerveProj)
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫ x.hom) }
  map s x hx v := by
    have hlift : lift (stdSimplex.isTerminalObj₀.from lmNerve.{u} ≫ v) (𝟙 lmNerve.{u}) ≫
        (stdSimplex.map s.unop ▷ lmNerve.{u}) =
        lift (stdSimplex.isTerminalObj₀.from lmNerve.{u} ≫ (v ≫ stdSimplex.map s.unop))
          (𝟙 lmNerve.{u}) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change IsOperadMap lmNerveProj (q_M ≫ lmNerveProj)
      (lift (stdSimplex.isTerminalObj₀.from lmNerve.{u} ≫ v) (𝟙 lmNerve.{u}) ≫
        (stdSimplex.map s.unop ▷ lmNerve.{u}) ≫ x.hom)
    rw [← Category.assoc, hlift]
    exact hx (v ≫ stdSimplex.map s.unop)

/-- The canonical evaluation map `LinFun_𝒞^𝒦(RMod_A(𝒞), ℳ) ⟶ lModAAmbient` given by precomposition
with the `A`-bimodule `A` (Remark 4.6.2.9 followed by evaluation at `A`). -/
noncomputable def thetaAmbient (𝒦 : ObjectProperty SSet.{u}) {M_tens : SSet.{u}}
    (q_M : M_tens ⟶ lmNerve.{u}) (A : assocNerve.{u} ⟶ pullback q_M inclAssocLM)
    (hAp : A ≫ pullback.snd q_M inclAssocLM = 𝟙 assocNerve.{u})
    (hA : IsOperadMap assocNerveProj (pullback.snd q_M inclAssocLM ≫ assocNerveProj) A) :
    linFunColim 𝒦 q_M A ⟶ lModAAmbient q_M A where
  app n := ↾fun (x : LinFunColimSimplex 𝒦 q_M A n) ↦
    { hom := (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ
        aBimod (pullback.snd q_M inclAssocLM) A hAp hA) ≫ x.hom
      over_lm := by
        rw [Category.assoc, x.over_lm, ← Category.assoc,
          CartesianMonoidalCategory.tensorHom_snd, Category.assoc, aBimod_comp_proj,
          Category.comp_id]
      restrict_alg := by
        have hcomp : (𝟙 (stdSimplex.obj n.unop : SSet.{u}) ⊗ₘ inclAssocLM) ≫
            (𝟙 _ ⊗ₘ aBimod (pullback.snd q_M inclAssocLM) A hAp hA) =
            (𝟙 _ ⊗ₘ aBimodAssoc (pullback.snd q_M inclAssocLM) A hAp hA) ≫
              (𝟙 _ ⊗ₘ pullback.fst (rModAProj (pullback.snd q_M inclAssocLM) A) inclAssocLM) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [aBimodAssoc]
        rw [← Category.assoc, hcomp, Category.assoc, x.restrict_alg, ← Category.assoc,
          CartesianMonoidalCategory.tensorHom_snd, Category.assoc, ← Category.assoc
          (aBimodAssoc _ _ _ _), aBimodAssoc_comp_piA] }
  naturality _ _ s := ConcreteCategory.hom_ext _ _ fun (x : LinFunColimSimplex 𝒦 q_M A _) ↦
    LModAAmbientSimplex.ext (by
      change (𝟙 _ ⊗ₘ aBimod (pullback.snd q_M inclAssocLM) A hAp hA) ≫
          (stdSimplex.map s.unop ▷ _) ≫ x.hom =
        (stdSimplex.map s.unop ▷ _) ≫
          (𝟙 _ ⊗ₘ aBimod (pullback.snd q_M inclAssocLM) A hAp hA) ≫ x.hom
      rw [← Category.assoc, ← Category.assoc]
      congr 1)

/-- Canonical product equivalence `A ⊗ B ⟶ ∏ᶜ ![A, B]` indexed by `ULift (Fin 2)`. -/
noncomputable def pairToPi₂ {F : ULift.{u} (Fin 2) → SSet.{u}} :
    F ⟨⟨0, by decide⟩⟩ ⊗ F ⟨⟨1, by decide⟩⟩ ⟶ ∏ᶜ F :=
  Limits.Pi.lift fun i ↦ match i with
    | ⟨⟨0, _⟩⟩ => fst _ _
    | ⟨⟨1, _⟩⟩ => snd _ _

end Ch04S08S04I001Helpers

namespace HASpec

open Ch04S08S04I001Helpers

/-- Higher Algebra, Theorem 4.8.4.1 (September 18, 2017, pp. 730–731). Let `𝒦` be a collection of
simplicial sets which includes `N(Δ)^op`, let `𝒞^⊗` be a monoidal ∞-category, and let `ℳ` be an
∞-category left-tensored over `𝒞`. Assume that `𝒞` and `ℳ` admit `𝒦`-indexed colimits, and that
the tensor product functors `𝒞 × 𝒞 → 𝒞` and `𝒞 × ℳ → ℳ` preserve `𝒦`-indexed colimits separately
in each variable. Let `A` be an algebra object of `𝒞`, and let `θ` denote the composition
`LinFun_𝒞^𝒦(RMod_A(𝒞), ℳ) ⊆ LinFun_𝒞(RMod_A(𝒞), ℳ) → Fun(LMod_A(RMod_A(𝒞)), LMod_A(ℳ)) → LMod_A(ℳ)`
given by Remark 4.6.2.9 followed by evaluation at the `A`-bimodule given by `A`. Then `θ` is an
equivalence of ∞-categories.

The pair `(𝒞^⊗, ℳ)` is encoded by a coCartesian fibration of ∞-operads `q_M : M_tens ⟶ N(LM^⊗)`
(HA Definition 4.2.1.19), with `𝒞^⊗ := M_tens ×_{N(LM^⊗)} N(Assoc^⊗)`, underlying ∞-categories
`𝒞 := (M_tens)_a` and `ℳ := (M_tens)_m`, and tensor/action functors characterized by
`IsTensorFunctor`. The right-module ∞-category left-tensored over `𝒞` is `rModAObj` (dual of HA
Construction 4.3.2.2 and Notation 4.3.3.6), and `thetaAmbient` is precomposition with the canonical
`A`-bimodule `aBimod` (`Pr_assoc ≫ A`). Since `lModASubcomplex.ι` is a monomorphism, the existence
of a factorization `θ` through `LMod_A(ℳ)` that is a categorical equivalence asserts both that
`thetaAmbient` lands in `LMod_A(ℳ)` and that the resulting functor `θ` is an equivalence of
∞-categories. -/
def linearFunctorsFromRightModules : Prop :=
  ∀ (𝒦 : ObjectProperty SSet.{u}),
    𝒦 (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) →
    ∀ (M_tens : SSet.{u}) [M_tens.Quasicategory] (q_M : M_tens ⟶ lmNerve.{u}),
      IsOperadCocartesianFibration lmNerveProj q_M →
      let C_tens : SSet.{u} := pullback q_M inclAssocLM
      let p_C : C_tens ⟶ assocNerve.{u} := pullback.snd q_M inclAssocLM
      let C : SSet.{u} := strictFiber q_M (ComposableArrows.mk₀ LMOperators.algObj)
      let M : SSet.{u} := strictFiber q_M (ComposableArrows.mk₀ LMOperators.modObj)
      let algProjEdges : ∀ _ : ULift.{u} (Fin 2),
          Edge (X := lmNerve.{u}) (ComposableArrows.mk₀ LMOperators.algPair)
            (ComposableArrows.mk₀ LMOperators.algObj) :=
        fun i ↦ nerve.edgeMk (LMOperators.algProj i)
      let algMulEdge :
          Edge (X := lmNerve.{u}) (ComposableArrows.mk₀ LMOperators.algPair)
            (ComposableArrows.mk₀ LMOperators.algObj) :=
        nerve.edgeMk LMOperators.algMul
      let actProjEdges : ∀ i : ULift.{u} (Fin 2),
          Edge (X := lmNerve.{u}) (ComposableArrows.mk₀ LMOperators.actPair)
            (ComposableArrows.mk₀ (LMOperators.actTarget i)) :=
        fun i ↦ nerve.edgeMk (LMOperators.actProj i)
      let actMulEdge :
          Edge (X := lmNerve.{u}) (ComposableArrows.mk₀ LMOperators.actPair)
            (ComposableArrows.mk₀ LMOperators.modObj) :=
        nerve.edgeMk LMOperators.actMul
      AdmitsColimitsIndexedBy 𝒦 C →
      AdmitsColimitsIndexedBy 𝒦 M →
      (∀ T_C : (∏ᶜ fun _ : ULift.{u} (Fin 2) ↦ C) ⟶ C,
        IsTensorFunctor q_M algProjEdges algMulEdge T_C →
        PreservesColimitsSeparatelyIndexedBy 𝒦 (pairToPi₂ ≫ T_C)) →
      (∀ T_M : (∏ᶜ fun i : ULift.{u} (Fin 2) ↦
          strictFiber q_M (ComposableArrows.mk₀ (LMOperators.actTarget i))) ⟶ M,
        IsTensorFunctor q_M actProjEdges actMulEdge T_M →
        PreservesColimitsSeparatelyIndexedBy 𝒦 (pairToPi₂ ≫ T_M)) →
      ∀ (A : assocNerve.{u} ⟶ C_tens)
        (hAp : A ≫ p_C = 𝟙 assocNerve.{u})
        (hA : IsOperadMap assocNerveProj (p_C ≫ assocNerveProj) A),
        ∃ θ : linFunColim 𝒦 q_M A ⟶ (lModASubcomplex q_M A : SSet.{u}),
          θ ≫ (lModASubcomplex q_M A).ι = thetaAmbient 𝒦 q_M A hAp hA ∧
          IsCategoricalEquivalence θ

end HASpec
