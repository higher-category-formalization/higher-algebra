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

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift isTerminalTensorUnit)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  overMappingSpace)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

namespace Bimodules

noncomputable section

/-! ### Operadic definitions (HA Definitions 2.1.1.10, 2.1.2.3, 2.1.2.7, 2.1.2.10, 2.1.2.13, 2.1.3.1) -/

/-- Inert morphisms in `Fin∗`. -/
def inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i

/-- The inert projection `ρⁱ : ⟨n⟩ ⟶ ⟨1⟩` in `Fin∗`. -/
def ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
  ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩

/-- ∞-operad structure over `N(Fin∗)` (HA Definition 2.1.1.10). -/
def isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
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

/-- Inert edges in an ∞-operad over `N(Fin∗)`. -/
def inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
    IsCocartesianEdge p e

/-- Maps of ∞-operads over `N(Fin∗)`. -/
def isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
  F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)

/-- Fibrations of ∞-operads (HA Definition 2.1.2.10). -/
def isOperadFibration {X O : SSet.{u}} [X.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
  isInfinityOperad X (p ≫ r) ∧ isOperadMap (p ≫ r) r p ∧ IsCategoricalFibration p

/-- CoCartesian fibrations of ∞-operads (HA Definition 2.1.2.13). -/
def isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
  IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)

/-- Relative mapping space over `S`. -/
abbrev FunOver {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
  overMappingSpace (Over.mk a) (Over.mk p)

/-- Underlying morphism of a vertex of `FunOver a p`. -/
def overMap {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (FunOver a p) _⦋0⦌) : P ⟶ X :=
  lift (𝟙 P) (SSet.stdSimplex.isTerminalObj₀.from P) ≫
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p a Δ[0]
      (SSet.yonedaEquiv.symm F)).val

theorem overMap_over {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (FunOver a p) _⦋0⦌) :
    overMap F ≫ p = a := by
  dsimp only [overMap]
  rw [Category.assoc, (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p a Δ[0]
    (SSet.yonedaEquiv.symm F)).property, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
    Category.id_comp]

attribute [irreducible] overMap

/-- ∞-category of algebra objects `Alg_{P/O}(X)` (HA Definition 2.1.3.1). -/
def AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
    (FunOver α p).Subcomplex :=
  fullSubcategory (FunOver α p) fun F ↦
    isOperadMap (α ≫ r) (p ≫ r) (overMap (HomotopyCategory.objEquiv F))

/-! ### The categories `Assoc⊗`, `LM⊗`, `RM⊗`, and `BM⊗` -/

/-- Objects of `Assoc⊗`. -/
@[ext]
structure AssocObj : Type u where
  base : FinitePointed.{u}

/-- Morphisms of `Assoc⊗`: pointed maps with linear orderings on fibers. -/
def AssocHom (X Y : AssocObj.{u}) : Type u :=
  { p : (X.base ⟶ Y.base) × (ULift.{u} (Fin Y.base.arity) → List (ULift.{u} (Fin X.base.arity))) //
    (∀ j, (p.2 j).Nodup) ∧
    (∀ j i, i ∈ p.2 j ↔ p.1.toFun (some i) = some j) }

def assocId (X : AssocObj.{u}) : AssocHom X X :=
  ⟨(𝟙 X.base, fun j ↦ [j]),
    ⟨fun _ ↦ List.nodup_singleton _, fun _ _ ↦ by simp [CategoryStruct.id, Pointed.Hom.id]⟩⟩

def assocComp {X Y Z : AssocObj.{u}} (α : AssocHom X Y) (β : AssocHom Y Z) : AssocHom X Z :=
  ⟨(α.1.1 ≫ β.1.1, fun k ↦ (β.1.2 k).flatMap α.1.2),
    ⟨fun k ↦ List.nodup_flatMap.2
      ⟨fun j _ ↦ α.2.1 j,
        (β.2.1 k).imp fun {j₁ j₂} hne i hi₁ hi₂ ↦
          hne (Option.some.inj (((α.2.2 j₁ i).1 hi₁).symm.trans ((α.2.2 j₂ i).1 hi₂)))⟩,
     fun k i ↦ by
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨j, hj, hij⟩
        change β.1.1.toFun (α.1.1.toFun (some i)) = some k
        rw [(α.2.2 j i).1 hij, (β.2.2 k j).1 hj]
      · intro hik
        change β.1.1.toFun (α.1.1.toFun (some i)) = some k at hik
        cases h1 : α.1.1.toFun (some i) with
        | none => rw [h1, β.1.1.map_point] at hik; cases hik
        | some j => exact ⟨j, (β.2.2 k j).2 (by rwa [h1] at hik), (α.2.2 j i).2 h1⟩⟩⟩

instance instCategoryAssocObj : SmallCategory AssocObj.{u} where
  Hom := AssocHom
  id := assocId
  comp := @assocComp
  id_comp α := Subtype.ext (Prod.ext (Category.id_comp α.1.1)
    (funext fun j ↦ by simp [assocComp, assocId]))
  comp_id α := Subtype.ext (Prod.ext (Category.comp_id α.1.1)
    (funext fun j ↦ by simp [assocComp, assocId]))
  assoc α β γ := Subtype.ext (Prod.ext (Category.assoc α.1.1 β.1.1 γ.1.1)
    (funext fun k ↦ by simp [assocComp, List.flatMap_assoc]))

/-- Objects of `LM⊗`. -/
@[ext]
structure LMObj : Type u where
  base : FinitePointed.{u}
  isModule : ULift.{u} (Fin base.arity) → Bool

/-- Morphisms of `LM⊗` (HA Definition 4.2.1.7): module element is maximal in each module fiber. -/
def LMHom (X Y : LMObj.{u}) : Type u :=
  { α : AssocHom ⟨X.base⟩ ⟨Y.base⟩ //
    (∀ i j, X.isModule i = true → α.1.1.toFun (some i) = some j → Y.isModule j = true) ∧
    ∀ j, Y.isModule j = true →
      ∃ (es : List (ULift.{u} (Fin X.base.arity))) (m : ULift.{u} (Fin X.base.arity)),
        α.1.2 j = es ++ [m] ∧ (∀ i ∈ es, X.isModule i = false) ∧ X.isModule m = true }

def lmId (X : LMObj.{u}) : LMHom X X :=
  ⟨assocId ⟨X.base⟩,
    ⟨fun i j h1 h2 ↦ by
      simp only [assocId, CategoryStruct.id, Pointed.Hom.id, id_eq, Option.some.injEq] at h2
      subst h2; exact h1,
    fun j hj ↦ ⟨[], j, rfl, (fun _ h ↦ by cases h), hj⟩⟩⟩

def lmComp {X Y Z : LMObj.{u}} (α : LMHom X Y) (β : LMHom Y Z) : LMHom X Z :=
  ⟨assocComp α.1 β.1,
    ⟨fun i k hi hik ↦ by
      change β.1.1.1.toFun (α.1.1.1.toFun (some i)) = some k at hik
      cases h1 : α.1.1.1.toFun (some i) with
      | none => rw [h1, β.1.1.1.map_point] at hik; cases hik
      | some j => exact β.2.1 j k (α.2.1 i j hi h1) (by rwa [h1] at hik),
    fun k hk ↦ by
      obtain ⟨es2, j0, hβ, hes2, hj0⟩ := β.2.2 k hk
      obtain ⟨es1, m0, hα, hes1, hm0⟩ := α.2.2 j0 hj0
      refine ⟨es2.flatMap α.1.1.2 ++ es1, m0, ?_, ?_, hm0⟩
      · change (β.1.1.2 k).flatMap α.1.1.2 = _
        rw [hβ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hα, List.append_assoc]
      · intro i hi
        rcases List.mem_append.1 hi with hi2 | hi1
        · rw [List.mem_flatMap] at hi2
          obtain ⟨j, hj, hij⟩ := hi2
          cases hx : X.isModule i with
          | false => rfl
          | true =>
            have htrue := α.2.1 i j hx ((α.1.2.2 j i).1 hij)
            exact absurd (htrue.symm.trans (hes2 j hj)) (by decide)
        · exact hes1 i hi1⟩⟩

instance instCategoryLMObj : SmallCategory LMObj.{u} where
  Hom := LMHom
  id := lmId
  comp := @lmComp
  id_comp α := Subtype.ext (Subtype.ext (Prod.ext (Category.id_comp α.1.1.1)
    (funext fun j ↦ by simp [lmComp, lmId, assocComp, assocId])))
  comp_id α := Subtype.ext (Subtype.ext (Prod.ext (Category.comp_id α.1.1.1)
    (funext fun j ↦ by simp [lmComp, lmId, assocComp, assocId])))
  assoc α β γ := Subtype.ext (Subtype.ext (Prod.ext (Category.assoc α.1.1.1 β.1.1.1 γ.1.1.1)
    (funext fun k ↦ by simp [lmComp, assocComp, List.flatMap_assoc])))

/-- Objects of `RM⊗` (HA Variant 4.2.1.36). -/
@[ext]
structure RMObj : Type u where
  base : FinitePointed.{u}
  isModule : ULift.{u} (Fin base.arity) → Bool

/-- Morphisms of `RM⊗`: module element is minimal in each module fiber (`m :: es`). -/
def RMHom (X Y : RMObj.{u}) : Type u :=
  { α : AssocHom ⟨X.base⟩ ⟨Y.base⟩ //
    (∀ i j, X.isModule i = true → α.1.1.toFun (some i) = some j → Y.isModule j = true) ∧
    ∀ j, Y.isModule j = true →
      ∃ (m : ULift.{u} (Fin X.base.arity)) (es : List (ULift.{u} (Fin X.base.arity))),
        α.1.2 j = m :: es ∧ X.isModule m = true ∧ (∀ i ∈ es, X.isModule i = false) }

def rmId (X : RMObj.{u}) : RMHom X X :=
  ⟨assocId ⟨X.base⟩,
    ⟨fun i j h1 h2 ↦ by
      simp only [assocId, CategoryStruct.id, Pointed.Hom.id, id_eq, Option.some.injEq] at h2
      subst h2; exact h1,
    fun j hj ↦ ⟨j, [], rfl, hj, (fun _ h ↦ by cases h)⟩⟩⟩

def rmComp {X Y Z : RMObj.{u}} (α : RMHom X Y) (β : RMHom Y Z) : RMHom X Z :=
  ⟨assocComp α.1 β.1,
    ⟨fun i k hi hik ↦ by
      change β.1.1.1.toFun (α.1.1.1.toFun (some i)) = some k at hik
      cases h1 : α.1.1.1.toFun (some i) with
      | none => rw [h1, β.1.1.1.map_point] at hik; cases hik
      | some j => exact β.2.1 j k (α.2.1 i j hi h1) (by rwa [h1] at hik),
    fun k hk ↦ by
      obtain ⟨j0, es2, hβ, hj0, hes2⟩ := β.2.2 k hk
      obtain ⟨m0, es1, hα, hm0, hes1⟩ := α.2.2 j0 hj0
      refine ⟨m0, es1 ++ es2.flatMap α.1.1.2, ?_, hm0, ?_⟩
      · change (β.1.1.2 k).flatMap α.1.1.2 = _
        rw [hβ, List.flatMap_cons, hα, List.cons_append]
      · intro i hi
        rcases List.mem_append.1 hi with hi1 | hi2
        · exact hes1 i hi1
        · rw [List.mem_flatMap] at hi2
          obtain ⟨j, hj, hij⟩ := hi2
          cases hx : X.isModule i with
          | false => rfl
          | true =>
            have htrue := α.2.1 i j hx ((α.1.2.2 j i).1 hij)
            exact absurd (htrue.symm.trans (hes2 j hj)) (by decide)⟩⟩

instance instCategoryRMObj : SmallCategory RMObj.{u} where
  Hom := RMHom
  id := rmId
  comp := @rmComp
  id_comp α := Subtype.ext (Subtype.ext (Prod.ext (Category.id_comp α.1.1.1)
    (funext fun j ↦ by simp [rmComp, rmId, assocComp, assocId])))
  comp_id α := Subtype.ext (Subtype.ext (Prod.ext (Category.comp_id α.1.1.1)
    (funext fun j ↦ by simp [rmComp, rmId, assocComp, assocId])))
  assoc α β γ := Subtype.ext (Subtype.ext (Prod.ext (Category.assoc α.1.1.1 β.1.1.1 γ.1.1.1)
    (funext fun k ↦ by simp [rmComp, assocComp, List.flatMap_assoc])))

/-- The three colors `a₋ = 0`, `m = 1`, `a₊ = 2` of `BM⊗` (HA Definition 4.3.1.1). -/
abbrev BMColor : Type := Fin 3
abbrev bmAMinus : BMColor := 0
abbrev bmMod : BMColor := 1
abbrev bmAPlus : BMColor := 2

/-- Objects of `BM⊗` (HA Notation 4.3.1.5). -/
@[ext]
structure BMObj : Type u where
  base : FinitePointed.{u}
  color : ULift.{u} (Fin base.arity) → BMColor

/-- Morphisms of `BM⊗` (HA Notation 4.3.1.5(2)). -/
def BMHom (X Y : BMObj.{u}) : Type u :=
  { α : AssocHom ⟨X.base⟩ ⟨Y.base⟩ //
    (∀ j, Y.color j = bmAMinus → ∀ i ∈ α.1.2 j, X.color i = bmAMinus) ∧
    (∀ j, Y.color j = bmAPlus → ∀ i ∈ α.1.2 j, X.color i = bmAPlus) ∧
    (∀ j, Y.color j = bmMod →
      ∃ (ls : List (ULift.{u} (Fin X.base.arity))) (m : ULift.{u} (Fin X.base.arity))
        (rs : List (ULift.{u} (Fin X.base.arity))),
        α.1.2 j = ls ++ [m] ++ rs ∧
        (∀ i ∈ ls, X.color i = bmAMinus) ∧ X.color m = bmMod ∧
        (∀ i ∈ rs, X.color i = bmAPlus)) }

def bmId (X : BMObj.{u}) : BMHom X X :=
  ⟨assocId ⟨X.base⟩,
    ⟨fun j hj i hi ↦ by simp [assocId] at hi; subst hi; exact hj,
     fun j hj i hi ↦ by simp [assocId] at hi; subst hi; exact hj,
     fun j hj ↦ ⟨[], j, [], rfl, (fun _ h ↦ by cases h), hj, (fun _ h ↦ by cases h)⟩⟩⟩

def bmComp {X Y Z : BMObj.{u}} (α : BMHom X Y) (β : BMHom Y Z) : BMHom X Z :=
  ⟨assocComp α.1 β.1,
    ⟨fun k hk i hi ↦ by
      rw [show (assocComp α.1 β.1).1.2 k = (β.1.1.2 k).flatMap α.1.1.2 from rfl,
        List.mem_flatMap] at hi
      obtain ⟨j, hj, hij⟩ := hi
      exact α.2.1 j (β.2.1 k hk j hj) i hij,
     fun k hk i hi ↦ by
      rw [show (assocComp α.1 β.1).1.2 k = (β.1.1.2 k).flatMap α.1.1.2 from rfl,
        List.mem_flatMap] at hi
      obtain ⟨j, hj, hij⟩ := hi
      exact α.2.2.1 j (β.2.2.1 k hk j hj) i hij,
     fun k hk ↦ by
      obtain ⟨ls₂, j₀, rs₂, hβ, hls₂, hj₀, hrs₂⟩ := β.2.2.2 k hk
      obtain ⟨ls₁, m₀, rs₁, hα, hls₁, hm₀, hrs₁⟩ := α.2.2.2 j₀ hj₀
      refine ⟨ls₂.flatMap α.1.1.2 ++ ls₁, m₀, rs₁ ++ rs₂.flatMap α.1.1.2, ?_, ?_, hm₀, ?_⟩
      · change (β.1.1.2 k).flatMap α.1.1.2 = _
        rw [hβ, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hα]
        simp only [List.append_assoc]
      · intro i hi
        rcases List.mem_append.1 hi with hi₂ | hi₁
        · rw [List.mem_flatMap] at hi₂
          obtain ⟨j, hj, hij⟩ := hi₂
          exact α.2.1 j (hls₂ j hj) i hij
        · exact hls₁ i hi₁
      · intro i hi
        rcases List.mem_append.1 hi with hi₁ | hi₂
        · exact hrs₁ i hi₁
        · rw [List.mem_flatMap] at hi₂
          obtain ⟨j, hj, hij⟩ := hi₂
          exact α.2.2.1 j (hrs₂ j hj) i hij⟩⟩

instance instCategoryBMObj : SmallCategory BMObj.{u} where
  Hom := BMHom
  id := bmId
  comp := @bmComp
  id_comp α := Subtype.ext (Subtype.ext (Prod.ext (Category.id_comp α.1.1.1)
    (funext fun j ↦ by simp [bmComp, bmId, assocComp, assocId])))
  comp_id α := Subtype.ext (Subtype.ext (Prod.ext (Category.comp_id α.1.1.1)
    (funext fun j ↦ by simp [bmComp, bmId, assocComp, assocId])))
  assoc α β γ := Subtype.ext (Subtype.ext (Prod.ext (Category.assoc α.1.1.1 β.1.1.1 γ.1.1.1)
    (funext fun k ↦ by simp [bmComp, assocComp, List.flatMap_assoc])))

/-! ### Forgetful functors, embeddings, and distinguished objects -/

def assocForget : AssocObj.{u} ⥤ FinitePointed.{u} where
  obj X := X.base
  map α := α.1.1

def lmForget : LMObj.{u} ⥤ FinitePointed.{u} where
  obj X := X.base
  map α := α.1.1.1

def rmForget : RMObj.{u} ⥤ FinitePointed.{u} where
  obj X := X.base
  map α := α.1.1.1

def bmForget : BMObj.{u} ⥤ FinitePointed.{u} where
  obj X := X.base
  map α := α.1.1.1

/-- The canonical embedding `LM⊗ ↪ BM⊗` (HA Remark 4.3.1.9). -/
def lmToBM : LMObj.{u} ⥤ BMObj.{u} where
  obj X := ⟨X.base, fun i ↦ if X.isModule i then bmMod else bmAMinus⟩
  map {X Y} α :=
    ⟨α.1,
      ⟨fun j hj i hi ↦ by
        have hY : Y.isModule j = false := by
          cases h : Y.isModule j <;> simp [h, bmMod, bmAMinus] at hj ⊢
        cases hX : X.isModule i with
        | false => simp [hX]
        | true =>
          have := α.2.1 i j hX ((α.1.2.2 j i).1 hi)
          exact absurd (this.symm.trans hY) (by decide),
       fun j hj ↦ by cases h : Y.isModule j <;> simp [h, bmMod, bmAMinus, bmAPlus] at hj,
       fun j hj ↦ by
        have hY : Y.isModule j = true := by
          cases h : Y.isModule j <;> simp [h, bmMod, bmAMinus] at hj ⊢
        obtain ⟨es, m, hα, hes, hm⟩ := α.2.2 j hY
        exact ⟨es, m, [], by simpa using hα, fun i hi ↦ by simp [hes i hi], by simp [hm],
          fun _ h ↦ by cases h⟩⟩⟩

/-- The canonical embedding `RM⊗ ↪ BM⊗` (HA Remark 4.3.1.9). -/
def rmToBM : RMObj.{u} ⥤ BMObj.{u} where
  obj X := ⟨X.base, fun i ↦ if X.isModule i then bmMod else bmAPlus⟩
  map {X Y} α :=
    ⟨α.1,
      ⟨fun j hj ↦ by cases h : Y.isModule j <;> simp [h, bmMod, bmAMinus, bmAPlus] at hj,
       fun j hj i hi ↦ by
        have hY : Y.isModule j = false := by
          cases h : Y.isModule j <;> simp [h, bmMod, bmAPlus] at hj ⊢
        cases hX : X.isModule i with
        | false => simp [hX]
        | true =>
          have := α.2.1 i j hX ((α.1.2.2 j i).1 hi)
          exact absurd (this.symm.trans hY) (by decide),
       fun j hj ↦ by
        have hY : Y.isModule j = true := by
          cases h : Y.isModule j <;> simp [h, bmMod, bmAPlus] at hj ⊢
        obtain ⟨m, es, hα, hm, hes⟩ := α.2.2 j hY
        exact ⟨[], m, es, by simpa using hα, (fun _ h ↦ by cases h), by simp [hm],
          fun i hi ↦ by simp [hes i hi]⟩⟩⟩

/-- The canonical embedding `Assoc⊗ ↪ LM⊗` onto the `a`-color. -/
def assocToLM : AssocObj.{u} ⥤ LMObj.{u} where
  obj X := ⟨X.base, fun _ ↦ false⟩
  map α := ⟨α, ⟨fun _ _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩⟩

/-- The canonical embedding `Assoc⊗ ↪ RM⊗` onto the `a`-color. -/
def assocToRM : AssocObj.{u} ⥤ RMObj.{u} where
  obj X := ⟨X.base, fun _ ↦ false⟩
  map α := ⟨α, ⟨fun _ _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩⟩

abbrev Assoc : SSet.{u} := nerve AssocObj.{u}
abbrev LM : SSet.{u} := nerve LMObj.{u}
abbrev RM : SSet.{u} := nerve RMObj.{u}
abbrev BM : SSet.{u} := nerve BMObj.{u}

def assocMap : Assoc.{u} ⟶ FinitePointed.nerve.{u} := nerveMap assocForget
def lmMap : LM.{u} ⟶ FinitePointed.nerve.{u} := nerveMap lmForget
def rmMap : RM.{u} ⟶ FinitePointed.nerve.{u} := nerveMap rmForget
def bmMap : BM.{u} ⟶ FinitePointed.nerve.{u} := nerveMap bmForget

def lmIncl : LM.{u} ⟶ BM.{u} := nerveMap lmToBM
def rmIncl : RM.{u} ⟶ BM.{u} := nerveMap rmToBM
def assocMinusInclLM : Assoc.{u} ⟶ LM.{u} := nerveMap assocToLM
def assocPlusInclRM : Assoc.{u} ⟶ RM.{u} := nerveMap assocToRM
def assocMinusInclBM : Assoc.{u} ⟶ BM.{u} := assocMinusInclLM ≫ lmIncl
def assocPlusInclBM : Assoc.{u} ⟶ BM.{u} := assocPlusInclRM ≫ rmIncl

abbrev objZeroA : AssocObj.{u} := ⟨FinitePointed.obj 0⟩
abbrev objOneA : AssocObj.{u} := ⟨FinitePointed.obj 1⟩

/-- The unique active unit morphism `⟨0⟩ ⟶ ⟨1⟩` in `Assoc⊗`. -/
def unitMorAssoc : objZeroA.{u} ⟶ objOneA.{u} :=
  ⟨(⟨fun _ ↦ none, rfl⟩, fun _ ↦ []),
    ⟨fun _ ↦ List.nodup_nil, fun _ i ↦ i.down.elim0⟩⟩

abbrev objLM_a : LMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ false⟩
abbrev objLM_m : LMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ true⟩
abbrev objRM_a : RMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ false⟩
abbrev objRM_m : RMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ true⟩

/-! ### Construction 4.3.2.1: the pairing functor `Pr : LM⊗ × RM⊗ ⥤ BM⊗` -/

/-- The lexicographically ordered active subset `K = (⟨m⟩° × T) ∪ (S × ⟨n⟩°) ⊆ ⟨m⟩° × ⟨n⟩°`
of Construction 4.3.2.1(1). -/
def prElems (X : LMObj.{u}) (Y : RMObj.{u}) : List (Fin X.base.arity × Fin Y.base.arity) :=
  (List.finRange X.base.arity).flatMap fun i ↦
    ((List.finRange Y.base.arity).filter fun j ↦ X.isModule ⟨i⟩ || Y.isModule ⟨j⟩).map (i, ·)

theorem mem_prElems (X : LMObj.{u}) (Y : RMObj.{u}) (p : Fin X.base.arity × Fin Y.base.arity) :
    p ∈ prElems X Y ↔ X.isModule ⟨p.1⟩ = true ∨ Y.isModule ⟨p.2⟩ = true := by
  rcases p with ⟨i, j⟩
  simp only [prElems, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, Bool.or_eq_true]
  constructor
  · rintro ⟨i', j', h, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact h
  · intro h; exact ⟨i, j, h, rfl⟩

theorem nodup_prElems (X : LMObj.{u}) (Y : RMObj.{u}) : (prElems X Y).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ ↦ ?_, ?_⟩
  · exact ((List.nodup_finRange _).filter _).map fun _ _ h ↦ (Prod.mk.inj h).2
  · exact (List.nodup_finRange _).imp fun {i₁ i₂} hne p hp₁ hp₂ ↦ by
      simp only [List.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm

def prPair (X : LMObj.{u}) (Y : RMObj.{u}) (k : ULift.{u} (Fin (prElems X Y).length)) :
    Fin X.base.arity × Fin Y.base.arity :=
  (prElems X Y)[k.down]

theorem prPair_mem (X : LMObj.{u}) (Y : RMObj.{u}) (k : ULift.{u} (Fin (prElems X Y).length)) :
    prPair X Y k ∈ prElems X Y :=
  List.getElem_mem _

def prIdx (X : LMObj.{u}) (Y : RMObj.{u}) (p : Fin X.base.arity × Fin Y.base.arity)
    (hp : p ∈ prElems X Y) : ULift.{u} (Fin (prElems X Y).length) :=
  ⟨⟨(prElems X Y).idxOf p, List.idxOf_lt_length_iff.2 hp⟩⟩

theorem prPair_prIdx (X : LMObj.{u}) (Y : RMObj.{u}) (p : Fin X.base.arity × Fin Y.base.arity)
    (hp : p ∈ prElems X Y) : prPair X Y (prIdx X Y p hp) = p :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.2 hp)

theorem prIdx_prPair (X : LMObj.{u}) (Y : RMObj.{u}) (k : ULift.{u} (Fin (prElems X Y).length)) :
    prIdx X Y (prPair X Y k) (prPair_mem X Y k) = k := by
  apply ULift.ext; apply Fin.ext
  exact List.Nodup.idxOf_getElem (nodup_prElems X Y) k.down.val k.down.isLt

/-- Object assignment of `Pr : LM⊗ × RM⊗ ⥤ BM⊗` (HA Construction 4.3.2.1(1)). -/
abbrev prObj (X : LMObj.{u}) (Y : RMObj.{u}) : BMObj.{u} where
  base := FinitePointed.obj (prElems X Y).length
  color k :=
    let p := prPair X Y k
    if X.isModule ⟨p.1⟩ then
      if Y.isModule ⟨p.2⟩ then bmMod else bmAPlus
    else bmAMinus

/-- Underlying pointed map `γ` of `Pr(α, β)` (HA Construction 4.3.2.1(2)(i)). -/
def prBaseMap {X X' : LMObj.{u}} {Y Y' : RMObj.{u}} (α : LMHom X X') (β : RMHom Y Y') :
    (prObj X Y).base ⟶ (prObj X' Y').base where
  toFun
    | none => none
    | some k =>
      let p := prPair X Y k
      match h1 : α.1.1.1.toFun (some ⟨p.1⟩), h2 : β.1.1.1.toFun (some ⟨p.2⟩) with
      | some i', some j' =>
        have hmem : (i'.down, j'.down) ∈ prElems X' Y' := by
          rw [mem_prElems]
          rcases (mem_prElems X Y p).1 (prPair_mem X Y k) with hX | hY
          · exact Or.inl (α.2.1 ⟨p.1⟩ i' hX h1)
          · exact Or.inr (β.2.1 ⟨p.2⟩ j' hY h2)
        some (prIdx X' Y' (i'.down, j'.down) hmem)
      | _, _ => none
  map_point := rfl

/-- Ordered list of active pairs in `γ⁻¹{(i', j')}` (HA Construction 4.3.2.1(2)(ii)–(iv)). -/
def prFiberPairs {X X' : LMObj.{u}} {Y Y' : RMObj.{u}} (α : LMHom X X') (β : RMHom Y Y')
    (i' : Fin X'.base.arity) (j' : Fin Y'.base.arity) :
    List (Fin X.base.arity × Fin Y.base.arity) :=
  let aX := (α.1.1.2 ⟨i'⟩).filter fun i ↦ !X.isModule i
  let mX := (α.1.1.2 ⟨i'⟩).filter fun i ↦ X.isModule i
  let mY := (β.1.1.2 ⟨j'⟩).filter fun j ↦ Y.isModule j
  let aY := (β.1.1.2 ⟨j'⟩).filter fun j ↦ !Y.isModule j
  (aX.flatMap fun i ↦ mY.map fun j ↦ (i.down, j.down)) ++
  (mX.flatMap fun i ↦ mY.map fun j ↦ (i.down, j.down)) ++
  (mX.flatMap fun i ↦ aY.map fun j ↦ (i.down, j.down))

theorem mem_prFiberPairs {X X' : LMObj.{u}} {Y Y' : RMObj.{u}}
    (α : LMHom X X') (β : RMHom Y Y') (i' : Fin X'.base.arity) (j' : Fin Y'.base.arity)
    (p : Fin X.base.arity × Fin Y.base.arity) :
    p ∈ prFiberPairs α β i' j' ↔
      (X.isModule ⟨p.1⟩ = true ∨ Y.isModule ⟨p.2⟩ = true) ∧
      ⟨p.1⟩ ∈ α.1.1.2 ⟨i'⟩ ∧ ⟨p.2⟩ ∈ β.1.1.2 ⟨j'⟩ := by
  rcases p with ⟨i, j⟩
  simp only [prFiberPairs, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map,
    Bool.not_eq_true']
  constructor
  · rintro ((⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, heq⟩ | ⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, heq⟩) |
        ⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, heq⟩)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨Or.inr hb2, ha1, hb1⟩
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨Or.inl ha2, ha1, hb1⟩
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨Or.inl ha2, ha1, hb1⟩
  · rintro ⟨hmod, hi, hj⟩
    cases hX : X.isModule ⟨i⟩ <;> cases hY : Y.isModule ⟨j⟩
    · simp [hX, hY] at hmod
    · exact Or.inl (Or.inl ⟨⟨i⟩, ⟨hi, hX⟩, ⟨j⟩, ⟨hj, hY⟩, rfl⟩)
    · exact Or.inr ⟨⟨i⟩, ⟨hi, hX⟩, ⟨j⟩, ⟨hj, hY⟩, rfl⟩
    · exact Or.inl (Or.inr ⟨⟨i⟩, ⟨hi, hX⟩, ⟨j⟩, ⟨hj, hY⟩, rfl⟩)

theorem nodup_prFiberPairs {X X' : LMObj.{u}} {Y Y' : RMObj.{u}}
    (α : LMHom X X') (β : RMHom Y Y') (i' : Fin X'.base.arity) (j' : Fin Y'.base.arity) :
    (prFiberPairs α β i' j').Nodup := by
  have hblk : ∀ (l₁ : List (ULift.{u} (Fin X.base.arity)))
      (l₂ : List (ULift.{u} (Fin Y.base.arity))), l₁.Nodup → l₂.Nodup →
      (l₁.flatMap fun i ↦ l₂.map fun j ↦ (i.down, j.down)).Nodup := fun l₁ l₂ h₁ h₂ ↦
    List.nodup_flatMap.2 ⟨fun i _ ↦ h₂.map fun _ _ h ↦ ULift.ext (Prod.mk.inj h).2,
      h₁.imp fun {a b} hne p hp₁ hp₂ ↦ by
        simp only [List.mem_map] at hp₁ hp₂
        rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, h⟩
        exact hne (ULift.ext (Prod.mk.inj h).1.symm)⟩
  dsimp only [prFiberPairs]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hblk _ _ ((α.1.2.1 _).filter _) ((β.1.2.1 _).filter _),
    hblk _ _ ((α.1.2.1 _).filter _) ((β.1.2.1 _).filter _), ?_⟩,
    hblk _ _ ((α.1.2.1 _).filter _) ((β.1.2.1 _).filter _), ?_⟩
  · intro p hp₁ q hp₂ heqp; subst heqp
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map, Bool.not_eq_true'] at hp₁ hp₂
    rcases hp₁ with ⟨a, ⟨_, ha⟩, b, ⟨_, _⟩, rfl⟩
    rcases hp₂ with ⟨a', ⟨_, ha'⟩, b', ⟨_, _⟩, heq⟩
    rcases Prod.mk.inj heq with ⟨h1, _⟩
    have : a' = a := ULift.ext h1; subst this
    exact absurd (ha.symm.trans ha') (by decide)
  · intro p hp₁ q hp₂ heqp; subst heqp
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map,
      Bool.not_eq_true'] at hp₁ hp₂
    rcases hp₂ with ⟨a', ⟨_, _⟩, b', ⟨_, hb'⟩, heq⟩
    rcases hp₁ with ⟨a, ⟨_, _⟩, b, ⟨_, hb⟩, rfl⟩ | ⟨a, ⟨_, _⟩, b, ⟨_, hb⟩, rfl⟩ <;>
    · rcases Prod.mk.inj heq with ⟨_, h2⟩
      have : b' = b := ULift.ext h2; subst this
      exact absurd (hb.symm.trans hb') (by decide)

/-- Ordered fiber of `Pr(α, β)` over `k' ∈ (prObj X' Y').base`. -/
def prFiber {X X' : LMObj.{u}} {Y Y' : RMObj.{u}} (α : LMHom X X') (β : RMHom Y Y')
    (k' : ULift.{u} (Fin (prElems X' Y').length)) : List (ULift.{u} (Fin (prElems X Y).length)) :=
  (prFiberPairs α β (prPair X' Y' k').1 (prPair X' Y' k').2).pmap (prIdx X Y) fun p hp ↦
    (mem_prElems X Y p).2 ((mem_prFiberPairs α β _ _ p).1 hp).1

theorem prBaseMap_eq_some_iff {X X' : LMObj.{u}} {Y Y' : RMObj.{u}}
    (α : LMHom X X') (β : RMHom Y Y')
    (k : ULift.{u} (Fin (prElems X Y).length)) (k' : ULift.{u} (Fin (prElems X' Y').length)) :
    (prBaseMap α β).toFun (some k) = some k' ↔
      α.1.1.1.toFun (some ⟨(prPair X Y k).1⟩) = some ⟨(prPair X' Y' k').1⟩ ∧
      β.1.1.1.toFun (some ⟨(prPair X Y k).2⟩) = some ⟨(prPair X' Y' k').2⟩ := by
  dsimp only [prBaseMap]
  split
  · rename_i i' j' h1 h2
    simp only [Option.some.injEq]
    constructor
    · intro hk
      have hpair := congrArg (prPair X' Y') hk
      rw [prPair_prIdx] at hpair
      rcases Prod.mk.inj hpair with ⟨hi, hj⟩
      exact ⟨by rw [h1]; exact congrArg some (ULift.ext hi),
        by rw [h2]; exact congrArg some (ULift.ext hj)⟩
    · rintro ⟨hi, hj⟩
      have hi' : i' = ⟨(prPair X' Y' k').1⟩ := Option.some.inj (h1.symm.trans hi)
      have hj' : j' = ⟨(prPair X' Y' k').2⟩ := Option.some.inj (h2.symm.trans hj)
      have hpair : (i'.down, j'.down) = prPair X' Y' k' := Prod.ext (congrArg ULift.down hi')
        (congrArg ULift.down hj')
      have hidx : ∀ (p₁ p₂ : Fin X'.base.arity × Fin Y'.base.arity)
          (h₁ : p₁ ∈ prElems X' Y') (h₂ : p₂ ∈ prElems X' Y'),
          p₁ = p₂ → prIdx X' Y' p₁ h₁ = prIdx X' Y' p₂ h₂ := by
        rintro p _ _ _ rfl; rfl
      exact (hidx _ _ _ (prPair_mem X' Y' k') hpair).trans (prIdx_prPair X' Y' k')
  · rename_i hnone
    constructor
    · intro h; cases h
    · rintro ⟨hi, hj⟩; exact absurd hj (hnone _ _ hi)

/-- Morphism assignment `Pr(α, β)` of `Pr : LM⊗ × RM⊗ ⥤ BM⊗` (HA Construction 4.3.2.1(2)). -/
def prHom {X X' : LMObj.{u}} {Y Y' : RMObj.{u}} (α : LMHom X X') (β : RMHom Y Y') :
    BMHom (prObj X Y) (prObj X' Y') :=
  ⟨⟨(prBaseMap α β, prFiber α β),
    ⟨fun k' ↦ (nodup_prFiberPairs α β _ _).pmap fun a ha b hb hab ↦ by
      have := congrArg (prPair X Y) hab; rwa [prPair_prIdx, prPair_prIdx] at this,
     fun k' k ↦ by
      dsimp only [prFiber]
      rw [prBaseMap_eq_some_iff, List.mem_pmap]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [prPair_prIdx]
        obtain ⟨_, hi, hj⟩ := (mem_prFiberPairs α β _ _ p).1 hp
        exact ⟨(α.1.2.2 _ _).1 hi, (β.1.2.2 _ _).1 hj⟩
      · rintro ⟨hi, hj⟩
        refine ⟨prPair X Y k, ?_, prIdx_prPair X Y k⟩
        exact (mem_prFiberPairs α β _ _ _).2
          ⟨(mem_prElems X Y _).1 (prPair_mem X Y k), (α.1.2.2 _ _).2 hi, (β.1.2.2 _ _).2 hj⟩⟩⟩,
   ⟨fun k' hk' k hk ↦ by
      dsimp only [prObj] at hk' ⊢
      have hX' : X'.isModule ⟨(prPair X' Y' k').1⟩ = false := by
        cases h : X'.isModule ⟨(prPair X' Y' k').1⟩ with
        | false => rfl
        | true =>
          cases h2 : Y'.isModule ⟨(prPair X' Y' k').2⟩ <;>
            simp [h, h2, bmMod, bmAMinus, bmAPlus] at hk'
      have hY' : Y'.isModule ⟨(prPair X' Y' k').2⟩ = true := by
        rcases (mem_prElems X' Y' _).1 (prPair_mem X' Y' k') with h1 | h2
        · exact absurd (h1.symm.trans hX') (by decide)
        · exact h2
      dsimp only [prFiber] at hk
      rw [List.mem_pmap] at hk
      rcases hk with ⟨p, hp, rfl⟩
      rw [prPair_prIdx]
      obtain ⟨hmod, hi, _⟩ := (mem_prFiberPairs α β _ _ p).1 hp
      cases hX : X.isModule ⟨p.1⟩ with
      | false => simp
      | true =>
        exact absurd ((α.2.1 _ _ hX ((α.1.2.2 _ _).1 hi)).symm.trans hX') (by decide),
    fun k' hk' k hk ↦ by
      dsimp only [prObj] at hk' ⊢
      have hX' : X'.isModule ⟨(prPair X' Y' k').1⟩ = true := by
        cases h : X'.isModule ⟨(prPair X' Y' k').1⟩ with
        | true => rfl
        | false => simp [h, bmAMinus, bmAPlus] at hk'
      have hY' : Y'.isModule ⟨(prPair X' Y' k').2⟩ = false := by
        cases h : Y'.isModule ⟨(prPair X' Y' k').2⟩ with
        | false => rfl
        | true => simp [hX', h, bmMod, bmAPlus] at hk'
      dsimp only [prFiber] at hk
      rw [List.mem_pmap] at hk
      rcases hk with ⟨p, hp, rfl⟩
      rw [prPair_prIdx]
      obtain ⟨hmod, _, hj⟩ := (mem_prFiberPairs α β _ _ p).1 hp
      have hY : Y.isModule ⟨p.2⟩ = false := by
        cases h : Y.isModule ⟨p.2⟩ with
        | false => rfl
        | true => exact absurd ((β.2.1 _ _ h ((β.1.2.2 _ _).1 hj)).symm.trans hY') (by decide)
      have hX : X.isModule ⟨p.1⟩ = true := by
        rcases hmod with h1 | h2
        · exact h1
        · exact absurd (h2.symm.trans hY) (by decide)
      simp [hX, hY],
    fun k' hk' ↦ by
      dsimp only [prObj] at hk'
      have hX' : X'.isModule ⟨(prPair X' Y' k').1⟩ = true := by
        cases h : X'.isModule ⟨(prPair X' Y' k').1⟩ with
        | true => rfl
        | false => simp [h, bmMod, bmAMinus] at hk'
      have hY' : Y'.isModule ⟨(prPair X' Y' k').2⟩ = true := by
        cases h : Y'.isModule ⟨(prPair X' Y' k').2⟩ with
        | true => rfl
        | false => simp [hX', h, bmMod, bmAPlus] at hk'
      obtain ⟨esX, mX, hα, hesX, hmX⟩ := α.2.2 ⟨(prPair X' Y' k').1⟩ hX'
      obtain ⟨mY, esY, hβ, hmY, hesY⟩ := β.2.2 ⟨(prPair X' Y' k').2⟩ hY'
      have haX : (α.1.1.2 ⟨(prPair X' Y' k').1⟩).filter (fun i ↦ !X.isModule i) = esX := by
        rw [hα, List.filter_append, List.filter_cons, List.filter_nil, hmX,
          List.filter_eq_self.2 (fun i hi ↦ by simp [hesX i hi])]
        simp
      have hmX' : (α.1.1.2 ⟨(prPair X' Y' k').1⟩).filter (fun i ↦ X.isModule i) = [mX] := by
        rw [hα, List.filter_append, List.filter_cons, List.filter_nil, hmX,
          List.filter_eq_nil_iff.2 (fun i hi ↦ by simp [hesX i hi])]
        simp
      have hmY' : (β.1.1.2 ⟨(prPair X' Y' k').2⟩).filter (fun j ↦ Y.isModule j) = [mY] := by
        rw [hβ, List.filter_cons, hmY,
          List.filter_eq_nil_iff.2 (fun j hj ↦ by simp [hesY j hj])]
        simp
      have haY : (β.1.1.2 ⟨(prPair X' Y' k').2⟩).filter (fun j ↦ !Y.isModule j) = esY := by
        rw [hβ, List.filter_cons, hmY,
          List.filter_eq_self.2 (fun j hj ↦ by simp [hesY j hj])]
        simp
      have hfp : prFiberPairs α β (prPair X' Y' k').1 (prPair X' Y' k').2 =
          (esX.map fun i ↦ (i.down, mY.down)) ++ [(mX.down, mY.down)] ++
          (esY.map fun j ↦ (mX.down, j.down)) := by
        dsimp only [prFiberPairs]
        rw [haX, hmX', hmY', haY]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
          List.map_nil]
        congr 2
        have hfm : ∀ l : List (ULift.{u} (Fin X.base.arity)),
            l.flatMap (fun i ↦ [(i.down, mY.down)]) = l.map (fun i ↦ (i.down, mY.down)) := by
          intro l; induction l with | nil => rfl | cons a t ih => simp [ih]
        exact hfm esX
      have hmMem : (mX.down, mY.down) ∈ prElems X Y := (mem_prElems X Y _).2 (Or.inl hmX)
      refine ⟨esX.pmap (fun i hi ↦ prIdx X Y (i.down, mY.down) ((mem_prElems X Y _).2 (Or.inr hmY)))
            (fun _ _ ↦ trivial),
        prIdx X Y (mX.down, mY.down) hmMem,
        esY.pmap (fun j hj ↦ prIdx X Y (mX.down, j.down) ((mem_prElems X Y _).2 (Or.inl hmX)))
            (fun _ _ ↦ trivial),
        ?_, ?_, ?_, ?_⟩
      · dsimp only [prFiber]
        have hcongr : ∀ (l₁ l₂ : List (Fin X.base.arity × Fin Y.base.arity))
            (h₁ : ∀ p ∈ l₁, p ∈ prElems X Y) (h₂ : ∀ p ∈ l₂, p ∈ prElems X Y),
            l₁ = l₂ → l₁.pmap (prIdx X Y) h₁ = l₂.pmap (prIdx X Y) h₂ := by
          rintro l _ h₁ h₂ rfl; rfl
        rw [hcongr _ _ _ (fun p hp ↦ (mem_prElems X Y p).2 (by
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
          rcases hp with (⟨i, _, rfl⟩ | rfl) | ⟨j, _, rfl⟩
          · exact Or.inr hmY
          · exact Or.inl hmX
          · exact Or.inl hmX)) hfp]
        simp only [List.pmap_append, List.pmap_map, List.pmap_cons,
          List.append_assoc, List.cons_append, List.nil_append]
        have hpmL : ∀ (l : List (ULift.{u} (Fin X.base.arity)))
            (h : ∀ a ∈ l, (a.down, mY.down) ∈ prElems X Y),
            l.pmap (fun a h ↦ prIdx X Y (a.down, mY.down) h) h =
              l.map (fun a ↦ prIdx X Y (a.down, mY.down) ((mem_prElems X Y _).2 (Or.inr hmY))) := by
          intro l; induction l with | nil => intro _; rfl | cons a t ih => intro h; simp [ih]
        have hpmR : ∀ (l : List (ULift.{u} (Fin Y.base.arity)))
            (h : ∀ a ∈ l, (mX.down, a.down) ∈ prElems X Y),
            l.pmap (fun a h ↦ prIdx X Y (mX.down, a.down) h) h =
              l.map (fun a ↦ prIdx X Y (mX.down, a.down) ((mem_prElems X Y _).2 (Or.inl hmX))) := by
          intro l; induction l with | nil => intro _; rfl | cons a t ih => intro h; simp [ih]
        simp only [List.pmap_eq_map]
        rw [hpmL, hpmR]
      · intro k hk
        rw [List.mem_pmap] at hk
        rcases hk with ⟨i, hi, _, rfl⟩
        dsimp only [prObj]; rw [prPair_prIdx]; simp [hesX i hi]
      · dsimp only [prObj]; rw [prPair_prIdx]; simp [hmX, hmY]
      · intro k hk
        rw [List.mem_pmap] at hk
        rcases hk with ⟨j, hj, _, rfl⟩
        dsimp only [prObj]; rw [prPair_prIdx]; simp [hmX, hesY j hj]⟩⟩

theorem prFiberPairs_id (X : LMObj.{u}) (Y : RMObj.{u})
    (i : Fin X.base.arity) (j : Fin Y.base.arity)
    (h : X.isModule ⟨i⟩ = true ∨ Y.isModule ⟨j⟩ = true) :
    prFiberPairs (lmId X) (rmId Y) i j = [(i, j)] := by
  dsimp only [prFiberPairs, lmId, rmId, assocId]
  cases hX : X.isModule ⟨i⟩ <;> cases hY : Y.isModule ⟨j⟩
  · simp [hX, hY] at h
  · simp [hX, hY]
  · simp [hX, hY]
  · simp [hX, hY]

theorem prFiberPairs_comp {X₁ X₂ X₃ : LMObj.{u}} {Y₁ Y₂ Y₃ : RMObj.{u}}
    (α₁ : LMHom X₁ X₂) (α₂ : LMHom X₂ X₃) (β₁ : RMHom Y₁ Y₂) (β₂ : RMHom Y₂ Y₃)
    (i₃ : Fin X₃.base.arity) (j₃ : Fin Y₃.base.arity)
    (h₃ : X₃.isModule ⟨i₃⟩ = true ∨ Y₃.isModule ⟨j₃⟩ = true) :
    prFiberPairs (lmComp α₁ α₂) (rmComp β₁ β₂) i₃ j₃ =
      (prFiberPairs α₂ β₂ i₃ j₃).flatMap fun p ↦ prFiberPairs α₁ β₁ p.1 p.2 := by
  have hfm : ∀ {α : Type u} {β : Type} (l : List α) (f : α → β),
      (l.flatMap fun a ↦ [f a]) = l.map f := fun l f ↦ by
    induction l with | nil => rfl | cons a t ih => simp [ih]
  have hfnil : ∀ {α : Type u} {β : Type} (l : List α),
      (l.flatMap fun _ ↦ ([] : List β)) = [] := fun l ↦ by
    induction l with | nil => rfl | cons a t ih => simp [ih]
  have hLM_nil : ∀ (A B : LMObj.{u}) (f : LMHom A B) (i : ULift.{u} (Fin B.base.arity)),
      B.isModule i = false → (f.1.1.2 i).filter (fun a ↦ A.isModule a) = [] := by
    intro A B f i hi
    rw [List.filter_eq_nil_iff]
    intro a ha
    cases hA : A.isModule a with
    | false => simp
    | true => exact absurd ((f.2.1 a i hA ((f.1.2.2 i a).1 ha)).symm.trans hi) (by decide)
  have hLM_all : ∀ (A B : LMObj.{u}) (f : LMHom A B) (i : ULift.{u} (Fin B.base.arity)),
      B.isModule i = false → (f.1.1.2 i).filter (fun a ↦ !A.isModule a) = f.1.1.2 i := by
    intro A B f i hi
    rw [List.filter_eq_self]
    intro a ha
    cases hA : A.isModule a with
    | false => simp
    | true => exact absurd ((f.2.1 a i hA ((f.1.2.2 i a).1 ha)).symm.trans hi) (by decide)
  have hRM_nil : ∀ (A B : RMObj.{u}) (f : RMHom A B) (j : ULift.{u} (Fin B.base.arity)),
      B.isModule j = false → (f.1.1.2 j).filter (fun a ↦ A.isModule a) = [] := by
    intro A B f j hj
    rw [List.filter_eq_nil_iff]
    intro a ha
    cases hA : A.isModule a with
    | false => simp
    | true => exact absurd ((f.2.1 a j hA ((f.1.2.2 j a).1 ha)).symm.trans hj) (by decide)
  have hRM_all : ∀ (A B : RMObj.{u}) (f : RMHom A B) (j : ULift.{u} (Fin B.base.arity)),
      B.isModule j = false → (f.1.1.2 j).filter (fun a ↦ !A.isModule a) = f.1.1.2 j := by
    intro A B f j hj
    rw [List.filter_eq_self]
    intro a ha
    cases hA : A.isModule a with
    | false => simp
    | true => exact absurd ((f.2.1 a j hA ((f.1.2.2 j a).1 ha)).symm.trans hj) (by decide)
  cases hX₃ : X₃.isModule ⟨i₃⟩ <;> cases hY₃ : Y₃.isModule ⟨j₃⟩
  · simp [hX₃, hY₃] at h₃
  · -- Case (false, true)
    obtain ⟨m₂, es₂, hβ₂, hm₂, hes₂⟩ := β₂.2.2 ⟨j₃⟩ hY₃
    obtain ⟨m₁, es₁, hβ₁, hm₁, hes₁⟩ := β₁.2.2 m₂ hm₂
    have hmY₂ : (β₂.1.1.2 ⟨j₃⟩).filter (fun j ↦ Y₂.isModule j) = [m₂] := by
      rw [hβ₂, List.filter_cons, hm₂,
        List.filter_eq_nil_iff.2 (fun j hj ↦ by simp [hes₂ j hj])]
      simp
    have hmY₁ : (β₁.1.1.2 m₂).filter (fun j ↦ Y₁.isModule j) = [m₁] := by
      rw [hβ₁, List.filter_cons, hm₁,
        List.filter_eq_nil_iff.2 (fun j hj ↦ by simp [hes₁ j hj])]
      simp
    have hmY₁₂ : ((rmComp β₁ β₂).1.1.2 ⟨j₃⟩).filter (fun j ↦ Y₁.isModule j) = [m₁] := by
      change ((β₂.1.1.2 ⟨j₃⟩).flatMap β₁.1.1.2).filter (fun j ↦ Y₁.isModule j) = [m₁]
      rw [hβ₂, List.flatMap_cons, List.filter_append, hmY₁]
      have hnil : (es₂.flatMap β₁.1.1.2).filter (fun j ↦ Y₁.isModule j) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj; rw [List.mem_flatMap] at hj; rcases hj with ⟨b, hb, hjb⟩
        have := hRM_nil Y₁ Y₂ β₁ b (hes₂ b hb)
        rw [List.filter_eq_nil_iff] at this; exact this j hjb
      rw [hnil, List.append_nil]
    dsimp only [prFiberPairs]
    rw [hLM_nil X₁ X₃ (lmComp α₁ α₂) ⟨i₃⟩ hX₃, hLM_all X₁ X₃ (lmComp α₁ α₂) ⟨i₃⟩ hX₃,
      hLM_nil X₂ X₃ α₂ ⟨i₃⟩ hX₃, hLM_all X₂ X₃ α₂ ⟨i₃⟩ hX₃, hmY₂, hmY₁₂]
    simp only [List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
    rw [hfm, hfm, List.flatMap_map]
    change ((α₂.1.1.2 ⟨i₃⟩).flatMap α₁.1.1.2).map (fun i ↦ (i.down, m₁.down)) =
      (α₂.1.1.2 ⟨i₃⟩).flatMap fun i₂ ↦ prFiberPairs α₁ β₁ i₂.down m₂.down
    rw [List.map_flatMap]
    refine List.flatMap_congr fun i₂ hi₂ ↦ ?_
    have hi₂f : X₂.isModule i₂ = false := by
      cases h : X₂.isModule i₂ with
      | false => rfl
      | true => exact absurd ((α₂.2.1 i₂ ⟨i₃⟩ h ((α₂.1.2.2 _ _).1 hi₂)).symm.trans hX₃) (by decide)
    dsimp only [prFiberPairs]
    rw [hLM_nil X₁ X₂ α₁ i₂ hi₂f, hLM_all X₁ X₂ α₁ i₂ hi₂f, hmY₁]
    simp only [List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
    exact (hfm _ _).symm
  · -- Case (true, false)
    obtain ⟨es₂, m₂, hα₂, hes₂, hm₂⟩ := α₂.2.2 ⟨i₃⟩ hX₃
    obtain ⟨es₁, m₁, hα₁, hes₁, hm₁⟩ := α₁.2.2 m₂ hm₂
    have hmX₂ : (α₂.1.1.2 ⟨i₃⟩).filter (fun i ↦ X₂.isModule i) = [m₂] := by
      rw [hα₂, List.filter_append, List.filter_cons, List.filter_nil, hm₂,
        List.filter_eq_nil_iff.2 (fun i hi ↦ by simp [hes₂ i hi])]
      simp
    have hmX₁ : (α₁.1.1.2 m₂).filter (fun i ↦ X₁.isModule i) = [m₁] := by
      rw [hα₁, List.filter_append, List.filter_cons, List.filter_nil, hm₁,
        List.filter_eq_nil_iff.2 (fun i hi ↦ by simp [hes₁ i hi])]
      simp
    have hmX₁₂ : ((lmComp α₁ α₂).1.1.2 ⟨i₃⟩).filter (fun i ↦ X₁.isModule i) = [m₁] := by
      change ((α₂.1.1.2 ⟨i₃⟩).flatMap α₁.1.1.2).filter (fun i ↦ X₁.isModule i) = [m₁]
      rw [hα₂, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.filter_append, hmX₁]
      have hnil : (es₂.flatMap α₁.1.1.2).filter (fun i ↦ X₁.isModule i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i hi; rw [List.mem_flatMap] at hi; rcases hi with ⟨a, ha, hia⟩
        have := hLM_nil X₁ X₂ α₁ a (hes₂ a ha)
        rw [List.filter_eq_nil_iff] at this; exact this i hia
      rw [hnil, List.nil_append]
    dsimp only [prFiberPairs]
    rw [hRM_nil Y₁ Y₃ (rmComp β₁ β₂) ⟨j₃⟩ hY₃, hRM_all Y₁ Y₃ (rmComp β₁ β₂) ⟨j₃⟩ hY₃,
      hRM_nil Y₂ Y₃ β₂ ⟨j₃⟩ hY₃, hRM_all Y₂ Y₃ β₂ ⟨j₃⟩ hY₃, hmX₂, hmX₁₂]
    simp only [List.map_nil, hfnil, List.flatMap_nil, List.nil_append, List.flatMap_cons,
      List.append_nil, List.flatMap_map]
    change ((β₂.1.1.2 ⟨j₃⟩).flatMap β₁.1.1.2).map (fun j ↦ (m₁.down, j.down)) =
      (β₂.1.1.2 ⟨j₃⟩).flatMap fun j₂ ↦ prFiberPairs α₁ β₁ m₂.down j₂.down
    rw [List.map_flatMap]
    refine List.flatMap_congr fun j₂ hj₂ ↦ ?_
    have hj₂f : Y₂.isModule j₂ = false := by
      cases h : Y₂.isModule j₂ with
      | false => rfl
      | true => exact absurd ((β₂.2.1 j₂ ⟨j₃⟩ h ((β₂.1.2.2 _ _).1 hj₂)).symm.trans hY₃) (by decide)
    dsimp only [prFiberPairs]
    rw [hRM_nil Y₁ Y₂ β₁ j₂ hj₂f, hRM_all Y₁ Y₂ β₁ j₂ hj₂f, hmX₁]
    simp only [List.map_nil, hfnil, List.flatMap_nil, List.nil_append, List.flatMap_cons,
      List.append_nil]
  · -- Case (true, true)
    obtain ⟨esX₂, mX₂, hα₂, hesX₂, hmX₂⟩ := α₂.2.2 ⟨i₃⟩ hX₃
    obtain ⟨esX₁, mX₁, hα₁, hesX₁, hmX₁⟩ := α₁.2.2 mX₂ hmX₂
    obtain ⟨mY₂, esY₂, hβ₂, hmY₂, hesY₂⟩ := β₂.2.2 ⟨j₃⟩ hY₃
    obtain ⟨mY₁, esY₁, hβ₁, hmY₁, hesY₁⟩ := β₁.2.2 mY₂ hmY₂
    have hsplitLM : ∀ (A B : LMObj.{u}) (f : LMHom A B) (i : ULift.{u} (Fin B.base.arity))
        (es : List (ULift.{u} (Fin A.base.arity))) (m : ULift.{u} (Fin A.base.arity)),
        f.1.1.2 i = es ++ [m] → (∀ a ∈ es, A.isModule a = false) → A.isModule m = true →
        (f.1.1.2 i).filter (fun a ↦ !A.isModule a) = es ∧
        (f.1.1.2 i).filter (fun a ↦ A.isModule a) = [m] := fun A B f i es m hf hes hm ↦ by
      rw [hf, List.filter_append, List.filter_append, List.filter_cons, List.filter_cons,
        List.filter_nil, List.filter_nil, hm]
      refine ⟨?_, ?_⟩
      · rw [List.filter_eq_self.2 (fun a ha ↦ by simp [hes a ha])]; simp
      · rw [List.filter_eq_nil_iff.2 (fun a ha ↦ by simp [hes a ha])]; simp
    have hsplitRM : ∀ (A B : RMObj.{u}) (f : RMHom A B) (j : ULift.{u} (Fin B.base.arity))
        (m : ULift.{u} (Fin A.base.arity)) (es : List (ULift.{u} (Fin A.base.arity))),
        f.1.1.2 j = m :: es → A.isModule m = true → (∀ a ∈ es, A.isModule a = false) →
        (f.1.1.2 j).filter (fun a ↦ A.isModule a) = [m] ∧
        (f.1.1.2 j).filter (fun a ↦ !A.isModule a) = es := fun A B f j m es hf hm hes ↦ by
      rw [hf, List.filter_cons, List.filter_cons, hm]
      refine ⟨?_, ?_⟩
      · rw [List.filter_eq_nil_iff.2 (fun a ha ↦ by simp [hes a ha])]; simp
      · rw [List.filter_eq_self.2 (fun a ha ↦ by simp [hes a ha])]; simp
    have h12LM : (lmComp α₁ α₂).1.1.2 ⟨i₃⟩ = (esX₂.flatMap α₁.1.1.2 ++ esX₁) ++ [mX₁] := by
      change (α₂.1.1.2 ⟨i₃⟩).flatMap α₁.1.1.2 = _
      rw [hα₂, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hα₁,
        List.append_assoc]
    have h12LM_es : ∀ i ∈ esX₂.flatMap α₁.1.1.2 ++ esX₁, X₁.isModule i = false := by
      intro i hi; rcases List.mem_append.1 hi with h1 | h2
      · rw [List.mem_flatMap] at h1; rcases h1 with ⟨a, ha, hia⟩
        cases hx : X₁.isModule i with
        | false => rfl
        | true =>
          exact absurd ((α₁.2.1 i a hx ((α₁.1.2.2 _ _).1 hia)).symm.trans (hesX₂ a ha))
            (by decide)
      · exact hesX₁ i h2
    have h12RM : (rmComp β₁ β₂).1.1.2 ⟨j₃⟩ = mY₁ :: (esY₁ ++ esY₂.flatMap β₁.1.1.2) := by
      change (β₂.1.1.2 ⟨j₃⟩).flatMap β₁.1.1.2 = _
      rw [hβ₂, List.flatMap_cons, hβ₁, List.cons_append]
    have h12RM_es : ∀ j ∈ esY₁ ++ esY₂.flatMap β₁.1.1.2, Y₁.isModule j = false := by
      intro j hj; rcases List.mem_append.1 hj with h1 | h2
      · exact hesY₁ j h1
      · rw [List.mem_flatMap] at h2; rcases h2 with ⟨b, hb, hjb⟩
        cases hy : Y₁.isModule j with
        | false => rfl
        | true =>
          exact absurd ((β₁.2.1 j b hy ((β₁.1.2.2 _ _).1 hjb)).symm.trans (hesY₂ b hb))
            (by decide)
    obtain ⟨hA12, hM12X⟩ := hsplitLM X₁ X₃ (lmComp α₁ α₂) ⟨i₃⟩ _ mX₁ h12LM h12LM_es hmX₁
    obtain ⟨hM12Y, hB12⟩ := hsplitRM Y₁ Y₃ (rmComp β₁ β₂) ⟨j₃⟩ mY₁ _ h12RM hmY₁ h12RM_es
    obtain ⟨hA2, hM2X⟩ := hsplitLM X₂ X₃ α₂ ⟨i₃⟩ esX₂ mX₂ hα₂ hesX₂ hmX₂
    obtain ⟨hM2Y, hB2⟩ := hsplitRM Y₂ Y₃ β₂ ⟨j₃⟩ mY₂ esY₂ hβ₂ hmY₂ hesY₂
    obtain ⟨hA1, hM1X⟩ := hsplitLM X₁ X₂ α₁ mX₂ esX₁ mX₁ hα₁ hesX₁ hmX₁
    obtain ⟨hM1Y, hB1⟩ := hsplitRM Y₁ Y₂ β₁ mY₂ mY₁ esY₁ hβ₁ hmY₁ hesY₁
    have hL : (esX₂.map fun i ↦ (i.down, mY₂.down)).flatMap (fun p ↦ prFiberPairs α₁ β₁ p.1 p.2) =
        (esX₂.flatMap α₁.1.1.2).map fun i ↦ (i.down, mY₁.down) := by
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun i₂ hi₂ ↦ ?_
      dsimp only [prFiberPairs]
      rw [hLM_nil X₁ X₂ α₁ i₂ (hesX₂ i₂ hi₂), hLM_all X₁ X₂ α₁ i₂ (hesX₂ i₂ hi₂), hM1Y]
      simp only [List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
      exact hfm _ _
    have hM : prFiberPairs α₁ β₁ mX₂.down mY₂.down =
        (esX₁.map fun i ↦ (i.down, mY₁.down)) ++ [(mX₁.down, mY₁.down)] ++
        (esY₁.map fun j ↦ (mX₁.down, j.down)) := by
      dsimp only [prFiberPairs]
      rw [hA1, hM1X, hM1Y, hB1]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hfm]
    have hR : (esY₂.map fun j ↦ (mX₂.down, j.down)).flatMap (fun p ↦ prFiberPairs α₁ β₁ p.1 p.2) =
        (esY₂.flatMap β₁.1.1.2).map fun j ↦ (mX₁.down, j.down) := by
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun j₂ hj₂ ↦ ?_
      dsimp only [prFiberPairs]
      rw [hRM_nil Y₁ Y₂ β₁ j₂ (hesY₂ j₂ hj₂), hRM_all Y₁ Y₂ β₁ j₂ (hesY₂ j₂ hj₂), hM1X]
      simp only [List.map_nil, hfnil, List.flatMap_nil, List.nil_append, List.flatMap_cons,
        List.append_nil]
    conv_lhs => dsimp only [prFiberPairs]
    conv_rhs => rw [prFiberPairs]
    rw [hA12, hM12X, hM12Y, hB12, hA2, hM2X, hM2Y, hB2]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hfm, List.flatMap_append, hL, hM, hR, List.map_append, List.append_assoc]

/-- The functor `Pr : LM⊗ × RM⊗ ⥤ BM⊗` of HA Construction 4.3.2.1. -/
def prFunctor : LMObj.{u} × RMObj.{u} ⥤ BMObj.{u} where
  obj p := prObj p.1 p.2
  map f := prHom f.1 f.2
  map_id p := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x; cases x with
      | none => rfl
      | some k =>
        change (prBaseMap (lmId p.1) (rmId p.2)).toFun (some k) = some k
        rw [prBaseMap_eq_some_iff]; exact ⟨rfl, rfl⟩
    · funext k'
      change prFiber (lmId p.1) (rmId p.2) k' = [k']
      dsimp only [prFiber]
      have hcongr : ∀ (l₁ l₂ : List (Fin p.1.base.arity × Fin p.2.base.arity))
          (h₁ : ∀ q ∈ l₁, q ∈ prElems p.1 p.2) (h₂ : ∀ q ∈ l₂, q ∈ prElems p.1 p.2),
          l₁ = l₂ → l₁.pmap (prIdx p.1 p.2) h₁ = l₂.pmap (prIdx p.1 p.2) h₂ := by
        rintro l _ h₁ h₂ rfl; rfl
      rw [hcongr _ _ _ (fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq; exact prPair_mem p.1 p.2 k')
        (prFiberPairs_id p.1 p.2 _ _ ((mem_prElems p.1 p.2 _).1 (prPair_mem p.1 p.2 k')))]
      simp [prIdx_prPair]
  map_comp {p₁ p₂ p₃} f g := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext x; cases x with
      | none => rfl
      | some k =>
        change (prBaseMap (lmComp f.1 g.1) (rmComp f.2 g.2)).toFun (some k) =
          (prBaseMap g.1 g.2).toFun ((prBaseMap f.1 f.2).toFun (some k))
        cases h1 : (prBaseMap f.1 f.2).toFun (some k) with
        | none =>
          cases h2 : (prBaseMap (lmComp f.1 g.1) (rmComp f.2 g.2)).toFun (some k) with
          | none => rfl
          | some k₃ =>
            obtain ⟨hi, hj⟩ := (prBaseMap_eq_some_iff _ _ _ _).1 h2
            change g.1.1.1.1.toFun (f.1.1.1.1.toFun (some ⟨(prPair p₁.1 p₁.2 k).1⟩)) = _ at hi
            change g.2.1.1.1.toFun (f.2.1.1.1.toFun (some ⟨(prPair p₁.1 p₁.2 k).2⟩)) = _ at hj
            cases hf1 : f.1.1.1.1.toFun (some ⟨(prPair p₁.1 p₁.2 k).1⟩) with
            | none => rw [hf1, g.1.1.1.1.map_point] at hi; cases hi
            | some i₂ =>
              cases hf2 : f.2.1.1.1.toFun (some ⟨(prPair p₁.1 p₁.2 k).2⟩) with
              | none => rw [hf2, g.2.1.1.1.map_point] at hj; cases hj
              | some j₂ =>
                have hmem : (i₂.down, j₂.down) ∈ prElems p₂.1 p₂.2 := by
                  rw [mem_prElems]
                  rcases (mem_prElems p₁.1 p₁.2 _).1 (prPair_mem p₁.1 p₁.2 k) with hX | hY
                  · exact Or.inl (f.1.2.1 _ _ hX hf1)
                  · exact Or.inr (f.2.2.1 _ _ hY hf2)
                have hsome : (prBaseMap f.1 f.2).toFun (some k) =
                    some (prIdx p₂.1 p₂.2 (i₂.down, j₂.down) hmem) :=
                  (prBaseMap_eq_some_iff _ _ _ _).2 (by rw [prPair_prIdx]; exact ⟨hf1, hf2⟩)
                rw [h1] at hsome; cases hsome
        | some k₂ =>
          obtain ⟨hfi, hfj⟩ := (prBaseMap_eq_some_iff _ _ _ _).1 h1
          cases h2 : (prBaseMap g.1 g.2).toFun (some k₂) with
          | none =>
            cases h3 : (prBaseMap (lmComp f.1 g.1) (rmComp f.2 g.2)).toFun (some k) with
            | none => rfl
            | some k₃ =>
              obtain ⟨hi, hj⟩ := (prBaseMap_eq_some_iff _ _ _ _).1 h3
              change g.1.1.1.1.toFun (f.1.1.1.1.toFun (some ⟨(prPair p₁.1 p₁.2 k).1⟩)) = _ at hi
              change g.2.1.1.1.toFun (f.2.1.1.1.toFun (some ⟨(prPair p₁.1 p₁.2 k).2⟩)) = _ at hj
              rw [hfi] at hi; rw [hfj] at hj
              have hsome : (prBaseMap g.1 g.2).toFun (some k₂) = some k₃ :=
                (prBaseMap_eq_some_iff _ _ _ _).2 ⟨hi, hj⟩
              rw [h2] at hsome; cases hsome
          | some k₃ =>
            obtain ⟨hgi, hgj⟩ := (prBaseMap_eq_some_iff _ _ _ _).1 h2
            refine (prBaseMap_eq_some_iff _ _ _ _).2 ⟨?_, ?_⟩
            · change g.1.1.1.1.toFun (f.1.1.1.1.toFun (some ⟨(prPair p₁.1 p₁.2 k).1⟩)) = _
              rw [hfi, hgi]
            · change g.2.1.1.1.toFun (f.2.1.1.1.toFun (some ⟨(prPair p₁.1 p₁.2 k).2⟩)) = _
              rw [hfj, hgj]
    · funext k₃
      change prFiber (lmComp f.1 g.1) (rmComp f.2 g.2) k₃ =
        (prFiber g.1 g.2 k₃).flatMap (prFiber f.1 f.2)
      dsimp only [prFiber]
      have hcongr : ∀ (l₁ l₂ : List (Fin p₁.1.base.arity × Fin p₁.2.base.arity))
          (h₁ : ∀ q ∈ l₁, q ∈ prElems p₁.1 p₁.2) (h₂ : ∀ q ∈ l₂, q ∈ prElems p₁.1 p₁.2),
          l₁ = l₂ → l₁.pmap (prIdx p₁.1 p₁.2) h₁ = l₂.pmap (prIdx p₁.1 p₁.2) h₂ := by
        rintro l _ h₁ h₂ rfl; rfl
      rw [hcongr _ _ _ (fun q hq ↦ by
        rw [List.mem_flatMap] at hq; rcases hq with ⟨p, _, hpq⟩
        exact (mem_prElems p₁.1 p₁.2 q).2 ((mem_prFiberPairs f.1 f.2 _ _ q).1 hpq).1)
        (prFiberPairs_comp f.1 g.1 f.2 g.2 _ _ ((mem_prElems p₃.1 p₃.2 _).1 (prPair_mem p₃.1 p₃.2 k₃)))]
      have hind : ∀ (l : List (Fin p₂.1.base.arity × Fin p₂.2.base.arity))
          (h₁ : ∀ a ∈ l.flatMap fun p ↦ prFiberPairs f.1 f.2 p.1 p.2, a ∈ prElems p₁.1 p₁.2)
          (h₂ : ∀ a ∈ l, a ∈ prElems p₂.1 p₂.2),
          (l.flatMap fun p ↦ prFiberPairs f.1 f.2 p.1 p.2).pmap (prIdx p₁.1 p₁.2) h₁ =
            (l.pmap (prIdx p₂.1 p₂.2) h₂).flatMap (prFiber f.1 f.2) := by
        intro l; induction l with
        | nil => intros; rfl
        | cons hd tl ih =>
          intro h₁ h₂
          simp only [List.flatMap_cons, List.pmap_cons, List.pmap_append]
          congr 1
          · dsimp only [prFiber]
            exact hcongr _ _ _ _ (by rw [prPair_prIdx])
          · exact ih _ _
      exact hind _ _ _

/-- Simplexwise application of a bifunctor `F : A × B ⥤ C` on nerve simplices. -/
def nerveBifunctorSimplex {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (F : A × B ⥤ C) {d : SimplexCategoryᵒᵖ}
    (a : (nerve A).obj d) (b : (nerve B).obj d) : (nerve C).obj d :=
  Functor.prod' a b ⋙ F

/-- Nerve map `nerve A ⊗ nerve B ⟶ nerve C` induced by a bifunctor `F : A × B ⥤ C`. -/
def nerveBifunctor {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (F : A × B ⥤ C) : nerve A ⊗ nerve B ⟶ nerve C where
  app d := ↾fun p ↦
    nerveBifunctorSimplex F ((fst (nerve A) (nerve B)).app d p)
      ((snd (nerve A) (nerve B)).app d p)
  naturality d₁ d₂ θ := by
    apply ConcreteCategory.hom_ext; intro p
    have ha : (fst (nerve A) (nerve B)).app d₂ ((nerve A ⊗ nerve B).map θ p) =
        (nerve A).map θ ((fst (nerve A) (nerve B)).app d₁ p) :=
      ConcreteCategory.congr_hom ((fst (nerve A) (nerve B)).naturality θ) p
    have hb : (snd (nerve A) (nerve B)).app d₂ ((nerve A ⊗ nerve B).map θ p) =
        (nerve B).map θ ((snd (nerve A) (nerve B)).app d₁ p) :=
      ConcreteCategory.congr_hom ((snd (nerve A) (nerve B)).naturality θ) p
    change nerveBifunctorSimplex F
        ((fst (nerve A) (nerve B)).app d₂ ((nerve A ⊗ nerve B).map θ p))
        ((snd (nerve A) (nerve B)).app d₂ ((nerve A ⊗ nerve B).map θ p)) =
      (nerve C).map θ (nerveBifunctorSimplex F
        ((fst (nerve A) (nerve B)).app d₁ p) ((snd (nerve A) (nerve B)).app d₁ p))
    rw [ha, hb]
    rfl

/-- The pairing map `Pr : LM⊗ × RM⊗ ⟶ BM⊗` of HA Construction 4.3.2.1. -/
def prMap : LM.{u} ⊗ RM.{u} ⟶ BM.{u} :=
  nerveBifunctor prFunctor

/-! ### Exact slice identifications (HA Remark 4.3.2.4): `Pr(-, m) = lmIncl`, `Pr(m, -) = rmIncl` -/

theorem prElems_objRM_m (X : LMObj.{u}) :
    prElems X objRM_m = (List.finRange X.base.arity).map (·, (0 : Fin 1)) := by
  dsimp only [prElems, objRM_m]
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, Bool.or_true,
    List.filter_cons, ↓reduceIte, List.filter_nil, List.map_cons]
  induction (List.finRange X.base.arity) with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem prElems_objLM_m (Y : RMObj.{u}) :
    prElems objLM_m Y = (List.finRange Y.base.arity).map ((0 : Fin 1), ·) := by
  dsimp only [prElems, objLM_m]
  simp [List.finRange_succ]

theorem bmHom_heq_of_eq {X₁ X₂ Y₁ Y₂ : BMObj.{u}} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (α : BMHom X₁ Y₁) (β : BMHom X₂ Y₂)
    (h1 : HEq α.1.1.1 β.1.1.1) (h2 : HEq α.1.1.2 β.1.1.2) : HEq α β := by
  subst hX; subst hY
  exact heq_of_eq (Subtype.ext (Subtype.ext (Prod.ext (eq_of_heq h1) (eq_of_heq h2))))

theorem finitePointed_hom_heq {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : FinitePointed.obj m₁ ⟶ FinitePointed.obj n₁)
    (g : FinitePointed.obj m₂ ⟶ FinitePointed.obj n₂)
    (h : ∀ (k₁ : Fin m₁) (k₂ : Fin m₂), k₁.val = k₂.val →
      Option.map (fun x : ULift.{u} (Fin n₁) ↦ x.down.val) (f.toFun (some ⟨k₁⟩)) =
      Option.map (fun x : ULift.{u} (Fin n₂) ↦ x.down.val) (g.toFun (some ⟨k₂⟩))) :
    HEq f g := by
  subst hm; subst hn
  refine heq_of_eq (Pointed.Hom.ext (funext fun x ↦ ?_))
  cases x with
  | none => exact f.map_point.trans g.map_point.symm
  | some k =>
    have hk := h k.down k.down rfl
    cases hf : f.toFun (some k) <;> cases hg : g.toFun (some k) <;> simp [hf, hg] at hk ⊢
    exact ULift.ext (Fin.ext hk)

theorem fiber_list_heq {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : ULift.{u} (Fin n₁) → List (ULift.{u} (Fin m₁)))
    (g : ULift.{u} (Fin n₂) → List (ULift.{u} (Fin m₂)))
    (h : ∀ (j₁ : Fin n₁) (j₂ : Fin n₂), j₁.val = j₂.val →
      (f ⟨j₁⟩).map (fun x ↦ x.down.val) = (g ⟨j₂⟩).map (fun x ↦ x.down.val)) :
    HEq f g := by
  subst hm; subst hn
  refine heq_of_eq (funext fun ⟨j⟩ ↦ ?_)
  exact List.map_injective_iff.2 (fun _ _ hab ↦ ULift.ext (Fin.ext hab)) (h j j rfl)

theorem prPair_objRM_m (X : LMObj.{u}) (k : Fin (prElems X objRM_m).length)
    (k' : Fin X.base.arity) (hk : k.val = k'.val) :
    prPair X objRM_m ⟨k⟩ = (k', (0 : Fin 1)) := by
  dsimp only [prPair]
  have hget : (prElems X objRM_m)[k.val]'(k.isLt) = (k', (0 : Fin 1)) := by
    simp only [prElems_objRM_m, List.getElem_map, List.getElem_finRange]
    exact Prod.ext (Fin.ext hk) rfl
  exact hget

theorem prIdx_objRM_m (X : LMObj.{u}) (i : Fin X.base.arity)
    (hp : (i, (0 : Fin 1)) ∈ prElems X objRM_m) :
    (prIdx X objRM_m (i, (0 : Fin 1)) hp).down.val = i.val := by
  dsimp only [prIdx]
  have hlen : (prElems X objRM_m).length = X.base.arity := by
    rw [prElems_objRM_m, List.length_map, List.length_finRange]
  have hget : (prElems X objRM_m)[i.val]'(by omega) = (i, (0 : Fin 1)) := by
    simp [prElems_objRM_m]
  have hi := List.Nodup.idxOf_getElem (nodup_prElems X objRM_m) i.val (by omega)
  rwa [hget] at hi

theorem prPair_objLM_m (Y : RMObj.{u}) (k : Fin (prElems objLM_m Y).length)
    (k' : Fin Y.base.arity) (hk : k.val = k'.val) :
    prPair objLM_m Y ⟨k⟩ = ((0 : Fin 1), k') := by
  dsimp only [prPair]
  have hget : (prElems objLM_m Y)[k.val]'(k.isLt) = ((0 : Fin 1), k') := by
    simp only [prElems_objLM_m, List.getElem_map, List.getElem_finRange]
    exact Prod.ext rfl (Fin.ext hk)
  exact hget

theorem prIdx_objLM_m (Y : RMObj.{u}) (j : Fin Y.base.arity)
    (hp : ((0 : Fin 1), j) ∈ prElems objLM_m Y) :
    (prIdx objLM_m Y ((0 : Fin 1), j) hp).down.val = j.val := by
  dsimp only [prIdx]
  have hlen : (prElems objLM_m Y).length = Y.base.arity := by
    rw [prElems_objLM_m, List.length_map, List.length_finRange]
  have hget : (prElems objLM_m Y)[j.val]'(by omega) = ((0 : Fin 1), j) := by
    simp [prElems_objLM_m]
  have hj := List.Nodup.idxOf_getElem (nodup_prElems objLM_m Y) j.val (by omega)
  rwa [hget] at hj

theorem bmObj_ext {m n : ℕ} (h : m = n)
    (c₁ : ULift.{u} (Fin m) → BMColor) (c₂ : ULift.{u} (Fin n) → BMColor)
    (hc : ∀ (k₁ : Fin m) (k₂ : Fin n), k₁.val = k₂.val → c₁ ⟨k₁⟩ = c₂ ⟨k₂⟩) :
    (⟨FinitePointed.obj m, c₁⟩ : BMObj.{u}) = ⟨FinitePointed.obj n, c₂⟩ := by
  subst h
  congr 1
  funext ⟨k⟩
  exact hc k k rfl

theorem prFunctor_slice_RM_obj (X : LMObj.{u}) :
    prFunctor.obj (X, objRM_m) = lmToBM.obj X := by
  rcases X with ⟨⟨n⟩, isMod⟩
  have hlen : (prElems ⟨⟨n⟩, isMod⟩ objRM_m).length = n := by
    rw [prElems_objRM_m, List.length_map, List.length_finRange]
  refine bmObj_ext hlen _ _ fun k₁ k₂ hk ↦ ?_
  change (if isMod ⟨(prPair ⟨⟨n⟩, isMod⟩ objRM_m ⟨k₁⟩).1⟩ then
      if (objRM_m : RMObj.{u}).isModule ⟨(prPair ⟨⟨n⟩, isMod⟩ objRM_m ⟨k₁⟩).2⟩ then
        bmMod else bmAPlus
    else bmAMinus) = (if isMod ⟨k₂⟩ then bmMod else bmAMinus)
  rw [prPair_objRM_m ⟨⟨n⟩, isMod⟩ k₁ k₂ hk]
  simp

theorem prFunctor_slice_LM_obj (Y : RMObj.{u}) :
    prFunctor.obj (objLM_m, Y) = rmToBM.obj Y := by
  rcases Y with ⟨⟨n⟩, isMod⟩
  have hlen : (prElems objLM_m ⟨⟨n⟩, isMod⟩).length = n := by
    rw [prElems_objLM_m, List.length_map, List.length_finRange]
  refine bmObj_ext hlen _ _ fun k₁ k₂ hk ↦ ?_
  change (if (objLM_m : LMObj.{u}).isModule ⟨(prPair objLM_m ⟨⟨n⟩, isMod⟩ ⟨k₁⟩).1⟩ then
      if isMod ⟨(prPair objLM_m ⟨⟨n⟩, isMod⟩ ⟨k₁⟩).2⟩ then bmMod else bmAPlus
    else bmAMinus) = (if isMod ⟨k₂⟩ then bmMod else bmAPlus)
  rw [prPair_objLM_m ⟨⟨n⟩, isMod⟩ k₁ k₂ hk]
  simp

theorem prFunctor_slice_RM_hom {X X' : LMObj.{u}} (α : X ⟶ X') :
    HEq (prFunctor.map (X := (X, objRM_m)) (Y := (X', objRM_m)) (α, 𝟙 objRM_m))
      (lmToBM.map α) := by
  change HEq (prHom α (rmId objRM_m)) (lmToBM.map α)
  have hlen : (prElems X objRM_m).length = X.base.arity := by
    rw [prElems_objRM_m, List.length_map, List.length_finRange]
  have hlen' : (prElems X' objRM_m).length = X'.base.arity := by
    rw [prElems_objRM_m, List.length_map, List.length_finRange]
  refine bmHom_heq_of_eq (prFunctor_slice_RM_obj X) (prFunctor_slice_RM_obj X') _ _ ?_ ?_
  · refine finitePointed_hom_heq hlen hlen' _ _ fun k₁ k₂ hk ↦ ?_
    change Option.map (fun x : ULift.{u} (Fin (prElems X' objRM_m).length) ↦ x.down.val)
        ((prBaseMap α (rmId objRM_m)).toFun (some ⟨k₁⟩)) =
      Option.map (fun x : ULift.{u} (Fin X'.base.arity) ↦ x.down.val)
        (α.1.1.1.toFun (some ⟨k₂⟩))
    cases hα : α.1.1.1.toFun (some ⟨k₂⟩) with
    | none =>
      have hnone : (prBaseMap α (rmId objRM_m)).toFun (some ⟨k₁⟩) = none := by
        cases hres : (prBaseMap α (rmId objRM_m)).toFun (some ⟨k₁⟩) with
        | none => rfl
        | some k' =>
          have hi := ((prBaseMap_eq_some_iff α (rmId objRM_m) ⟨k₁⟩ k').1 hres).1
          rw [prPair_objRM_m X k₁ k₂ hk] at hi
          rw [hα] at hi; cases hi
      rw [hnone]; rfl
    | some i' =>
      have hmem : (i'.down, (0 : Fin 1)) ∈ prElems X' objRM_m :=
        (mem_prElems X' objRM_m _).2 (Or.inr rfl)
      have hsome : (prBaseMap α (rmId objRM_m)).toFun (some ⟨k₁⟩) =
          some (prIdx X' objRM_m (i'.down, (0 : Fin 1)) hmem) := by
        refine (prBaseMap_eq_some_iff α (rmId objRM_m) ⟨k₁⟩ _).2 ?_
        rw [prPair_objRM_m X k₁ k₂ hk, prPair_prIdx]
        exact ⟨hα, rfl⟩
      rw [hsome]
      exact congrArg some (prIdx_objRM_m X' i'.down hmem)
  · refine fiber_list_heq hlen hlen' _ _ fun j₁ j₂ hj ↦ ?_
    change (prFiber α (rmId objRM_m) ⟨j₁⟩).map (fun x ↦ x.down.val) =
      (α.1.1.2 ⟨j₂⟩).map (fun x ↦ x.down.val)
    dsimp only [prFiber]
    have hfm : ∀ (l : List (ULift.{u} (Fin X.base.arity))),
        (l.flatMap fun a ↦ [(a.down, (0 : Fin 1))]) = l.map fun a ↦ (a.down, (0 : Fin 1)) := by
      intro l; induction l with | nil => rfl | cons a t ih => simp [ih]
    have hfp : prFiberPairs α (rmId objRM_m)
        (prPair X' objRM_m ⟨j₁⟩).1 (prPair X' objRM_m ⟨j₁⟩).2 =
        (α.1.1.2 ⟨j₂⟩).map fun a ↦ (a.down, (0 : Fin 1)) := by
      rw [prPair_objRM_m X' j₁ j₂ hj]
      dsimp only [prFiberPairs, rmId, assocId, objRM_m]
      simp only [List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.map_nil]
      cases hmod : X'.isModule ⟨j₂⟩ with
      | false =>
        have hnil : (α.1.1.2 ⟨j₂⟩).filter (fun a ↦ X.isModule a) = [] := by
          rw [List.filter_eq_nil_iff]; intro a ha
          cases hX : X.isModule a with
          | false => simp
          | true => exact absurd ((α.2.1 a ⟨j₂⟩ hX ((α.1.2.2 _ _).1 ha)).symm.trans hmod) (by decide)
        have hall : (α.1.1.2 ⟨j₂⟩).filter (fun a ↦ !X.isModule a) = α.1.1.2 ⟨j₂⟩ := by
          rw [List.filter_eq_self]; intro a ha
          cases hX : X.isModule a with
          | false => simp
          | true => exact absurd ((α.2.1 a ⟨j₂⟩ hX ((α.1.2.2 _ _).1 ha)).symm.trans hmod) (by decide)
        rw [hnil, hall]
        simp only [List.flatMap_nil, List.append_nil, hfm, List.map_nil]
      | true =>
        obtain ⟨es, m, hα, hes, hm⟩ := α.2.2 ⟨j₂⟩ hmod
        have ha : (α.1.1.2 ⟨j₂⟩).filter (fun a ↦ !X.isModule a) = es := by
          rw [hα, List.filter_append, List.filter_cons, List.filter_nil, hm,
            List.filter_eq_self.2 (fun a ha ↦ by simp [hes a ha])]; simp
        have hm' : (α.1.1.2 ⟨j₂⟩).filter (fun a ↦ X.isModule a) = [m] := by
          rw [hα, List.filter_append, List.filter_cons, List.filter_nil, hm,
            List.filter_eq_nil_iff.2 (fun a ha ↦ by simp [hes a ha])]; simp
        rw [ha, hm', hα]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfm, List.map_append,
          List.map_cons, List.map_nil]
    have hcongr : ∀ (l₁ l₂ : List (Fin X.base.arity × Fin 1))
        (h₁ : ∀ p ∈ l₁, p ∈ prElems X objRM_m) (h₂ : ∀ p ∈ l₂, p ∈ prElems X objRM_m),
        l₁ = l₂ → l₁.pmap (prIdx X objRM_m) h₁ = l₂.pmap (prIdx X objRM_m) h₂ := by
      rintro l _ h₁ h₂ rfl; rfl
    rw [hcongr _ _ _ (fun p hp ↦ by
      simp only [List.mem_map] at hp; rcases hp with ⟨a, _, rfl⟩
      exact (mem_prElems X objRM_m _).2 (Or.inr rfl)) hfp]
    rw [List.pmap_map, List.map_pmap]
    have hpm : ∀ (l : List (ULift.{u} (Fin X.base.arity)))
        (h : ∀ a ∈ l, (a.down, (0 : Fin 1)) ∈ prElems X objRM_m),
        l.pmap (fun a ha ↦ (prIdx X objRM_m (a.down, (0 : Fin 1)) ha).down.val) h =
          l.map (fun x ↦ x.down.val) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a t ih =>
        intro h
        simp only [List.pmap_cons, List.map_cons, ih]
        congr 1
        exact prIdx_objRM_m X a.down _
    exact hpm _ _

theorem prFunctor_slice_LM_hom {Y Y' : RMObj.{u}} (β : Y ⟶ Y') :
    HEq (prFunctor.map (X := (objLM_m, Y)) (Y := (objLM_m, Y')) (𝟙 objLM_m, β))
      (rmToBM.map β) := by
  change HEq (prHom (lmId objLM_m) β) (rmToBM.map β)
  have hlen : (prElems objLM_m Y).length = Y.base.arity := by
    rw [prElems_objLM_m, List.length_map, List.length_finRange]
  have hlen' : (prElems objLM_m Y').length = Y'.base.arity := by
    rw [prElems_objLM_m, List.length_map, List.length_finRange]
  refine bmHom_heq_of_eq (prFunctor_slice_LM_obj Y) (prFunctor_slice_LM_obj Y') _ _ ?_ ?_
  · refine finitePointed_hom_heq hlen hlen' _ _ fun k₁ k₂ hk ↦ ?_
    change Option.map (fun x : ULift.{u} (Fin (prElems objLM_m Y').length) ↦ x.down.val)
        ((prBaseMap (lmId objLM_m) β).toFun (some ⟨k₁⟩)) =
      Option.map (fun x : ULift.{u} (Fin Y'.base.arity) ↦ x.down.val)
        (β.1.1.1.toFun (some ⟨k₂⟩))
    cases hβ : β.1.1.1.toFun (some ⟨k₂⟩) with
    | none =>
      have hnone : (prBaseMap (lmId objLM_m) β).toFun (some ⟨k₁⟩) = none := by
        cases hres : (prBaseMap (lmId objLM_m) β).toFun (some ⟨k₁⟩) with
        | none => rfl
        | some k' =>
          have hj := ((prBaseMap_eq_some_iff (lmId objLM_m) β ⟨k₁⟩ k').1 hres).2
          rw [prPair_objLM_m Y k₁ k₂ hk] at hj
          rw [hβ] at hj; cases hj
      rw [hnone]; rfl
    | some j' =>
      have hmem : ((0 : Fin 1), j'.down) ∈ prElems objLM_m Y' :=
        (mem_prElems objLM_m Y' _).2 (Or.inl rfl)
      have hsome : (prBaseMap (lmId objLM_m) β).toFun (some ⟨k₁⟩) =
          some (prIdx objLM_m Y' ((0 : Fin 1), j'.down) hmem) := by
        refine (prBaseMap_eq_some_iff (lmId objLM_m) β ⟨k₁⟩ _).2 ?_
        rw [prPair_objLM_m Y k₁ k₂ hk, prPair_prIdx]
        exact ⟨rfl, hβ⟩
      rw [hsome]
      exact congrArg some (prIdx_objLM_m Y' j'.down hmem)
  · refine fiber_list_heq hlen hlen' _ _ fun j₁ j₂ hj ↦ ?_
    change (prFiber (lmId objLM_m) β ⟨j₁⟩).map (fun x ↦ x.down.val) =
      (β.1.1.2 ⟨j₂⟩).map (fun x ↦ x.down.val)
    dsimp only [prFiber]
    have hfp : prFiberPairs (lmId objLM_m) β
        (prPair objLM_m Y' ⟨j₁⟩).1 (prPair objLM_m Y' ⟨j₁⟩).2 =
        (β.1.1.2 ⟨j₂⟩).map fun b ↦ ((0 : Fin 1), b.down) := by
      rw [prPair_objLM_m Y' j₁ j₂ hj]
      dsimp only [prFiberPairs, lmId, assocId, objLM_m]
      simp only [List.filter_cons, List.filter_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_nil]
      cases hmod : Y'.isModule ⟨j₂⟩ with
      | false =>
        have hnil : (β.1.1.2 ⟨j₂⟩).filter (fun b ↦ Y.isModule b) = [] := by
          rw [List.filter_eq_nil_iff]; intro b hb
          cases hY : Y.isModule b with
          | false => simp
          | true => exact absurd ((β.2.1 b ⟨j₂⟩ hY ((β.1.2.2 _ _).1 hb)).symm.trans hmod) (by decide)
        have hall : (β.1.1.2 ⟨j₂⟩).filter (fun b ↦ !Y.isModule b) = β.1.1.2 ⟨j₂⟩ := by
          rw [List.filter_eq_self]; intro b hb
          cases hY : Y.isModule b with
          | false => simp
          | true => exact absurd ((β.2.1 b ⟨j₂⟩ hY ((β.1.2.2 _ _).1 hb)).symm.trans hmod) (by decide)
        rw [hnil, hall]; simp
      | true =>
        obtain ⟨m, es, hβ, hm, hes⟩ := β.2.2 ⟨j₂⟩ hmod
        have hm' : (β.1.1.2 ⟨j₂⟩).filter (fun b ↦ Y.isModule b) = [m] := by
          rw [hβ, List.filter_cons, hm,
            List.filter_eq_nil_iff.2 (fun b hb ↦ by simp [hes b hb])]; simp
        have hb : (β.1.1.2 ⟨j₂⟩).filter (fun b ↦ !Y.isModule b) = es := by
          rw [hβ, List.filter_cons, hm,
            List.filter_eq_self.2 (fun b hb ↦ by simp [hes b hb])]; simp
        rw [hm', hb, hβ]; simp
    have hcongr : ∀ (l₁ l₂ : List (Fin 1 × Fin Y.base.arity))
        (h₁ : ∀ p ∈ l₁, p ∈ prElems objLM_m Y) (h₂ : ∀ p ∈ l₂, p ∈ prElems objLM_m Y),
        l₁ = l₂ → l₁.pmap (prIdx objLM_m Y) h₁ = l₂.pmap (prIdx objLM_m Y) h₂ := by
      rintro l _ h₁ h₂ rfl; rfl
    rw [hcongr _ _ _ (fun p hp ↦ by
      simp only [List.mem_map] at hp; rcases hp with ⟨b, _, rfl⟩
      exact (mem_prElems objLM_m Y _).2 (Or.inl rfl)) hfp]
    rw [List.pmap_map, List.map_pmap]
    have hpm : ∀ (l : List (ULift.{u} (Fin Y.base.arity)))
        (h : ∀ b ∈ l, ((0 : Fin 1), b.down) ∈ prElems objLM_m Y),
        l.pmap (fun b hb ↦ (prIdx objLM_m Y ((0 : Fin 1), b.down) hb).down.val) h =
          l.map (fun x ↦ x.down.val) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons b t ih =>
        intro h
        simp only [List.pmap_cons, List.map_cons, ih]
        congr 1
        exact prIdx_objLM_m Y b.down _
    exact hpm _ _

theorem const_nerve_eq {C : Type u} [SmallCategory C] (c : C) {X : SSet.{u}}
    {d : SimplexCategoryᵒᵖ} (x : X.obj d) :
    (SSet.const (Y := nerve C) (nerveEquiv.symm c) : X ⟶ nerve C).app d x =
      (CategoryTheory.Functor.const (Fin (d.unop.len + 1))).obj c := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
  have h1 : ∀ g : (0 : Fin 1) ⟶ 0, (nerveEquiv.symm c).map g = 𝟙 c := fun g ↦ by
    rw [Subsingleton.elim g (𝟙 0), CategoryTheory.Functor.map_id]
    rfl
  change (nerveEquiv.symm c).map (homOfLE ((d.unop.const ⦋0⦌ 0).toOrderHom.monotone f.le)) =
    eqToHom rfl ≫ 𝟙 c ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.comp_id]
  exact h1 _

theorem nerveBifunctor_slice_right {A B C : Type u} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] (F : A × B ⥤ C) (b : B) (G : A ⥤ C)
    (hobj : ∀ a : A, F.obj (a, b) = G.obj a)
    (hmap : ∀ {a a' : A} (f : a ⟶ a'),
      HEq (F.map (X := (a, b)) (Y := (a', b)) (f, 𝟙 b)) (G.map f)) :
    lift (𝟙 (nerve A)) (SSet.const (Y := nerve B) (nerveEquiv.symm b)) ≫ nerveBifunctor F =
      nerveMap G := by
  let cb : nerve A ⟶ nerve B := SSet.const (Y := nerve B) (nerveEquiv.symm b)
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  have h1 : (fst (nerve A) (nerve B)).app d ((lift (𝟙 (nerve A)) cb).app d x) = x := by
    have h := congrArg (fun (f : nerve A ⟶ nerve A) ↦ f.app d x)
      (CartesianMonoidalCategory.lift_fst (𝟙 (nerve A)) cb)
    simpa only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] using h
  have h2 : (snd (nerve A) (nerve B)).app d ((lift (𝟙 (nerve A)) cb).app d x) = cb.app d x := by
    have h := congrArg (fun (f : nerve A ⟶ nerve B) ↦ f.app d x)
      (CartesianMonoidalCategory.lift_snd (𝟙 (nerve A)) cb)
    simpa only [NatTrans.comp_app, types_comp_apply] using h
  have hstep : ((lift (𝟙 (nerve A)) cb ≫ nerveBifunctor F).app d) x =
      nerveBifunctorSimplex F
        ((fst (nerve A) (nerve B)).app d ((lift (𝟙 (nerve A)) cb).app d x))
        ((snd (nerve A) (nerve B)).app d ((lift (𝟙 (nerve A)) cb).app d x)) := rfl
  rw [hstep, h1, h2]
  change nerveBifunctorSimplex F x (cb.app d x) = x ⋙ G
  rw [show cb.app d x = (CategoryTheory.Functor.const (Fin (d.unop.len + 1))).obj b from
    const_nerve_eq b x]
  refine CategoryTheory.Functor.hext (fun i ↦ hobj (x.obj i)) fun i j f ↦ ?_
  exact hmap (x.map f)

theorem nerveBifunctor_slice_left {A B C : Type u} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] (F : A × B ⥤ C) (a : A) (G : B ⥤ C)
    (hobj : ∀ b : B, F.obj (a, b) = G.obj b)
    (hmap : ∀ {b b' : B} (g : b ⟶ b'),
      HEq (F.map (X := (a, b)) (Y := (a, b')) (𝟙 a, g)) (G.map g)) :
    lift (SSet.const (Y := nerve A) (nerveEquiv.symm a)) (𝟙 (nerve B)) ≫ nerveBifunctor F =
      nerveMap G := by
  let ca : nerve B ⟶ nerve A := SSet.const (Y := nerve A) (nerveEquiv.symm a)
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
  have h1 : (fst (nerve A) (nerve B)).app d ((lift ca (𝟙 (nerve B))).app d y) = ca.app d y := by
    have h := congrArg (fun (f : nerve B ⟶ nerve A) ↦ f.app d y)
      (CartesianMonoidalCategory.lift_fst ca (𝟙 (nerve B)))
    simpa only [NatTrans.comp_app, types_comp_apply] using h
  have h2 : (snd (nerve A) (nerve B)).app d ((lift ca (𝟙 (nerve B))).app d y) = y := by
    have h := congrArg (fun (f : nerve B ⟶ nerve B) ↦ f.app d y)
      (CartesianMonoidalCategory.lift_snd ca (𝟙 (nerve B)))
    simpa only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] using h
  have hstep : ((lift ca (𝟙 (nerve B)) ≫ nerveBifunctor F).app d) y =
      nerveBifunctorSimplex F
        ((fst (nerve A) (nerve B)).app d ((lift ca (𝟙 (nerve B))).app d y))
        ((snd (nerve A) (nerve B)).app d ((lift ca (𝟙 (nerve B))).app d y)) := rfl
  rw [hstep, h1, h2]
  change nerveBifunctorSimplex F (ca.app d y) y = y ⋙ G
  rw [show ca.app d y = (CategoryTheory.Functor.const (Fin (d.unop.len + 1))).obj a from
    const_nerve_eq a y]
  refine CategoryTheory.Functor.hext (fun i ↦ hobj (y.obj i)) fun i j f ↦ ?_
  exact hmap (y.map f)

/-- Remark 4.3.2.4: `LM⊗ × {m} ↪ LM⊗ × RM⊗ —Pr→ BM⊗` coincides with `LM⊗ ↪ BM⊗`. -/
theorem prMap_slice_RM :
    lift (𝟙 LM.{u}) (SSet.const (nerveEquiv.symm objRM_m.{u})) ≫ prMap = lmIncl :=
  nerveBifunctor_slice_right prFunctor objRM_m lmToBM prFunctor_slice_RM_obj prFunctor_slice_RM_hom

/-- Dual of Remark 4.3.2.4: `{m} × RM⊗ ↪ LM⊗ × RM⊗ —Pr→ BM⊗` coincides with `RM⊗ ↪ BM⊗`. -/
theorem prMap_slice_LM :
    lift (SSet.const (nerveEquiv.symm objLM_m.{u})) (𝟙 RM.{u}) ≫ prMap = rmIncl :=
  nerveBifunctor_slice_left prFunctor objLM_m rmToBM prFunctor_slice_LM_obj prFunctor_slice_LM_hom

end

end Bimodules

open Bimodules

/-- Higher Algebra, Construction 4.3.2.1 (pp. 540–541). The pairing functor
`Pr : LM⊗ × RM⊗ ⟶ BM⊗` carries `((⟨m⟩, S), (⟨n⟩, T))` to `(X_∗, c₋, c₊)` where
`X = (⟨m⟩° × T) ∪ (S × ⟨n⟩°) ⊆ ⟨m⟩° × ⟨n⟩°` with lexicographical ordering and colors
`a₋` on `(⟨m⟩° \ S) × T`, `m` on `S × T`, and `a₊` on `S × (⟨n⟩° \ T)`.

The claims verify that `Pr` satisfies the slice identifications of Remark 4.3.2.4
(`Pr(-, m) = lmIncl` and `Pr(m, -) = rmIncl`), that `LM⊗`, `RM⊗`, `BM⊗` are ∞-operads over
`N(Fin∗)`, and that `Pr` preserves inert morphisms in both variables simultaneously (for inert
`α` in `LM⊗` and inert `β` in `RM⊗`, `Pr(α, β)` is inert in `BM⊗`). -/
def bimodulePairingConstruction : Prop :=
  isInfinityOperad LM.{u} lmMap ∧
  isInfinityOperad RM.{u} rmMap ∧
  isInfinityOperad BM.{u} bmMap ∧
  lift (𝟙 LM.{u}) (SSet.const (nerveEquiv.symm objRM_m.{u})) ≫ prMap = lmIncl ∧
  lift (SSet.const (nerveEquiv.symm objLM_m.{u})) (𝟙 RM.{u}) ≫ prMap = rmIncl ∧
  ∀ (e₁ : (Δ[1] : SSet.{u}) ⟶ LM.{u}) (e₂ : (Δ[1] : SSet.{u}) ⟶ RM.{u}),
    inertEdge lmMap e₁ → inertEdge rmMap e₂ →
    inertEdge bmMap (lift e₁ e₂ ≫ prMap)

end HASpec
