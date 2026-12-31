module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift isTerminalTensorUnit)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  fullSubcategory isCocartesianFibration_iff_exists_isCocartesianEdge nerveEdge
  overMappingSpace overMappingSpaceHomEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

namespace FreeLeftModules

noncomputable section

/-! ### Operadic definitions (HA Definitions 2.1.1.10, 2.1.2.3, 2.1.2.13, 2.1.3.1) -/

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

/-! ### The categories `Assoc⊗` and `LM⊗` (HA Definitions 4.1.1.3 and 4.2.1.7) -/

/-- Objects of the associative operad category `Assoc⊗`. -/
@[ext]
structure AssocObj : Type u where
  base : FinitePointed.{u}

/-- Morphisms in `Assoc⊗`: pointed maps equipped with linear orders on active fibers. -/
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

/-- Objects of `LM⊗`: finite pointed sets with a subset of module elements (`isModule = true`). -/
@[ext]
structure LMObj : Type u where
  base : FinitePointed.{u}
  isModule : ULift.{u} (Fin base.arity) → Bool

/-- Morphisms in `LM⊗` (HA Definition 4.2.1.7). -/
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

def assocForget : AssocObj.{u} ⥤ FinitePointed.{u} where
  obj X := X.base
  map α := α.1.1

def lmToAssoc : LMObj.{u} ⥤ AssocObj.{u} where
  obj X := ⟨X.base⟩
  map α := α.1

abbrev assocToLM : AssocObj.{u} ⥤ LMObj.{u} where
  obj X := ⟨X.base, fun _ ↦ false⟩
  map α := ⟨α, ⟨fun _ _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩⟩

def lmForget : LMObj.{u} ⥤ FinitePointed.{u} := lmToAssoc ⋙ assocForget

abbrev Assoc : SSet.{u} := nerve AssocObj.{u}
abbrev LM : SSet.{u} := nerve LMObj.{u}
def assocMap : Assoc.{u} ⟶ FinitePointed.nerve.{u} := nerveMap assocForget
def lmMap : LM.{u} ⟶ FinitePointed.nerve.{u} := nerveMap lmForget
def assocIncl : Assoc.{u} ⟶ LM.{u} := nerveMap assocToLM

abbrev objZeroA : AssocObj.{u} := ⟨FinitePointed.obj 0⟩
abbrev objOneA : AssocObj.{u} := ⟨FinitePointed.obj 1⟩

/-- The unique active unit morphism `⟨0⟩ ⟶ ⟨1⟩` in `Assoc⊗`. -/
def unitMorAssoc : objZeroA.{u} ⟶ objOneA.{u} :=
  ⟨(⟨fun _ ↦ none, rfl⟩, fun _ ↦ []),
    ⟨fun _ ↦ List.nodup_nil, fun _ i ↦ i.down.elim0⟩⟩

abbrev objA : LMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ false⟩
abbrev objM : LMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ true⟩
abbrev objAM : LMObj.{u} := ⟨FinitePointed.obj 2, fun i ↦ decide (i.down = 1)⟩

/-- The active binary action morphism `(⟨2⟩, {1}) ⟶ (⟨1⟩, {0})` in `LM⊗`. -/
def actMor : objAM.{u} ⟶ objM.{u} :=
  ⟨⟨(⟨fun x ↦ Option.map (fun _ ↦ ⟨0⟩) x, rfl⟩, fun _ ↦ [⟨0⟩, ⟨1⟩]),
    ⟨fun _ ↦ by simp, fun j i ↦ by
      have hj : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      subst hj; rcases i with ⟨i⟩; fin_cases i <;> simp⟩⟩,
   ⟨fun _ _ _ _ ↦ rfl,
    fun _ _ ↦ ⟨[⟨0⟩], ⟨1⟩, rfl, fun i hi ↦ by simp at hi; subst hi; rfl, rfl⟩⟩⟩

/-- The inert projection `(⟨2⟩, {1}) ⟶ (⟨1⟩, ∅)` onto the algebra factor. -/
def ρA : objAM.{u} ⟶ objA.{u} :=
  ⟨⟨(⟨fun x ↦ if x = some ⟨0⟩ then some ⟨0⟩ else none, by simp⟩, fun _ ↦ [⟨0⟩]),
    ⟨fun _ ↦ by simp, fun j i ↦ by
      have hj : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      subst hj; rcases i with ⟨i⟩; fin_cases i <;> simp⟩⟩,
   ⟨fun i _ hi h ↦ by
      rcases i with ⟨i⟩; fin_cases i
      · cases hi
      · simp at h,
    fun _ h ↦ by cases h⟩⟩

/-- The inert projection `(⟨2⟩, {1}) ⟶ (⟨1⟩, {0})` onto the module factor. -/
def ρM : objAM.{u} ⟶ objM.{u} :=
  ⟨⟨(⟨fun x ↦ if x = some ⟨1⟩ then some ⟨0⟩ else none, by simp⟩, fun _ ↦ [⟨1⟩]),
    ⟨fun _ ↦ by simp, fun j i ↦ by
      have hj : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      subst hj; rcases i with ⟨i⟩; fin_cases i <;> simp⟩⟩,
   ⟨fun _ _ _ _ ↦ rfl,
    fun _ _ ↦ ⟨[], ⟨1⟩, rfl, (fun _ h ↦ by cases h), rfl⟩⟩⟩

/-- The 2-simplex of `nerve C` corresponding to a composable pair `f : X ⟶ Y`, `g : Y ⟶ Z`. -/
def nerveTwoSimplex {C : Type u} [SmallCategory C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Δ[2] : SSet.{u}) ⟶ nerve C :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₂ f g)

/-! ### Algebras, left modules, fibers, and forgetful maps for `q : O ⟶ LM⊗` -/

/-- The ∞-category `Alg(C) = Alg_{Assoc/LM}(O)` of associative algebras. -/
abbrev AlgC {O : SSet.{u}} (q : O ⟶ LM.{u}) : (FunOver assocIncl q).Subcomplex :=
  AlgOver lmMap assocIncl q

/-- The ∞-category `LMod(M) = Alg_{/LM}(O)` of left module pairs `(A, M)`. -/
abbrev LMod {O : SSet.{u}} (q : O ⟶ LM.{u}) : (FunOver (𝟙 LM.{u}) q).Subcomplex :=
  AlgOver lmMap (𝟙 LM.{u}) q

/-- The underlying ∞-category `M = O_m` left-tensored over `C⊗`. -/
abbrev fiberM {O : SSet.{u}} (q : O ⟶ LM.{u}) : SSet.{u} :=
  pullback q (SSet.const (nerveEquiv.symm objM) : (Δ[0] : SSet.{u}) ⟶ LM.{u})

/-- Inclusion of the module fiber `O_m ↪ O`. -/
abbrev fiberMProj {O : SSet.{u}} (q : O ⟶ LM.{u}) : fiberM q ⟶ O :=
  pullback.fst q (SSet.const (nerveEquiv.symm objM) : (Δ[0] : SSet.{u}) ⟶ LM.{u})

theorem quasicategory_fiberM {O : SSet.{u}} {q : O ⟶ LM.{u}} (hq : IsCocartesianFibration q) :
    (fiberM q).Quasicategory := by
  have : SSet.InnerFibration q := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq |>.1
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  exact SSet.quasicategory_of_innerFibration
    (pullback.snd q (SSet.const (nerveEquiv.symm objM) : (Δ[0] : SSet.{u}) ⟶ LM.{u}))

/-- Restriction `LMod(M) ⟶ Fun_{/LM}(Assoc⊗, O)` along `Assoc⊗ ↪ LM⊗`. -/
def restrictToAlgFun {O : SSet.{u}} (q : O ⟶ LM.{u}) :
    (LMod q : SSet.{u}) ⟶ FunOver assocIncl q :=
  let fam : LM ⊗ (LMod q : SSet.{u}) ⟶ O :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk q) (LMod q : SSet.{u}) (LMod q).ι).val
  (overMappingSpaceHomEquiv (Over.mk assocIncl) (Over.mk q) (LMod q : SSet.{u})).symm
    ⟨(assocIncl ▷ (LMod q : SSet.{u})) ≫ fam, by
      have hfam : fam ≫ q = fst LM (LMod q : SSet.{u}) := by
        simpa using (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk q)
          (LMod q : SSet.{u}) (LMod q).ι).property
      change (assocIncl ▷ (LMod q : SSet.{u})) ≫ fam ≫ q =
        fst Assoc (LMod q : SSet.{u}) ≫ assocIncl
      rw [hfam, CartesianMonoidalCategory.whiskerRight_fst]⟩

/-- Evaluation forgetful functor `LMod(M) ⟶ M = O_m` at `m ∈ LM⊗`. -/
def forgetToFiberM {O : SSet.{u}} (q : O ⟶ LM.{u}) :
    (LMod q : SSet.{u}) ⟶ fiberM q :=
  let fam : LM ⊗ (LMod q : SSet.{u}) ⟶ O :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk q) (LMod q : SSet.{u}) (LMod q).ι).val
  let pt : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  pullback.lift
    ((λ_ (LMod q : SSet.{u})).inv ≫ (e0.inv ▷ (LMod q : SSet.{u})) ≫
      (pt ▷ (LMod q : SSet.{u})) ≫ fam)
    (SSet.stdSimplex.isTerminalObj₀.from _)
    (by
      have hfam : fam ≫ q = fst LM (LMod q : SSet.{u}) := by
        simpa using (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk q)
          (LMod q : SSet.{u}) (LMod q).ι).property
      rw [Category.assoc, Category.assoc, Category.assoc, hfam]
      simp only [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
      rfl)

/-- The ∞-category `LMod_A(M) = LMod(M) ×_{Alg(C)} {A}` of left `A`-modules in `M`. -/
abbrev LModOfAlg {O : SSet.{u}} (q : O ⟶ LM.{u}) (A : (AlgC q : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  pullback (restrictToAlgFun q)
    (SSet.const ((AlgC q).ι.app (op ⦋0⦌) A) : (Δ[0] : SSet.{u}) ⟶ FunOver assocIncl q)

/-- Canonical inclusion `LMod_A(M) ⟶ LMod(M)`. -/
abbrev lModOfAlgToLMod {O : SSet.{u}} (q : O ⟶ LM.{u}) (A : (AlgC q : SSet.{u}) _⦋0⦌) :
    LModOfAlg q A ⟶ (LMod q : SSet.{u}) :=
  pullback.fst (restrictToAlgFun q)
    (SSet.const ((AlgC q).ι.app (op ⦋0⦌) A) : (Δ[0] : SSet.{u}) ⟶ FunOver assocIncl q)

/-- Forgetful functor `G_A : LMod_A(M) ⟶ M` for a fixed algebra `A ∈ Alg(C)`. -/
abbrev forgetToFiberMA {O : SSet.{u}} (q : O ⟶ LM.{u}) (A : (AlgC q : SSet.{u}) _⦋0⦌) :
    LModOfAlg q A ⟶ fiberM q :=
  lModOfAlgToLMod q A ≫ forgetToFiberM q

/-! ### Free left module condition (HA Definition 4.2.4.1) -/

/-- Witnessing 2-simplices in `O` expressing that `e_λ` represents `(id_A, λ) : (A, M₀) → (A, M)`
in `O_{(a,m)}` and `d₁(σ_act)` represents the composite `A ⊗ M₀ —(id ⊗ λ)→ A ⊗ M → M` over
`actMor : (⟨2⟩, {1}) ⟶ m`. -/
def IsActionCompositeTuple {O : SSet.{u}} (q : O ⟶ LM.{u})
    (Mbar : (LMod q : SSet.{u}) _⦋0⦌) (M₀ : (fiberM q) _⦋0⦌)
    (lam : (fiberM q).Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar))
    (e_lam p_M diag_M : (Δ[1] : SSet.{u}) ⟶ O)
    (σ_A σ_M1 σ_M2 σ_act : (Δ[2] : SSet.{u}) ⟶ O) : Prop :=
  let mbar : LM ⟶ O := overMap ((LMod q).ι.app (op ⦋0⦌) Mbar)
  σ_A ≫ q = nerveTwoSimplex (𝟙 objAM) ρA ∧
  stdSimplex.δ (2 : Fin 3) ≫ σ_A = e_lam ∧
  stdSimplex.δ (0 : Fin 3) ≫ σ_A = nerveEdge ρA ≫ mbar ∧
  IsCocartesianEdge q (stdSimplex.δ (1 : Fin 3) ≫ σ_A) ∧
  σ_M1 ≫ q = nerveTwoSimplex (𝟙 objAM) ρM ∧
  stdSimplex.δ (2 : Fin 3) ≫ σ_M1 = e_lam ∧
  stdSimplex.δ (0 : Fin 3) ≫ σ_M1 = nerveEdge ρM ≫ mbar ∧
  stdSimplex.δ (1 : Fin 3) ≫ σ_M1 = diag_M ∧
  σ_M2 ≫ q = nerveTwoSimplex ρM (𝟙 objM) ∧
  stdSimplex.δ (2 : Fin 3) ≫ σ_M2 = p_M ∧
  IsCocartesianEdge q p_M ∧
  stdSimplex.δ (0 : Fin 3) ≫ σ_M2 = SSet.yonedaEquiv.symm lam.edge ≫ fiberMProj q ∧
  stdSimplex.δ (1 : Fin 3) ≫ σ_M2 = diag_M ∧
  σ_act ≫ q = nerveTwoSimplex (𝟙 objAM) actMor ∧
  stdSimplex.δ (2 : Fin 3) ≫ σ_act = e_lam ∧
  stdSimplex.δ (0 : Fin 3) ≫ σ_act = nerveEdge actMor ≫ mbar

/-- HA Definition 4.2.4.1: `lam : M₀ → M` exhibits `Mbar = (A, M) ∈ LMod(M)` as a free left
`A`-module generated by `M₀` when the induced composite `A ⊗ M₀ —(id ⊗ lam)→ A ⊗ M → M` is an
equivalence in `M` (equivalently, `d₁(σ_act)` over `actMor` is `q`-coCartesian). -/
def IsFreeLeftModule {O : SSet.{u}} (q : O ⟶ LM.{u})
    (Mbar : (LMod q : SSet.{u}) _⦋0⦌) (M₀ : (fiberM q) _⦋0⦌)
    (lam : (fiberM q).Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar)) : Prop :=
  ∃ (e_lam p_M diag_M : (Δ[1] : SSet.{u}) ⟶ O)
    (σ_A σ_M1 σ_M2 σ_act : (Δ[2] : SSet.{u}) ⟶ O),
    IsActionCompositeTuple q Mbar M₀ lam e_lam p_M diag_M σ_A σ_M1 σ_M2 σ_act ∧
    IsCocartesianEdge q (stdSimplex.δ (1 : Fin 3) ≫ σ_act)

/-- Specialization of `IsFreeLeftModule` to `M ∈ LMod_A(M)`. -/
abbrev IsFreeLeftModuleOfAlg {O : SSet.{u}} (q : O ⟶ LM.{u})
    (A : (AlgC q : SSet.{u}) _⦋0⦌) (M : (LModOfAlg q A) _⦋0⦌) (M₀ : (fiberM q) _⦋0⦌)
    (lam : (fiberM q).Edge M₀ ((forgetToFiberMA q A).app (op ⦋0⦌) M)) : Prop :=
  IsFreeLeftModule q ((lModOfAlgToLMod q A).app (op ⦋0⦌) M) M₀ lam

end

end FreeLeftModules

open FreeLeftModules

/-- Higher Algebra, Definition 4.2.4.1 (p. 530). Let `C⊗` be a monoidal ∞-category and `M` an
∞-category left-tensored over `C⊗`, encoded by a coCartesian fibration of ∞-operads
`q : O ⟶ LM⊗`. Given `Mbar = (A, M) ∈ LMod(M)`, `M₀ ∈ M`, and a morphism `lam : M₀ → M` in `M`,
`lam` exhibits `M` as a free left `A`-module generated by `M₀` (`IsFreeLeftModule q Mbar M₀ lam`)
if the induced map `A ⊗ M₀ —(id ⊗ lam)→ A ⊗ M → M` is an equivalence in `M`.

The well-definedness claims state:
1. A witnessing action-composite tuple `(e_lam, p_M, diag_M, σ_A, σ_M1, σ_M2, σ_act)` always
   exists, and `IsCocartesianEdge q (d₁ σ_act)` holds for one tuple iff it holds for every tuple.
2. For every witnessing tuple and every factorization `τ` over `actMor ≫ 𝟙 objM` of `d₁ σ_act`
   through a `q`-coCartesian lift `c₀` over `actMor` followed by a fiber morphism `f` in `O_m`
   (representing `A ⊗ M₀ —(id ⊗ lam)→ A ⊗ M → M`), `IsFreeLeftModule q Mbar M₀ lam` holds iff `f`
   is an equivalence in `O`.
3. `IsFreeLeftModule q Mbar M₀ lam` depends only on the homotopy class of `lam` in `hM`. -/
def freeLeftModule : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ LM.{u}),
    isOperadCocartesianFibration lmMap q →
    ∀ (Mbar : (LMod q : SSet.{u}) _⦋0⦌) (M₀ : (fiberM q) _⦋0⦌)
      (lam : (fiberM q).Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar)),
      (∃ (e_lam p_M diag_M : (Δ[1] : SSet.{u}) ⟶ O)
          (σ_A σ_M1 σ_M2 σ_act : (Δ[2] : SSet.{u}) ⟶ O),
          IsActionCompositeTuple q Mbar M₀ lam e_lam p_M diag_M σ_A σ_M1 σ_M2 σ_act) ∧
      (∀ (e_lam p_M diag_M : (Δ[1] : SSet.{u}) ⟶ O)
          (σ_A σ_M1 σ_M2 σ_act : (Δ[2] : SSet.{u}) ⟶ O),
          IsActionCompositeTuple q Mbar M₀ lam e_lam p_M diag_M σ_A σ_M1 σ_M2 σ_act →
          (IsFreeLeftModule q Mbar M₀ lam ↔
            IsCocartesianEdge q (stdSimplex.δ (1 : Fin 3) ≫ σ_act)) ∧
          (∀ (c₀ f : (Δ[1] : SSet.{u}) ⟶ O) (τ : (Δ[2] : SSet.{u}) ⟶ O),
            τ ≫ q = nerveTwoSimplex actMor (𝟙 objM) →
            stdSimplex.δ (2 : Fin 3) ≫ τ = c₀ →
            IsCocartesianEdge q c₀ →
            stdSimplex.δ (1 : Fin 3) ≫ τ = stdSimplex.δ (1 : Fin 3) ≫ σ_act →
            stdSimplex.δ (0 : Fin 3) ≫ τ = f →
            (IsFreeLeftModule q Mbar M₀ lam ↔ IsEquivalenceEdge f))) ∧
      (∀ (lam' : (fiberM q).Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar)),
        HomotopyCategory.homMk lam = HomotopyCategory.homMk lam' →
        (IsFreeLeftModule q Mbar M₀ lam ↔ IsFreeLeftModule q Mbar M₀ lam'))

end HASpec
