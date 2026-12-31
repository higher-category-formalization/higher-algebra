module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.RelativeNerve
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift isTerminalTensorUnit)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv relativeNerve
  relativeNerveFiberInclusion relativeNerveMap relativeNerveProjection relativeNerveReindex
  isPullback_relativeNerveFiber isPullback_relativeNerveReindex)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal rightMappingSpace rightMappingSpaceMap
   rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

namespace BarrBeck

noncomputable section

/-- Inert morphisms in `Fin∗` (HA Definition 2.1.1.8). -/
def inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i

/-- The canonical inert collapse `ρ^i : ⟨n⟩ ⟶ ⟨1⟩`. -/
def ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
  ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩

/-- ∞-operad condition over `N(Fin∗)` (HA Definition 2.1.1.10). -/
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

/-- CoCartesian fibrations of ∞-operads (HA Definition 2.1.2.13): a map of ∞-operads
`p : X ⟶ O` over `N(Fin∗)` which is a coCartesian fibration of simplicial sets. -/
def isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
  IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r) ∧ isOperadMap (p ≫ r) r p

/-- Relative mapping space over `S`. -/
abbrev FunOver {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
  overMappingSpace (Over.mk a) (Over.mk p)

/-- Underlying morphism of a vertex of `FunOver a p` (same formula as
`overMappingSpaceVertexEquiv`, exposed via `sectionSpaceHomEquiv`). -/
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

theorem fst_comp_overMap {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (FunOver a p) _⦋0⦌) :
    fst P Δ[0] ≫ overMap F =
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p a Δ[0]
        (SSet.yonedaEquiv.symm F)).val := by
  dsimp only [overMap]; rw [← Category.assoc]
  have hs : fst P Δ[0] ≫ lift (𝟙 P) (SSet.stdSimplex.isTerminalObj₀.from P) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hs, Category.id_comp]

attribute [irreducible] overMap

/-- ∞-category of algebra objects `Alg_{P/O}(X)` (HA Definition 2.1.3.1). -/
def AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
    (FunOver α p).Subcomplex :=
  fullSubcategory (FunOver α p) fun F ↦
    isOperadMap (α ≫ r) (p ≫ r) (overMap (HomotopyCategory.objEquiv F))

/-! ### The associative and left-module ∞-operads (`Assoc⊗` and `LM⊗`) -/

/-- Objects of the ordinary category `Assoc⊗` (HA Remark 4.1.1.4). -/
structure AssocObj : Type u where
  base : FinitePointed.{u}

/-- Morphisms of `Assoc⊗`: pointed maps with a linear order on each fiber, encoded as a
duplicate-free list of elements in the fiber. -/
def AssocHom (X Y : AssocObj.{u}) : Type u :=
  { p : (X.base ⟶ Y.base) × (ULift.{u} (Fin Y.base.arity) → List (ULift.{u} (Fin X.base.arity))) //
    (∀ j, (p.2 j).Nodup) ∧ ∀ j i, i ∈ p.2 j ↔ p.1.toFun (some i) = some j }

def assocId (X : AssocObj.{u}) : AssocHom X X :=
  ⟨(𝟙 X.base, fun j ↦ [j]),
    ⟨fun _ ↦ List.nodup_singleton _, fun j i ↦ by simp [CategoryStruct.id, Pointed.Hom.id]⟩⟩

def assocComp {X Y Z : AssocObj.{u}} (α : AssocHom X Y) (β : AssocHom Y Z) : AssocHom X Z :=
  ⟨(α.1.1 ≫ β.1.1, fun k ↦ (β.1.2 k).flatMap α.1.2),
    ⟨fun k ↦ List.nodup_flatMap.2 ⟨fun j _ ↦ α.2.1 j,
      (β.2.1 k).imp fun {j1 j2} hne i hi1 hi2 ↦
        hne (Option.some.inj (((α.2.2 j1 i).1 hi1).symm.trans ((α.2.2 j2 i).1 hi2)))⟩,
    fun k i ↦ by
      simp only [List.mem_flatMap, α.2.2, β.2.2]
      constructor
      · rintro ⟨j, hj, hi⟩; change β.1.1.toFun (α.1.1.toFun (some i)) = some k; rw [hi, hj]
      · intro h
        change β.1.1.toFun (α.1.1.toFun (some i)) = some k at h
        cases h1 : α.1.1.toFun (some i) with
        | none => rw [h1, β.1.1.map_point] at h; cases h
        | some j => exact ⟨j, by rwa [h1] at h, rfl⟩⟩⟩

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

/-- Objects of the ordinary category `LM⊗` (HA Notation 4.2.1.6): `false` = algebra color `a`,
`true` = module color `m`. -/
structure LMObj : Type u where
  base : FinitePointed.{u}
  isModule : ULift.{u} (Fin base.arity) → Bool

/-- Morphisms of `LM⊗` (HA Notation 4.2.1.6). -/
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

/-! ### Strict simplicial monoid `Fun(C, C)` and its left actions -/

def eMul {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (g f : ((ihom C).obj C).obj d) : ((ihom C).obj C).obj d :=
  SSet.yonedaEquiv (curry
    (lift (uncurry (SSet.yonedaEquiv.symm f)) (snd C _) ≫ uncurry (SSet.yonedaEquiv.symm g)))

def eOne {C : SSet.{u}} (d : SimplexCategoryᵒᵖ) : ((ihom C).obj C).obj d :=
  SSet.yonedaEquiv (curry (fst C Δ[d.unop.len]))

def actOnFun {C D : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (f : ((ihom C).obj C).obj d) (x : ((ihom D).obj C).obj d) : ((ihom D).obj C).obj d :=
  SSet.yonedaEquiv (curry
    (lift (uncurry (SSet.yonedaEquiv.symm x)) (snd D _) ≫ uncurry (SSet.yonedaEquiv.symm f)))

def actOnObj {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (f : ((ihom C).obj C).obj d) (x : C.obj d) : C.obj d :=
  SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm x) (𝟙 _) ≫ uncurry (SSet.yonedaEquiv.symm f))

def emptySSet : SSet.{u} := (Functor.const _).obj PEmpty

theorem yonedaEquiv_symm_map {X : SSet.{u}} {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
    (z : X.obj d₁) :
    SSet.yonedaEquiv.symm (X.map θ z) = stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm z := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  rfl

theorem eOne_mul {C : SSet.{u}} {d : SimplexCategoryᵒᵖ} (f : ((ihom C).obj C).obj d) :
    eMul (eOne d) f = f := by
  dsimp only [eMul, eOne]; apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]; apply uncurry_injective
  rw [uncurry_curry, Equiv.symm_apply_apply, uncurry_curry, CartesianMonoidalCategory.lift_fst]

theorem eMul_one {C : SSet.{u}} {d : SimplexCategoryᵒᵖ} (f : ((ihom C).obj C).obj d) :
    eMul f (eOne d) = f := by
  dsimp only [eMul, eOne]; apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]; apply uncurry_injective
  rw [uncurry_curry, Equiv.symm_apply_apply, uncurry_curry]
  have : lift (fst C Δ[d.unop.len]) (snd C Δ[d.unop.len]) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [this, Category.id_comp]

theorem eMul_assoc {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (a b c : ((ihom C).obj C).obj d) :
    eMul (eMul a b) c = eMul a (eMul b c) := by
  dsimp only [eMul]; apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; apply uncurry_injective
  rw [uncurry_curry, uncurry_curry, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    uncurry_curry, uncurry_curry, ← Category.assoc]
  congr 1

theorem eOne_nat {C : SSet.{u}} {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂) :
    ((ihom C).obj C).map θ (eOne d₁) = eOne d₂ := by
  dsimp only [eOne]; apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_fst]

theorem eMul_nat {C : SSet.{u}} {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
    (g f : ((ihom C).obj C).obj d₁) :
    ((ihom C).obj C).map θ (eMul g f) =
      eMul (((ihom C).obj C).map θ g) (((ihom C).obj C).map θ f) := by
  dsimp only [eMul]; apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_map, yonedaEquiv_symm_map, yonedaEquiv_symm_map,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry,
    uncurry_natural_left, uncurry_natural_left, ← Category.assoc _ (lift _ _),
    ← Category.assoc (lift _ _)]
  congr 1

theorem actOnFun_one {C D : SSet.{u}} {d : SimplexCategoryᵒᵖ} (x : ((ihom D).obj C).obj d) :
    actOnFun (eOne d) x = x := by
  dsimp only [actOnFun, eOne]; apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]; apply uncurry_injective
  rw [uncurry_curry, Equiv.symm_apply_apply, uncurry_curry, CartesianMonoidalCategory.lift_fst]

theorem actOnFun_mul {C D : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (g f : ((ihom C).obj C).obj d) (x : ((ihom D).obj C).obj d) :
    actOnFun (eMul g f) x = actOnFun g (actOnFun f x) := by
  dsimp only [actOnFun, eMul]; apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; apply uncurry_injective
  rw [uncurry_curry, uncurry_curry, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    uncurry_curry, uncurry_curry, ← Category.assoc]
  congr 1

theorem actOnFun_nat {C D : SSet.{u}} {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
    (f : ((ihom C).obj C).obj d₁) (x : ((ihom D).obj C).obj d₁) :
    ((ihom D).obj C).map θ (actOnFun f x) =
      actOnFun (((ihom C).obj C).map θ f) (((ihom D).obj C).map θ x) := by
  dsimp only [actOnFun]; apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_map, yonedaEquiv_symm_map, yonedaEquiv_symm_map,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, uncurry_natural_left,
    uncurry_natural_left, ← Category.assoc _ (lift _ _), ← Category.assoc (lift _ _)]
  congr 1

theorem actOnObj_one {C : SSet.{u}} {d : SimplexCategoryᵒᵖ} (x : C.obj d) :
    actOnObj (eOne d) x = x := by
  dsimp only [actOnObj, eOne]; apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, uncurry_curry,
    CartesianMonoidalCategory.lift_fst]

theorem actOnObj_mul {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (g f : ((ihom C).obj C).obj d) (x : C.obj d) :
    actOnObj (eMul g f) x = actOnObj g (actOnObj f x) := by
  dsimp only [actOnObj, eMul]; apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, uncurry_curry, ← Category.assoc]
  congr 1

theorem actOnObj_nat {C : SSet.{u}} {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
    (f : ((ihom C).obj C).obj d₁) (x : C.obj d₁) :
    C.map θ (actOnObj f x) = actOnObj (((ihom C).obj C).map θ f) (C.map θ x) := by
  dsimp only [actOnObj]; apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_map, yonedaEquiv_symm_map, yonedaEquiv_symm_map,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, uncurry_natural_left,
    ← Category.assoc (stdSimplex.map θ.unop), ← Category.assoc (lift _ _)]
  congr 1

/-- Binary operation on `E_d ⊕ M_d` turning any strict left `E`-action on `M` into a strict
monoid on `E_d ⊕ M_d` with unit `Sum.inl (eOne d)`. -/
def actionCombine {C M : SSet.{u}}
    (act : ∀ {d : SimplexCategoryᵒᵖ}, ((ihom C).obj C).obj d → M.obj d → M.obj d)
    {d : SimplexCategoryᵒᵖ}
    (u v : ((ihom C).obj C).obj d ⊕ M.obj d) : ((ihom C).obj C).obj d ⊕ M.obj d :=
  match u, v with
  | Sum.inl g, Sum.inl f => Sum.inl (eMul g f)
  | Sum.inl g, Sum.inr x => Sum.inr (act g x)
  | Sum.inr x, _ => Sum.inr x

/-- The fiber simplicial set at `X ∈ LM⊗` for a left `Fun(C, C)`-action on `M`. -/
abbrev actionObj (C M : SSet.{u}) (X : LMObj.{u}) : SSet.{u} where
  obj d :=
    { x : ULift.{u} (Fin X.base.arity) → ((ihom C).obj C).obj d ⊕ M.obj d //
      ∀ i, (x i).isRight = X.isModule i }
  map θ := ↾fun x ↦
    ⟨fun i ↦ Sum.map (((ihom C).obj C).map θ) (M.map θ) (x.1 i), fun i ↦ by
      cases h : x.1 i <;> simpa [h] using x.2 i⟩
  map_id d := by
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
    cases h : x.1 i <;> simp [h]
  map_comp θ₁ θ₂ := by
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
    cases h : x.1 i <;> simp [h]

/-- The strict `LM⊗`-diagram in `SSet` associated to a strict left `Fun(C, C)`-action on `M`. -/
abbrev mkActionFunctor (C M : SSet.{u})
    (act : ∀ {d : SimplexCategoryᵒᵖ}, ((ihom C).obj C).obj d → M.obj d → M.obj d)
    (h_one : ∀ {d} (x : M.obj d), act (eOne d) x = x)
    (h_mul : ∀ {d} (g f : ((ihom C).obj C).obj d) (x : M.obj d),
      act (eMul g f) x = act g (act f x))
    (h_nat : ∀ {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
      (f : ((ihom C).obj C).obj d₁) (x : M.obj d₁),
      M.map θ (act f x) = act (((ihom C).obj C).map θ f) (M.map θ x)) :
    LMObj.{u} ⥤ SSet.{u} where
  obj X := actionObj C M X
  map {X Y} α :=
    { app := fun d ↦ ↾fun x ↦
        ⟨fun j ↦ ((α.1.1.2 j).map x.1).foldr (actionCombine @act) (Sum.inl (eOne d)), fun j ↦ by
          have hfold : ∀ l : List (((ihom C).obj C).obj d ⊕ M.obj d),
              (l.foldr (actionCombine @act) (Sum.inl (eOne d))).isRight = l.any Sum.isRight := by
            intro l; induction l with
            | nil => rfl
            | cons a t ih =>
              simp only [List.foldr_cons, List.any_cons, ← ih]
              cases a <;> cases (t.foldr (actionCombine @act) (Sum.inl (eOne d))) <;> rfl
          rw [hfold, List.any_map]
          cases hj : Y.isModule j with
          | false =>
            rw [List.any_eq_false]; intro i hi
            have hxf : X.isModule i = false := by
              cases hx : X.isModule i with
              | false => rfl
              | true =>
                exact absurd ((α.2.1 i j hx ((α.1.2.2 j i).1 hi)).symm.trans hj) (by decide)
            simp [x.2 i, hxf]
          | true =>
            obtain ⟨es, m0, hα, _, hm0⟩ := α.2.2 j hj
            rw [List.any_eq_true]
            exact ⟨m0, by rw [hα]; simp, by simp [x.2 m0, hm0]⟩⟩
      naturality := fun {d₁ d₂} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext j
        have hcnat : ∀ u v,
            Sum.map (((ihom C).obj C).map θ) (M.map θ) (actionCombine @act u v) =
            actionCombine @act (Sum.map (((ihom C).obj C).map θ) (M.map θ) u)
              (Sum.map (((ihom C).obj C).map θ) (M.map θ) v) := by
          intro u v; cases u with
          | inr _ => rfl
          | inl g =>
            cases v with
            | inl f => exact congrArg Sum.inl (eMul_nat θ g f)
            | inr y => exact congrArg Sum.inr (h_nat θ g y)
        change ((α.1.1.2 j).map fun i ↦ Sum.map (((ihom C).obj C).map θ) (M.map θ) (x.1 i)).foldr
            (actionCombine @act) (Sum.inl (eOne d₂)) =
          Sum.map (((ihom C).obj C).map θ) (M.map θ)
            (((α.1.1.2 j).map x.1).foldr (actionCombine @act) (Sum.inl (eOne d₁)))
        induction (α.1.1.2 j) with
        | nil => exact congrArg Sum.inl (eOne_nat θ).symm
        | cons a t ih => simp only [List.map_cons, List.foldr_cons, hcnat, ih] }
  map_id X := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext j
    change actionCombine @act (x.1 j) (Sum.inl (eOne d)) = x.1 j
    cases x.1 j with
    | inl f => exact congrArg Sum.inl (eMul_one f)
    | inr _ => rfl
  map_comp {X Y Z} α β := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; funext k
    have hcl : ∀ z, actionCombine @act (Sum.inl (eOne d)) z = z := fun z ↦ by
      cases z with
      | inl f => exact congrArg Sum.inl (eOne_mul f)
      | inr y => exact congrArg Sum.inr (h_one y)
    have hca : ∀ (a b c : ((ihom C).obj C).obj d ⊕ M.obj d),
        actionCombine @act (actionCombine @act a b) c =
        actionCombine @act a (actionCombine @act b c) := fun a b c ↦ by
      cases a with
      | inr _ => rfl
      | inl a =>
        cases b with
        | inr _ => rfl
        | inl b =>
          cases c with
          | inl c => exact congrArg Sum.inl (eMul_assoc a b c)
          | inr c => exact congrArg Sum.inr (h_mul a b c)
    have happ : ∀ (l1 l2 : List (((ihom C).obj C).obj d ⊕ M.obj d)),
        (l1 ++ l2).foldr (actionCombine @act) (Sum.inl (eOne d)) =
        actionCombine @act (l1.foldr (actionCombine @act) (Sum.inl (eOne d)))
          (l2.foldr (actionCombine @act) (Sum.inl (eOne d))) := by
      intro l1 l2; induction l1 with
      | nil => exact (hcl _).symm
      | cons a t ih => simp only [List.cons_append, List.foldr_cons, ih, hca]
    change (((β.1.1.2 k).flatMap α.1.1.2).map x.1).foldr (actionCombine @act) (Sum.inl (eOne d)) =
      ((β.1.1.2 k).map fun j ↦
        ((α.1.1.2 j).map x.1).foldr (actionCombine @act) (Sum.inl (eOne d))).foldr
        (actionCombine @act) (Sum.inl (eOne d))
    induction (β.1.1.2 k) with
    | nil => rfl
    | cons j t ih =>
      simp only [List.flatMap_cons, List.map_append, happ, List.map_cons, List.foldr_cons, ih]

abbrev FEnd (C : SSet.{u}) : AssocObj.{u} ⥤ SSet.{u} :=
  assocToLM ⋙ mkActionFunctor C emptySSet (fun _ x ↦ x.elim) (fun x ↦ x.elim)
    (fun _ _ x ↦ x.elim) (fun _ _ x ↦ x.elim)

abbrev FObj (C : SSet.{u}) : LMObj.{u} ⥤ SSet.{u} :=
  mkActionFunctor C C (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C)

abbrev FFun (C D : SSet.{u}) : LMObj.{u} ⥤ SSet.{u} :=
  mkActionFunctor C ((ihom D).obj C) (@actOnFun C D)
    (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)

abbrev EndOp (C : SSet.{u}) : SSet.{u} := relativeNerve (FEnd C)
abbrev EndProj (C : SSet.{u}) : EndOp C ⟶ Assoc.{u} := relativeNerveProjection (FEnd C)
abbrev ActObj (C : SSet.{u}) : SSet.{u} := relativeNerve (FObj C)
abbrev ActObjProj (C : SSet.{u}) : ActObj C ⟶ LM.{u} := relativeNerveProjection (FObj C)
abbrev ActFun (C D : SSet.{u}) : SSet.{u} := relativeNerve (FFun C D)
abbrev ActFunProj (C D : SSet.{u}) : ActFun C D ⟶ LM.{u} := relativeNerveProjection (FFun C D)

abbrev AlgEnd (C : SSet.{u}) : (FunOver (𝟙 Assoc.{u}) (EndProj C)).Subcomplex :=
  AlgOver assocMap (𝟙 Assoc.{u}) (EndProj C)

abbrev LModObj (C : SSet.{u}) : (FunOver (𝟙 LM.{u}) (ActObjProj C)).Subcomplex :=
  AlgOver lmMap (𝟙 LM.{u}) (ActObjProj C)

abbrev LModFun (C D : SSet.{u}) : (FunOver (𝟙 LM.{u}) (ActFunProj C D)).Subcomplex :=
  AlgOver lmMap (𝟙 LM.{u}) (ActFunProj C D)

/-! ### Forgetful functors to the underlying module and algebra -/

def getRight {α β : Type u} (u : α ⊕ β) (h : u.isRight = true) : β :=
  match u, h with
  | Sum.inr v, _ => v
  | Sum.inl _, h => False.elim (by cases h)

def getLeft {α β : Type u} (u : α ⊕ β) (h : u.isRight = false) : α :=
  match u, h with
  | Sum.inl v, _ => v
  | Sum.inr _, h => False.elim (by cases h)

def projM {C M : SSet.{u}} (act : ∀ {d}, ((ihom C).obj C).obj d → M.obj d → M.obj d)
    (h1 h2 h3) : (mkActionFunctor C M act h1 h2 h3).obj objM ⟶ M where
  app _ := ↾fun x ↦ getRight (x.1 ⟨0⟩) (x.2 ⟨0⟩)
  naturality d₁ d₂ θ := by
    apply ConcreteCategory.hom_ext; intro x
    have hu : ∀ (u : ((ihom C).obj C).obj d₁ ⊕ M.obj d₁) (hu : u.isRight = true)
        (hu' : (Sum.map (((ihom C).obj C).map θ) (M.map θ) u).isRight = true),
        getRight (Sum.map (((ihom C).obj C).map θ) (M.map θ) u) hu' =
          M.map θ (getRight u hu) := by
      rintro (_ | v) hu hu'
      · cases hu
      · rfl
    exact hu (x.1 ⟨0⟩) (x.2 ⟨0⟩) _

def forgetModule {C M : SSet.{u}} (act : ∀ {d}, ((ihom C).obj C).obj d → M.obj d → M.obj d)
    (h1 h2 h3) :
    (AlgOver lmMap (𝟙 LM.{u})
      (relativeNerveProjection (mkActionFunctor C M act h1 h2 h3)) : SSet.{u}) ⟶ M :=
  let FM := mkActionFunctor C M act h1 h2 h3
  let LModM := AlgOver lmMap (𝟙 LM.{u}) (relativeNerveProjection FM)
  let fam : LM ⊗ (LModM : SSet.{u}) ⟶ relativeNerve FM :=
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv
      (relativeNerveProjection FM) (𝟙 LM.{u}) (LModM : SSet.{u}) LModM.ι).val
  let pt : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  let liftM : (LModM : SSet.{u}) ⟶ FM.obj objM :=
    (isPullback_relativeNerveFiber FM objM).lift
      ((λ_ (LModM : SSet.{u})).inv ≫ (e0.inv ▷ (LModM : SSet.{u})) ≫
        (pt ▷ (LModM : SSet.{u})) ≫ fam)
      (SSet.stdSimplex.isTerminalObj₀.from _)
      (by
        have hfam : fam ≫ relativeNerveProjection FM = fst LM (LModM : SSet.{u}) := by
          simpa using (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv
            (relativeNerveProjection FM) (𝟙 LM.{u}) (LModM : SSet.{u}) LModM.ι).property
        rw [Category.assoc, Category.assoc, Category.assoc, hfam]
        simp only [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
        rfl)
  liftM ≫ projM act h1 h2 h3

def forgetFun (C D : SSet.{u}) : (LModFun C D : SSet.{u}) ⟶ (ihom D).obj C :=
  forgetModule (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)

def forgetObj (C : SSet.{u}) : (LModObj C : SSet.{u}) ⟶ C :=
  forgetModule (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C)

def restrictToEnd {C M : SSet.{u}} (act : ∀ {d}, ((ihom C).obj C).obj d → M.obj d → M.obj d)
    (h1 h2 h3) :
    (AlgOver lmMap (𝟙 LM.{u})
      (relativeNerveProjection (mkActionFunctor C M act h1 h2 h3)) : SSet.{u}) ⟶
      FunOver (𝟙 Assoc.{u}) (EndProj C) :=
  let FM := mkActionFunctor C M act h1 h2 h3
  let LModM := AlgOver lmMap (𝟙 LM.{u}) (relativeNerveProjection FM)
  let fam : LM ⊗ (LModM : SSet.{u}) ⟶ relativeNerve FM :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk (relativeNerveProjection FM))
      (LModM : SSet.{u}) LModM.ι).val
  let reind : Assoc ⊗ (LModM : SSet.{u}) ⟶ relativeNerve (assocToLM ⋙ FM) :=
    (isPullback_relativeNerveReindex assocToLM FM).lift
      ((assocIncl ▷ (LModM : SSet.{u})) ≫ fam)
      (fst Assoc (LModM : SSet.{u}))
      (by
        have hfam : fam ≫ relativeNerveProjection FM = fst LM (LModM : SSet.{u}) := by
          simpa using (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u}))
            (Over.mk (relativeNerveProjection FM)) (LModM : SSet.{u}) LModM.ι).property
        rw [Category.assoc, hfam, CartesianMonoidalCategory.whiskerRight_fst]; rfl)
  let invNat : assocToLM ⋙ FM ⟶ FEnd C :=
    { app := fun X ↦
        { app := fun d ↦ ↾fun x ↦ ⟨fun i ↦ Sum.inl (getLeft (x.1 i) (x.2 i)), fun _ ↦ rfl⟩
          naturality := fun {d₁ d₂} θ ↦ by
            apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; funext i
            have hu : ∀ (u : ((ihom C).obj C).obj d₁ ⊕ M.obj d₁) (hu : u.isRight = false)
                (hu' : (Sum.map (((ihom C).obj C).map θ) (M.map θ) u).isRight = false),
                (Sum.inl (getLeft (Sum.map (((ihom C).obj C).map θ) (M.map θ) u) hu') :
                  ((ihom C).obj C).obj d₂ ⊕ PEmpty.{u + 1}) =
                Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ)
                  (Sum.inl (getLeft u hu)) := by
              rintro (f | _) hu hu'
              · rfl
              · cases hu
            exact hu (x.1 i) (x.2 i) _ }
      naturality := fun {X Y} α ↦ by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; funext j
        have hcomb : ∀ (u v : ((ihom C).obj C).obj d ⊕ M.obj d)
            (hu : u.isRight = false) (hv : v.isRight = false)
            (huv : (actionCombine @act u v).isRight = false),
            (Sum.inl (getLeft (actionCombine @act u v) huv) :
              ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) =
            @actionCombine C emptySSet (fun _ y ↦ y.elim) d
              (Sum.inl (getLeft u hu)) (Sum.inl (getLeft v hv)) := by
          rintro (g | _) (f | _) hu hv huv
          · rfl
          · cases hv
          · cases hu
          · cases hu
        have hstep : ∀ (L : List (ULift.{u} (Fin X.base.arity)))
            (hL : ((L.map x.1).foldr (actionCombine @act) (Sum.inl (eOne d))).isRight = false),
            (Sum.inl (getLeft ((L.map x.1).foldr (actionCombine @act) (Sum.inl (eOne d))) hL) :
              ((ihom C).obj C).obj d ⊕ PEmpty.{u + 1}) =
            (L.map fun i ↦ Sum.inl (getLeft (x.1 i) (x.2 i))).foldr
              (@actionCombine C emptySSet (fun _ y ↦ y.elim) d) (Sum.inl (eOne d)) := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons a t ih =>
            intro hL
            have htf : ((t.map x.1).foldr (actionCombine @act) (Sum.inl (eOne d))).isRight = false := by
              have ha0 := x.2 a
              cases ha : x.1 a with
              | inr _ => simp [ha] at ha0
              | inl _ =>
                cases ht : (t.map x.1).foldr (actionCombine @act) (Sum.inl (eOne d)) with
                | inl _ => rfl
                | inr _ => simp [List.map_cons, List.foldr_cons, ha, ht, actionCombine] at hL
            simp only [List.map_cons, List.foldr_cons]
            exact (hcomb _ _ (x.2 a) htf hL).trans (congrArg _ (ih htf))
        exact hstep (α.1.2 j) _ }
  (overMappingSpaceHomEquiv (Over.mk (𝟙 Assoc.{u})) (Over.mk (EndProj C))
    (LModM : SSet.{u})).symm
    ⟨reind ≫ relativeNerveMap invNat, by
      change reind ≫ relativeNerveMap invNat ≫ relativeNerveProjection (FEnd C) =
        fst Assoc (LModM : SSet.{u}) ≫ 𝟙 Assoc
      rw [HigherToposTheory.relativeNerveMap_projection, IsPullback.lift_snd, Category.comp_id]⟩

def restrictFun (C D : SSet.{u}) :
    (LModFun C D : SSet.{u}) ⟶ FunOver (𝟙 Assoc.{u}) (EndProj C) :=
  restrictToEnd (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)

def restrictObj (C : SSet.{u}) :
    (LModObj C : SSet.{u}) ⟶ FunOver (𝟙 Assoc.{u}) (EndProj C) :=
  restrictToEnd (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C) (@actOnObj_nat C)

abbrev LModFunOverG (C D : SSet.{u}) (G : D ⟶ C) : SSet.{u} :=
  pullback (forgetFun C D) (SSet.const (SSet.functionSpaceVertexEquiv D C G) : (Δ[0] : SSet.{u}) ⟶ _)

abbrev LModFunOfMonad (C D : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  pullback (restrictFun C D) (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)

abbrev LModObjOfMonad (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  pullback (restrictObj C) (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)

abbrev forgetModObj (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    LModObjOfMonad C T ⟶ C :=
  pullback.fst (restrictObj C) (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _) ≫
    forgetObj C

/-! ### Action edge and classifying condition for a module `Gbar ∈ LMod(Fun(D, C))` -/

theorem simplex_zero_value_eq {F : LMObj.{u} ⥤ SSet.{u}}
    {s₁ s₂ : HigherToposTheory.RelativeNerve.Simplex F 0} (h : s₁ = s₂)
    {a : LMObj.{u}} (h₁ : s₁.base.obj 0 = a) (h₂ : s₂.base.obj 0 = a) :
    s₁.value 0 ≫ F.map (eqToHom h₁) = s₂.value 0 ≫ F.map (eqToHom h₂) := by
  subst h; rfl

theorem forgetModule_vertex {C M : SSet.{u}}
    (act : ∀ {d}, ((ihom C).obj C).obj d → M.obj d → M.obj d) (h1 h2 h3)
    (Gbar : (AlgOver lmMap (𝟙 LM.{u})
      (relativeNerveProjection (mkActionFunctor C M act h1 h2 h3)) : SSet.{u}) _⦋0⦌)
    {X : LMObj.{u}} (α : X ⟶ objM.{u}) :
    let FM := mkActionFunctor C M act h1 h2 h3
    let LModM := AlgOver lmMap (𝟙 LM.{u}) (relativeNerveProjection FM)
    let g : LM ⟶ relativeNerve FM := overMap (LModM.ι.app (op ⦋0⦌) Gbar)
    let s : HigherToposTheory.RelativeNerve.Simplex FM 1 := SSet.yonedaEquiv (nerveEdge α ≫ g)
    ∀ hBase : s.base = ComposableArrows.mk₁ α,
      M.δ (0 : Fin 2) (SSet.yonedaEquiv (s.value 1 ≫
        FM.map (eqToHom (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) hBase)) ≫
        projM act h1 h2 h3)) =
      (forgetModule act h1 h2 h3).app (op ⦋0⦌) Gbar := by
  intro FM LModM g s hBase
  let e1 : (Δ[1] : SSet.{u}) ⟶ M :=
    s.value 1 ≫ FM.map (eqToHom (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) hBase)) ≫
      projM act h1 h2 h3
  rw [← stdSimplex.yonedaEquiv_δ_comp]
  let pt : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  let fam : LM ⊗ (LModM : SSet.{u}) ⟶ relativeNerve FM :=
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv
      (relativeNerveProjection FM) (𝟙 LM.{u}) (LModM : SSet.{u}) LModM.ι).val
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  let liftM : (LModM : SSet.{u}) ⟶ FM.obj objM :=
    (isPullback_relativeNerveFiber FM objM).lift
      ((λ_ (LModM : SSet.{u})).inv ≫ (e0.inv ▷ (LModM : SSet.{u})) ≫
        (pt ▷ (LModM : SSet.{u})) ≫ fam)
      (SSet.stdSimplex.isTerminalObj₀.from _)
      (by
        have hfam : fam ≫ relativeNerveProjection FM = fst LM (LModM : SSet.{u}) := by
          simpa using (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv
            (relativeNerveProjection FM) (𝟙 LM.{u}) (LModM : SSet.{u}) LModM.ι).property
        rw [Category.assoc, Category.assoc, Category.assoc, hfam]
        simp only [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
        rfl)
  change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ e1) =
    (projM act h1 h2 h3).app (op ⦋0⦌) (liftM.app (op ⦋0⦌) Gbar)
  dsimp only [e1]
  rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  congr 1
  have hpt : stdSimplex.map (SimplexCategory.δ 0) ≫ nerveEdge α ≫ g =
      SSet.yonedaEquiv.symm (liftM.app (op ⦋0⦌) Gbar) ≫ relativeNerveFiberInclusion FM objM := by
    have hδ : stdSimplex.map (SimplexCategory.δ 0) ≫ nerveEdge α = pt := by
      apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality]
      change (nerve LMObj).map (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ α) =
        ComposableArrows.mk₀ objM
      exact ComposableArrows.ext₀ rfl
    rw [← Category.assoc, hδ]
    have hGbar : SSet.yonedaEquiv.symm Gbar ≫ liftM ≫ relativeNerveFiberInclusion FM objM =
        SSet.yonedaEquiv.symm Gbar ≫ (λ_ (LModM : SSet.{u})).inv ≫
          (e0.inv ▷ (LModM : SSet.{u})) ≫ (pt ▷ (LModM : SSet.{u})) ≫ fam := by
      rw [IsPullback.lift_fst]
    have hval : SSet.yonedaEquiv.symm (liftM.app (op ⦋0⦌) Gbar) =
        SSet.yonedaEquiv.symm Gbar ≫ liftM := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
    rw [hval, Category.assoc, hGbar]
    have hfam : (LM ◁ SSet.yonedaEquiv.symm Gbar) ≫ fam = fst LM Δ[0] ≫ g := by
      have h3' : SSet.yonedaEquiv.symm (LModM.ι.app (op ⦋0⦌) Gbar) =
          SSet.yonedaEquiv.symm Gbar ≫ LModM.ι := by
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
      dsimp only [fam, g]
      rw [fst_comp_overMap, h3']
      change (LM ◁ SSet.yonedaEquiv.symm Gbar) ≫ uncurry (LModM.ι ≫ pullback.fst _ _) =
        uncurry ((SSet.yonedaEquiv.symm Gbar ≫ LModM.ι) ≫ pullback.fst _ _)
      conv_rhs => rw [Category.assoc, uncurry_natural_left]
      rfl
    calc
      pt ≫ g = (λ_ (Δ[0] : SSet.{u})).inv ≫ (e0.inv ▷ Δ[0]) ≫ (pt ▷ Δ[0]) ≫
          fst LM Δ[0] ≫ g := by
        have hf : (λ_ (Δ[0] : SSet.{u})).inv ≫ (e0.inv ▷ Δ[0]) ≫ (pt ▷ Δ[0]) ≫ fst LM Δ[0] = pt := by
          rw [CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc (e0.inv ▷ _),
            CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc, ← Category.assoc]
          have h1' : ((λ_ (Δ[0] : SSet.{u})).inv ≫ fst (𝟙_ SSet.{u}) Δ[0]) ≫ e0.inv = 𝟙 Δ[0] :=
            SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [h1', Category.id_comp]
        simpa only [Category.assoc] using congrArg (· ≫ g) hf.symm
      _ = (λ_ (Δ[0] : SSet.{u})).inv ≫ (e0.inv ▷ Δ[0]) ≫ (pt ▷ Δ[0]) ≫
          (LM ◁ SSet.yonedaEquiv.symm Gbar) ≫ fam := by
        rw [hfam]
      _ = _ := by
        rw [← Category.assoc (pt ▷ _), ← MonoidalCategory.whisker_exchange, Category.assoc,
          ← Category.assoc (e0.inv ▷ _), ← MonoidalCategory.whisker_exchange, Category.assoc,
          ← Category.assoc (λ_ _).inv, ← MonoidalCategory.leftUnitor_inv_naturality]
        simp only [Category.assoc]; rfl
  have hsim : s.restrict (SimplexCategory.δ 0) =
      HigherToposTheory.RelativeNerve.constantBaseSimplex FM objM ⦋0⦌
        (liftM.app (op ⦋0⦌) Gbar) := by
    have hL : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ nerveEdge α ≫ g) =
        s.restrict (SimplexCategory.δ 0) := by
      rw [← SSet.yonedaEquiv_naturality]; rfl
    have hR : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (liftM.app (op ⦋0⦌) Gbar) ≫
          relativeNerveFiberInclusion FM objM) =
        HigherToposTheory.RelativeNerve.constantBaseSimplex FM objM ⦋0⦌
          (liftM.app (op ⦋0⦌) Gbar) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    exact hL.symm.trans ((congrArg SSet.yonedaEquiv hpt).trans hR)
  have hveq := simplex_zero_value_eq hsim
    (show (s.restrict (SimplexCategory.δ 0)).base.obj 0 = objM from
      congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) hBase)
    rfl
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  have hl : (HigherToposTheory.RelativeNerve.constantBaseSimplex FM objM ⦋0⦌
      (liftM.app (op ⦋0⦌) Gbar)).value 0 ≫ FM.map (eqToHom rfl) =
      SSet.yonedaEquiv.symm (liftM.app (op ⦋0⦌) Gbar) := by
    rw [eqToHom_refl, FM.map_id, Category.comp_id]
    change stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (le_refl 0)) ≫ _ = _
    have hp : HigherToposTheory.RelativeNerve.prefixInclusion (le_refl 0) = 𝟙 ⦋0⦌ := by
      ext k : 3; rfl
    rw [hp, SSet.stdSimplex.{u}.map_id, Category.id_comp]
  have hsr : (s.restrict (SimplexCategory.δ 0)).value 0 =
      stdSimplex.map (SimplexCategory.δ 0) ≫ s.value 1 := by
    change stdSimplex.map (HigherToposTheory.RelativeNerve.prefixRestriction
      (SimplexCategory.δ 0) 0) ≫ s.value 1 = _
    congr 1
  exact (congrArg (· ≫ FM.map (eqToHom _)) hsr.symm).trans (hveq.trans hl)

def actionPairOf {C D : SSet.{u}} (g : LM.{u} ⟶ ActFun C D)
    (hw : g ≫ ActFunProj C D = 𝟙 LM.{u}) :
    ((ihom C).obj C) _⦋0⦌ × ((ihom D).obj C) _⦋0⦌ :=
  let s : HigherToposTheory.RelativeNerve.Simplex (FFun C D) 1 :=
    SSet.yonedaEquiv (nerveEdge actMor ≫ g)
  have hBase : s.base = ComposableArrows.mk₁ actMor := by
    change (ActFunProj C D).app (op ⦋1⦌) (SSet.yonedaEquiv (nerveEdge actMor ≫ g)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hw, Category.comp_id]
    rfl
  let xAM : ((FFun C D).obj objAM) _⦋0⦌ :=
    SSet.yonedaEquiv (s.value 0 ≫ (FFun C D).map (eqToHom
      (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 0) hBase)))
  (getLeft (xAM.1 ⟨0⟩) (xAM.2 ⟨0⟩), getRight (xAM.1 ⟨1⟩) (xAM.2 ⟨1⟩))

/-- Extract the underlying pair `(T', G')` from a module `Gbar ∈ LMod(Fun(D, C))`. -/
def actionPair {C D : SSet.{u}} (Gbar : (LModFun C D : SSet.{u}) _⦋0⦌) :
    ((ihom C).obj C) _⦋0⦌ × ((ihom D).obj C) _⦋0⦌ :=
  actionPairOf (overMap ((LModFun C D).ι.app (op ⦋0⦌) Gbar))
    (overMap_over ((LModFun C D).ι.app (op ⦋0⦌) Gbar))

theorem actionEdge_src_eq {C D : SSet.{u}} (g : LM.{u} ⟶ ActFun C D)
    (hw : g ≫ ActFunProj C D = 𝟙 LM.{u}) :
    let s : HigherToposTheory.RelativeNerve.Simplex (FFun C D) 1 :=
      SSet.yonedaEquiv (nerveEdge actMor ≫ g)
    ∀ hBase : s.base = ComposableArrows.mk₁ actMor,
      ((ihom D).obj C).δ (1 : Fin 2) (SSet.yonedaEquiv (s.value 1 ≫ (FFun C D).map (eqToHom
        (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) hBase)) ≫
        projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D))) =
      actOnFun (actionPairOf g hw).1 (actionPairOf g hw).2 := by
  intro s hBase
  let actEdgeMap : (Δ[1] : SSet.{u}) ⟶ (ihom D).obj C :=
    s.value 1 ≫ (FFun C D).map (eqToHom
      (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) hBase)) ≫
      projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)
  have hcomp := s.compatible (show (0 : Fin 2) ≤ 1 by decide)
  rw [← stdSimplex.yonedaEquiv_δ_comp]
  have hpre : stdSimplex.δ (1 : Fin 2) =
      stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (show (0 : Fin 2).val ≤ (1 : Fin 2).val by decide)) := by
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
    congr 1; ext k : 3; fin_cases k; rfl
  rw [hpre]
  dsimp only [actEdgeMap]
  rw [← Category.assoc, ← Category.assoc, hcomp, Category.assoc, Category.assoc,
    ← Category.assoc ((FFun C D).map _), ← (FFun C D).map_comp]
  have hmor : ∀ {b : ComposableArrows LMObj 1} (hb : b = ComposableArrows.mk₁ actMor),
      b.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ≫
        eqToHom (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) hb) =
      eqToHom (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 0) hb) ≫ actMor := by
    intro b hb; subst hb; simp [ComposableArrows.mk₁]
  rw [hmor hBase, (FFun C D).map_comp, ← Category.assoc, ← Category.assoc,
    Category.assoc (s.value 0 ≫ _), SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  let xAM : ((FFun C D).obj objAM) _⦋0⦌ := SSet.yonedaEquiv (s.value 0 ≫ (FFun C D).map (eqToHom
    (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 0) hBase)))
  change getRight (actionCombine (@actOnFun C D) (xAM.1 ⟨0⟩)
        (actionCombine (@actOnFun C D) (xAM.1 ⟨1⟩) (Sum.inl (eOne (op ⦋0⦌))))) _ =
    actOnFun (getLeft (xAM.1 ⟨0⟩) (xAM.2 ⟨0⟩)) (getRight (xAM.1 ⟨1⟩) (xAM.2 ⟨1⟩))
  have hact : ∀ (u v : ((ihom C).obj C) _⦋0⦌ ⊕ ((ihom D).obj C) _⦋0⦌)
      (hu : u.isRight = false) (hv : v.isRight = true)
      (huv : (actionCombine (@actOnFun C D) u
        (actionCombine (@actOnFun C D) v (Sum.inl (eOne (op ⦋0⦌))))).isRight = true),
      getRight (actionCombine (@actOnFun C D) u
        (actionCombine (@actOnFun C D) v (Sum.inl (eOne (op ⦋0⦌))))) huv =
      actOnFun (getLeft u hu) (getRight v hv) := by
    rintro (t | _) (_ | v) hu hv huv
    · cases hv
    · rfl
    · cases hu
    · cases hu
  exact hact (xAM.1 ⟨0⟩) (xAM.1 ⟨1⟩) (xAM.2 ⟨0⟩) (xAM.2 ⟨1⟩) _

/-- The action edge `T' ∘ G' ⟶ G` in `Fun(D, C)` determined by `Gbar` on `actMor`. -/
def actionEdge {C D : SSet.{u}} (Gbar : (LModFun C D : SSet.{u}) _⦋0⦌) :
    ((ihom D).obj C).Edge (actOnFun (actionPair Gbar).1 (actionPair Gbar).2)
      ((forgetFun C D).app (op ⦋0⦌) Gbar) :=
  let g : LM ⟶ ActFun C D := overMap ((LModFun C D).ι.app (op ⦋0⦌) Gbar)
  let s : HigherToposTheory.RelativeNerve.Simplex (FFun C D) 1 :=
    SSet.yonedaEquiv (nerveEdge actMor ≫ g)
  have hBase : s.base = ComposableArrows.mk₁ actMor := by
    have hw : g ≫ ActFunProj C D = 𝟙 LM := overMap_over ((LModFun C D).ι.app (op ⦋0⦌) Gbar)
    change (ActFunProj C D).app (op ⦋1⦌) (SSet.yonedaEquiv (nerveEdge actMor ≫ g)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hw, Category.comp_id]
    rfl
  { edge := SSet.yonedaEquiv (s.value 1 ≫ (FFun C D).map (eqToHom
      (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) hBase)) ≫
      projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D))
    src_eq := actionEdge_src_eq g (overMap_over ((LModFun C D).ι.app (op ⦋0⦌) Gbar)) hBase
    tgt_eq := forgetModule_vertex (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D)
      (@actOnFun_nat C D) Gbar actMor hBase }

theorem inertEdgeM_src_eq {C D : SSet.{u}} (g : LM.{u} ⟶ ActFun C D)
    (hw : g ≫ ActFunProj C D = 𝟙 LM.{u}) :
    let s : HigherToposTheory.RelativeNerve.Simplex (FFun C D) 1 :=
      SSet.yonedaEquiv (nerveEdge ρM ≫ g)
    ∀ hBase : s.base = ComposableArrows.mk₁ ρM,
      ((ihom D).obj C).δ (1 : Fin 2) (SSet.yonedaEquiv (s.value 1 ≫ (FFun C D).map (eqToHom
        (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) hBase)) ≫
        projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D))) =
      (actionPairOf g hw).2 := by
  intro s hBase
  let edgeMap : (Δ[1] : SSet.{u}) ⟶ (ihom D).obj C :=
    s.value 1 ≫ (FFun C D).map (eqToHom
      (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) hBase)) ≫
      projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D)
  have hcomp := s.compatible (show (0 : Fin 2) ≤ 1 by decide)
  rw [← stdSimplex.yonedaEquiv_δ_comp]
  have hpre : stdSimplex.δ (1 : Fin 2) =
      stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion (show (0 : Fin 2).val ≤ (1 : Fin 2).val by decide)) := by
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
    congr 1; ext k : 3; fin_cases k; rfl
  rw [hpre]
  dsimp only [edgeMap]
  rw [← Category.assoc, ← Category.assoc, hcomp, Category.assoc, Category.assoc,
    ← Category.assoc ((FFun C D).map _), ← (FFun C D).map_comp]
  have hmor : ∀ {b : ComposableArrows LMObj 1} (hb : b = ComposableArrows.mk₁ ρM),
      b.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ≫
        eqToHom (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) hb) =
      eqToHom (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 0) hb) ≫ ρM := by
    intro b hb; subst hb; simp [ComposableArrows.mk₁]
  rw [hmor hBase, (FFun C D).map_comp, ← Category.assoc, ← Category.assoc,
    Category.assoc (s.value 0 ≫ _), SSet.yonedaEquiv_comp]
  let sAct : HigherToposTheory.RelativeNerve.Simplex (FFun C D) 1 :=
    SSet.yonedaEquiv (nerveEdge actMor ≫ g)
  have hBaseAct : sAct.base = ComposableArrows.mk₁ actMor := by
    change (ActFunProj C D).app (op ⦋1⦌) (SSet.yonedaEquiv (nerveEdge actMor ≫ g)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hw, Category.comp_id]
    rfl
  have h0eq : s.value 0 ≫ (FFun C D).map (eqToHom
        (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 0) hBase)) =
      sAct.value 0 ≫ (FFun C D).map (eqToHom
        (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 0) hBaseAct)) := by
    have hδ : stdSimplex.map (SimplexCategory.δ 1) ≫ nerveEdge ρM ≫ g =
        stdSimplex.map (SimplexCategory.δ 1) ≫ nerveEdge actMor ≫ g := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1; apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality]
      exact ComposableArrows.ext₀ rfl
    have hsim : s.restrict (SimplexCategory.δ 1) = sAct.restrict (SimplexCategory.δ 1) := by
      have h1' := congrArg SSet.yonedaEquiv hδ
      rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality] at h1'
      exact h1'
    have hveq := simplex_zero_value_eq hsim
      (show (s.restrict (SimplexCategory.δ 1)).base.obj 0 = objAM from
        congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 0) hBase)
      (show (sAct.restrict (SimplexCategory.δ 1)).base.obj 0 = objAM from
        congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 0) hBaseAct)
    have h1 : (s.restrict (SimplexCategory.δ (1 : Fin 2))).value 0 = s.value 0 := by
      dsimp only [HigherToposTheory.RelativeNerve.Simplex.restrict]
      have hp : HigherToposTheory.RelativeNerve.prefixRestriction
          (SimplexCategory.δ (1 : Fin 2)) (0 : Fin 1) = 𝟙 ⦋0⦌ := by
        ext k : 3; fin_cases k; rfl
      rw [hp]; erw [SSet.stdSimplex.map_id, Category.id_comp]; rfl
    have h2 : (sAct.restrict (SimplexCategory.δ (1 : Fin 2))).value 0 = sAct.value 0 := by
      dsimp only [HigherToposTheory.RelativeNerve.Simplex.restrict]
      have hp : HigherToposTheory.RelativeNerve.prefixRestriction
          (SimplexCategory.δ (1 : Fin 2)) (0 : Fin 1) = 𝟙 ⦋0⦌ := by
        ext k : 3; fin_cases k; rfl
      rw [hp]; erw [SSet.stdSimplex.map_id, Category.id_comp]; rfl
    exact (congrArg (· ≫ (FFun C D).map (eqToHom _)) h1.symm).trans
      (hveq.trans (congrArg (· ≫ (FFun C D).map (eqToHom _)) h2))
  rw [h0eq]
  let xAM : ((FFun C D).obj objAM) _⦋0⦌ := SSet.yonedaEquiv (sAct.value 0 ≫ (FFun C D).map
    (eqToHom (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 0) hBaseAct)))
  change getRight (actionCombine (@actOnFun C D) (xAM.1 ⟨1⟩) (Sum.inl (eOne (op ⦋0⦌)))) _ =
    getRight (xAM.1 ⟨1⟩) (xAM.2 ⟨1⟩)
  have hm : ∀ (v : ((ihom C).obj C) _⦋0⦌ ⊕ ((ihom D).obj C) _⦋0⦌)
      (hv : v.isRight = true)
      (hv' : (actionCombine (@actOnFun C D) v (Sum.inl (eOne (op ⦋0⦌)))).isRight = true),
      getRight (actionCombine (@actOnFun C D) v (Sum.inl (eOne (op ⦋0⦌)))) hv' =
      getRight v hv := by
    rintro (_ | v) hv hv'
    · cases hv
    · rfl
  exact hm (xAM.1 ⟨1⟩) (xAM.2 ⟨1⟩) _

/-- The inert equivalence edge `G' ⟶ G` in `Fun(D, C)` determined by `Gbar` on `ρM`. -/
def inertEdgeM {C D : SSet.{u}} (Gbar : (LModFun C D : SSet.{u}) _⦋0⦌) :
    ((ihom D).obj C).Edge (actionPair Gbar).2 ((forgetFun C D).app (op ⦋0⦌) Gbar) :=
  let g : LM ⟶ ActFun C D := overMap ((LModFun C D).ι.app (op ⦋0⦌) Gbar)
  let s : HigherToposTheory.RelativeNerve.Simplex (FFun C D) 1 :=
    SSet.yonedaEquiv (nerveEdge ρM ≫ g)
  have hBase : s.base = ComposableArrows.mk₁ ρM := by
    have hw : g ≫ ActFunProj C D = 𝟙 LM := overMap_over ((LModFun C D).ι.app (op ⦋0⦌) Gbar)
    change (ActFunProj C D).app (op ⦋1⦌) (SSet.yonedaEquiv (nerveEdge ρM ≫ g)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hw, Category.comp_id]
    rfl
  { edge := SSet.yonedaEquiv (s.value 1 ≫ (FFun C D).map (eqToHom
      (congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) hBase)) ≫
      projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D))
    src_eq := inertEdgeM_src_eq g (overMap_over ((LModFun C D).ι.app (op ⦋0⦌) Gbar)) hBase
    tgt_eq := forgetModule_vertex (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D)
      (@actOnFun_nat C D) Gbar ρM hBase }

theorem pre_actOnFun_vertex {C D : SSet.{u}}
    (T' : ((ihom C).obj C) _⦋0⦌) (G' : ((ihom D).obj C) _⦋0⦌) :
    ((pre ((SSet.functionSpaceVertexEquiv D C).symm G')).app C).app (op ⦋0⦌) T' =
      actOnFun T' G' := by
  let g' : D ⟶ C := (SSet.functionSpaceVertexEquiv D C).symm G'
  have hT' : T' = SSet.functionSpaceVertexEquiv C C ((SSet.functionSpaceVertexEquiv C C).symm T') :=
    (Equiv.apply_symm_apply _ _).symm
  rw [hT', SSet.functionSpaceVertexEquiv_pre]
  dsimp only [actOnFun, g']
  apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
  apply uncurry_injective; rw [uncurry_curry]
  have hun {A : SSet.{u}} (f : A ⟶ C) :
      uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A C f)) =
        CartesianMonoidalCategory.fst A Δ[0] ≫ f := by
    have := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint f Δ[0]
    simpa using this
  have hG' : G' = SSet.functionSpaceVertexEquiv D C ((SSet.functionSpaceVertexEquiv D C).symm G') :=
    (Equiv.apply_symm_apply _ _).symm
  conv_rhs => rw [hG']
  rw [hun, hun, hun]
  simp [Category.assoc]

/-- Classifying condition for an action edge `T' ∘ G' ⟶ G0` in `Fun(D, C)`. -/
def isClassifyingEndomorphism {C D : SSet.{u}} [C.Quasicategory]
    (T' : ((ihom C).obj C) _⦋0⦌) (G' G0 : ((ihom D).obj C) _⦋0⦌)
    (act : ((ihom D).obj C).Edge (actOnFun T' G') G0) : Prop :=
  ∀ U : C ⟶ C,
    let g' : D ⟶ C := (SSet.functionSpaceVertexEquiv D C).symm G'
    let preG' : (ihom C).obj C ⟶ (ihom D).obj C := (pre g').app C
    let vU := SSet.functionSpaceVertexEquiv C C U
    HasSimplicialHomotopyInverse
      (rightMappingSpaceMap preG' vU T' ≫
        (eqToHom (congrArg₂ rightMappingSpace
          (SSet.functionSpaceVertexEquiv_pre g' U)
          (pre_actOnFun_vertex T' G'))) ≫
        rightMappingSpacePostcompose (SSet.functionSpaceVertexEquiv D C (g' ≫ U)) act)

/-- Classifying condition of HA Definition 4.7.3.2: `Gbar ∈ LMod(Fun(D, C))` lies over `G`
and its action edge `T' ∘ G' ⟶ G` exhibits `T` as a classifying object for endomorphisms of `G`. -/
def IsEndomorphismMonad {C D : SSet.{u}} [C.Quasicategory] (G : D ⟶ C)
    (Gbar : (LModFun C D : SSet.{u}) _⦋0⦌) : Prop :=
  (forgetFun C D).app (op ⦋0⦌) Gbar = SSet.functionSpaceVertexEquiv D C G ∧
  isClassifyingEndomorphism (actionPair Gbar).1 (actionPair Gbar).2
    ((forgetFun C D).app (op ⦋0⦌) Gbar) (actionEdge Gbar)

end

end BarrBeck

open BarrBeck

/-- Higher Algebra, Definition 4.7.3.2 (p. 684). Let `G : D ⟶ C` be a functor between
∞-categories. An endomorphism monad of `G` consists of a monad `T ∈ Alg(End(C))` together with
a left `T`-module `Gbar ∈ LMod_T(Fun(D, C))` whose image in `Fun(D, C)` coincides with `G`,
such that the action map `T ∘ G ⟶ G` exhibits `T` as a classifying object for endomorphisms
of `G`.

The claims express that the endomorphism monoidal ∞-category `End(C)⊗ ⟶ Assoc⊗` and its left
actions on `C` and `Fun(D, C)` over `LM⊗` are coCartesian fibrations of ∞-operads, that the
resulting algebra and module ∞-categories and fibers are quasicategories, and that every
endomorphism monad `Gbar` of `G` is a final object of the fiber
`LMod(Fun(D, C)) ×_{Fun(D, C)} {G}` (hence unique up to equivalence when it exists,
Corollary 4.7.1.40). -/
def endomorphismMonad : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (G : D ⟶ C),
    ∃ (_ : (EndOp C).Quasicategory) (_ : (ActObj C).Quasicategory)
        (_ : (ActFun C D).Quasicategory),
      isOperadCocartesianFibration assocMap (EndProj C) ∧
      isOperadCocartesianFibration lmMap (ActObjProj C) ∧
      isOperadCocartesianFibration lmMap (ActFunProj C D) ∧
      (AlgEnd C : SSet.{u}).Quasicategory ∧
      (LModObj C : SSet.{u}).Quasicategory ∧
      (LModFun C D : SSet.{u}).Quasicategory ∧
      (LModFunOverG C D G).Quasicategory ∧
      (∀ T : (AlgEnd C : SSet.{u}) _⦋0⦌,
        (LModFunOfMonad C D T).Quasicategory ∧
        (LModObjOfMonad C T).Quasicategory) ∧
      (∀ Gbar : (LModFunOverG C D G) _⦋0⦌,
        IsEndomorphismMonad G ((pullback.fst (forgetFun C D)
          (SSet.const (SSet.functionSpaceVertexEquiv D C G) : (Δ[0] : SSet.{u}) ⟶ _)).app
            (op ⦋0⦌) Gbar) →
        IsFinal (LModFunOverG C D G) Gbar)

end HASpec
