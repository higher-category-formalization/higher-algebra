module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.CatInfinityTriangles
public import HigherToposTheory.Chapter3.RelativeNerve
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
public import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.LocalizationColimits
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.UniversalColimitsClassification
public import HigherToposTheory.Chapter7.LeftAdjointableSquares
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift isTerminalTensorUnit)
open HigherToposTheory (AdjunctionUnitTransformation ClassifiesCartesianFibration
  CoherentNerveEdge IsCartesianEdge IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  IsEquivalenceEdge IsLeftAdjointableSquare IsLimitDiagram IsQuasicategoryLeftAdjoint
  SmallQuasicategory ambientOppositeCatInfinity catInfinity catInfinityEdgeFunctor
  catInfinityEdgeSource catInfinityEdgeTarget fullSubcategory homotopyNatIsoOfHomotopy
  isPullback_relativeNerveFiber isPullback_relativeNerveReindex nerveEdge nerveJoinIso
  overMappingSpace overMappingSpaceHomEquiv pushPullTransform relativeNerve
  relativeNerveFiberInclusion relativeNerveMap relativeNerveProjection simplicialJoinBifunctor
  simplicialLeftCone simplicialRightCone simplicialRightConeDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse rightMappingSpace rightMappingSpaceMap
   rightMappingSpacePostcompose)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HASpec

namespace TotalizationMonad

noncomputable section

/-! ### Self-contained endomorphism monads and `LMod_T` over `Assoc⊗` and `LM⊗` -/

def inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i

def inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
    IsCocartesianEdge p e

def isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
  F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)

abbrev FunOver {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
  overMappingSpace (Over.mk a) (Over.mk p)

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

def AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
    (FunOver α p).Subcomplex :=
  fullSubcategory (FunOver α p) fun F ↦
    isOperadMap (α ≫ r) (p ≫ r) (overMap (HomotopyCategory.objEquiv F))

structure AssocObj : Type u where
  base : FinitePointed.{u}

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

structure LMObj : Type u where
  base : FinitePointed.{u}
  isModule : ULift.{u} (Fin base.arity) → Bool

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

abbrev objAAssoc : AssocObj.{u} := ⟨FinitePointed.obj 1⟩
abbrev objM : LMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ true⟩
abbrev objAM : LMObj.{u} := ⟨FinitePointed.obj 2, fun i ↦ decide (i.down = 1)⟩

def actMor : objAM.{u} ⟶ objM.{u} :=
  ⟨⟨(⟨fun x ↦ Option.map (fun _ ↦ ⟨0⟩) x, rfl⟩, fun _ ↦ [⟨0⟩, ⟨1⟩]),
    ⟨fun _ ↦ by simp, fun j i ↦ by
      have hj : j = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      subst hj; rcases i with ⟨i⟩; fin_cases i <;> simp⟩⟩,
   ⟨fun _ _ _ _ ↦ rfl,
    fun _ _ ↦ ⟨[⟨0⟩], ⟨1⟩, rfl, fun i hi ↦ by simp at hi; subst hi; rfl, rfl⟩⟩⟩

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

def actionCombine {C M : SSet.{u}}
    (act : ∀ {d : SimplexCategoryᵒᵖ}, ((ihom C).obj C).obj d → M.obj d → M.obj d)
    {d : SimplexCategoryᵒᵖ}
    (u v : ((ihom C).obj C).obj d ⊕ M.obj d) : ((ihom C).obj C).obj d ⊕ M.obj d :=
  match u, v with
  | Sum.inl g, Sum.inl f => Sum.inl (eMul g f)
  | Sum.inl g, Sum.inr x => Sum.inr (act g x)
  | Sum.inr x, _ => Sum.inr x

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

def projA (C : SSet.{u}) : (FEnd C).obj objAAssoc ⟶ (ihom C).obj C where
  app _ := ↾fun x ↦ getLeft (x.1 ⟨0⟩) (x.2 ⟨0⟩)
  naturality d₁ d₂ θ := by
    apply ConcreteCategory.hom_ext; intro x
    have hu : ∀ (u : ((ihom C).obj C).obj d₁ ⊕ PEmpty.{u + 1}) (hu : u.isRight = false)
        (hu' : (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u).isRight = false),
        getLeft (Sum.map (((ihom C).obj C).map θ) (emptySSet.map θ) u) hu' =
          ((ihom C).obj C).map θ (getLeft u hu) := by
      rintro (v | _) hu hu'
      · rfl
      · cases hu
    exact hu (x.1 ⟨0⟩) (x.2 ⟨0⟩) _

def forgetEnd (C : SSet.{u}) : (AlgEnd C : SSet.{u}) ⟶ (ihom C).obj C :=
  let AEnd := AlgEnd C
  let fam : Assoc ⊗ (AEnd : SSet.{u}) ⟶ EndOp C :=
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv
      (EndProj C) (𝟙 Assoc.{u}) (AEnd : SSet.{u}) AEnd.ι).val
  let pt : (Δ[0] : SSet.{u}) ⟶ Assoc := SSet.const (nerveEquiv.symm objAAssoc)
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  let liftA : (AEnd : SSet.{u}) ⟶ (FEnd C).obj objAAssoc :=
    (isPullback_relativeNerveFiber (FEnd C) objAAssoc).lift
      ((λ_ (AEnd : SSet.{u})).inv ≫ (e0.inv ▷ (AEnd : SSet.{u})) ≫
        (pt ▷ (AEnd : SSet.{u})) ≫ fam)
      (SSet.stdSimplex.isTerminalObj₀.from _)
      (by
        have hfam : fam ≫ EndProj C = fst Assoc (AEnd : SSet.{u}) := by
          simpa using (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv
            (EndProj C) (𝟙 Assoc.{u}) (AEnd : SSet.{u}) AEnd.ι).property
        rw [Category.assoc, Category.assoc, Category.assoc, hfam]
        simp only [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
        rfl)
  liftA ≫ projA C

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

abbrev LModFunOfMonad (C D : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  pullback (restrictFun C D) (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)

abbrev LModObjOfMonad (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  pullback (restrictObj C) (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)

abbrev forgetModObj (C : SSet.{u}) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    LModObjOfMonad C T ⟶ C :=
  pullback.fst (restrictObj C) (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _) ≫
    forgetObj C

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

def IsEndomorphismMonad {C D : SSet.{u}} [C.Quasicategory] (G : D ⟶ C)
    (Gbar : (LModFun C D : SSet.{u}) _⦋0⦌) : Prop :=
  (forgetFun C D).app (op ⦋0⦌) Gbar = SSet.functionSpaceVertexEquiv D C G ∧
  isClassifyingEndomorphism (actionPair Gbar).1 (actionPair Gbar).2
    ((forgetFun C D).app (op ⦋0⦌) Gbar) (actionEdge Gbar)

def evalFunObj {C D : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (y : D.obj d) (g : ((ihom D).obj C).obj d) : C.obj d :=
  SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm y) (𝟙 _) ≫ uncurry (SSet.yonedaEquiv.symm g))

theorem evalFunObj_act {C D : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (y : D.obj d) (f : ((ihom C).obj C).obj d) (g : ((ihom D).obj C).obj d) :
    evalFunObj y (actOnFun f g) = actOnObj f (evalFunObj y g) := by
  dsimp only [evalFunObj, actOnFun, actOnObj]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, uncurry_curry, ← Category.assoc]
  congr 1

theorem evalFunObj_nat {C D : SSet.{u}} {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
    (y : D.obj d₁) (g : ((ihom D).obj C).obj d₁) :
    C.map θ (evalFunObj y g) = evalFunObj (D.map θ y) (((ihom D).obj C).map θ g) := by
  dsimp only [evalFunObj]
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_map, yonedaEquiv_symm_map, yonedaEquiv_symm_map,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, uncurry_natural_left,
    ← Category.assoc (stdSimplex.map θ.unop), ← Category.assoc (lift _ _)]
  congr 1

def evalActionObj (C D : SSet.{u}) (X : LMObj.{u}) :
    D ⊗ (FFun C D).obj X ⟶ (FObj C).obj X where
  app d := ↾fun p ↦
    ⟨fun i ↦ Sum.map id (evalFunObj p.1) (p.2.1 i), fun i ↦ by
      cases h : p.2.1 i <;> simpa [h] using p.2.2 i⟩
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext; funext i
    change Sum.map id (evalFunObj (D.map θ p.1))
        (Sum.map (((ihom C).obj C).map θ) (((ihom D).obj C).map θ) (p.2.1 i)) =
      Sum.map (((ihom C).obj C).map θ) (C.map θ) (Sum.map id (evalFunObj p.1) (p.2.1 i))
    cases h : p.2.1 i with
    | inl f => rfl
    | inr g => simp only [Sum.map_inr, evalFunObj_nat]

theorem evalActionObj_naturality (C D : SSet.{u}) {X Y : LMObj.{u}} (α : X ⟶ Y) :
    (D ◁ (FFun C D).map α) ≫ evalActionObj C D Y =
      evalActionObj C D X ≫ (FObj C).map α := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro p
  apply Subtype.ext; funext j
  have hhom : ∀ (u v : ((ihom C).obj C).obj d ⊕ ((ihom D).obj C).obj d),
      Sum.map id (evalFunObj p.1) (actionCombine (@actOnFun C D) u v) =
      actionCombine (@actOnObj C) (Sum.map id (evalFunObj p.1) u)
        (Sum.map id (evalFunObj p.1) v) := by
    intro u v; cases u with
    | inr _ => rfl
    | inl f =>
      cases v with
      | inl g => rfl
      | inr x => exact congrArg Sum.inr (evalFunObj_act p.1 f x)
  change Sum.map id (evalFunObj p.1)
      (((α.1.1.2 j).map p.2.1).foldr (actionCombine (@actOnFun C D)) (Sum.inl (eOne d))) =
    ((α.1.1.2 j).map fun i ↦ Sum.map id (evalFunObj p.1) (p.2.1 i)).foldr
      (actionCombine (@actOnObj C)) (Sum.inl (eOne d))
  induction (α.1.1.2 j) with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.foldr_cons, hhom, ih]

def evalActFunSimplex (C D : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (y : D.obj d) (s : (ActFun C D).obj d) : (ActObj C).obj d where
  base := s.base
  value j :=
    lift (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
      (Nat.le_of_lt_succ j.isLt)) ≫ SSet.yonedaEquiv.symm y) (s.value j) ≫
      evalActionObj C D (s.base.obj j)
  compatible {i j} h := by
    rw [← Category.assoc]
    have h1 : stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
          (show i.val ≤ j.val from h)) ≫
        lift (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
          (Nat.le_of_lt_succ j.isLt)) ≫ SSet.yonedaEquiv.symm y) (s.value j) =
        lift (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
          (Nat.le_of_lt_succ i.isLt)) ≫ SSet.yonedaEquiv.symm y) (s.value i) ≫
        (D ◁ (FFun C D).map (s.base.map (homOfLE h))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerLeft_fst]
        rw [← Category.assoc, ← SSet.stdSimplex.map_comp,
          HigherToposTheory.RelativeNerve.prefixInclusion_comp]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd]
        exact s.compatible h
    rw [h1, Category.assoc, evalActionObj_naturality, ← Category.assoc]

def evalActFun (C D : SSet.{u}) : D ⊗ ActFun C D ⟶ ActObj C where
  app d := ↾fun p ↦
    evalActFunSimplex C D ((fst D (ActFun C D)).app d p) ((snd D (ActFun C D)).app d p)
  naturality d₁ d₂ θ := by
    apply ConcreteCategory.hom_ext; intro p
    have hy : (fst D (ActFun C D)).app d₂ ((D ⊗ ActFun C D).map θ p) =
        D.map θ ((fst D (ActFun C D)).app d₁ p) :=
      ConcreteCategory.congr_hom ((fst D (ActFun C D)).naturality θ) p
    have hs : (snd D (ActFun C D)).app d₂ ((D ⊗ ActFun C D).map θ p) =
        (ActFun C D).map θ ((snd D (ActFun C D)).app d₁ p) :=
      ConcreteCategory.congr_hom ((snd D (ActFun C D)).naturality θ) p
    change evalActFunSimplex C D
        ((fst D (ActFun C D)).app d₂ ((D ⊗ ActFun C D).map θ p))
        ((snd D (ActFun C D)).app d₂ ((D ⊗ ActFun C D).map θ p)) =
      (ActObj C).map θ (evalActFunSimplex C D
        ((fst D (ActFun C D)).app d₁ p) ((snd D (ActFun C D)).app d₁ p))
    rw [hy, hs]
    generalize (fst D (ActFun C D)).app d₁ p = y
    generalize (snd D (ActFun C D)).app d₁ p = s
    refine HigherToposTheory.RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    change lift (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
          (Nat.le_of_lt_succ j.isLt)) ≫ SSet.yonedaEquiv.symm (D.map θ y))
        (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixRestriction θ.unop j) ≫
          s.value (θ.unop.toOrderHom j)) ≫
          evalActionObj C D (s.base.obj (θ.unop.toOrderHom j)) =
      stdSimplex.map (HigherToposTheory.RelativeNerve.prefixRestriction θ.unop j) ≫
        lift (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
          (Nat.le_of_lt_succ (θ.unop.toOrderHom j).isLt)) ≫
          SSet.yonedaEquiv.symm y) (s.value (θ.unop.toOrderHom j)) ≫
          evalActionObj C D (s.base.obj (θ.unop.toOrderHom j))
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      rw [yonedaEquiv_symm_map, ← Category.assoc, ← Category.assoc, ← SSet.stdSimplex.map_comp,
        ← SSet.stdSimplex.map_comp,
        HigherToposTheory.RelativeNerve.prefixRestriction_comp_inclusion]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]

theorem evalActFun_proj (C D : SSet.{u}) :
    evalActFun C D ≫ ActObjProj C = snd D (ActFun C D) ≫ ActFunProj C D := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro p; rfl

def inducedRaw {C D : SSet.{u}} (Gbar : (LModFun C D : SSet.{u}) _⦋0⦌) :
    D ⟶ FunOver (𝟙 LM.{u}) (ActObjProj C) :=
  let g : LM ⟶ ActFun C D := overMap ((LModFun C D).ι.app (op ⦋0⦌) Gbar)
  have hw : g ≫ ActFunProj C D = 𝟙 LM := overMap_over ((LModFun C D).ι.app (op ⦋0⦌) Gbar)
  (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk (ActObjProj C)) D).symm
    ⟨(β_ LM.{u} D).hom ≫ (D ◁ g) ≫ evalActFun C D, by
      change (β_ LM.{u} D).hom ≫ (D ◁ g) ≫ evalActFun C D ≫ ActObjProj C = fst LM.{u} D ≫ 𝟙 LM.{u}
      rw [evalActFun_proj, ← Category.assoc (D ◁ g), CartesianMonoidalCategory.whiskerLeft_snd,
        Category.assoc, hw, Category.comp_id, Category.comp_id]
      exact CartesianMonoidalCategory.braiding_hom_snd LM.{u} D⟩

def IsInducedModFunctor {C D : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (Gbar : (LModFunOfMonad C D T) _⦋0⦌) (G' : D ⟶ LModObjOfMonad C T) : Prop :=
  G' ≫ pullback.fst (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _) ≫ (LModObj C).ι =
    inducedRaw ((pullback.fst (restrictFun C D)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋0⦌) Gbar)

/-! ### Canonical 2-simplex homotopy and Beck–Chevalley mate extraction from `Cat_∞` -/

def castEdge {X : SSet.{u}} {x y x' y' : X _⦋0⦌} (e : X.Edge x y)
    (hx : x = x') (hy : y = y') : X.Edge x' y' where
  edge := e.edge
  src_eq := e.src_eq.trans hx
  tgt_eq := e.tgt_eq.trans hy

def mapEdge {X Y : SSet.{u}} (φ : X ⟶ Y) {x y : X _⦋0⦌} (e : X.Edge x y) :
    Y.Edge (φ.app (op ⦋0⦌) x) (φ.app (op ⦋0⦌) y) where
  edge := φ.app (op ⦋1⦌) e.edge
  src_eq := by
    change Y.map (SimplexCategory.δ (1 : Fin 2)).op (φ.app (op ⦋1⦌) e.edge) = φ.app (op ⦋0⦌) x
    exact ((ConcreteCategory.congr_hom
      (φ.naturality (SimplexCategory.δ (1 : Fin 2)).op) e.edge).symm).trans
      (congrArg (φ.app (op ⦋0⦌)) (show X.map (SimplexCategory.δ (1 : Fin 2)).op e.edge = x from
        e.src_eq))
  tgt_eq := by
    change Y.map (SimplexCategory.δ (0 : Fin 2)).op (φ.app (op ⦋1⦌) e.edge) = φ.app (op ⦋0⦌) y
    exact ((ConcreteCategory.congr_hom
      (φ.naturality (SimplexCategory.δ (0 : Fin 2)).op) e.edge).symm).trans
      (congrArg (φ.app (op ⦋0⦌)) (show X.map (SimplexCategory.δ (0 : Fin 2)).op e.edge = y from
        e.tgt_eq))

def homotopyToEdge {A B : SSet.{u}} (h : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) (f g : A ⟶ B)
    (h0 : SSet.ι₀ ≫ h = f) (h1 : SSet.ι₁ ≫ h = g) :
    ((ihom A).obj B).Edge (SSet.functionSpaceVertexEquiv A B f)
      (SSet.functionSpaceVertexEquiv A B g) :=
  let e0 := isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
  Edge.mk (SSet.yonedaEquiv (curry h))
    (by
      apply SSet.yonedaEquiv.symm.injective
      rw [show SSet.yonedaEquiv.symm (((ihom A).obj B).δ (1 : Fin 2)
            (SSet.yonedaEquiv (curry h))) = stdSimplex.δ (1 : Fin 2) ≫ curry h by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          exact (ConcreteCategory.congr_hom
            ((curry h).naturality (SimplexCategory.δ (1 : Fin 2)).op)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm,
        SSet.functionSpaceVertexEquiv, Equiv.trans_apply, Equiv.trans_apply,
        Equiv.symm_apply_apply, curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom,
        Category.comp_id, curry']
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
      have hι₀ : A ◁ stdSimplex.δ (1 : Fin 2) = (A ◁ e0.inv) ≫ (ρ_ A).hom ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc, Category.assoc,
            SSet.ι₀_fst, Category.comp_id,
            show e0.inv = CartesianMonoidalCategory.toUnit _ from
              isTerminalTensorUnit.hom_ext _ _,
            CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom]
        · simp [SSet.ι₀, stdSimplex.δ_one_eq_const]
      rw [hι₀, Category.assoc, Category.assoc, h0])
    (by
      apply SSet.yonedaEquiv.symm.injective
      rw [show SSet.yonedaEquiv.symm (((ihom A).obj B).δ (0 : Fin 2)
            (SSet.yonedaEquiv (curry h))) = stdSimplex.δ (0 : Fin 2) ≫ curry h by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          exact (ConcreteCategory.congr_hom
            ((curry h).naturality (SimplexCategory.δ (0 : Fin 2)).op)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm,
        SSet.functionSpaceVertexEquiv, Equiv.trans_apply, Equiv.trans_apply,
        Equiv.symm_apply_apply, curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom,
        Category.comp_id, curry']
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
      have hι₁ : A ◁ stdSimplex.δ (0 : Fin 2) = (A ◁ e0.inv) ≫ (ρ_ A).hom ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc, Category.assoc,
            SSet.ι₁_fst, Category.comp_id,
            show e0.inv = CartesianMonoidalCategory.toUnit _ from
              isTerminalTensorUnit.hom_ext _ _,
            CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom]
        · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const]
      rw [hι₁, Category.assoc, Category.assoc, h1])

def edgeToHomotopy {A B : SSet.{u}} {f g : A ⟶ B}
    (e : ((ihom A).obj B).Edge (SSet.functionSpaceVertexEquiv A B f)
      (SSet.functionSpaceVertexEquiv A B g)) : SSet.Homotopy f g where
  h := uncurry (SSet.yonedaEquiv.symm e.edge)
  h₀ := by
    let e0 := isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
    have hι₀ : SSet.ι₀ = (ρ_ A).inv ≫ (A ◁ e0.hom) ≫ (A ◁ stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B f) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e.src_eq
    have hun : uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B f)) =
        fst A Δ[0] ≫ f := by
      simpa using LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint f Δ[0]
    rw [hι₀, Category.assoc, Category.assoc, ← uncurry_natural_left, hδ, hun]
    rw [← Category.assoc, ← Category.assoc]
    have h1 : ((ρ_ A).inv ≫ (A ◁ e0.hom)) ≫ fst A Δ[0] = 𝟙 A := by simp
    rw [h1, Category.id_comp]
    rfl
  h₁ := by
    let e0 := isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
    have hι₁ : SSet.ι₁ = (ρ_ A).inv ≫ (A ◁ e0.hom) ≫ (A ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B g) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e.tgt_eq
    have hun : uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B g)) =
        fst A Δ[0] ≫ g := by
      simpa using LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint g Δ[0]
    rw [hι₁, Category.assoc, Category.assoc, ← uncurry_natural_left, hδ, hun]
    rw [← Category.assoc, ← Category.assoc]
    have h1 : ((ρ_ A).inv ≫ (A ◁ e0.hom)) ≫ fst A Δ[0] = 𝟙 A := by simp
    rw [h1, Category.id_comp]
    rfl
  rel := ((Subcomplex.isInitialBot (X := A)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

def evalAtVertex {A B : SSet.{u}} (x : A _⦋0⦌) : (ihom A).obj B ⟶ B :=
  (λ_ ((ihom A).obj B)).inv ≫
    ((isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀).hom ▷ ((ihom A).obj B)) ≫
    ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ A) ▷ ((ihom A).obj B)) ≫
    (ihom.ev A).app B

theorem homIsoULiftEquivalenceCore_app_vertex_val {C D : SmallQuasicategory.{u}}
    (k : C.1 ⟶ D.1) :
    ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌)
      ((catInfinity.homVertexEquiv C D).symm k)).down.1 =
    SSet.functionSpaceVertexEquiv C.1 D.1 k := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (catInfinity.homIsoULiftEquivalenceCore_hom_comp C D) (op ⦋0⦌))
    ((catInfinity.homVertexEquiv C D).symm k)
  rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply] at h
  have := HigherToposTheory.isIso_simplicialULiftExpComparison.{u, u + 1} C.1 D.1
  have hinj := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
    (inferInstance : Mono (HigherToposTheory.simplicialULiftExpComparison.{u, u + 1} C.1 D.1))
    (op ⦋0⦌))
  have hv := HigherToposTheory.simplicialULiftExpComparison_vertex.{u} k
  exact congrArg ULift.down (hinj (h.trans hv.symm))

/-- Extract the canonical invertible natural transformation edge in `Fun(C₀, C₂)` from a
2-simplex `σ : Δ[2] ⟶ Cat_∞`. -/
def twoSimplexFunEdge {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₂).symm h).val) :
    ((ihom C₀.1).obj C₂.1).Edge
      (SSet.functionSpaceVertexEquiv C₀.1 C₂.1 h)
      (SSet.functionSpaceVertexEquiv C₀.1 C₂.1 (f ≫ g)) := by
  let b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} := (boundary 2).ι ≫ σ
  let eRaw := catInfinity.twoSimplexEquiv (C₀ := C₀) (C₁ := C₁) (C₂ := C₂) (f := f) (g := g) (h := h) b
    (by dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hf)
    (by dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hg)
    (by dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hh)
    ⟨σ, rfl⟩
  let eCoreLift := eRaw.map (catInfinity.homIsoULiftEquivalenceCore C₀ C₂).hom
  have hsrc : ((ihom C₀.1).obj C₂.1).δ (1 : Fin 2) eCoreLift.edge.down.1 =
      SSet.functionSpaceVertexEquiv C₀.1 C₂.1 h :=
    (congrArg (fun z : ((SSet.uliftFunctor.{u + 1, u}).obj
      (((ihom C₀.1).obj C₂.1).equivalenceCore : SSet.{u})) _⦋0⦌ ↦ z.down.1)
      eCoreLift.src_eq).trans (homIsoULiftEquivalenceCore_app_vertex_val (C := C₀) (D := C₂) h)
  have htgt : ((ihom C₀.1).obj C₂.1).δ (0 : Fin 2) eCoreLift.edge.down.1 =
      SSet.functionSpaceVertexEquiv C₀.1 C₂.1 (f ≫ g) :=
    (congrArg (fun z : ((SSet.uliftFunctor.{u + 1, u}).obj
      (((ihom C₀.1).obj C₂.1).equivalenceCore : SSet.{u})) _⦋0⦌ ↦ z.down.1)
      eCoreLift.tgt_eq).trans (homIsoULiftEquivalenceCore_app_vertex_val (C := C₀) (D := C₂) (f ≫ g))
  exact Edge.mk eCoreLift.edge.down.1 hsrc htgt

theorem isIso_twoSimplexFunEdge {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₂).symm h).val) :
    IsIso (HomotopyCategory.homMk (twoSimplexFunEdge σ hf hg hh)) := by
  let _ : C₂.1.Quasicategory := C₂.2
  let _ : ((ihom C₀.1).obj C₂.1).Quasicategory := HigherToposTheory.quasicategory_ihom C₀.1 C₂.1
  refine (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
    (twoSimplexFunEdge σ hf hg hh)).1 ?_
  dsimp only [twoSimplexFunEdge]
  exact ((catInfinity.twoSimplexEquiv (C₀ := C₀) (C₁ := C₁) (C₂ := C₂) (f := f) (g := g) (h := h)
    ((boundary 2).ι ≫ σ)
    (by rw [← Category.assoc, boundary.ι_ι]; exact hf)
    (by rw [← Category.assoc, boundary.ι_ι]; exact hg)
    (by rw [← Category.assoc, boundary.ι_ι]; exact hh)
    ⟨σ, rfl⟩).map (catInfinity.homIsoULiftEquivalenceCore C₀ C₂).hom).edge.down.2

def homotopyNatIsoOfIsoFunEdge {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (e : ((ihom A).obj B).Edge (SSet.functionSpaceVertexEquiv A B f)
      (SSet.functionSpaceVertexEquiv A B g))
    (he : IsIso (HomotopyCategory.homMk e)) :
    mapHomotopyCategory f ≅ mapHomotopyCategory g :=
  homotopyNatIsoOfHomotopy (edgeToHomotopy e) fun x ↦ by
    have hcomp : (Edge.ofSimplicialObjectHomotopy (edgeToHomotopy e).toSimplicialObjectHomotopy x).edge =
        (e.map (evalAtVertex x)).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [HigherToposTheory.simplicialHomotopy_component_yoneda (edgeToHomotopy e) x]
      change HigherToposTheory.IntervalCorrespondence.intervalEdge x ≫
          uncurry (SSet.yonedaEquiv.symm e.edge) =
        SSet.yonedaEquiv.symm ((evalAtVertex x).app (op ⦋1⦌) e.edge)
      rw [show SSet.yonedaEquiv.symm ((evalAtVertex x).app (op ⦋1⦌) e.edge) =
          SSet.yonedaEquiv.symm e.edge ≫ evalAtVertex x by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]]
      dsimp only [evalAtVertex]
      rw [MonoidalClosed.uncurry_eq,
        ← Category.assoc (HigherToposTheory.IntervalCorrespondence.intervalEdge x),
        ← Category.assoc (SSet.yonedaEquiv.symm e.edge),
        ← Category.assoc (SSet.yonedaEquiv.symm e.edge ≫ _),
        ← Category.assoc ((SSet.yonedaEquiv.symm e.edge ≫ _) ≫ _)]
      congr 1
    have hEqEdge :
        Edge.ofSimplicialObjectHomotopy (edgeToHomotopy e).toSimplicialObjectHomotopy x =
          castEdge (e.map (evalAtVertex x))
            (by
              have h1 := (Edge.ofSimplicialObjectHomotopy (edgeToHomotopy e).toSimplicialObjectHomotopy x).src_eq
              have h2 := (e.map (evalAtVertex x)).src_eq
              rw [hcomp] at h1
              exact h2.symm.trans h1)
            (by
              have h1 := (Edge.ofSimplicialObjectHomotopy (edgeToHomotopy e).toSimplicialObjectHomotopy x).tgt_eq
              have h2 := (e.map (evalAtVertex x)).tgt_eq
              rw [hcomp] at h1
              exact h2.symm.trans h1) :=
      Edge.ext hcomp
    have hMapIso : IsIso (HomotopyCategory.homMk (e.map (evalAtVertex x))) := by
      change IsIso ((mapHomotopyCategory (evalAtVertex x)).map (HomotopyCategory.homMk e))
      infer_instance
    have hCast : ∀ {X : SSet.{u}} {a b a' b' : X _⦋0⦌} (u : X.Edge a b)
        (ha : a = a') (hb : b = b'),
        IsIso (HomotopyCategory.homMk u) →
        IsIso (HomotopyCategory.homMk (castEdge u ha hb)) := by
      rintro X a b _ _ u rfl rfl hu; exact hu
    rw [hEqEdge]
    exact hCast _ _ _ hMapIso

/-- Construct the canonical ∞-categorical mate `F^{(0)} ∘ d^1 ⟶ G ∘ F` as a morphism in
`((ihom C0).obj C0).HomotopyCategory` from a unit `u` of `F ⊣ G`, a counit `ε0` of `F0 ⊣ d0`,
and the two canonical 2-simplex edges `eUpper : h ⟶ G ≫ d1` (invertible) and
`eLower : h ⟶ G ≫ d0` of the commuting square. -/
def canonicalMateHom {C C0 C1 : SSet.{u}} {G : C ⟶ C0} {d0 d1 : C0 ⟶ C1} {h : C ⟶ C1}
    (eUpper : ((ihom C).obj C1).Edge (SSet.functionSpaceVertexEquiv C C1 h)
      (SSet.functionSpaceVertexEquiv C C1 (G ≫ d1)))
    (hUpperIso : IsIso (HomotopyCategory.homMk eUpper))
    (eLower : ((ihom C).obj C1).Edge (SSet.functionSpaceVertexEquiv C C1 h)
      (SSet.functionSpaceVertexEquiv C C1 (G ≫ d0)))
    {F : C0 ⟶ C} {F0 : C1 ⟶ C0}
    (u : AdjunctionUnitTransformation F G)
    (ε0 : AdjunctionUnitTransformation (opFunctor.map d0) (opFunctor.map F0)) :
    HomotopyCategory.mk (SSet.functionSpaceVertexEquiv C0 C0 (d1 ≫ F0)) ⟶
      HomotopyCategory.mk (SSet.functionSpaceVertexEquiv C0 C0 (F ≫ G)) :=
  let e_u : ((ihom C0).obj C0).Edge
      (SSet.functionSpaceVertexEquiv C0 C0 (d1 ≫ F0))
      (SSet.functionSpaceVertexEquiv C0 C0 (F ≫ G ≫ d1 ≫ F0)) :=
    homotopyToEdge (u.h ≫ d1 ≫ F0) (d1 ≫ F0) (F ≫ G ≫ d1 ≫ F0)
      (by rw [← Category.assoc, u.h₀, Category.id_comp])
      (by rw [← Category.assoc, u.h₁, Category.assoc])
  let whisk : (ihom C).obj C1 ⟶ (ihom C0).obj C0 := (pre F).app C1 ≫ (ihom C0).map F0
  let e_up : ((ihom C0).obj C0).Edge
      (SSet.functionSpaceVertexEquiv C0 C0 (F ≫ h ≫ F0))
      (SSet.functionSpaceVertexEquiv C0 C0 (F ≫ G ≫ d1 ≫ F0)) :=
    castEdge (mapEdge whisk eUpper)
      (by
        change ((ihom C0).map F0).app (op ⦋0⦌) (((pre F).app C1).app (op ⦋0⦌) _) = _
        rw [SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_post, Category.assoc])
      (by
        change ((ihom C0).map F0).app (op ⦋0⦌) (((pre F).app C1).app (op ⦋0⦌) _) = _
        rw [SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_post,
          Category.assoc, Category.assoc])
  let e_lo : ((ihom C0).obj C0).Edge
      (SSet.functionSpaceVertexEquiv C0 C0 (F ≫ h ≫ F0))
      (SSet.functionSpaceVertexEquiv C0 C0 (F ≫ G ≫ d0 ≫ F0)) :=
    castEdge (mapEdge whisk eLower)
      (by
        change ((ihom C0).map F0).app (op ⦋0⦌) (((pre F).app C1).app (op ⦋0⦌) _) = _
        rw [SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_post, Category.assoc])
      (by
        change ((ihom C0).map F0).app (op ⦋0⦌) (((pre F).app C1).app (op ⦋0⦌) _) = _
        rw [SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_post,
          Category.assoc, Category.assoc])
  let e_ε : ((ihom C0).obj C0).Edge
      (SSet.functionSpaceVertexEquiv C0 C0 (F ≫ G ≫ d0 ≫ F0))
      (SSet.functionSpaceVertexEquiv C0 C0 (F ≫ G)) :=
    homotopyToEdge (((F ≫ G) ▷ (Δ[1] : SSet.{u})) ≫ ε0.opCounit.h)
      (F ≫ G ≫ d0 ≫ F0) (F ≫ G)
      (by rw [SSet.ι₀_comp_assoc, ε0.opCounit.h₀, Category.assoc])
      (by rw [SSet.ι₁_comp_assoc, ε0.opCounit.h₁, Category.comp_id])
  haveI : IsIso (HomotopyCategory.homMk e_up) := by
    have hMapIso : IsIso (HomotopyCategory.homMk (mapEdge whisk eUpper)) := by
      change IsIso ((mapHomotopyCategory whisk).map (HomotopyCategory.homMk eUpper))
      infer_instance
    have hCast : ∀ {X : SSet.{u}} {a b a' b' : X _⦋0⦌} (w : X.Edge a b)
        (ha : a = a') (hb : b = b'),
        IsIso (HomotopyCategory.homMk w) →
        IsIso (HomotopyCategory.homMk (castEdge w ha hb)) := by
      rintro X a b _ _ w rfl rfl hw; exact hw
    exact hCast _ _ _ hMapIso
  HomotopyCategory.homMk e_u ≫ inv (HomotopyCategory.homMk e_up) ≫
    HomotopyCategory.homMk e_lo ≫ HomotopyCategory.homMk e_ε

/-! ### Cosimplicial totalization top-square geometry helpers -/

def shiftHomDelta {m n : SimplexCategory} (f : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 (fun i ↦ (f.toOrderHom i).succ)
      monotone' := fun a b hab ↦ by
        cases a using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ i =>
          cases b using Fin.cases with
          | zero => exact absurd (Nat.le_zero.1 hab) (Nat.succ_ne_zero _)
          | succ j =>
            exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hab)) }

def mkSquareFunctor {C : Type} [Category C] {x y : C} (α : x ⟶ y) :
    ULift.{u + 1} (Fin 2 × Fin 2) ⥤ C × Fin 2 where
  obj p := match p with
    | ⟨(i, ⟨0, _⟩)⟩ => (x, i)
    | ⟨(i, ⟨_ + 1, _⟩)⟩ => (y, i)
  map {p q} f := match p, q, f with
    | ⟨(_, ⟨0, _⟩)⟩, ⟨(_, ⟨0, _⟩)⟩, f => (𝟙 x, homOfLE f.down.down.1)
    | ⟨(_, ⟨0, _⟩)⟩, ⟨(_, ⟨_ + 1, _⟩)⟩, f => (α, homOfLE f.down.down.1)
    | ⟨(_, ⟨_ + 1, _⟩)⟩, ⟨(_, ⟨0, _⟩)⟩, f =>
        False.elim (Nat.not_succ_le_zero _ f.down.down.2)
    | ⟨(_, ⟨_ + 1, _⟩)⟩, ⟨(_, ⟨_ + 1, _⟩)⟩, f => (𝟙 y, homOfLE f.down.down.1)
  map_id p := by
    rcases p with ⟨⟨i, ⟨j, hj⟩⟩⟩
    cases j <;> rfl
  map_comp {p q r} f g := by
    rcases p with ⟨⟨i₁, ⟨j₁, hj₁⟩⟩⟩
    rcases q with ⟨⟨i₂, ⟨j₂, hj₂⟩⟩⟩
    rcases r with ⟨⟨i₃, ⟨j₃, hj₃⟩⟩⟩
    cases j₁ <;> cases j₂ <;> cases j₃
    · exact Prod.ext (Category.id_comp _).symm rfl
    · exact Prod.ext (Category.id_comp _).symm rfl
    · exact False.elim (Nat.not_succ_le_zero _ g.down.down.2)
    · exact Prod.ext (Category.comp_id _).symm rfl
    · exact False.elim (Nat.not_succ_le_zero _ f.down.down.2)
    · exact False.elim (Nat.not_succ_le_zero _ f.down.down.2)
    · exact False.elim (Nat.not_succ_le_zero _ g.down.down.2)
    · exact Prod.ext (Category.id_comp _).symm rfl

def shiftObjAug (x : AugmentedSimplexCategory) : AugmentedSimplexCategory :=
  match x with
  | .star => .of ⦋0⦌
  | .of m => .of ⦋m.len + 1⦌

def d0Aug (x : AugmentedSimplexCategory) : x ⟶ shiftObjAug x :=
  match x with
  | .star => WithInitial.starInitial.to (WithInitial.of ⦋0⦌)
  | .of m => WithInitial.incl.map (SimplexCategory.δ (0 : Fin (m.len + 2)))

def shiftMapAug {x y : AugmentedSimplexCategory} (α : x ⟶ y) :
    shiftObjAug x ⟶ shiftObjAug y :=
  match x, y, α with
  | .star, .star, _ => 𝟙 _
  | .star, .of n, _ => WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0)
  | .of _, .of _, α => WithInitial.incl.map (shiftHomDelta α)

def TAugFunctor : AugmentedSimplexCategory × Fin 2 ⥤ AugmentedSimplexCategory where
  obj p := match p with
    | (x, ⟨0, _⟩) => x
    | (x, ⟨_ + 1, _⟩) => shiftObjAug x
  map {p q} f := match p, q, f with
    | (_, ⟨0, _⟩), (_, ⟨0, _⟩), f => f.1
    | (_, ⟨0, _⟩), (y, ⟨_ + 1, _⟩), f => f.1 ≫ d0Aug y
    | (_, ⟨_ + 1, _⟩), (_, ⟨0, _⟩), f => False.elim (Nat.not_succ_le_zero _ f.2.down.down)
    | (_, ⟨_ + 1, _⟩), (_, ⟨_ + 1, _⟩), f => shiftMapAug f.1
  map_id p := by
    rcases p with ⟨x, ⟨i, hi⟩⟩
    cases i
    · rfl
    · cases x with
      | of m =>
        change WithInitial.incl.map (shiftHomDelta (𝟙 m)) = WithInitial.incl.map (𝟙 _)
        congr 1; ext t; cases t using Fin.cases <;> rfl
      | star => rfl
  map_comp {p q r} f g := by
    rcases p with ⟨x, ⟨i, hi⟩⟩
    rcases q with ⟨y, ⟨j, hj⟩⟩
    rcases r with ⟨z, ⟨l, hl⟩⟩
    cases i <;> cases j <;> cases l
    · rfl
    · exact Category.assoc _ _ _
    · exact False.elim (Nat.not_succ_le_zero _ g.2.down.down)
    · change (f.1 ≫ g.1) ≫ d0Aug z = (f.1 ≫ d0Aug y) ≫ shiftMapAug g.1
      rw [Category.assoc, Category.assoc]
      congr 1
      cases y <;> cases z
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
      · exact PEmpty.elim g.1
      · exact WithInitial.starInitial.hom_ext _ _
      · exact WithInitial.starInitial.hom_ext _ _
    · exact False.elim (Nat.not_succ_le_zero _ f.2.down.down)
    · exact False.elim (Nat.not_succ_le_zero _ f.2.down.down)
    · exact False.elim (Nat.not_succ_le_zero _ g.2.down.down)
    · cases x <;> cases y <;> cases z
      · exact congrArg WithInitial.incl.map (by ext t; cases t using Fin.cases <;> rfl)
      · exact PEmpty.elim g.1
      · exact PEmpty.elim f.1
      · exact PEmpty.elim f.1
      · exact congrArg WithInitial.incl.map (by ext t; rfl)
      · exact PEmpty.elim g.1
      · exact (Category.id_comp _).symm
      · rfl

abbrev NDeltaPlus : SSet.{u + 1} := nerve (AsSmall.{u + 1} AugmentedSimplexCategory)

abbrev augTopSquare : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ NDeltaPlus.{u} :=
  (SSet.prodStdSimplex.isoNerve 1 1).hom ≫
    nerveMap (mkSquareFunctor (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)) ⋙
      TAugFunctor ⋙ AsSmall.up)

abbrev augEdgeNeg1To0 : (Δ[1] : SSet.{u + 1}) ⟶ NDeltaPlus.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁
    (AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌))))

abbrev sqTopHoriz : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
  lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

abbrev sqBotHoriz : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
  lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1))

abbrev sqLeftVert : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1}))

abbrev sqRightVert : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1}))

abbrev sqDiag : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
  lift (𝟙 (Δ[1] : SSet.{u + 1})) (𝟙 (Δ[1] : SSet.{u + 1}))

abbrev sqTriUpper : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
    (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))

abbrev sqTriLower : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
    (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))

theorem sqTopHoriz_augTopSquare : sqTopHoriz.{u} ≫ augTopSquare.{u} = augEdgeNeg1To0.{u} := by
  apply SSet.yonedaEquiv.injective
  have hr : SSet.yonedaEquiv augEdgeNeg1To0.{u} =
      ComposableArrows.mk₁ (AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌))) :=
    Equiv.apply_symm_apply _ _
  rw [hr]
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ULift.ext (WithInitial.starInitial.hom_ext _ _)

theorem sqLeftVert_augTopSquare : sqLeftVert.{u} ≫ augTopSquare.{u} = augEdgeNeg1To0.{u} := by
  apply SSet.yonedaEquiv.injective
  have hr : SSet.yonedaEquiv augEdgeNeg1To0.{u} =
      ComposableArrows.mk₁ (AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌))) :=
    Equiv.apply_symm_apply _ _
  rw [hr]
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ULift.ext (WithInitial.starInitial.hom_ext _ _)

theorem δ2_sqTriUpper : stdSimplex.δ (2 : Fin 3) ≫ sqTriUpper.{u} = sqTopHoriz.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · rw [Category.assoc, lift_snd, lift_snd]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl

theorem δ0_sqTriUpper : stdSimplex.δ (0 : Fin 3) ≫ sqTriUpper.{u} = sqRightVert.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · rw [Category.assoc, lift_snd, lift_snd]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl

theorem δ1_sqTriUpper : stdSimplex.δ (1 : Fin 3) ≫ sqTriUpper.{u} = sqDiag.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · rw [Category.assoc, lift_snd, lift_snd]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl

theorem δ2_sqTriLower : stdSimplex.δ (2 : Fin 3) ≫ sqTriLower.{u} = sqLeftVert.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · rw [Category.assoc, lift_snd, lift_snd]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl

theorem δ0_sqTriLower : stdSimplex.δ (0 : Fin 3) ≫ sqTriLower.{u} = sqBotHoriz.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · rw [Category.assoc, lift_snd, lift_snd]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl

theorem δ1_sqTriLower : stdSimplex.δ (1 : Fin 3) ≫ sqTriLower.{u} = sqDiag.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  · rw [Category.assoc, lift_snd, lift_snd]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl

theorem src_sqBotHoriz :
    stdSimplex.δ (1 : Fin 2) ≫ sqBotHoriz.{u} ≫ augTopSquare.{u} =
      stdSimplex.δ (0 : Fin 2) ≫ augEdgeNeg1To0.{u} := by
  apply SSet.yonedaEquiv.injective; exact ComposableArrows.ext₀ rfl

theorem src_sqRightVert :
    stdSimplex.δ (1 : Fin 2) ≫ sqRightVert.{u} ≫ augTopSquare.{u} =
      stdSimplex.δ (0 : Fin 2) ≫ augEdgeNeg1To0.{u} := by
  apply SSet.yonedaEquiv.injective; exact ComposableArrows.ext₀ rfl

theorem tgt_sqRightVert :
    stdSimplex.δ (0 : Fin 2) ≫ sqRightVert.{u} ≫ augTopSquare.{u} =
      stdSimplex.δ (0 : Fin 2) ≫ sqBotHoriz.{u} ≫ augTopSquare.{u} := by
  apply SSet.yonedaEquiv.injective; exact ComposableArrows.ext₀ rfl

theorem src_sqDiag :
    stdSimplex.δ (1 : Fin 2) ≫ sqDiag.{u} ≫ augTopSquare.{u} =
      stdSimplex.δ (1 : Fin 2) ≫ augEdgeNeg1To0.{u} := by
  apply SSet.yonedaEquiv.injective; exact ComposableArrows.ext₀ rfl

theorem tgt_sqDiag :
    stdSimplex.δ (0 : Fin 2) ≫ sqDiag.{u} ≫ augTopSquare.{u} =
      stdSimplex.δ (0 : Fin 2) ≫ sqBotHoriz.{u} ≫ augTopSquare.{u} := by
  apply SSet.yonedaEquiv.injective; exact ComposableArrows.ext₀ rfl

abbrev topC (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) : SmallQuasicategory.{u} :=
  HigherToposTheory.coherentNerveVertexEquiv HigherToposTheory.catInfinitySimplicial.{u}
    (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ augEdgeNeg1To0 ≫ Cbar))

abbrev topC0 (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) : SmallQuasicategory.{u} :=
  HigherToposTheory.coherentNerveVertexEquiv HigherToposTheory.catInfinitySimplicial.{u}
    (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ augEdgeNeg1To0 ≫ Cbar))

abbrev topC1 (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) : SmallQuasicategory.{u} :=
  HigherToposTheory.coherentNerveVertexEquiv HigherToposTheory.catInfinitySimplicial.{u}
    (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ sqBotHoriz ≫ augTopSquare ≫ Cbar))

def topGNerveEdge (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    CoherentNerveEdge (show HigherToposTheory.catInfinitySimplicial.{u} from topC Cbar)
      (topC0 Cbar) :=
  ⟨augEdgeNeg1To0 ≫ Cbar, rfl, rfl⟩

def topD0NerveEdge (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    CoherentNerveEdge (show HigherToposTheory.catInfinitySimplicial.{u} from topC0 Cbar)
      (topC1 Cbar) :=
  ⟨sqBotHoriz ≫ augTopSquare ≫ Cbar,
    by
      have h : stdSimplex.δ (1 : Fin 2) ≫ sqBotHoriz ≫ augTopSquare ≫ Cbar =
          stdSimplex.δ (0 : Fin 2) ≫ augEdgeNeg1To0 ≫ Cbar := by
        simpa only [Category.assoc] using congrArg (· ≫ Cbar) src_sqBotHoriz.{u}
      exact congrArg (fun f ↦ HigherToposTheory.coherentNerveVertexEquiv
        HigherToposTheory.catInfinitySimplicial.{u} (SSet.yonedaEquiv f)) h,
    rfl⟩

def topD1NerveEdge (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    CoherentNerveEdge (show HigherToposTheory.catInfinitySimplicial.{u} from topC0 Cbar)
      (topC1 Cbar) :=
  ⟨sqRightVert ≫ augTopSquare ≫ Cbar,
    by
      have h : stdSimplex.δ (1 : Fin 2) ≫ sqRightVert ≫ augTopSquare ≫ Cbar =
          stdSimplex.δ (0 : Fin 2) ≫ augEdgeNeg1To0 ≫ Cbar := by
        simpa only [Category.assoc] using congrArg (· ≫ Cbar) src_sqRightVert.{u}
      exact congrArg (fun f ↦ HigherToposTheory.coherentNerveVertexEquiv
        HigherToposTheory.catInfinitySimplicial.{u} (SSet.yonedaEquiv f)) h,
    by
      have h : stdSimplex.δ (0 : Fin 2) ≫ sqRightVert ≫ augTopSquare ≫ Cbar =
          stdSimplex.δ (0 : Fin 2) ≫ sqBotHoriz ≫ augTopSquare ≫ Cbar := by
        simpa only [Category.assoc] using congrArg (· ≫ Cbar) tgt_sqRightVert.{u}
      exact congrArg (fun f ↦ HigherToposTheory.coherentNerveVertexEquiv
        HigherToposTheory.catInfinitySimplicial.{u} (SSet.yonedaEquiv f)) h⟩

def topDiagNerveEdge (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    CoherentNerveEdge (show HigherToposTheory.catInfinitySimplicial.{u} from topC Cbar)
      (topC1 Cbar) :=
  ⟨sqDiag ≫ augTopSquare ≫ Cbar,
    by
      have h : stdSimplex.δ (1 : Fin 2) ≫ sqDiag ≫ augTopSquare ≫ Cbar =
          stdSimplex.δ (1 : Fin 2) ≫ augEdgeNeg1To0 ≫ Cbar := by
        simpa only [Category.assoc] using congrArg (· ≫ Cbar) src_sqDiag.{u}
      exact congrArg (fun f ↦ HigherToposTheory.coherentNerveVertexEquiv
        HigherToposTheory.catInfinitySimplicial.{u} (SSet.yonedaEquiv f)) h,
    by
      have h : stdSimplex.δ (0 : Fin 2) ≫ sqDiag ≫ augTopSquare ≫ Cbar =
          stdSimplex.δ (0 : Fin 2) ≫ sqBotHoriz ≫ augTopSquare ≫ Cbar := by
        simpa only [Category.assoc] using congrArg (· ≫ Cbar) tgt_sqDiag.{u}
      exact congrArg (fun f ↦ HigherToposTheory.coherentNerveVertexEquiv
        HigherToposTheory.catInfinitySimplicial.{u} (SSet.yonedaEquiv f)) h⟩

def topG (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) : (topC Cbar).1 ⟶ (topC0 Cbar).1 :=
  catInfinity.edgeEquiv (topC Cbar) (topC0 Cbar) (topGNerveEdge Cbar)

def topD0 (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) : (topC0 Cbar).1 ⟶ (topC1 Cbar).1 :=
  catInfinity.edgeEquiv (topC0 Cbar) (topC1 Cbar) (topD0NerveEdge Cbar)

def topD1 (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) : (topC0 Cbar).1 ⟶ (topC1 Cbar).1 :=
  catInfinity.edgeEquiv (topC0 Cbar) (topC1 Cbar) (topD1NerveEdge Cbar)

def topDiag (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) : (topC Cbar).1 ⟶ (topC1 Cbar).1 :=
  catInfinity.edgeEquiv (topC Cbar) (topC1 Cbar) (topDiagNerveEdge Cbar)

theorem topG_symm_val (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    ((catInfinity.edgeEquiv (topC Cbar) (topC0 Cbar)).symm (topG Cbar)).val =
      augEdgeNeg1To0 ≫ Cbar := by
  unfold topG
  exact congrArg Subtype.val
    ((catInfinity.edgeEquiv (topC Cbar) (topC0 Cbar)).symm_apply_apply (topGNerveEdge Cbar))

theorem topD0_symm_val (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    ((catInfinity.edgeEquiv (topC0 Cbar) (topC1 Cbar)).symm (topD0 Cbar)).val =
      sqBotHoriz ≫ augTopSquare ≫ Cbar := by
  unfold topD0
  exact congrArg Subtype.val
    ((catInfinity.edgeEquiv (topC0 Cbar) (topC1 Cbar)).symm_apply_apply (topD0NerveEdge Cbar))

theorem topD1_symm_val (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    ((catInfinity.edgeEquiv (topC0 Cbar) (topC1 Cbar)).symm (topD1 Cbar)).val =
      sqRightVert ≫ augTopSquare ≫ Cbar := by
  unfold topD1
  exact congrArg Subtype.val
    ((catInfinity.edgeEquiv (topC0 Cbar) (topC1 Cbar)).symm_apply_apply (topD1NerveEdge Cbar))

theorem topDiag_symm_val (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    ((catInfinity.edgeEquiv (topC Cbar) (topC1 Cbar)).symm (topDiag Cbar)).val =
      sqDiag ≫ augTopSquare ≫ Cbar := by
  unfold topDiag
  exact congrArg Subtype.val
    ((catInfinity.edgeEquiv (topC Cbar) (topC1 Cbar)).symm_apply_apply (topDiagNerveEdge Cbar))

def topEdgeUpper (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    ((ihom (topC Cbar).1).obj (topC1 Cbar).1).Edge
      (SSet.functionSpaceVertexEquiv (topC Cbar).1 (topC1 Cbar).1 (topDiag Cbar))
      (SSet.functionSpaceVertexEquiv (topC Cbar).1 (topC1 Cbar).1 (topG Cbar ≫ topD1 Cbar)) :=
  twoSimplexFunEdge (sqTriUpper ≫ augTopSquare ≫ Cbar)
    (by rw [← Category.assoc, δ2_sqTriUpper, ← Category.assoc, sqTopHoriz_augTopSquare]
        exact (topG_symm_val Cbar).symm)
    (by rw [← Category.assoc, δ0_sqTriUpper]; exact (topD1_symm_val Cbar).symm)
    (by rw [← Category.assoc, δ1_sqTriUpper]; exact (topDiag_symm_val Cbar).symm)

theorem isIso_topEdgeUpper (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    IsIso (HomotopyCategory.homMk (topEdgeUpper Cbar)) :=
  isIso_twoSimplexFunEdge (sqTriUpper ≫ augTopSquare ≫ Cbar) _ _ _

def topEdgeLower (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    ((ihom (topC Cbar).1).obj (topC1 Cbar).1).Edge
      (SSet.functionSpaceVertexEquiv (topC Cbar).1 (topC1 Cbar).1 (topDiag Cbar))
      (SSet.functionSpaceVertexEquiv (topC Cbar).1 (topC1 Cbar).1 (topG Cbar ≫ topD0 Cbar)) :=
  twoSimplexFunEdge (sqTriLower ≫ augTopSquare ≫ Cbar)
    (by rw [← Category.assoc, δ2_sqTriLower, ← Category.assoc, sqLeftVert_augTopSquare]
        exact (topG_symm_val Cbar).symm)
    (by rw [← Category.assoc, δ0_sqTriLower]; exact (topD0_symm_val Cbar).symm)
    (by rw [← Category.assoc, δ1_sqTriLower]; exact (topDiag_symm_val Cbar).symm)

theorem isIso_topEdgeLower (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    IsIso (HomotopyCategory.homMk (topEdgeLower Cbar)) :=
  isIso_twoSimplexFunEdge (sqTriLower ≫ augTopSquare ≫ Cbar) _ _ _

def topSquareIso (Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u}) :
    mapHomotopyCategory (topG Cbar) ⋙ mapHomotopyCategory (topD1 Cbar) ≅
      mapHomotopyCategory (topG Cbar) ⋙ mapHomotopyCategory (topD0 Cbar) :=
  letI : (topC1 Cbar).1.Quasicategory := (topC1 Cbar).2
  let ηUpper : mapHomotopyCategory (topDiag Cbar) ≅
      mapHomotopyCategory (topG Cbar) ⋙ mapHomotopyCategory (topD1 Cbar) :=
    homotopyNatIsoOfIsoFunEdge (topEdgeUpper Cbar) (isIso_topEdgeUpper Cbar) ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp (topG Cbar) (topD1 Cbar)))
  let ηLower : mapHomotopyCategory (topDiag Cbar) ≅
      mapHomotopyCategory (topG Cbar) ⋙ mapHomotopyCategory (topD0 Cbar) :=
    homotopyNatIsoOfIsoFunEdge (topEdgeLower Cbar) (isIso_topEdgeLower Cbar) ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp (topG Cbar) (topD0 Cbar)))
  ηUpper.symm ≪≫ ηLower

end

end TotalizationMonad

open TotalizationMonad

/-- Higher Algebra, Theorem 4.7.5.2 (pp. 704–705). Let `C• : N(Δ) ⟶ Cat_∞` be a cosimplicial
∞-category satisfying:
`(*)` For every map `α : [m] ⟶ [n]` in `Δ`, the square
```
  C^m  --d^0--> C^{m+1}
   |               |
   v               v
  C^n  --d^0--> C^{n+1}
```
is left adjointable (Definition 4.7.4.13; characterized via the classified Cartesian fibration over
`(Δ[1] ⊗ Δ[1])^op` per Proposition 4.7.4.17(1)).

Then `C•` admits a totalization `C = lim C•` (represented by a limit diagram
`Cbar : N(Δ_+) ⟶ Cat_∞` extending `C•`), and for every such totalization with forgetful functor
`G : C ⟶ C^0`:
(1) `G : C ⟶ C^0` admits a left adjoint `F`.
(2) The canonical square
```
  C   --G--> C^0
  |           |
  G          d^1
  v           v
  C^0 -d^0-> C^1
```
is left adjointable (both via its classified Cartesian fibration and directly via the pinned HTT
Definition 7.3.1.2 criterion `IsLeftAdjointableSquare ηTop` extracted from `topSquare ≫ Cbar`),
`d^0 : C^0 ⟶ C^1` admits a left adjoint `F^(0)`, and the canonical mate
`F^(0) ∘ d^1 ⟶ G ∘ F` is an equivalence (both as `pushPullTransform` on homotopy categories and
as the canonical mate morphism in `Fun(C^0, C^0)`).
(3) The adjoint functors `C^0 ⇄ C` satisfy the hypotheses of Theorem 4.7.3.5(c) (`G` is
    conservative, and every `G`-split simplicial object of `C` admits a colimit in `C` which is
    preserved by `G`), and `G` is monadic: there exists an endomorphism monad `(T, Gbar)` of `G`
    (with its induced monad multiplication in `Alg(End(C^0))`), and for every endomorphism monad
    `(T, Gbar)` of `G` and its canonical induced comparison functor `G' : C ⟶ LMod_T(C^0)`, `G'`
    is a categorical equivalence with `G' ≫ forgetModObj C0 T = G` and underlying endofunctor
    `T ≃ G ∘ F ≃ F^(0) ∘ d^1` in `Fun(C^0, C^0)`. -/
def cosimplicialTotalizationMonadic : Prop :=
  let PreservesBot : MorphismProperty SimplexCategory := fun _ _ f ↦ f.toOrderHom 0 = 0
  letI : PreservesBot.IsMultiplicative :=
    { id_mem := fun _ ↦ rfl
      comp_mem := fun f g hf hg ↦ by
        change g.toOrderHom (f.toOrderHom 0) = 0
        rw [hf, hg] }
  let ΔNegInf := WideSubcategory PreservesBot
  let shiftHom {m n : SimplexCategory} (f : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
    SimplexCategory.Hom.mk
      { toFun := Fin.cases 0 (fun i ↦ (f.toOrderHom i).succ)
        monotone' := fun a b hab ↦ by
          cases a using Fin.cases with
          | zero => exact Fin.zero_le _
          | succ i =>
            cases b using Fin.cases with
            | zero => exact absurd (Nat.le_zero.1 hab) (Nat.succ_ne_zero _)
            | succ j =>
              exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hab)) }
  let inclDeltaToNegInf : SimplexCategory ⥤ ΔNegInf :=
    { obj := fun m ↦ ⟨⦋m.len + 1⦌⟩
      map := fun f ↦ ⟨shiftHom f, rfl⟩
      map_id := fun _ ↦ by
        ext i
        cases i using Fin.cases <;> rfl
      map_comp := fun _ _ ↦ by
        ext i
        cases i using Fin.cases <;> rfl }
  let NDeltaOp : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)
  let NNegInfOp : SSet.{u} := nerve (AsSmall.{u} ΔNegInfᵒᵖ)
  let inclNegInfOp : NDeltaOp ⟶ NNegInfOp :=
    nerveMap (AsSmall.down ⋙ inclDeltaToNegInf.op ⋙ AsSmall.up)
  let isSplit {D : SSet.{u}} (U : NDeltaOp ⟶ D) : Prop :=
    ∃ U' : NNegInfOp ⟶ D, inclNegInfOp ≫ U' = U
  let NDelta : SSet.{u + 1} := nerve (AsSmall.{u + 1} SimplexCategory)
  let inclΔ : NDelta ⟶ NDeltaPlus.{u} :=
    nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up)
  let joinToAug : Join (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory) ⥤
      AsSmall.{u + 1} AugmentedSimplexCategory :=
    { obj := fun x ↦ match x with
        | .left _ => AsSmall.up.obj WithInitial.star
        | .right m => AsSmall.up.obj (WithInitial.of (AsSmall.down.obj m))
      map := fun {x y} f ↦ match x, y, f with
        | .left _, .left _, _ => 𝟙 _
        | .left _, .right m, _ =>
            AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of (AsSmall.down.obj m)))
        | .right _, .right _, f => AsSmall.up.map (WithInitial.incl.map (AsSmall.down.map f.down))
      map_id := fun x ↦ by cases x <;> rfl
      map_comp := fun {x y z} f g ↦ by
        cases x <;> cases y <;> cases z
        · rfl
        · exact ULift.ext (WithInitial.starInitial.hom_ext _ _)
        · exact PEmpty.elim g
        · exact ULift.ext (WithInitial.starInitial.hom_ext _ _)
        · exact PEmpty.elim f
        · exact PEmpty.elim f
        · exact PEmpty.elim g
        · rfl }
  let augToJoin : AsSmall.{u + 1} AugmentedSimplexCategory ⥤
      Join (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory) :=
    { obj := fun x ↦ match x with
        | ⟨.star⟩ => .left ⟨0⟩
        | ⟨.of m⟩ => .right (AsSmall.up.obj m)
      map := fun {x y} f ↦ match x, y, f with
        | ⟨.star⟩, ⟨.star⟩, _ => ULift.up (𝟙 _)
        | ⟨.star⟩, ⟨.of _⟩, _ => PUnit.unit
        | ⟨.of _⟩, ⟨.star⟩, f => PEmpty.elim (AsSmall.down.map f)
        | ⟨.of _⟩, ⟨.of _⟩, f => ULift.up (AsSmall.up.map (AsSmall.down.map f))
      map_id := fun x ↦ by
        cases x with | up x =>
        cases x <;> rfl
      map_comp := fun {x y z} f g ↦ by
        cases x with | up x =>
        cases y with | up y =>
        cases z with | up z =>
        cases x <;> cases y <;> cases z
        · rfl
        · exact PEmpty.elim (AsSmall.down.map g)
        · exact PEmpty.elim (AsSmall.down.map f)
        · exact PEmpty.elim (AsSmall.down.map f)
        · rfl
        · exact PEmpty.elim (AsSmall.down.map g)
        · rfl
        · rfl }
  let nerveJoinAugIso :
      nerve (Join (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)) ≅ NDeltaPlus :=
    { hom := nerveMap joinToAug
      inv := nerveMap augToJoin
      hom_inv_id := by
        have h : joinToAug ⋙ augToJoin = 𝟭 _ :=
          CategoryTheory.Functor.ext
            (fun x ↦ by
              cases x with
              | left a => cases a with | up a => fin_cases a; rfl
              | right _ => rfl)
            (fun x y f ↦ by
              cases x with
              | left a =>
                cases y with
                | left b =>
                  change (_ : Join.left (ULift.up (0 : Fin 1)) ⟶
                    Join.left (ULift.up (0 : Fin 1))) = _
                  exact ULift.ext (ULift.ext (Subsingleton.elim _ _))
                | right b =>
                  change (_ : Join.left (ULift.up (0 : Fin 1)) ⟶ Join.right b) = _
                  exact Subsingleton.elim _ _
              | right _ =>
                cases y with
                | left _ => exact PEmpty.elim f
                | right _ =>
                  change f = eqToHom rfl ≫ f ≫ eqToHom rfl
                  simp only [eqToHom_refl, Category.id_comp, Category.comp_id])
        exact NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
          change x ⋙ (joinToAug ⋙ augToJoin) = x
          rw [h]
          rfl)
      inv_hom_id := by
        have h : augToJoin ⋙ joinToAug = 𝟭 _ :=
          CategoryTheory.Functor.ext
            (fun x ↦ by
              obtain ⟨x, rfl⟩ : ∃ a, x = AsSmall.up.obj a := ⟨AsSmall.down.obj x, rfl⟩
              cases x <;> rfl)
            (fun x y f ↦ by
              obtain ⟨x, rfl⟩ : ∃ a, x = AsSmall.up.obj a := ⟨AsSmall.down.obj x, rfl⟩
              obtain ⟨y, rfl⟩ : ∃ b, y = AsSmall.up.obj b := ⟨AsSmall.down.obj y, rfl⟩
              cases x <;> cases y
              · change f = 𝟙 _ ≫ f ≫ 𝟙 _
                exact (Category.id_comp _).symm.trans (Category.comp_id _).symm
              · exact PEmpty.elim (AsSmall.down.map f)
              · exact ULift.ext (WithInitial.starInitial.hom_ext _ _)
              · exact ULift.ext (WithInitial.starInitial.hom_ext _ _))
        exact NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
          change x ⋙ (augToJoin ⋙ joinToAug) = x
          rw [h]
          rfl) }
  let augIso : simplicialLeftCone NDelta ≅ NDeltaPlus :=
    simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.isoNerve.{u + 1} 0).prod (Iso.refl _)) ≪≫
      (nerveJoinIso (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)).symm ≪≫
      nerveJoinAugIso
  let uliftSquareIso : (SSet.uliftFunctor.{u + 1, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅
      (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    NatIso.ofComponents
      (fun _ ↦ Equiv.toIso
        { toFun := fun ⟨(a, b)⟩ ↦ (⟨a.down⟩, ⟨b.down⟩)
          invFun := fun (a, b) ↦ ⟨(⟨a.down⟩, ⟨b.down⟩)⟩
          left_inv := fun ⟨(_, _)⟩ ↦ rfl
          right_inv := fun (_, _) ↦ rfl })
      (fun _ ↦ rfl)
  let opEdgeMap (e : (Δ[1] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1])) :
      (Δ[1] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]).op :=
    (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e
  let topHoriz : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  let botHoriz : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  let leftVert : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u}))
  let rightVert : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u}))
  let isLeftAdjointableSquare (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}) : Prop :=
    let χ : (SSet.uliftFunctor.{u + 1, u}).obj (((Δ[1] : SSet.{u}) ⊗ Δ[1]).op) ⟶
        ambientOppositeCatInfinity.{u} :=
      opFunctor.map uliftSquareIso.hom ≫ opFunctor.map σ ≫ catInfinity.oppositeIso.hom
    ∃ (E : SSet.{u}) (p : E ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]).op),
      ClassifiesCartesianFibration p χ ∧
      let p₀ := pullback.snd p (opEdgeMap topHoriz)
      let p₁ := pullback.snd p (opEdgeMap botHoriz)
      IsCocartesianFibration p₀ ∧ IsCocartesianFibration p₁ ∧
      ∀ (τ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).op ⟶ E) (hτ : τ ≫ p = 𝟙 _),
        IsCartesianEdge p (opEdgeMap leftVert ≫ τ) →
        IsCartesianEdge p (opEdgeMap rightVert ≫ τ) →
        IsCocartesianEdge p₀ (pullback.lift (opEdgeMap topHoriz ≫ τ) (𝟙 _)
          (by rw [Category.assoc, hτ, Category.comp_id, Category.id_comp])) →
        IsCocartesianEdge p₁ (pullback.lift (opEdgeMap botHoriz ≫ τ) (𝟙 _)
          (by rw [Category.assoc, hτ, Category.comp_id, Category.id_comp]))
  let TDelta : SimplexCategory × Fin 2 ⥤ SimplexCategory :=
    { obj := fun p ↦ match p with
        | (m, ⟨0, _⟩) => m
        | (m, ⟨_ + 1, _⟩) => ⦋m.len + 1⦌
      map := fun {p q} f ↦ match p, q, f with
        | (_, ⟨0, _⟩), (_, ⟨0, _⟩), f => f.1
        | (_, ⟨0, _⟩), (n, ⟨_ + 1, _⟩), f => f.1 ≫ SimplexCategory.δ (0 : Fin (n.len + 2))
        | (_, ⟨_ + 1, _⟩), (_, ⟨0, _⟩), f => False.elim (Nat.not_succ_le_zero _ f.2.down.down)
        | (_, ⟨_ + 1, _⟩), (_, ⟨_ + 1, _⟩), f => shiftHomDelta f.1
      map_id := fun p ↦ by
        rcases p with ⟨m, ⟨i, hi⟩⟩
        cases i
        · rfl
        · ext t; cases t using Fin.cases <;> rfl
      map_comp := fun {p q r} f g ↦ by
        rcases p with ⟨m, ⟨i, hi⟩⟩
        rcases q with ⟨n, ⟨j, hj⟩⟩
        rcases r with ⟨k, ⟨l, hl⟩⟩
        cases i <;> cases j <;> cases l
        · rfl
        · exact Category.assoc _ _ _
        · exact False.elim (Nat.not_succ_le_zero _ g.2.down.down)
        · ext t; rfl
        · exact False.elim (Nat.not_succ_le_zero _ f.2.down.down)
        · exact False.elim (Nat.not_succ_le_zero _ f.2.down.down)
        · exact False.elim (Nat.not_succ_le_zero _ g.2.down.down)
        · ext t; cases t using Fin.cases <;> rfl }
  let squareOfDelta {m n : SimplexCategory} (α : m ⟶ n) :
      (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ NDelta :=
    (SSet.prodStdSimplex.isoNerve 1 1).hom ≫ nerveMap (mkSquareFunctor α ⋙ TDelta ⋙ AsSmall.up)
  ∀ Cdiag : NDelta ⟶ catInfinity.{u},
    (∀ (m n : SimplexCategory) (α : m ⟶ n), isLeftAdjointableSquare (squareOfDelta α ≫ Cdiag)) →
    (∃ Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u},
      inclΔ ≫ Cbar = Cdiag ∧ IsLimitDiagram (augIso.hom ≫ Cbar)) ∧
    ∀ Cbar : NDeltaPlus.{u} ⟶ catInfinity.{u},
      inclΔ ≫ Cbar = Cdiag → IsLimitDiagram (augIso.hom ≫ Cbar) →
      let C : SSet.{u} := (topC Cbar).1
      let C0 : SSet.{u} := (topC0 Cbar).1
      let C1 : SSet.{u} := (topC1 Cbar).1
      letI : C.Quasicategory := (topC Cbar).2
      letI : C0.Quasicategory := (topC0 Cbar).2
      letI : C1.Quasicategory := (topC1 Cbar).2
      letI : C0.op.Quasicategory := HigherToposTheory.quasicategory_op
      let G : C ⟶ C0 := topG Cbar
      let d0 : C0 ⟶ C1 := topD0 Cbar
      let d1 : C0 ⟶ C1 := topD1 Cbar
      let ηTop : mapHomotopyCategory G ⋙ mapHomotopyCategory d1 ≅
          mapHomotopyCategory G ⋙ mapHomotopyCategory d0 :=
        topSquareIso Cbar
      -- (1) `G : C ⟶ C^0` admits a left adjoint `F`
      (∃ F : C0 ⟶ C, IsQuasicategoryLeftAdjoint F G) ∧
      -- (2) The top square is left adjointable and the canonical mate `F^(0) ∘ d^1 ⟶ G ∘ F` is an equivalence
      isLeftAdjointableSquare (augTopSquare ≫ Cbar) ∧
      IsLeftAdjointableSquare (p' := G) (q' := G) (p := d1) (q := d0) ηTop ∧
      (∃ F0 : C1 ⟶ C0, IsQuasicategoryLeftAdjoint F0 d0) ∧
      (∀ (F : C0 ⟶ C) (F0 : C1 ⟶ C0)
        (adj : mapHomotopyCategory F ⊣ mapHomotopyCategory G)
        (adj0 : mapHomotopyCategory F0 ⊣ mapHomotopyCategory d0),
        IsIso (pushPullTransform adj0 adj ηTop.hom)) ∧
      (∀ (F : C0 ⟶ C) (F0 : C1 ⟶ C0)
        (u : AdjunctionUnitTransformation F G)
        (ε0 : AdjunctionUnitTransformation (opFunctor.map d0) (opFunctor.map F0)),
        u.IsUnit → ε0.IsUnit →
        IsIso (canonicalMateHom (topEdgeUpper Cbar) (isIso_topEdgeUpper Cbar)
          (topEdgeLower Cbar) u ε0)) ∧
      -- (3) Barr–Beck hypotheses and monadic equivalence `C ≃ LMod_T(C^0)` with `T ≃ G ∘ F ≃ F^(0) ∘ d^1`
      (∀ e : (Δ[1] : SSet.{u}) ⟶ C, IsEquivalenceEdge e ↔ IsEquivalenceEdge (e ≫ G)) ∧
      (∀ V : NDeltaOp ⟶ C, isSplit (V ≫ G) →
        (∃ Vbar : simplicialRightCone NDeltaOp ⟶ C,
          simplicialRightConeDiagram.app NDeltaOp ≫ Vbar = V ∧ IsColimitDiagram Vbar) ∧
        (∀ Vbar : simplicialRightCone NDeltaOp ⟶ C,
          simplicialRightConeDiagram.app NDeltaOp ≫ Vbar = V →
          IsColimitDiagram Vbar → IsColimitDiagram (Vbar ≫ G))) ∧
      (∃ (T : (AlgEnd C0 : SSet.{u}) _⦋0⦌) (Gbar : (LModFunOfMonad C0 C T) _⦋0⦌)
          (G' : C ⟶ LModObjOfMonad C0 T),
        IsEndomorphismMonad G
          ((pullback.fst (restrictFun C0 C)
            (SSet.const ((AlgEnd C0).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app
              (op ⦋0⦌) Gbar) ∧
        IsInducedModFunctor Gbar G' ∧
        IsCategoricalEquivalence G') ∧
      (∀ (T : (AlgEnd C0 : SSet.{u}) _⦋0⦌) (Gbar : (LModFunOfMonad C0 C T) _⦋0⦌)
          (G' : C ⟶ LModObjOfMonad C0 T),
        IsEndomorphismMonad G
          ((pullback.fst (restrictFun C0 C)
            (SSet.const ((AlgEnd C0).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app
              (op ⦋0⦌) Gbar) →
        IsInducedModFunctor Gbar G' →
        IsCategoricalEquivalence G' ∧
        G' ≫ forgetModObj C0 T = G ∧
        (∀ F : C0 ⟶ C, IsQuasicategoryLeftAdjoint F G →
          ∃ e : ((ihom C0).obj C0).Edge ((forgetEnd C0).app (op ⦋0⦌) T)
            (SSet.functionSpaceVertexEquiv C0 C0 (F ≫ G)),
            IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge)) ∧
        (∀ F0 : C1 ⟶ C0, IsQuasicategoryLeftAdjoint F0 d0 →
          ∃ e : ((ihom C0).obj C0).Edge ((forgetEnd C0).app (op ⦋0⦌) T)
            (SSet.functionSpaceVertexEquiv C0 C0 (d1 ≫ F0)),
            IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge)))

end HASpec
