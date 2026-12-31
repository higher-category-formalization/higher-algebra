module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.RelativeNerve
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FilteredUniverse
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift isTerminalTensorUnit)
open HigherToposTheory (IsCocartesianEdge IsColimitDiagram IsEquivalenceEdge IsLimitDiagram
  IsQuasicategoryLeftAdjoint catInfinity catInfinityEdgeFunctor catInfinityEdgeSource
  catInfinityEdgeTarget fullSubcategory isPullback_relativeNerveFiber
  isPullback_relativeNerveReindex nerveEdge overMappingSpace overMappingSpaceHomEquiv
  relativeNerve relativeNerveFiberInclusion relativeNerveMap relativeNerveProjection
  simplicialJoinBifunctor simplicialJoinStdIso simplicialLeftCone simplicialLeftConeDiagram
  simplicialRightCone simplicialRightConeDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse rightMappingSpace rightMappingSpaceMap
   rightMappingSpacePostcompose uliftStdIso)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HASpec

namespace LimitMonad

noncomputable section

/-- Inert morphisms in `Fin∗`. -/
def inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i

/-- Inert edges in an ∞-operad over `N(Fin∗)`. -/
def inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
    IsCocartesianEdge p e

/-- Maps of ∞-operads over `N(Fin∗)`. -/
def isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
  F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)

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

/-- ∞-category of algebra objects `Alg_{P/O}(X)`. -/
def AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
    (FunOver α p).Subcomplex :=
  fullSubcategory (FunOver α p) fun F ↦
    isOperadMap (α ≫ r) (p ≫ r) (overMap (HomotopyCategory.objEquiv F))

/-- Objects of `Assoc⊗`. -/
structure AssocObj : Type u where
  base : FinitePointed.{u}

/-- Morphisms of `Assoc⊗`. -/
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

/-- Objects of `LM⊗`. -/
structure LMObj : Type u where
  base : FinitePointed.{u}
  isModule : ULift.{u} (Fin base.arity) → Bool

/-- Morphisms of `LM⊗`. -/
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

/-- Underlying endofunctor of a monad `T ∈ Alg(End(C))`. -/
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

end

end LimitMonad

open LimitMonad

/-- Higher Algebra, Proposition 4.7.5.1 (p. 703). Let `J` be a small ∞-category and let
`q : J ⟶ Cat_∞` be a diagram having a limit `C ∈ Cat_∞`. Let `0 ∈ J` be an object and let
`C^0 = q(0)`. Suppose that:
(1) The evaluation functor `G : C ⟶ C^0` admits a left adjoint `F`.
(2) For every object `j ∈ J`, there exists a morphism `0 ⟶ j` in `J`.

Then:
- `G : C ⟶ C^0` satisfies the hypotheses of the ∞-categorical Barr–Beck theorem
  (Theorem 4.7.3.5(c)): `G` is conservative (`α` is an equivalence in `C` iff `G(α)` is an
  equivalence in `C^0`), and every `G`-split simplicial object of `C` (Definition 4.7.2.2)
  admits a colimit in `C`, which is preserved by `G`;
- `G` is monadic: there exists an endomorphism monad `(T, Gbar)` of `G` (Definition 4.7.3.2,
  carrying the induced monad multiplication in `Alg(End(C^0))` and left `T`-module structure on
  `G`), and for every endomorphism monad `(T, Gbar)` of `G` and its canonical induced comparison
  functor `G' : C ⟶ LMod_T(C^0)` (Definition 4.7.3.4), `G'` is a categorical equivalence with
  `G' ≫ forgetModObj C0 T = G` and underlying endofunctor `T ≃ G ∘ F` in `Fun(C^0, C^0)`. -/
def limitDiagramMonadic : Prop :=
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
      map_id := fun m ↦ by
        ext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      map_comp := fun f g ↦ by
        ext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl }
  let NDeltaOp : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)
  let NNegInfOp : SSet.{u} := nerve (AsSmall.{u} ΔNegInfᵒᵖ)
  let inclNegInfOp : NDeltaOp ⟶ NNegInfOp :=
    nerveMap (AsSmall.down ⋙ inclDeltaToNegInf.op ⋙ AsSmall.up)
  let isSplit {D : SSet.{u}} (U : NDeltaOp ⟶ D) : Prop :=
    ∃ U' : NNegInfOp ⟶ D, inclNegInfOp ≫ U' = U
  ∀ (J : SSet.{u}) [J.Quasicategory]
    (q : (SSet.uliftFunctor.{u + 1, u}).obj J ⟶ catInfinity.{u})
    (qbar : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj J) ⟶ catInfinity.{u}),
    simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj J) ≫ qbar = q →
    IsLimitDiagram qbar →
    ∀ (v0 : J _⦋0⦌),
      let v0Lift : (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj J :=
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map (SSet.const v0)
      let coneEdge : (Δ[1] : SSet.{u + 1}) ⟶
          simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj J) :=
        (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ v0Lift)
      let GEdge : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} := coneEdge ≫ qbar
      let C : SSet.{u} := (catInfinityEdgeSource GEdge).1
      let C0 : SSet.{u} := (catInfinityEdgeTarget GEdge).1
      letI : C0.Quasicategory := (catInfinityEdgeTarget GEdge).2
      let G : C ⟶ C0 := catInfinityEdgeFunctor GEdge
      (∃ F : C0 ⟶ C, IsQuasicategoryLeftAdjoint F G) →
      (∀ j : J _⦋0⦌, Nonempty (Edge v0 j)) →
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
            IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge)))

end HASpec
