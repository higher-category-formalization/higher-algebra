module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.CatInfinityObjectwiseOpposite
public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.SlicePresentability
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsPresentableQuasicategory
  IsQuasicategoryLeftAdjoint
  ambientUniversalProjection catInfinity catInfinityEdgeFunctor catInfinityEdgeSource
  catInfinityEdgeTarget catInfinityVertex evalAtVertex fullSubcategory largeCatInfinity
  nerveEdge nerveProdIso simplicialUndercategory simplicialUndercategoryPostcomp
  simplicialUndercategoryProjection)
open HigherToposTheory.SimplicialMap (IsFullyFaithful)
open HigherToposTheory.CatInfinityObjectwiseOpposite (ambientObjectwiseOpposite)
open HigherToposTheory.ColimitPreservingBifunctors (PreservesSmallColimitsSeparately)
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Theorem 4.8.5.11 (September 2017, p. 749). The functor
`Θ̂_* : Pr^Alg → Pr^Mod_{M/}` is fully faithful and admits a right adjoint.

Here `\widehat{Cat}_∞ = largeCatInfinity.{u} = catInfinity.{u + 1}` classifies `(u + 1)`-small
∞-categories (Notation 4.8.5.10). `Mon^L_Assoc(Pr)` is the subcategory of
`Mon_Assoc(\widehat{Cat}_∞)` whose objects are `u`-presentable monoidal ∞-categories with
tensor product preserving `u`-small colimits separately in each variable and whose morphisms
preserve `u`-small colimits; `Pr^Mod` is the subcategory of `Mon_LM(\widehat{Cat}_∞)` whose
objects are pairs `(C⊗, M)` of `u`-presentable ∞-categories with tensor and action preserving
`u`-small colimits separately in each variable and whose morphisms preserve `u`-small colimits
on both factors; `Pr^Alg` is the ∞-category of pairs `(C⊗, A)` with `C⊗ ∈ Mon^L_Assoc(Pr)` and
`A ∈ Alg(C)`; `Θ̂ : Pr^Alg → Pr^Mod` classifies the universal right-module family `RMod_A(C)⊗`;
`x₀` is an initial object `(S×, Δ^0)` of `Pr^Alg`; `M = Θ̂(x₀) ∈ Pr^Mod`; and `Θ̂_*` is the
composite of a section `s` of `Pr^Alg_{x₀/} → Pr^Alg` with `Pr^Alg_{x₀/} → Pr^Mod_{M/}`. -/
def presentableModuleCategoryEmbeddingRightAdjoint : Prop :=
  let inert {M N : FinitePointed.{u + 2}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u + 2} (Fin N.arity),
      ∃! x : Option (ULift.{u + 2} (Fin M.arity)), f.toFun x = some i
  let isFiberwiseOrder {M N : FinitePointed.{u + 2}} (α : M ⟶ N)
      (le : ULift.{u + 2} (Fin M.arity) → ULift.{u + 2} (Fin M.arity) → Prop) : Prop :=
    (∀ a b, le a b → ∃ j, α.toFun (some a) = some j ∧ α.toFun (some b) = some j) ∧
    (∀ a j, α.toFun (some a) = some j → le a a) ∧
    (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b → le b a → a = b) ∧
    ∀ a b j, α.toFun (some a) = some j → α.toFun (some b) = some j → le a b ∨ le b a
  let AssocObj : Type (u + 2) := Σ _N : FinitePointed.{u + 2}, PUnit.{u + 3}
  let AssocHom (A B : AssocObj) : Type (u + 2) :=
    { f : (A.1 ⟶ B.1) × (ULift.{u + 2} (Fin A.1.arity) → ULift.{u + 2} (Fin A.1.arity) → Prop) //
      isFiberwiseOrder f.1 f.2 }
  let assocId (A : AssocObj) (h : isFiberwiseOrder (𝟙 A.1) (fun a b ↦ a = b)) : AssocHom A A :=
    ⟨(𝟙 A.1, fun a b ↦ a = b), h⟩
  ∃ (hAssocId : ∀ A : AssocObj, isFiberwiseOrder (𝟙 A.1) (fun a b ↦ a = b))
    (hAssocComp : ∀ {A B C : AssocObj} (f : AssocHom A B) (g : AssocHom B C),
      isFiberwiseOrder (f.1.1 ≫ g.1.1)
        (fun a b ↦ ∃ j₁ j₂, f.1.1.toFun (some a) = some j₁ ∧
          f.1.1.toFun (some b) = some j₂ ∧ g.1.2 j₁ j₂ ∧ (j₁ = j₂ → f.1.2 a b))),
  let assocId' (A : AssocObj) : AssocHom A A := assocId A (hAssocId A)
  let assocComp {A B C : AssocObj} (f : AssocHom A B) (g : AssocHom B C) : AssocHom A C :=
    ⟨(f.1.1 ≫ g.1.1, fun a b ↦ ∃ j₁ j₂, f.1.1.toFun (some a) = some j₁ ∧
        f.1.1.toFun (some b) = some j₂ ∧ g.1.2 j₁ j₂ ∧ (j₁ = j₂ → f.1.2 a b)),
      hAssocComp f g⟩
  ∃ (hAssocIdComp : ∀ {A B : AssocObj} (f : AssocHom A B), assocComp (assocId' A) f = f)
    (hAssocCompId : ∀ {A B : AssocObj} (f : AssocHom A B), assocComp f (assocId' B) = f)
    (hAssocAssoc : ∀ {A B C D : AssocObj} (f : AssocHom A B) (g : AssocHom B C)
      (h : AssocHom C D), assocComp (assocComp f g) h = assocComp f (assocComp g h)),
  letI assocCat : SmallCategory AssocObj :=
    { Hom := AssocHom
      id := assocId'
      comp := fun f g ↦ assocComp f g
      id_comp := hAssocIdComp
      comp_id := hAssocCompId
      assoc := hAssocAssoc }
  let LMObj : Type (u + 2) := Σ N : AssocObj, Fin N.1.arity → Bool
  let isLMHom {A B : LMObj} (f : AssocHom A.1 B.1) : Prop :=
    (∀ a : ULift.{u + 2} (Fin A.1.1.arity), A.2 a.down = true →
      ∀ j, f.1.1.toFun (some a) = some j → B.2 j.down = true) ∧
    ∀ j : ULift.{u + 2} (Fin B.1.1.arity), B.2 j.down = true →
      (∃! a, f.1.1.toFun (some a) = some j ∧ A.2 a.down = true) ∧
      ∀ a b, f.1.1.toFun (some a) = some j → f.1.1.toFun (some b) = some j →
        A.2 b.down = true → f.1.2 a b
  let LMHom (A B : LMObj) : Type (u + 2) := { f : AssocHom A.1 B.1 // isLMHom f }
  ∃ (hLMId : ∀ A : LMObj, isLMHom (A := A) (B := A) (assocId' A.1))
    (hLMComp : ∀ {A B C : LMObj} (f : LMHom A B) (g : LMHom B C),
      isLMHom (A := A) (B := C) (assocComp f.1 g.1)),
  letI lmCat : SmallCategory LMObj :=
    { Hom := LMHom
      id := fun A ↦ ⟨assocId' A.1, hLMId A⟩
      comp := fun f g ↦ ⟨assocComp f.1 g.1, hLMComp f g⟩
      id_comp := fun f ↦ Subtype.ext (hAssocIdComp f.1)
      comp_id := fun f ↦ Subtype.ext (hAssocCompId f.1)
      assoc := fun f g h ↦ Subtype.ext (hAssocAssoc f.1 g.1 h.1) }
  let RMObj : Type (u + 2) := Σ N : AssocObj, Fin N.1.arity → Fin 2
  let isRMHom {A B : RMObj} (f : AssocHom A.1 B.1) : Prop :=
    (∀ a : ULift.{u + 2} (Fin A.1.1.arity), A.2 a.down = 1 →
      ∀ j, f.1.1.toFun (some a) = some j → B.2 j.down = 1) ∧
    ∀ j : ULift.{u + 2} (Fin B.1.1.arity), B.2 j.down = 1 →
      (∃! a, f.1.1.toFun (some a) = some j ∧ A.2 a.down = 1) ∧
      ∀ a b, f.1.1.toFun (some a) = some j → f.1.1.toFun (some b) = some j →
        A.2 a.down = 1 → f.1.2 a b
  let RMHom (A B : RMObj) : Type (u + 2) := { f : AssocHom A.1 B.1 // isRMHom f }
  ∃ (hRMId : ∀ A : RMObj, isRMHom (A := A) (B := A) (assocId' A.1))
    (hRMComp : ∀ {A B C : RMObj} (f : RMHom A B) (g : RMHom B C),
      isRMHom (A := A) (B := C) (assocComp f.1 g.1)),
  letI rmCat : SmallCategory RMObj :=
    { Hom := RMHom
      id := fun A ↦ ⟨assocId' A.1, hRMId A⟩
      comp := fun f g ↦ ⟨assocComp f.1 g.1, hRMComp f g⟩
      id_comp := fun f ↦ Subtype.ext (hAssocIdComp f.1)
      comp_id := fun f ↦ Subtype.ext (hAssocCompId f.1)
      assoc := fun f g h ↦ Subtype.ext (hAssocAssoc f.1 g.1 h.1) }
  let TrivObj : Type (u + 2) := Σ _N : FinitePointed.{u + 2}, ULift.{u + 2} Unit
  let TrivHom (A B : TrivObj) : Type (u + 2) := { f : A.1 ⟶ B.1 // inert f }
  ∃ (hTrivId : ∀ A : TrivObj, inert (𝟙 A.1))
    (hTrivComp : ∀ {A B C : TrivObj} (f : TrivHom A B) (g : TrivHom B C), inert (f.1 ≫ g.1)),
  letI trivCat : SmallCategory TrivObj :=
    { Hom := TrivHom
      id := fun A ↦ ⟨𝟙 A.1, hTrivId A⟩
      comp := fun f g ↦ ⟨f.1 ≫ g.1, hTrivComp f g⟩
      id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
      comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let AssocNerve : SSet.{u + 2} := nerve AssocObj
  let LMNerve : SSet.{u + 2} := nerve LMObj
  let RMNerve : SSet.{u + 2} := nerve RMObj
  let TrivNerve : SSet.{u + 2} := nerve TrivObj
  let assocMap : AssocNerve ⟶ FinitePointed.nerve.{u + 2} :=
    nerveMap ({ obj := fun A ↦ A.1, map := fun f ↦ f.1.1,
                map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl } : AssocObj ⥤ FinitePointed.{u + 2})
  let rmMap : RMNerve ⟶ FinitePointed.nerve.{u + 2} :=
    nerveMap ({ obj := fun A ↦ A.1.1, map := fun f ↦ f.1.1.1,
                map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl } : RMObj ⥤ FinitePointed.{u + 2})
  ∃ (hIAssocLM : ∀ {A B : AssocObj} (f : AssocHom A B),
      isLMHom (A := ⟨A, fun _ ↦ false⟩) (B := ⟨B, fun _ ↦ false⟩) f)
    (hIAssocRM : ∀ {A B : AssocObj} (f : AssocHom A B),
      isRMHom (A := ⟨A, fun _ ↦ 0⟩) (B := ⟨B, fun _ ↦ 0⟩) f)
    (hTrivOrd : ∀ {A B : TrivObj} (f : TrivHom A B),
      isFiberwiseOrder f.1 (fun a b ↦ a = b ∧ ∃ j, f.1.toFun (some a) = some j))
    (hTrivLM : ∀ {A B : TrivObj} (f : TrivHom A B),
      isLMHom (A := ⟨⟨A.1, PUnit.unit⟩, fun _ ↦ true⟩) (B := ⟨⟨B.1, PUnit.unit⟩, fun _ ↦ true⟩)
        ⟨(f.1, fun a b ↦ a = b ∧ ∃ j, f.1.toFun (some a) = some j), hTrivOrd f⟩),
  let iTrivObj (N : TrivObj) : LMObj := ⟨⟨N.1, PUnit.unit⟩, fun _ ↦ true⟩
  let iTrivMap {A B : TrivObj} (f : A ⟶ B) : iTrivObj A ⟶ iTrivObj B :=
    ⟨⟨(f.1, fun a b ↦ a = b ∧ ∃ j, f.1.toFun (some a) = some j), hTrivOrd f⟩, hTrivLM f⟩
  ∃ (hTrivMapId : ∀ A : TrivObj, iTrivMap (𝟙 A) = 𝟙 (iTrivObj A))
    (hTrivMapComp : ∀ {A B C : TrivObj} (f : A ⟶ B) (g : B ⟶ C),
      iTrivMap (f ≫ g) = iTrivMap f ≫ iTrivMap g),
  let iAssocLM : AssocNerve ⟶ LMNerve :=
    nerveMap ({ obj := fun N ↦ ⟨N, fun _ ↦ false⟩
                map := fun f ↦ ⟨f, hIAssocLM f⟩
                map_id := fun _ ↦ Subtype.ext rfl
                map_comp := fun _ _ ↦ Subtype.ext rfl } : AssocObj ⥤ LMObj)
  let iAssocRM : AssocNerve ⟶ RMNerve :=
    nerveMap ({ obj := fun N ↦ ⟨N, fun _ ↦ 0⟩
                map := fun f ↦ ⟨f, hIAssocRM f⟩
                map_id := fun _ ↦ Subtype.ext rfl
                map_comp := fun _ _ ↦ Subtype.ext rfl } : AssocObj ⥤ RMObj)
  let iTrivLM : TrivNerve ⟶ LMNerve :=
    nerveMap ({ obj := iTrivObj
                map := fun f ↦ iTrivMap f
                map_id := hTrivMapId
                map_comp := fun f g ↦ hTrivMapComp f g } : TrivObj ⥤ LMObj)
  let objA : AssocObj := ⟨FinitePointed.obj 1, PUnit.unit⟩
  let objAA : AssocObj := ⟨FinitePointed.obj 2, PUnit.unit⟩
  let objLM_A : LMObj := ⟨objA, fun _ ↦ false⟩
  let objLM_M : LMObj := ⟨objA, fun _ ↦ true⟩
  let objLM_AM : LMObj := ⟨objAA, fun i ↦ decide (i.val = 1)⟩
  let objRM_M : RMObj := ⟨objA, fun _ ↦ 1⟩
  let objTriv1 : TrivObj := ⟨FinitePointed.obj 1, ⟨()⟩⟩
  let assocRhoFun (N : AssocObj) (i : ULift.{u + 2} (Fin N.1.arity)) : N.1 ⟶ objA.1 :=
    ⟨fun x ↦ x.bind fun a ↦ if a = i then some ⟨0⟩ else none, rfl⟩
  let lmRhoTarget (X : LMObj) (i : ULift.{u + 2} (Fin X.1.1.arity)) : LMObj :=
    ⟨objA, fun _ ↦ X.2 i.down⟩
  ∃ (hAssocRho : ∀ (N : AssocObj) (i : ULift.{u + 2} (Fin N.1.arity)),
      isFiberwiseOrder (assocRhoFun N i) (fun a b ↦ a = i ∧ b = i)),
  let assocRho (N : AssocObj) (i : ULift.{u + 2} (Fin N.1.arity)) : AssocHom N objA :=
    ⟨(assocRhoFun N i, fun a b ↦ a = i ∧ b = i), hAssocRho N i⟩
  ∃ (hLMRho : ∀ (X : LMObj) (i : ULift.{u + 2} (Fin X.1.1.arity)),
      isLMHom (A := X) (B := lmRhoTarget X i) (assocRho X.1 i))
    (hμAssoc : isFiberwiseOrder (M := objAA.1) (N := objA.1)
      ⟨Option.map (fun _ ↦ ⟨0⟩), rfl⟩ (fun a b ↦ a.down.val ≤ b.down.val)),
  let lmRho (X : LMObj) (i : ULift.{u + 2} (Fin X.1.1.arity)) : LMHom X (lmRhoTarget X i) :=
    ⟨assocRho X.1 i, hLMRho X i⟩
  let μAssoc : AssocHom objAA objA :=
    ⟨(⟨Option.map (fun _ ↦ ⟨0⟩), rfl⟩, fun a b ↦ a.down.val ≤ b.down.val), hμAssoc⟩
  ∃ (hρA : isLMHom (A := objLM_AM) (B := objLM_A) (assocRho objAA ⟨0⟩))
    (hρM : isLMHom (A := objLM_AM) (B := objLM_M) (assocRho objAA ⟨1⟩))
    (hμM : isLMHom (A := objLM_AM) (B := objLM_M) μAssoc),
  let ρA : LMHom objLM_AM objLM_A := ⟨assocRho objAA ⟨0⟩, hρA⟩
  let ρM : LMHom objLM_AM objLM_M := ⟨assocRho objAA ⟨1⟩, hρM⟩
  let μM : LMHom objLM_AM objLM_M := ⟨μAssoc, hμM⟩
  let prSet (X : LMObj) (Y : RMObj) : Finset (Fin (X.1.1.arity * Y.1.1.arity)) :=
    Finset.univ.filter fun p ↦
      let ij := finProdFinEquiv.symm p
      X.2 ij.1 || decide (Y.2 ij.2 = 1)
  let prIso (X : LMObj) (Y : RMObj) : Fin (prSet X Y).card ≃o (prSet X Y) :=
    (prSet X Y).orderIsoOfFin rfl
  let prPair (X : LMObj) (Y : RMObj) (k : ULift.{u + 2} (Fin (prSet X Y).card)) :
      Fin X.1.1.arity × Fin Y.1.1.arity :=
    finProdFinEquiv.symm (prIso X Y k.down).1
  ∃ (hPrMem : ∀ {X X' : LMObj} {Y Y' : RMObj} (α : LMHom X X') (β : RMHom Y Y')
      (k : ULift.{u + 2} (Fin (prSet X Y).card))
      (i' : ULift.{u + 2} (Fin X'.1.1.arity)) (j' : ULift.{u + 2} (Fin Y'.1.1.arity)),
      α.1.1.1.toFun (some ⟨(prPair X Y k).1⟩) = some i' →
      β.1.1.1.toFun (some ⟨(prPair X Y k).2⟩) = some j' →
      finProdFinEquiv (i'.down, j'.down) ∈ prSet X' Y'),
  let prMapFun {X X' : LMObj} {Y Y' : RMObj} (α : LMHom X X') (β : RMHom Y Y') :
      FinitePointed.obj (prSet X Y).card ⟶ FinitePointed.obj (prSet X' Y').card :=
    ⟨fun o ↦ match o with
      | none => none
      | some k =>
        let ij := prPair X Y k
        match hα : α.1.1.1.toFun (some ⟨ij.1⟩), hβ : β.1.1.1.toFun (some ⟨ij.2⟩) with
        | some i', some j' =>
          some ⟨(prIso X' Y').symm ⟨finProdFinEquiv (i'.down, j'.down), hPrMem α β k i' j' hα hβ⟩⟩
        | _, _ => none, rfl⟩
  let prOrder {X X' : LMObj} {Y Y' : RMObj} (α : LMHom X X') (β : RMHom Y Y')
      (k₁ k₂ : ULift.{u + 2} (Fin (prSet X Y).card)) : Prop :=
    let p₁ := prPair X Y k₁
    let p₂ := prPair X Y k₂
    ∃ i' j',
      α.1.1.1.toFun (some ⟨p₁.1⟩) = some i' ∧ β.1.1.1.toFun (some ⟨p₁.2⟩) = some j' ∧
      α.1.1.1.toFun (some ⟨p₂.1⟩) = some i' ∧ β.1.1.1.toFun (some ⟨p₂.2⟩) = some j' ∧
      ((Y.2 p₁.2 = 1 ∧ Y.2 p₂.2 = 1 ∧ p₁.2 = p₂.2 ∧ α.1.1.2 ⟨p₁.1⟩ ⟨p₂.1⟩) ∨
       (X.2 p₁.1 = true ∧ X.2 p₂.1 = true ∧ p₁.1 = p₂.1 ∧ β.1.1.2 ⟨p₁.2⟩ ⟨p₂.2⟩) ∨
       (Y.2 p₁.2 = 1 ∧ X.2 p₂.1 = true))
  have vAssoc (N : AssocObj) : AssocNerve _⦋0⦌ := ComposableArrows.mk₀ N
  have vLM (X : LMObj) : LMNerve _⦋0⦌ := ComposableArrows.mk₀ X
  have vObjRM_M : RMNerve _⦋0⦌ := ComposableArrows.mk₀ objRM_M
  have vObjTriv1 : TrivNerve _⦋0⦌ := ComposableArrows.mk₀ objTriv1
  have eAssocRho (N : AssocObj) (i : ULift.{u + 2} (Fin N.1.arity)) :
      (Δ[1] : SSet.{u + 2}) ⟶ AssocNerve := nerveEdge (assocRho N i)
  have eLMRho (X : LMObj) (i : ULift.{u + 2} (Fin X.1.1.arity)) :
      (Δ[1] : SSet.{u + 2}) ⟶ LMNerve := nerveEdge (lmRho X i)
  have eμAssoc : (Δ[1] : SSet.{u + 2}) ⟶ AssocNerve := nerveEdge μAssoc
  have eρA : (Δ[1] : SSet.{u + 2}) ⟶ LMNerve := nerveEdge ρA
  have eρM : (Δ[1] : SSet.{u + 2}) ⟶ LMNerve := nerveEdge ρM
  have eμM : (Δ[1] : SSet.{u + 2}) ⟶ LMNerve := nerveEdge μM
  have isPr₀Nerve (pr₀Nerve : LMNerve ⊗ RMNerve ⟶ AssocNerve) : Prop :=
    ∃ Pr₀ : LMObj × RMObj ⥤ AssocObj,
      (∀ X Y, Pr₀.obj (X, Y) = ⟨FinitePointed.obj (prSet X Y).card, PUnit.unit⟩) ∧
      (∀ {X X' : LMObj} {Y Y' : RMObj} (α : LMHom X X') (β : RMHom Y Y'),
        ∃ h₁ : Pr₀.obj (X, Y) = ⟨FinitePointed.obj (prSet X Y).card, PUnit.unit⟩,
        ∃ h₂ : Pr₀.obj (X', Y') = ⟨FinitePointed.obj (prSet X' Y').card, PUnit.unit⟩,
          (eqToHom h₁.symm ≫ Pr₀.map (α, β) ≫ eqToHom h₂).1 = (prMapFun α β, prOrder α β)) ∧
      pr₀Nerve = (nerveProdIso LMObj RMObj).inv ≫ nerveMap Pr₀
  -- Universal coCartesian fibration over \widehat{Cat}_∞ = largeCatInfinity.{u} = catInfinity.{u + 1}
  have twistingMap : largeCatInfinity.{u}.op ⟶ HigherToposTheory.ambientOppositeCatInfinity.{u + 1} :=
    catInfinity.oppositeIso.{u + 1}.hom ≫ ambientObjectwiseOpposite.{u + 1}
  let univCartTotal : SSet.{u + 2} :=
    pullback ambientUniversalProjection.{u + 1}.hom twistingMap
  have univCart : univCartTotal ⟶ largeCatInfinity.{u}.op :=
    pullback.snd ambientUniversalProjection.{u + 1}.hom twistingMap
  let univCocartTotal : SSet.{u + 2} := univCartTotal.op
  have univCocart : univCocartTotal ⟶ largeCatInfinity.{u} :=
    SSet.opFunctor.map univCart ≫ SSet.opFunctorCompOpFunctorIso.hom.app largeCatInfinity.{u}
  have isAssocMonoid (M : AssocNerve ⟶ largeCatInfinity.{u}) : Prop :=
    ∀ N : AssocObj,
      let CN : SSet.{u + 1} := (catInfinityVertex (SSet.const (vAssoc N) ≫ M)).1
      ∀ hsrc : ∀ i : ULift.{u + 1} (Fin N.1.arity),
          (catInfinityEdgeSource (eAssocRho N ⟨i.down⟩ ≫ M)).1 = CN,
        SSet.categoricalEquivalences
          (Pi.lift fun i : ULift.{u + 1} (Fin N.1.arity) ↦
            eqToHom (hsrc i).symm ≫ catInfinityEdgeFunctor (eAssocRho N ⟨i.down⟩ ≫ M))
  have isLMMonoid (M : LMNerve ⟶ largeCatInfinity.{u}) : Prop :=
    ∀ X : LMObj,
      let CX : SSet.{u + 1} := (catInfinityVertex (SSet.const (vLM X) ≫ M)).1
      ∀ hsrc : ∀ i : ULift.{u + 1} (Fin X.1.1.arity),
          (catInfinityEdgeSource (eLMRho X ⟨i.down⟩ ≫ M)).1 = CX,
        SSet.categoricalEquivalences
          (Pi.lift fun i : ULift.{u + 1} (Fin X.1.1.arity) ↦
            eqToHom (hsrc i).symm ≫ catInfinityEdgeFunctor (eLMRho X ⟨i.down⟩ ≫ M))
  have MonAssoc : ((ihom AssocNerve).obj largeCatInfinity.{u}).Subcomplex :=
    HigherToposTheory.fullSubcategory ((ihom AssocNerve).obj largeCatInfinity.{u}) fun v ↦
      isAssocMonoid ((functionSpaceVertexEquiv AssocNerve largeCatInfinity.{u}).symm
        (HomotopyCategory.objEquiv v))
  have CatMod : ((ihom LMNerve).obj largeCatInfinity.{u}).Subcomplex :=
    HigherToposTheory.fullSubcategory ((ihom LMNerve).obj largeCatInfinity.{u}) fun v ↦
      isLMMonoid ((functionSpaceVertexEquiv LMNerve largeCatInfinity.{u}).symm
        (HomotopyCategory.objEquiv v))
  have isInertEdge {X : SSet.{u + 2}} (r : X ⟶ FinitePointed.nerve.{u + 2})
      (e : (Δ[1] : SSet.{u + 2}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u + 2}) (f : M ⟶ N), e ≫ r = nerveEdge f ∧ inert f
  -- Presentable monoidal and left-tensored subcategories Mon^L_Assoc(Pr) and Pr^Mod
  have assocPrObj (M : AssocNerve ⟶ largeCatInfinity.{u}) : Prop :=
    let C : SSet.{u + 1} := (catInfinityVertex (SSet.const (vAssoc objA) ≫ M)).1
    let CAA : SSet.{u + 1} := (catInfinityVertex (SSet.const (vAssoc objAA) ≫ M)).1
    let e1 := eAssocRho objAA ⟨0⟩ ≫ M
    let e2 := eAssocRho objAA ⟨1⟩ ≫ M
    let eμ := eμAssoc ≫ M
    IsPresentableQuasicategory.{u, u + 1} C ∧
    ∀ (h1s : (catInfinityEdgeSource e1).1 = CAA) (h1t : (catInfinityEdgeTarget e1).1 = C)
      (h2s : (catInfinityEdgeSource e2).1 = CAA) (h2t : (catInfinityEdgeTarget e2).1 = C)
      (hμs : (catInfinityEdgeSource eμ).1 = CAA) (hμt : (catInfinityEdgeTarget eμ).1 = C),
      let F1 : CAA ⟶ C := eqToHom h1s.symm ≫ catInfinityEdgeFunctor e1 ≫ eqToHom h1t
      let F2 : CAA ⟶ C := eqToHom h2s.symm ≫ catInfinityEdgeFunctor e2 ≫ eqToHom h2t
      let L : CAA ⟶ C := eqToHom hμs.symm ≫ catInfinityEdgeFunctor eμ ≫ eqToHom hμt
      ∀ TC : C ⊗ C ⟶ C, AreHomotopic (lift F1 F2 ≫ TC) L →
        PreservesSmallColimitsSeparately.{u, u + 1} TC
  have assocPrEdge (e : (Δ[1] : SSet.{u + 2}) ⟶ (MonAssoc : SSet.{u + 2})) : Prop :=
    PreservesSmallColimits.{u, u + 1}
      (catInfinityEdgeFunctor (e ≫ MonAssoc.ι ≫ evalAtVertex (vAssoc objA) largeCatInfinity.{u}))
  have lmPrObj (M : LMNerve ⟶ largeCatInfinity.{u}) : Prop :=
    assocPrObj (iAssocLM ≫ M) ∧
    let C : SSet.{u + 1} := (catInfinityVertex (SSet.const (vLM objLM_A) ≫ M)).1
    let MM : SSet.{u + 1} := (catInfinityVertex (SSet.const (vLM objLM_M) ≫ M)).1
    let CAM : SSet.{u + 1} := (catInfinityVertex (SSet.const (vLM objLM_AM) ≫ M)).1
    let eA := eρA ≫ M
    let eM := eρM ≫ M
    let eμ := eμM ≫ M
    IsPresentableQuasicategory.{u, u + 1} MM ∧
    ∀ (hAs : (catInfinityEdgeSource eA).1 = CAM) (hAt : (catInfinityEdgeTarget eA).1 = C)
      (hMs : (catInfinityEdgeSource eM).1 = CAM) (hMt : (catInfinityEdgeTarget eM).1 = MM)
      (hμs : (catInfinityEdgeSource eμ).1 = CAM) (hμt : (catInfinityEdgeTarget eμ).1 = MM),
      let FA : CAM ⟶ C := eqToHom hAs.symm ≫ catInfinityEdgeFunctor eA ≫ eqToHom hAt
      let FM : CAM ⟶ MM := eqToHom hMs.symm ≫ catInfinityEdgeFunctor eM ≫ eqToHom hMt
      let L : CAM ⟶ MM := eqToHom hμs.symm ≫ catInfinityEdgeFunctor eμ ≫ eqToHom hμt
      ∀ TM : C ⊗ MM ⟶ MM, AreHomotopic (lift FA FM ≫ TM) L →
        PreservesSmallColimitsSeparately.{u, u + 1} TM
  have lmPrEdge (e : (Δ[1] : SSet.{u + 2}) ⟶ (CatMod : SSet.{u + 2})) : Prop :=
    PreservesSmallColimits.{u, u + 1}
      (catInfinityEdgeFunctor (e ≫ CatMod.ι ≫ evalAtVertex (vLM objLM_A) largeCatInfinity.{u})) ∧
    PreservesSmallColimits.{u, u + 1}
      (catInfinityEdgeFunctor (e ≫ CatMod.ι ≫ evalAtVertex (vLM objLM_M) largeCatInfinity.{u}))
  have MonAssocPrL : (MonAssoc : SSet.{u + 2}).Subcomplex :=
    { obj n := { σ |
        (∀ i : ⦋0⦌ ⟶ n.unop,
          assocPrObj ((functionSpaceVertexEquiv AssocNerve largeCatInfinity.{u}).symm
            ((stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ ≫ MonAssoc.ι).app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm 0)))) ∧
        (∀ θ : ⦋1⦌ ⟶ n.unop,
          assocPrEdge (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ)) }
      map {n m} α σ hσ := by
        have hMap (k : SimplexCategory) (β : k ⟶ m.unop) :
            stdSimplex.map β ≫ SSet.yonedaEquiv.symm ((MonAssoc : SSet.{u + 2}).map α σ) =
              stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
          have hα : SSet.yonedaEquiv.symm ((MonAssoc : SSet.{u + 2}).map α σ) =
              stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
            rfl
          rw [hα, ← Category.assoc, ← stdSimplex.map_comp]
        exact ⟨fun i ↦ by simpa only [← Category.assoc, hMap ⦋0⦌ i] using hσ.1 (i ≫ α.unop),
          fun θ ↦ by simpa only [hMap ⦋1⦌ θ] using hσ.2 (θ ≫ α.unop)⟩ }
  have PrMod : (CatMod : SSet.{u + 2}).Subcomplex :=
    { obj n := { σ |
        (∀ i : ⦋0⦌ ⟶ n.unop,
          lmPrObj ((functionSpaceVertexEquiv LMNerve largeCatInfinity.{u}).symm
            ((stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ ≫ CatMod.ι).app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm 0)))) ∧
        (∀ θ : ⦋1⦌ ⟶ n.unop,
          lmPrEdge (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ)) }
      map {n m} α σ hσ := by
        have hMap (k : SimplexCategory) (β : k ⟶ m.unop) :
            stdSimplex.map β ≫ SSet.yonedaEquiv.symm ((CatMod : SSet.{u + 2}).map α σ) =
              stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
          have hα : SSet.yonedaEquiv.symm ((CatMod : SSet.{u + 2}).map α σ) =
              stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
            rfl
          rw [hα, ← Category.assoc, ← stdSimplex.map_comp]
        exact ⟨fun i ↦ by simpa only [← Category.assoc, hMap ⦋0⦌ i] using hσ.1 (i ≫ α.unop),
          fun θ ↦ by simpa only [hMap ⦋1⦌ θ] using hσ.2 (θ ≫ α.unop)⟩ }
  have evAssocPr : AssocNerve ⊗ (MonAssocPrL : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    MonoidalClosed.uncurry (MonAssocPrL.ι ≫ MonAssoc.ι)
  let MonAssocPrTilde : SSet.{u + 2} := pullback univCocart evAssocPr
  have qPr : MonAssocPrTilde ⟶ AssocNerve ⊗ (MonAssocPrL : SSet.{u + 2}) :=
    pullback.snd univCocart evAssocPr
  let XPr : SSet.{u + 2} :=
    pullback ((ihom AssocNerve).map qPr)
      (MonoidalClosed.curry (𝟙 (AssocNerve ⊗ (MonAssocPrL : SSet.{u + 2}))))
  have PrAlg : XPr.Subcomplex :=
    HigherToposTheory.fullSubcategory XPr fun v ↦
      let A : AssocNerve ⟶ MonAssocPrTilde :=
        (functionSpaceVertexEquiv AssocNerve MonAssocPrTilde).symm
          ((pullback.fst ((ihom AssocNerve).map qPr)
            (MonoidalClosed.curry (𝟙 (AssocNerve ⊗ (MonAssocPrL : SSet.{u + 2}))))).app (op ⦋0⦌)
            (HomotopyCategory.objEquiv v))
      ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ AssocNerve,
        isInertEdge assocMap e → IsCocartesianEdge qPr (e ≫ A)
  let φ : (PrAlg : SSet.{u + 2}) ⟶ (MonAssocPrL : SSet.{u + 2}) :=
    PrAlg.ι ≫ pullback.snd ((ihom AssocNerve).map qPr) _
  let CAlg : SSet.{u + 2} := pullback qPr (AssocNerve ◁ φ)
  have qCAlg : CAlg ⟶ AssocNerve ⊗ (PrAlg : SSet.{u + 2}) :=
    pullback.snd qPr (AssocNerve ◁ φ)
  have aUniv : AssocNerve ⊗ (PrAlg : SSet.{u + 2}) ⟶ CAlg :=
    pullback.lift
      (MonoidalClosed.uncurry (PrAlg.ι ≫ pullback.fst ((ihom AssocNerve).map qPr) _))
      (𝟙 (AssocNerve ⊗ (PrAlg : SSet.{u + 2})))
      (by
        apply MonoidalClosed.curry_injective
        rw [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry, Category.id_comp,
          Category.assoc, pullback.condition, ← Category.assoc]
        change φ ≫ MonoidalClosed.curry (𝟙 (AssocNerve ⊗ (MonAssocPrL : SSet.{u + 2}))) =
          MonoidalClosed.curry (AssocNerve ◁ φ)
        rw [← MonoidalClosed.curry_natural_left, Category.comp_id])
  (∃ pr₀Nerve : LMNerve ⊗ RMNerve ⟶ AssocNerve, isPr₀Nerve pr₀Nerve) ∧
  ∀ (pr₀Nerve : LMNerve ⊗ RMNerve ⟶ AssocNerve), isPr₀Nerve pr₀Nerve →
    have pr₀S : RMNerve ⊗ (LMNerve ⊗ (PrAlg : SSet.{u + 2})) ⟶
        AssocNerve ⊗ (PrAlg : SSet.{u + 2}) :=
      lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ pr₀Nerve) (snd _ _ ≫ snd _ _)
    let pr₀AlgS : AssocNerve ⊗ (LMNerve ⊗ (PrAlg : SSet.{u + 2})) ⟶
        AssocNerve ⊗ (PrAlg : SSet.{u + 2}) :=
      (iAssocRM ▷ (LMNerve ⊗ (PrAlg : SSet.{u + 2}))) ≫ pr₀S
    have pr₀TrivS : AssocNerve ⊗ (TrivNerve ⊗ (PrAlg : SSet.{u + 2})) ⟶
        AssocNerve ⊗ (PrAlg : SSet.{u + 2}) :=
      (AssocNerve ◁ (iTrivLM ▷ (PrAlg : SSet.{u + 2}))) ≫ pr₀AlgS
    let RModRaw : SSet.{u + 2} :=
      pullback ((ihom RMNerve).map qCAlg) (MonoidalClosed.curry pr₀S)
    have RModC : RModRaw.Subcomplex :=
      HigherToposTheory.fullSubcategory RModRaw fun v ↦
        let F : RMNerve ⟶ CAlg :=
          (functionSpaceVertexEquiv RMNerve CAlg).symm
            ((pullback.fst ((ihom RMNerve).map qCAlg) (MonoidalClosed.curry pr₀S)).app (op ⦋0⦌)
              (HomotopyCategory.objEquiv v))
        ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ RMNerve,
          isInertEdge rmMap e → IsCocartesianEdge qCAlg (e ≫ F)
    let AlgRaw : SSet.{u + 2} :=
      pullback ((ihom AssocNerve).map qCAlg) (MonoidalClosed.curry pr₀AlgS)
    have AlgCtilde : AlgRaw.Subcomplex :=
      HigherToposTheory.fullSubcategory AlgRaw fun v ↦
        let F : AssocNerve ⟶ CAlg :=
          (functionSpaceVertexEquiv AssocNerve CAlg).symm
            ((pullback.fst ((ihom AssocNerve).map qCAlg) (MonoidalClosed.curry pr₀AlgS)).app (op ⦋0⦌)
              (HomotopyCategory.objEquiv v))
        ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ AssocNerve,
          isInertEdge assocMap e → IsCocartesianEdge qCAlg (e ≫ F)
    have qAlgCtilde : (AlgCtilde : SSet.{u + 2}) ⟶ LMNerve ⊗ (PrAlg : SSet.{u + 2}) :=
      AlgCtilde.ι ≫ pullback.snd ((ihom AssocNerve).map qCAlg) (MonoidalClosed.curry pr₀AlgS)
    let AlgTrivRaw : SSet.{u + 2} :=
      pullback ((ihom AssocNerve).map qCAlg) (MonoidalClosed.curry pr₀TrivS)
    have AlgTriv : AlgTrivRaw.Subcomplex :=
      HigherToposTheory.fullSubcategory AlgTrivRaw fun v ↦
        let F : AssocNerve ⟶ CAlg :=
          (functionSpaceVertexEquiv AssocNerve CAlg).symm
            ((pullback.fst ((ihom AssocNerve).map qCAlg) (MonoidalClosed.curry pr₀TrivS)).app (op ⦋0⦌)
              (HomotopyCategory.objEquiv v))
        ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ AssocNerve,
          isInertEdge assocMap e → IsCocartesianEdge qCAlg (e ≫ F)
    have qAlgTriv : (AlgTriv : SSet.{u + 2}) ⟶ TrivNerve ⊗ (PrAlg : SSet.{u + 2}) :=
      AlgTriv.ι ≫ pullback.snd ((ihom AssocNerve).map qCAlg) (MonoidalClosed.curry pr₀TrivS)
    have restAlgRaw : RModRaw ⟶ AlgRaw :=
      pullback.map ((ihom RMNerve).map qCAlg) (MonoidalClosed.curry pr₀S)
        ((ihom AssocNerve).map qCAlg) (MonoidalClosed.curry pr₀AlgS)
        ((pre iAssocRM).app CAlg) (𝟙 (LMNerve ⊗ (PrAlg : SSet.{u + 2})))
        ((pre iAssocRM).app (AssocNerve ⊗ (PrAlg : SSet.{u + 2})))
        (((pre iAssocRM).naturality qCAlg).symm)
        (by
          rw [Category.id_comp]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre_app,
            MonoidalClosed.uncurry_curry])
    (∃ ψ : (PrMod : SSet.{u + 2}) ⟶ (MonAssocPrL : SSet.{u + 2}),
      ψ ≫ MonAssocPrL.ι ≫ MonAssoc.ι =
        PrMod.ι ≫ CatMod.ι ≫ (pre iAssocLM).app largeCatInfinity.{u}) ∧
    ∀ (ψ : (PrMod : SSet.{u + 2}) ⟶ (MonAssocPrL : SSet.{u + 2})),
      ψ ≫ MonAssocPrL.ι ≫ MonAssoc.ι =
        PrMod.ι ≫ CatMod.ι ≫ (pre iAssocLM).app largeCatInfinity.{u} →
      let isTheta (Θ : (PrAlg : SSet.{u + 2}) ⟶ (PrMod : SSet.{u + 2})) : Prop :=
        Θ ≫ ψ = φ ∧
        ∃ (ATriv : TrivNerve ⊗ (PrAlg : SSet.{u + 2}) ⟶ (AlgTriv : SSet.{u + 2}))
          (Atilde : LMNerve ⊗ (PrAlg : SSet.{u + 2}) ⟶ (AlgCtilde : SSet.{u + 2}))
          (restAlg : (RModC : SSet.{u + 2}) ⟶ (AlgCtilde : SSet.{u + 2})),
          ATriv ≫ qAlgTriv = 𝟙 (TrivNerve ⊗ (PrAlg : SSet.{u + 2})) ∧
          (∀ (s : (PrAlg : SSet.{u + 2}) _⦋0⦌) (e : (Δ[1] : SSet.{u + 2}) ⟶ TrivNerve),
            IsCocartesianEdge qAlgTriv (lift e (SSet.const s) ≫ ATriv)) ∧
          lift (SSet.const vObjTriv1) (𝟙 (PrAlg : SSet.{u + 2})) ≫
            ATriv ≫ AlgTriv.ι ≫ pullback.fst ((ihom AssocNerve).map qCAlg) _ =
            MonoidalClosed.curry aUniv ∧
          Atilde ≫ qAlgCtilde = 𝟙 (LMNerve ⊗ (PrAlg : SSet.{u + 2})) ∧
          (∀ (s : (PrAlg : SSet.{u + 2}) _⦋0⦌) (e : (Δ[1] : SSet.{u + 2}) ⟶ LMNerve),
            IsCocartesianEdge qAlgCtilde (lift e (SSet.const s) ≫ Atilde)) ∧
          (iTrivLM ▷ (PrAlg : SSet.{u + 2})) ≫ Atilde ≫ AlgCtilde.ι ≫
            pullback.fst ((ihom AssocNerve).map qCAlg) _ =
            ATriv ≫ AlgTriv.ι ≫ pullback.fst ((ihom AssocNerve).map qCAlg) _ ∧
          restAlg ≫ AlgCtilde.ι = RModC.ι ≫ restAlgRaw ∧
          let RModA : SSet.{u + 2} := pullback restAlg Atilde
          let qA : RModA ⟶ LMNerve ⊗ (PrAlg : SSet.{u + 2}) := pullback.snd restAlg Atilde
          let evΘ : LMNerve ⊗ (PrAlg : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
            MonoidalClosed.uncurry (Θ ≫ PrMod.ι ≫ CatMod.ι)
          let EΘ : SSet.{u + 2} := pullback univCocart evΘ
          let pΘ : EΘ ⟶ LMNerve ⊗ (PrAlg : SSet.{u + 2}) := pullback.snd univCocart evΘ
          let evAssoc : pullback qA (iAssocLM ▷ (PrAlg : SSet.{u + 2})) ⟶ CAlg :=
            pullback.fst qA (iAssocLM ▷ (PrAlg : SSet.{u + 2})) ≫
              pullback.fst restAlg Atilde ≫ RModC.ι ≫
              pullback.fst ((ihom RMNerve).map qCAlg) _ ≫
              evalAtVertex vObjRM_M CAlg
          ∃ (e : RModA ⟶ EΘ) (eAssoc : pullback qA (iAssocLM ▷ (PrAlg : SSet.{u + 2})) ⟶ CAlg),
            e ≫ pΘ = qA ∧
            (∀ α : (Δ[1] : SSet.{u + 2}) ⟶ RModA,
              IsCocartesianEdge qA α → IsCocartesianEdge pΘ (α ≫ e)) ∧
            SSet.categoricalEquivalences e ∧
            eAssoc ≫ qCAlg = pullback.snd qA (iAssocLM ▷ (PrAlg : SSet.{u + 2})) ∧
            eAssoc ≫ pullback.fst qPr (AssocNerve ◁ φ) ≫ pullback.fst univCocart evAssocPr =
              pullback.fst qA (iAssocLM ▷ (PrAlg : SSet.{u + 2})) ≫
                e ≫ pullback.fst univCocart evΘ ∧
            AreHomotopic eAssoc evAssoc
      (∃ Θ : (PrAlg : SSet.{u + 2}) ⟶ (PrMod : SSet.{u + 2}), isTheta Θ) ∧
      ∀ Θ : (PrAlg : SSet.{u + 2}) ⟶ (PrMod : SSet.{u + 2}),
        isTheta Θ →
        (∃ x₀ : (PrAlg : SSet.{u + 2}) _⦋0⦌, IsInitial (PrAlg : SSet.{u + 2}) x₀) ∧
        ∀ x₀ : (PrAlg : SSet.{u + 2}) _⦋0⦌, IsInitial (PrAlg : SSet.{u + 2}) x₀ →
          let px₀ : (Δ[0] : SSet.{u + 2}) ⟶ (PrAlg : SSet.{u + 2}) := SSet.const x₀
          let θ : simplicialUndercategory px₀ ⟶ (PrAlg : SSet.{u + 2}) :=
            simplicialUndercategoryProjection px₀
          let Θunder : simplicialUndercategory px₀ ⟶ simplicialUndercategory (px₀ ≫ Θ) :=
            simplicialUndercategoryPostcomp px₀ Θ
          (∃ s : (PrAlg : SSet.{u + 2}) ⟶ simplicialUndercategory px₀, s ≫ θ = 𝟙 _) ∧
          ∀ s : (PrAlg : SSet.{u + 2}) ⟶ simplicialUndercategory px₀,
            s ≫ θ = 𝟙 _ →
            IsFullyFaithful (s ≫ Θunder) ∧
            ∃ R : simplicialUndercategory (px₀ ≫ Θ) ⟶ (PrAlg : SSet.{u + 2}),
              IsQuasicategoryLeftAdjoint (s ≫ Θunder) R

end HASpec
