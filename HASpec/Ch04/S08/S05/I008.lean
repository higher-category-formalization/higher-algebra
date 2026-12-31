module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AdjunctionUnitTransformation AreHomotopic IsCocartesianEdge
  IsCocartesianFibration IsColimitDiagram IsEquivalenceEdge IsQuasicategoryLeftAdjoint
  evalAtVertex fullSubcategory nerveEdge nerveProdIso overMappingSpace
  overMappingSpaceVertexEquiv simplicialRightCone simplicialRightConeDiagram)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 4.8.5.8 (September 2017, pp. 747–748). Let `C` be a monoidal
∞-category admitting geometric realizations of simplicial objects (`N(Δ)op`-indexed colimits)
whose tensor product `C × C → C` preserves geometric realizations. Let `M` be an ∞-category
left-tensored over `C` and let `M₀ ∈ M` be an object. Then there exists an algebra object
`A ∈ Alg(C)` and an equivalence `RMod_A(C) ≃ M` of ∞-categories left-tensored over `C` carrying
`A` to `M₀` if and only if:
1. `M` admits geometric realizations of simplicial objects;
2. the action map `C × M → M` preserves geometric realizations of simplicial objects;
3. the functor `F : C → M` given by `F(c) = c ⊗ M₀` admits a right adjoint `G : M → C`;
4. `G` preserves geometric realizations of simplicial objects;
5. `G` is conservative;
6. for every `N ∈ M` and `c ∈ C`, the canonical map
   `F(c ⊗ G(N)) ≃ (c ⊗ G(N)) ⊗ M₀ ≃ c ⊗ (G(N) ⊗ M₀) = c ⊗ F(G(N)) → c ⊗ N`
   is adjoint to an equivalence `c ⊗ G(N) → G(c ⊗ N)` in `C`.

The left action of `C` on `M` is exhibited by a coCartesian fibration of ∞-operads
`p : Mten ⟶ LMNerve` (Definition 4.2.1.19), with `Cten = pullback p iAssocLM` the underlying
monoidal ∞-category over `AssocNerve`. The left `C`-tensored ∞-category `RMod_A(C)⊗ ⟶ LMNerve`
is formed via Construction 4.3.2.1 (`Pr₀ : LM⊗ × RM⊗ → BM⊗ → Assoc⊗`), Construction 4.3.2.2,
and Construction 4.8.3.21, with the algebra family `Ã : LMNerve → Alg(C̃_a)` pulled back along
the functor `r : LM⊗ → Triv⊗` (`(⟨m⟩, S) ↦ S_*`) and the canonical natural isomorphism
`Pr₀(v_X, id)` so that `Ã` is uniquely determined up to contractible choice with no monodromy.

In clause (6), the associator `(c ⊗ G(N)) ⊗ M₀ ≃ c ⊗ (G(N) ⊗ M₀)` in `hM` is uniquely pinned
down by coCartesian lifts over `μ₁₂ ≫ μ = μ₃ = μ₂₃ ≫ μ` in `LM⊗` compatible with the chosen
tensor and action homotopies, the counit `ε_N : F(G(N)) → N` in `hM` is uniquely pinned down
by the adjunction triangle identity for `u : 𝟙 C → F ≫ G`, and the adjoint map
`c ⊗ G(N) → G(c ⊗ N)` in `hC` is `u_{c ⊗ G(N)} ≫ G(α ≫ (c ⊗ ε_N))`. -/
def rightModulesRecognition : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ x.bind fun a ↦ if a = i then some ⟨0⟩ else none, rfl⟩
  let isFiberwiseOrder {M N : FinitePointed.{u}} (α : M ⟶ N)
      (le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop) : Prop :=
    (∀ a b, le a b → ∃ j, α.toFun (some a) = some j ∧ α.toFun (some b) = some j) ∧
    (∀ a j, α.toFun (some a) = some j → le a a) ∧
    (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b → le b a → a = b) ∧
    ∀ a b j, α.toFun (some a) = some j → α.toFun (some b) = some j → le a b ∨ le b a
  let AssocObj : Type u := Σ _N : FinitePointed.{u}, PUnit.{u + 1}
  let AssocHom (A B : AssocObj) : Type u :=
    { f : (A.1 ⟶ B.1) × (ULift.{u} (Fin A.1.arity) → ULift.{u} (Fin A.1.arity) → Prop) //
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
  let LMObj : Type u := Σ N : AssocObj, Fin N.1.arity → Bool
  let isLMHom {A B : LMObj} (f : AssocHom A.1 B.1) : Prop :=
    (∀ a : ULift.{u} (Fin A.1.1.arity), A.2 a.down = true →
      ∀ j, f.1.1.toFun (some a) = some j → B.2 j.down = true) ∧
    ∀ j : ULift.{u} (Fin B.1.1.arity), B.2 j.down = true →
      (∃! a, f.1.1.toFun (some a) = some j ∧ A.2 a.down = true) ∧
      ∀ a b, f.1.1.toFun (some a) = some j → f.1.1.toFun (some b) = some j →
        A.2 b.down = true → f.1.2 a b
  let LMHom (A B : LMObj) : Type u := { f : AssocHom A.1 B.1 // isLMHom f }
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
  let RMObj : Type u := Σ N : AssocObj, Fin N.1.arity → Fin 2
  let isRMHom {A B : RMObj} (f : AssocHom A.1 B.1) : Prop :=
    (∀ a : ULift.{u} (Fin A.1.1.arity), A.2 a.down = 1 →
      ∀ j, f.1.1.toFun (some a) = some j → B.2 j.down = 1) ∧
    ∀ j : ULift.{u} (Fin B.1.1.arity), B.2 j.down = 1 →
      (∃! a, f.1.1.toFun (some a) = some j ∧ A.2 a.down = 1) ∧
      ∀ a b, f.1.1.toFun (some a) = some j → f.1.1.toFun (some b) = some j →
        A.2 a.down = 1 → f.1.2 a b
  let RMHom (A B : RMObj) : Type u := { f : AssocHom A.1 B.1 // isRMHom f }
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
  let TrivObj : Type u := Σ _N : FinitePointed.{u}, ULift.{u} Unit
  let TrivHom (A B : TrivObj) : Type u := { f : A.1 ⟶ B.1 // inert f }
  ∃ (hTrivId : ∀ A : TrivObj, inert (𝟙 A.1))
    (hTrivComp : ∀ {A B C : TrivObj} (f : TrivHom A B) (g : TrivHom B C), inert (f.1 ≫ g.1)),
  letI trivCat : SmallCategory TrivObj :=
    { Hom := TrivHom
      id := fun A ↦ ⟨𝟙 A.1, hTrivId A⟩
      comp := fun f g ↦ ⟨f.1 ≫ g.1, hTrivComp f g⟩
      id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
      comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let AssocNerve : SSet.{u} := nerve AssocObj
  let LMNerve : SSet.{u} := nerve LMObj
  let RMNerve : SSet.{u} := nerve RMObj
  let TrivNerve : SSet.{u} := nerve TrivObj
  let assocMap : AssocNerve ⟶ FinitePointed.nerve.{u} :=
    nerveMap ({ obj := fun A ↦ A.1, map := fun f ↦ f.1.1,
                map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl } : AssocObj ⥤ FinitePointed.{u})
  let lmMap : LMNerve ⟶ FinitePointed.nerve.{u} :=
    nerveMap ({ obj := fun A ↦ A.1.1, map := fun f ↦ f.1.1.1,
                map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl } : LMObj ⥤ FinitePointed.{u})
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
  let uRM : RMNerve ⟶ AssocNerve :=
    nerveMap ({ obj := fun A ↦ A.1, map := fun f ↦ f.1,
                map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl } : RMObj ⥤ AssocObj)
  -- Construction 4.3.2.1: Pr₀ : LM⊗ × RM⊗ ⟶ Assoc⊗
  let prSet (X : LMObj) (Y : RMObj) : Finset (Fin (X.1.1.arity * Y.1.1.arity)) :=
    Finset.univ.filter fun p ↦
      let ij := finProdFinEquiv.symm p
      X.2 ij.1 || decide (Y.2 ij.2 = 1)
  let prIso (X : LMObj) (Y : RMObj) :
      Fin (prSet X Y).card ≃o (prSet X Y) :=
    (prSet X Y).orderIsoOfFin rfl
  let prPair (X : LMObj) (Y : RMObj) (k : ULift.{u} (Fin (prSet X Y).card)) :
      Fin X.1.1.arity × Fin Y.1.1.arity :=
    finProdFinEquiv.symm (prIso X Y k.down).1
  ∃ (hPrMem : ∀ {X X' : LMObj} {Y Y' : RMObj} (α : LMHom X X') (β : RMHom Y Y')
      (k : ULift.{u} (Fin (prSet X Y).card))
      (i' : ULift.{u} (Fin X'.1.1.arity)) (j' : ULift.{u} (Fin Y'.1.1.arity)),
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
      (k₁ k₂ : ULift.{u} (Fin (prSet X Y).card)) : Prop :=
    let p₁ := prPair X Y k₁
    let p₂ := prPair X Y k₂
    ∃ i' j',
      α.1.1.1.toFun (some ⟨p₁.1⟩) = some i' ∧ β.1.1.1.toFun (some ⟨p₁.2⟩) = some j' ∧
      α.1.1.1.toFun (some ⟨p₂.1⟩) = some i' ∧ β.1.1.1.toFun (some ⟨p₂.2⟩) = some j' ∧
      ((Y.2 p₁.2 = 1 ∧ Y.2 p₂.2 = 1 ∧ p₁.2 = p₂.2 ∧ α.1.1.2 ⟨p₁.1⟩ ⟨p₂.1⟩) ∨
       (X.2 p₁.1 = true ∧ X.2 p₂.1 = true ∧ p₁.1 = p₂.1 ∧ β.1.1.2 ⟨p₁.2⟩ ⟨p₂.2⟩) ∨
       (Y.2 p₁.2 = 1 ∧ X.2 p₂.1 = true))
  -- Quantify over any nerve map pr₀Nerve : RM⊗ × LM⊗ ⟶ Assoc⊗ realizing Construction 4.3.2.1
  let isPr₀Nerve (pr₀Nerve : RMNerve ⊗ LMNerve ⟶ AssocNerve) : Prop :=
    ∃ Pr₀ : LMObj × RMObj ⥤ AssocObj,
      (∀ X Y, Pr₀.obj (X, Y) = ⟨FinitePointed.obj (prSet X Y).card, PUnit.unit⟩) ∧
      (∀ {X X' : LMObj} {Y Y' : RMObj} (α : LMHom X X') (β : RMHom Y Y'),
        ∃ h₁ : Pr₀.obj (X, Y) = ⟨FinitePointed.obj (prSet X Y).card, PUnit.unit⟩,
        ∃ h₂ : Pr₀.obj (X', Y') = ⟨FinitePointed.obj (prSet X' Y').card, PUnit.unit⟩,
          (eqToHom h₁.symm ≫ Pr₀.map (α, β) ≫ eqToHom h₂).1 = (prMapFun α β, prOrder α β)) ∧
      pr₀Nerve = lift (snd RMNerve LMNerve) (fst RMNerve LMNerve) ≫
        (nerveProdIso LMObj RMObj).inv ≫ nerveMap Pr₀
  -- Functor iTrivLM : TrivObj ⥤ LMObj (HA p. 543)
  let iTrivLM : TrivNerve ⟶ LMNerve :=
    nerveMap ({ obj := iTrivObj
                map := fun f ↦ iTrivMap f
                map_id := hTrivMapId
                map_comp := fun f g ↦ hTrivMapComp f g } : TrivObj ⥤ LMObj)
  let objA : LMObj := ⟨⟨FinitePointed.obj 1, PUnit.unit⟩, fun _ ↦ false⟩
  let objM : LMObj := ⟨⟨FinitePointed.obj 1, PUnit.unit⟩, fun _ ↦ true⟩
  let objAA : LMObj := ⟨⟨FinitePointed.obj 2, PUnit.unit⟩, fun _ ↦ false⟩
  let objAM : LMObj := ⟨⟨FinitePointed.obj 2, PUnit.unit⟩, fun i ↦ decide (i.val = 1)⟩
  let objAAM : LMObj := ⟨⟨FinitePointed.obj 3, PUnit.unit⟩, fun i ↦ decide (i.val = 2)⟩
  let f21_0 : FinitePointed.obj 2 ⟶ FinitePointed.obj 1 := ρ (FinitePointed.obj 2) ⟨0⟩
  let f21_1 : FinitePointed.obj 2 ⟶ FinitePointed.obj 1 := ρ (FinitePointed.obj 2) ⟨1⟩
  let f21_μ : FinitePointed.obj 2 ⟶ FinitePointed.obj 1 := ⟨Option.map (fun _ ↦ ⟨0⟩), rfl⟩
  let f32_μ12 : FinitePointed.obj 3 ⟶ FinitePointed.obj 2 :=
    ⟨fun x ↦ x.bind fun a ↦ if a.down.val ≤ 1 then some ⟨0⟩ else some ⟨1⟩, rfl⟩
  let f32_μ23 : FinitePointed.obj 3 ⟶ FinitePointed.obj 2 :=
    ⟨fun x ↦ x.bind fun a ↦ if a.down.val = 0 then some ⟨0⟩ else some ⟨1⟩, rfl⟩
  let f32_ρ12 : FinitePointed.obj 3 ⟶ FinitePointed.obj 2 :=
    ⟨fun x ↦ x.bind fun a ↦ if h : a.down.val ≤ 1 then
      some ⟨⟨a.down.val, by dsimp [FinitePointed.obj]; omega⟩⟩ else none, rfl⟩
  let f32_ρ23 : FinitePointed.obj 3 ⟶ FinitePointed.obj 2 :=
    ⟨fun x ↦ x.bind fun a ↦ if h : 1 ≤ a.down.val then
      some ⟨⟨a.down.val - 1, by dsimp [FinitePointed.obj]; have := a.down.isLt; dsimp [FinitePointed.obj] at this; omega⟩⟩ else none, rfl⟩
  let le0 : ULift.{u} (Fin 2) → ULift.{u} (Fin 2) → Prop := fun a b ↦ a = ⟨0⟩ ∧ b = ⟨0⟩
  let le1 : ULift.{u} (Fin 2) → ULift.{u} (Fin 2) → Prop := fun a b ↦ a = ⟨1⟩ ∧ b = ⟨1⟩
  let leμ : ULift.{u} (Fin 2) → ULift.{u} (Fin 2) → Prop := fun a b ↦ a.down.val ≤ b.down.val
  let leμ12 : ULift.{u} (Fin 3) → ULift.{u} (Fin 3) → Prop :=
    fun a b ↦ (a.down.val ≤ 1 ∧ b.down.val ≤ 1 ∧ a.down.val ≤ b.down.val) ∨
      (a.down.val = 2 ∧ b.down.val = 2)
  let leμ23 : ULift.{u} (Fin 3) → ULift.{u} (Fin 3) → Prop :=
    fun a b ↦ (a.down.val = 0 ∧ b.down.val = 0) ∨
      (1 ≤ a.down.val ∧ 1 ≤ b.down.val ∧ a.down.val ≤ b.down.val)
  let leρ12 : ULift.{u} (Fin 3) → ULift.{u} (Fin 3) → Prop := fun a b ↦ a = b ∧ a.down.val ≤ 1
  let leρ23 : ULift.{u} (Fin 3) → ULift.{u} (Fin 3) → Prop := fun a b ↦ a = b ∧ 1 ≤ a.down.val
  ∃ (hOrd0 : isFiberwiseOrder f21_0 le0)
    (hOrd1 : isFiberwiseOrder f21_1 le1)
    (hOrdμ : isFiberwiseOrder f21_μ leμ)
    (hOrdμ12 : isFiberwiseOrder f32_μ12 leμ12)
    (hOrdμ23 : isFiberwiseOrder f32_μ23 leμ23)
    (hOrdρ12 : isFiberwiseOrder f32_ρ12 leρ12)
    (hOrdρ23 : isFiberwiseOrder f32_ρ23 leρ23),
  let a0 : AssocHom objAA.1 objA.1 := ⟨(f21_0, le0), hOrd0⟩
  let a1 : AssocHom objAA.1 objA.1 := ⟨(f21_1, le1), hOrd1⟩
  let aμ : AssocHom objAA.1 objA.1 := ⟨(f21_μ, leμ), hOrdμ⟩
  let aμ12 : AssocHom objAAM.1 objAM.1 := ⟨(f32_μ12, leμ12), hOrdμ12⟩
  let aμ23 : AssocHom objAAM.1 objAM.1 := ⟨(f32_μ23, leμ23), hOrdμ23⟩
  let aρ12 : AssocHom objAAM.1 objAA.1 := ⟨(f32_ρ12, leρ12), hOrdρ12⟩
  let aρ23 : AssocHom objAAM.1 objAM.1 := ⟨(f32_ρ23, leρ23), hOrdρ23⟩
  ∃ (hρAA₁ : isLMHom (A := objAA) (B := objA) a0)
    (hρAA₂ : isLMHom (A := objAA) (B := objA) a1)
    (hμC : isLMHom (A := objAA) (B := objA) aμ)
    (hρA : isLMHom (A := objAM) (B := objA) a0)
    (hρM : isLMHom (A := objAM) (B := objM) a1)
    (hμM : isLMHom (A := objAM) (B := objM) aμ)
    (hμ₁₂ : isLMHom (A := objAAM) (B := objAM) aμ12)
    (hμ₂₃ : isLMHom (A := objAAM) (B := objAM) aμ23)
    (hρ₁₂ : isLMHom (A := objAAM) (B := objAA) aρ12)
    (hρ₂₃ : isLMHom (A := objAAM) (B := objAM) aρ23),
  let ρAA₁ : LMHom objAA objA := ⟨a0, hρAA₁⟩
  let ρAA₂ : LMHom objAA objA := ⟨a1, hρAA₂⟩
  let μC : LMHom objAA objA := ⟨aμ, hμC⟩
  let ρA : LMHom objAM objA := ⟨a0, hρA⟩
  let ρM : LMHom objAM objM := ⟨a1, hρM⟩
  let μM : LMHom objAM objM := ⟨aμ, hμM⟩
  let μ₁₂ : LMHom objAAM objAM := ⟨aμ12, hμ₁₂⟩
  let μ₂₃ : LMHom objAAM objAM := ⟨aμ23, hμ₂₃⟩
  let ρ₁₂ : LMHom objAAM objAA := ⟨aρ12, hρ₁₂⟩
  let ρ₂₃ : LMHom objAAM objAM := ⟨aρ23, hρ₂₃⟩
  have vObjA : LMNerve _⦋0⦌ := ComposableArrows.mk₀ objA
  have vObjM : LMNerve _⦋0⦌ := ComposableArrows.mk₀ objM
  have vObjAA : LMNerve _⦋0⦌ := ComposableArrows.mk₀ objAA
  have vObjAM : LMNerve _⦋0⦌ := ComposableArrows.mk₀ objAM
  have vObjAAM : LMNerve _⦋0⦌ := ComposableArrows.mk₀ objAAM
  have vObjRM_M : RMNerve _⦋0⦌ :=
    ComposableArrows.mk₀ (⟨⟨FinitePointed.obj 1, PUnit.unit⟩, fun _ ↦ 1⟩ : RMObj)
  have vObjTriv1 : TrivNerve _⦋0⦌ :=
    ComposableArrows.mk₀ (⟨FinitePointed.obj 1, ⟨()⟩⟩ : TrivObj)
  have eρAA₁ : (Δ[1] : SSet.{u}) ⟶ LMNerve := nerveEdge ρAA₁
  have eρAA₂ : (Δ[1] : SSet.{u}) ⟶ LMNerve := nerveEdge ρAA₂
  have eμC : (Δ[1] : SSet.{u}) ⟶ LMNerve := nerveEdge μC
  have eρA : (Δ[1] : SSet.{u}) ⟶ LMNerve := nerveEdge ρA
  have eρM : (Δ[1] : SSet.{u}) ⟶ LMNerve := nerveEdge ρM
  have eμM : (Δ[1] : SSet.{u}) ⟶ LMNerve := nerveEdge μM
  have eμ₁₂ : (Δ[1] : SSet.{u}) ⟶ LMNerve := nerveEdge μ₁₂
  have eμ₂₃ : (Δ[1] : SSet.{u}) ⟶ LMNerve := nerveEdge μ₂₃
  have eρ₁₂ : (Δ[1] : SSet.{u}) ⟶ LMNerve := nerveEdge ρ₁₂
  have eρ₂₃ : (Δ[1] : SSet.{u}) ⟶ LMNerve := nerveEdge ρ₂₃
  have isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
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
  have inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  have isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  have isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (Fun α p).Subcomplex :=
    HigherToposTheory.fullSubcategory (Fun α p) fun F ↦
      isOperadMap (α ≫ r) (p ≫ r) (map (HomotopyCategory.objEquiv F))
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  have induced {X S : SSet.{u}} (p : X ⟶ S) {T T' : S _⦋0⦌} (g : (Δ[1] : SSet.{u}) ⟶ S)
      (F : fiber p T ⟶ fiber p T') : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p T ∧ ι₁ ≫ H = F ≫ inc p T' ∧
      H ≫ p = snd _ _ ≫ g ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  have Δop : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)
  have AdmitsGeomReal (D : SSet.{u}) : Prop :=
    ∀ d : Δop ⟶ D, ∃ c : simplicialRightCone Δop ⟶ D,
      simplicialRightConeDiagram.app Δop ≫ c = d ∧ IsColimitDiagram c
  have PreservesGeomReal {D D' : SSet.{u}} (H : D ⟶ D') : Prop :=
    ∀ c : simplicialRightCone Δop ⟶ D, IsColimitDiagram c → IsColimitDiagram (c ≫ H)
  have IsConservative {D D' : SSet.{u}} (H : D ⟶ D') : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ D, IsEquivalenceEdge (e ≫ H) → IsEquivalenceEdge e
  (∃ pr₀Nerve : RMNerve ⊗ LMNerve ⟶ AssocNerve, isPr₀Nerve pr₀Nerve) ∧
  ∀ (pr₀Nerve : RMNerve ⊗ LMNerve ⟶ AssocNerve), isPr₀Nerve pr₀Nerve →
    let pr₀AlgNerve : AssocNerve ⊗ LMNerve ⟶ AssocNerve :=
      (iAssocRM ▷ LMNerve) ≫ pr₀Nerve
    let pr₀TrivNerve : AssocNerve ⊗ TrivNerve ⟶ AssocNerve :=
      (AssocNerve ◁ iTrivLM) ≫ pr₀AlgNerve
    ∀ (Mten : SSet.{u}) [Mten.Quasicategory] (p : Mten ⟶ LMNerve),
      isOperadCocartesianFibration lmMap p →
      let Cten : SSet.{u} := pullback p iAssocLM
      let pC : Cten ⟶ AssocNerve := pullback.snd p iAssocLM
      let C : SSet.{u} := fiber p vObjA
      let M : SSet.{u} := fiber p vObjM
      ∀ [C.Quasicategory] [M.Quasicategory],
      let AA : SSet.{u} := fiber p vObjAA
      let AM : SSet.{u} := fiber p vObjAM
      let isTensor (TC : C ⊗ C ⟶ C) : Prop :=
        ∃ (F₁ F₂ L : AA ⟶ C),
          induced p eρAA₁ F₁ ∧ induced p eρAA₂ F₂ ∧
          induced p eμC L ∧ AreHomotopic (lift F₁ F₂ ≫ TC) L
      let isAction (TM : C ⊗ M ⟶ M) : Prop :=
        ∃ (Fa : AM ⟶ C) (Fm L : AM ⟶ M),
          induced p eρA Fa ∧ induced p eρM Fm ∧
          induced p eμM L ∧ AreHomotopic (lift Fa Fm ≫ TM) L
      AdmitsGeomReal C →
      (∀ TC : C ⊗ C ⟶ C, isTensor TC → PreservesGeomReal TC) →
      ∀ M₀ : M _⦋0⦌,
        -- Construction 4.3.2.2 & 4.8.3.21: RMod(C)⊗ → LM⊗ and Alg(C̃_a) → LM⊗
        let RModRaw : SSet.{u} :=
          pullback ((ihom RMNerve).map pC) (MonoidalClosed.curry pr₀Nerve)
        have RModCten : RModRaw.Subcomplex :=
          HigherToposTheory.fullSubcategory RModRaw fun v ↦
            let F : RMNerve ⟶ Cten :=
              (functionSpaceVertexEquiv RMNerve Cten).symm
                ((pullback.fst ((ihom RMNerve).map pC) (MonoidalClosed.curry pr₀Nerve)).app (op ⦋0⦌)
                  (HomotopyCategory.objEquiv v))
            ∀ e : (Δ[1] : SSet.{u}) ⟶ RMNerve,
              inertEdge (uRM ≫ assocMap) e → inertEdge (pC ≫ assocMap) (e ≫ F)
        have qRMod : (RModCten : SSet.{u}) ⟶ LMNerve :=
          RModCten.ι ≫ pullback.snd ((ihom RMNerve).map pC) (MonoidalClosed.curry pr₀Nerve)
        let AlgRaw : SSet.{u} :=
          pullback ((ihom AssocNerve).map pC) (MonoidalClosed.curry pr₀AlgNerve)
        have AlgCtilde : AlgRaw.Subcomplex :=
          HigherToposTheory.fullSubcategory AlgRaw fun v ↦
            let F : AssocNerve ⟶ Cten :=
              (functionSpaceVertexEquiv AssocNerve Cten).symm
                ((pullback.fst ((ihom AssocNerve).map pC) (MonoidalClosed.curry pr₀AlgNerve)).app (op ⦋0⦌)
                  (HomotopyCategory.objEquiv v))
            ∀ e : (Δ[1] : SSet.{u}) ⟶ AssocNerve,
              inertEdge assocMap e → inertEdge (pC ≫ assocMap) (e ≫ F)
        have qAlgCtilde : (AlgCtilde : SSet.{u}) ⟶ LMNerve :=
          AlgCtilde.ι ≫ pullback.snd ((ihom AssocNerve).map pC) (MonoidalClosed.curry pr₀AlgNerve)
        let AlgTrivRaw : SSet.{u} :=
          pullback ((ihom AssocNerve).map pC) (MonoidalClosed.curry pr₀TrivNerve)
        have AlgTriv : AlgTrivRaw.Subcomplex :=
          HigherToposTheory.fullSubcategory AlgTrivRaw fun v ↦
            let F : AssocNerve ⟶ Cten :=
              (functionSpaceVertexEquiv AssocNerve Cten).symm
                ((pullback.fst ((ihom AssocNerve).map pC) (MonoidalClosed.curry pr₀TrivNerve)).app (op ⦋0⦌)
                  (HomotopyCategory.objEquiv v))
            ∀ e : (Δ[1] : SSet.{u}) ⟶ AssocNerve,
              inertEdge assocMap e → inertEdge (pC ≫ assocMap) (e ≫ F)
        have qAlgTriv : (AlgTriv : SSet.{u}) ⟶ TrivNerve :=
          AlgTriv.ι ≫ pullback.snd ((ihom AssocNerve).map pC) (MonoidalClosed.curry pr₀TrivNerve)
        have AlgC := AlgOver assocMap (𝟙 AssocNerve) pC
        have restAlgRaw : RModRaw ⟶ AlgRaw :=
          pullback.map ((ihom RMNerve).map pC) (MonoidalClosed.curry pr₀Nerve)
            ((ihom AssocNerve).map pC) (MonoidalClosed.curry pr₀AlgNerve)
            ((pre iAssocRM).app Cten) (𝟙 LMNerve) ((pre iAssocRM).app AssocNerve)
            (((pre iAssocRM).naturality pC).symm)
            (by
              rw [Category.id_comp]
              apply MonoidalClosed.uncurry_injective
              rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre_app,
                MonoidalClosed.uncurry_curry])
        -- LHS: ∃ A ∈ Alg(C) and a C-linear equivalence RMod_A(C)⊗ ≃ M⊗ carrying A to M₀
        let LHS : Prop :=
          ∃ (A : (AlgC : SSet.{u}) _⦋0⦌)
            (ATriv : TrivNerve ⟶ (AlgTriv : SSet.{u}))
            (Atilde : LMNerve ⟶ (AlgCtilde : SSet.{u}))
            (restAlg : (RModCten : SSet.{u}) ⟶ (AlgCtilde : SSet.{u})),
            ATriv ≫ qAlgTriv = 𝟙 TrivNerve ∧
            (∀ e : (Δ[1] : SSet.{u}) ⟶ TrivNerve, IsCocartesianEdge qAlgTriv (e ≫ ATriv)) ∧
            (functionSpaceVertexEquiv AssocNerve Cten).symm
              ((ATriv ≫ AlgTriv.ι ≫ pullback.fst _ _).app (op ⦋0⦌) vObjTriv1) = map A.1 ∧
            Atilde ≫ qAlgCtilde = 𝟙 LMNerve ∧
            (∀ e : (Δ[1] : SSet.{u}) ⟶ LMNerve, IsCocartesianEdge qAlgCtilde (e ≫ Atilde)) ∧
            iTrivLM ≫ Atilde ≫ AlgCtilde.ι ≫ pullback.fst _ _ =
              ATriv ≫ AlgTriv.ι ≫ pullback.fst _ _ ∧
            restAlg ≫ AlgCtilde.ι = RModCten.ι ≫ restAlgRaw ∧
            let RModAten : SSet.{u} := pullback restAlg Atilde
            let qA : RModAten ⟶ LMNerve := pullback.snd restAlg Atilde
            ∃ (U : RModAten ⟶ Mten)
              (evAssoc : pullback qA iAssocLM ⟶ Cten)
              (sA : RModAten _⦋0⦌)
              (hU : U ≫ p = qA),
              (∀ e : (Δ[1] : SSet.{u}) ⟶ RModAten,
                IsCocartesianEdge qA e → IsCocartesianEdge p (e ≫ U)) ∧
              SSet.categoricalEquivalences U ∧
              evAssoc ≫ pC = pullback.snd qA iAssocLM ∧
              evAssoc = pullback.fst qA iAssocLM ≫ pullback.fst restAlg Atilde ≫
                RModCten.ι ≫ pullback.fst _ _ ≫ evalAtVertex vObjRM_M Cten ∧
              AreHomotopic
                (pullback.map qA iAssocLM p iAssocLM U (𝟙 AssocNerve) (𝟙 LMNerve)
                  (by simp [hU]) (by simp))
                evAssoc ∧
              qA.app (op ⦋0⦌) sA = vObjM ∧
              (functionSpaceVertexEquiv RMNerve Cten).symm
                ((pullback.fst restAlg Atilde ≫ RModCten.ι ≫ pullback.fst _ _).app (op ⦋0⦌) sA) =
                uRM ≫ map A.1 ∧
              ∃ e : (Δ[1] : SSet.{u}) ⟶ M,
                IsEquivalenceEdge e ∧
                (e ≫ inc p vObjM).app (op ⦋0⦌)
                  (SSet.stdSimplex.obj₀Equiv.symm 0) = U.app (op ⦋0⦌) sA ∧
                e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = M₀
        -- RHS: conditions (1) through (6)
        let RHS : Prop :=
          AdmitsGeomReal M ∧
          (∀ TM : C ⊗ M ⟶ M, isAction TM → PreservesGeomReal TM) ∧
          ∀ (TC : C ⊗ C ⟶ C) (TM : C ⊗ M ⟶ M),
            isTensor TC → isAction TM →
            let F : C ⟶ M := lift (𝟙 C) (SSet.const M₀) ≫ TM
            ∃ (G : M ⟶ C) (u : AdjunctionUnitTransformation F G),
              u.IsUnit ∧
              IsQuasicategoryLeftAdjoint F G ∧
              PreservesGeomReal G ∧
              IsConservative G ∧
              -- Condition (6): canonical mate C ⊗ G(N) → G(C ⊗ N) is an equivalence
              ∀ (HC HFC₁ HFC₂ : AA ⊗ Δ[1] ⟶ Mten) (HM HFA HFM : AM ⊗ Δ[1] ⟶ Mten)
                (FC₁ FC₂ : AA ⟶ C) (FA : AM ⟶ C) (FM : AM ⟶ M),
                ι₀ ≫ HFC₁ = inc p vObjAA →
                ι₁ ≫ HFC₁ = FC₁ ≫ inc p vObjA →
                HFC₁ ≫ p = snd _ _ ≫ eρAA₁ →
                (∀ x : AA _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ HFC₁)) →
                ι₀ ≫ HFC₂ = inc p vObjAA →
                ι₁ ≫ HFC₂ = FC₂ ≫ inc p vObjA →
                HFC₂ ≫ p = snd _ _ ≫ eρAA₂ →
                (∀ x : AA _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ HFC₂)) →
                ι₀ ≫ HC = inc p vObjAA →
                ι₁ ≫ HC = (lift FC₁ FC₂ ≫ TC) ≫ inc p vObjA →
                HC ≫ p = snd _ _ ≫ eμC →
                (∀ x : AA _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ HC)) →
                ι₀ ≫ HFA = inc p vObjAM →
                ι₁ ≫ HFA = FA ≫ inc p vObjA →
                HFA ≫ p = snd _ _ ≫ eρA →
                (∀ x : AM _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ HFA)) →
                ι₀ ≫ HFM = inc p vObjAM →
                ι₁ ≫ HFM = FM ≫ inc p vObjM →
                HFM ≫ p = snd _ _ ≫ eρM →
                (∀ x : AM _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ HFM)) →
                ι₀ ≫ HM = inc p vObjAM →
                ι₁ ≫ HM = (lift FA FM ≫ TM) ≫ inc p vObjM →
                HM ≫ p = snd _ _ ≫ eμM →
                (∀ x : AM _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ HM)) →
                ∀ (c : C _⦋0⦌) (N : M _⦋0⦌),
                  let actC : M ⟶ M := lift (SSet.const c) (𝟙 M) ≫ TM
                  let gN : C _⦋0⦌ := G.app (op ⦋0⦌) N
                  let cgN : C _⦋0⦌ := TC.app (op ⦋0⦌) (c, gN)
                  let FcgN : M _⦋0⦌ := F.app (op ⦋0⦌) cgN
                  let FgN : M _⦋0⦌ := F.app (op ⦋0⦌) gN
                  let cFgN : M _⦋0⦌ := actC.app (op ⦋0⦌) FgN
                  let cN : M _⦋0⦌ := actC.app (op ⦋0⦌) N
                  let incA : C ⟶ Mten := inc p vObjA
                  let incM : M ⟶ Mten := inc p vObjM
                  let incAA : AA ⟶ Mten := inc p vObjAA
                  let incAM : AM ⟶ Mten := inc p vObjAM
                  let incAAM : fiber p vObjAAM ⟶ Mten := inc p vObjAAM
                  ∀ (w : (fiber p vObjAAM) _⦋0⦌)
                    (wAA : AA _⦋0⦌) (wAM : AM _⦋0⦌) (v₁ v₂ : AM _⦋0⦌),
                    FC₁.app (op ⦋0⦌) wAA = c → FC₂.app (op ⦋0⦌) wAA = gN →
                    FA.app (op ⦋0⦌) wAM = gN → FM.app (op ⦋0⦌) wAM = M₀ →
                    FA.app (op ⦋0⦌) v₁ = cgN → FM.app (op ⦋0⦌) v₁ = M₀ →
                    FA.app (op ⦋0⦌) v₂ = c → FM.app (op ⦋0⦌) v₂ = FgN →
                    ∀ (e12 : Edge (incAAM.app (op ⦋0⦌) w) (incAM.app (op ⦋0⦌) v₁))
                      (e23 : Edge (incAAM.app (op ⦋0⦌) w) (incAM.app (op ⦋0⦌) v₂))
                      (eAA : Edge (incAAM.app (op ⦋0⦌) w) (incAA.app (op ⦋0⦌) wAA))
                      (eAM : Edge (incAAM.app (op ⦋0⦌) w) (incAM.app (op ⦋0⦌) wAM))
                      (eHC : Edge (incAA.app (op ⦋0⦌) wAA) (incA.app (op ⦋0⦌) cgN))
                      (eHFC₁ : Edge (incAA.app (op ⦋0⦌) wAA) (incA.app (op ⦋0⦌) c))
                      (eHFC₂ : Edge (incAA.app (op ⦋0⦌) wAA) (incA.app (op ⦋0⦌) gN))
                      (eHM : Edge (incAM.app (op ⦋0⦌) wAM) (incM.app (op ⦋0⦌) FgN))
                      (eHFAw : Edge (incAM.app (op ⦋0⦌) wAM) (incA.app (op ⦋0⦌) gN))
                      (eHFMw : Edge (incAM.app (op ⦋0⦌) wAM) (incM.app (op ⦋0⦌) M₀))
                      (eHFA1 : Edge (incAM.app (op ⦋0⦌) v₁) (incA.app (op ⦋0⦌) cgN))
                      (eHFM1 : Edge (incAM.app (op ⦋0⦌) v₁) (incM.app (op ⦋0⦌) M₀))
                      (eHFA2 : Edge (incAM.app (op ⦋0⦌) v₂) (incA.app (op ⦋0⦌) c))
                      (eHFM2 : Edge (incAM.app (op ⦋0⦌) v₂) (incM.app (op ⦋0⦌) FgN))
                      (eH1 : Edge (incAM.app (op ⦋0⦌) v₁) (incM.app (op ⦋0⦌) FcgN))
                      (eH2 : Edge (incAM.app (op ⦋0⦌) v₂) (incM.app (op ⦋0⦌) cFgN))
                      (eu_gN : Edge gN (G.app (op ⦋0⦌) FgN))
                      (eu_cgN : Edge cgN (G.app (op ⦋0⦌) FcgN)),
                      IsCocartesianEdge p (SSet.yonedaEquiv.symm e12.edge) →
                      SSet.yonedaEquiv.symm e12.edge ≫ p = eμ₁₂ →
                      IsCocartesianEdge p (SSet.yonedaEquiv.symm e23.edge) →
                      SSet.yonedaEquiv.symm e23.edge ≫ p = eμ₂₃ →
                      IsCocartesianEdge p (SSet.yonedaEquiv.symm eAA.edge) →
                      SSet.yonedaEquiv.symm eAA.edge ≫ p = eρ₁₂ →
                      IsCocartesianEdge p (SSet.yonedaEquiv.symm eAM.edge) →
                      SSet.yonedaEquiv.symm eAM.edge ≫ p = eρ₂₃ →
                      eHC.edge = SSet.yonedaEquiv (lift (SSet.const wAA) (𝟙 _) ≫ HC) →
                      eHFC₁.edge = SSet.yonedaEquiv (lift (SSet.const wAA) (𝟙 _) ≫ HFC₁) →
                      eHFC₂.edge = SSet.yonedaEquiv (lift (SSet.const wAA) (𝟙 _) ≫ HFC₂) →
                      eHM.edge = SSet.yonedaEquiv (lift (SSet.const wAM) (𝟙 _) ≫ HM) →
                      eHFAw.edge = SSet.yonedaEquiv (lift (SSet.const wAM) (𝟙 _) ≫ HFA) →
                      eHFMw.edge = SSet.yonedaEquiv (lift (SSet.const wAM) (𝟙 _) ≫ HFM) →
                      eHFA1.edge = SSet.yonedaEquiv (lift (SSet.const v₁) (𝟙 _) ≫ HFA) →
                      eHFM1.edge = SSet.yonedaEquiv (lift (SSet.const v₁) (𝟙 _) ≫ HFM) →
                      eHFA2.edge = SSet.yonedaEquiv (lift (SSet.const v₂) (𝟙 _) ≫ HFA) →
                      eHFM2.edge = SSet.yonedaEquiv (lift (SSet.const v₂) (𝟙 _) ≫ HFM) →
                      eH1.edge = SSet.yonedaEquiv (lift (SSet.const v₁) (𝟙 _) ≫ HM) →
                      eH2.edge = SSet.yonedaEquiv (lift (SSet.const v₂) (𝟙 _) ≫ HM) →
                      eu_gN.edge = SSet.yonedaEquiv (lift (SSet.const gN) (𝟙 _) ≫ u.h) →
                      eu_cgN.edge = SSet.yonedaEquiv (lift (SSet.const cgN) (𝟙 _) ≫ u.h) →
                      -- Compatibility in h(Mten) locking w, v₁, v₂ to HC, HM, and projections:
                      (SSet.HomotopyCategory.homMk eAA ≫ SSet.HomotopyCategory.homMk eHFC₂ =
                        SSet.HomotopyCategory.homMk eAM ≫ SSet.HomotopyCategory.homMk eHFAw) →
                      (SSet.HomotopyCategory.homMk e12 ≫ SSet.HomotopyCategory.homMk eHFA1 =
                        SSet.HomotopyCategory.homMk eAA ≫ SSet.HomotopyCategory.homMk eHC) →
                      (SSet.HomotopyCategory.homMk e12 ≫ SSet.HomotopyCategory.homMk eHFM1 =
                        SSet.HomotopyCategory.homMk eAM ≫ SSet.HomotopyCategory.homMk eHFMw) →
                      (SSet.HomotopyCategory.homMk e23 ≫ SSet.HomotopyCategory.homMk eHFA2 =
                        SSet.HomotopyCategory.homMk eAA ≫ SSet.HomotopyCategory.homMk eHFC₁) →
                      (SSet.HomotopyCategory.homMk e23 ≫ SSet.HomotopyCategory.homMk eHFM2 =
                        SSet.HomotopyCategory.homMk eAM ≫ SSet.HomotopyCategory.homMk eHM) →
                      ∀ (α : HomotopyCategory.mk FcgN ⟶ HomotopyCategory.mk cFgN)
                        (ε : HomotopyCategory.mk FgN ⟶ HomotopyCategory.mk N),
                        (SSet.HomotopyCategory.homMk e12 ≫ SSet.HomotopyCategory.homMk eH1 ≫
                          (mapHomotopyCategory incM).map α =
                          SSet.HomotopyCategory.homMk e23 ≫ SSet.HomotopyCategory.homMk eH2) →
                        (SSet.HomotopyCategory.homMk eu_gN ≫
                          (mapHomotopyCategory G).map ε = 𝟙 (HomotopyCategory.mk gN)) →
                        let actε : HomotopyCategory.mk cFgN ⟶ HomotopyCategory.mk cN :=
                          (mapHomotopyCategory actC).map ε
                        let mate : HomotopyCategory.mk cgN ⟶ HomotopyCategory.mk (G.app (op ⦋0⦌) cN) :=
                          SSet.HomotopyCategory.homMk eu_cgN ≫
                            (mapHomotopyCategory G).map (α ≫ actε)
                        IsIso mate
        LHS ↔ RHS

end HASpec
