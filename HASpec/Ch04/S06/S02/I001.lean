module

import Mathlib.Tactic.IntervalCases
public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.AdjunctionUnitExchange
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.TriangleSectionFamilies

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (AdjunctionUnitTransformation AreHomotopic IsCocartesianEdge
  IsCocartesianFibration IsColimitDiagram fullSubcategory mem_fullSubcategory_obj_zero nerveEdge
  overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv
  range_le_fullSubcategory_of_vertices simplicialRightCone simplicialRightConeDiagram)
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv sectionSpaceHomEquiv
  sectionSpaceHomEquiv_comp_parameter)
open scoped Simplicial

universe u

namespace HASpec

namespace BimoduleSpec

noncomputable section

def constMap (Z : SSet.{u}) {W : SSet.{u}} (w : W _⦋0⦌) : Z ⟶ W :=
  SSet.stdSimplex.isTerminalObj₀.from Z ≫ SSet.const w
def inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
def ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
  ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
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
def inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
    IsCocartesianEdge p e
def isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
  F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
def isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
  IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
def AssocHom (X Y : FinitePointed.{u}) : Type u :=
  { p : (X ⟶ Y) × (ULift.{u} (Fin Y.arity) → List (ULift.{u} (Fin X.arity))) //
    (∀ j, (p.2 j).Nodup) ∧
    (∀ j i, i ∈ p.2 j ↔ p.1.toFun (some i) = some j) }
def assocId (X : FinitePointed.{u}) : AssocHom X X :=
  ⟨(𝟙 X, fun j ↦ [j]),
    ⟨fun _ ↦ List.nodup_singleton _, fun _ _ ↦ by simp [CategoryStruct.id, Pointed.Hom.id]⟩⟩
def assocComp {X Y Z : FinitePointed.{u}} (α : AssocHom X Y) (β : AssocHom Y Z) :
    AssocHom X Z :=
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
theorem assocComp_id_left {X Y : FinitePointed.{u}} (α : AssocHom X Y) :
    assocComp (assocId X) α = α :=
  Subtype.ext (Prod.ext (Category.id_comp α.1.1) (funext fun j ↦ by simp [assocComp, assocId]))

theorem assocComp_id_right {X Y : FinitePointed.{u}} (α : AssocHom X Y) :
    assocComp α (assocId Y) = α :=
  Subtype.ext (Prod.ext (Category.comp_id α.1.1) (funext fun j ↦ by simp [assocComp, assocId]))

theorem assocComp_assoc {W X Y Z : FinitePointed.{u}}
    (α : AssocHom W X) (β : AssocHom X Y) (γ : AssocHom Y Z) :
    assocComp (assocComp α β) γ = assocComp α (assocComp β γ) :=
  Subtype.ext (Prod.ext (Category.assoc α.1.1 β.1.1 γ.1.1)
    (funext fun k ↦ by simp [assocComp, List.flatMap_assoc]))

structure AssocObj : Type u where
  val : FinitePointed.{u}

instance assocCat : SmallCategory AssocObj.{u} where
  Hom X Y := AssocHom X.val Y.val
  id X := assocId X.val
  comp α β := assocComp α β
  id_comp α := assocComp_id_left α
  comp_id α := assocComp_id_right α
  assoc α β γ := assocComp_assoc α β γ

def assocProj : AssocObj.{u} ⥤ FinitePointed.{u} where
  obj X := X.val
  map α := α.1.1
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev AssocNerve : SSet.{u} := nerve AssocObj.{u}
def assocMap : AssocNerve.{u} ⟶ FinitePointed.nerve.{u} := nerveMap assocProj.{u}
def IsChain {m : ℕ} {I : Type u} (cL cR : I → Fin m) (a b : Fin m) (L : List I) : Prop :=
  List.rec (motive := fun _ ↦ Fin m → Prop)
    (fun a ↦ a = b)
    (fun i _ ih a ↦ cL i = a ∧ ih (cR i))
    L a
theorem hChainAppend : ∀ {m : ℕ} {I : Type u} (cL cR : I → Fin m) (l₁ l₂ : List I) (a b c : Fin m),
    IsChain cL cR a b l₁ → IsChain cL cR b c l₂ → IsChain cL cR a c (l₁ ++ l₂) := by
  intro m I cL cR l₁ l₂
  induction l₁ with
  | nil => intro a b c h1 h2; cases h1; exact h2
  | cons i rest ih =>
    intro a b c ⟨h1a, h1r⟩ h2
    exact ⟨h1a, ih _ _ _ h1r h2⟩
theorem eq_eqToHom_comp_eqToHom {C : Type u} [Category.{0} C] {x y : C} {f g : x ⟶ y}
    (h : f = g) (hx : x = x) (hy : y = y) : f = eqToHom hx ≫ g ≫ eqToHom hy := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, h]

theorem eqToHom_conj_trans {C : Type u} [Category.{0} C] {a b c d e f : C}
    (h1 : a = b) (h2 : b = c) (g : c ⟶ d) (h3 : d = e) (h4 : e = f) :
    eqToHom (h1.trans h2) ≫ g ≫ eqToHom (h3.trans h4) =
    eqToHom h1 ≫ (eqToHom h2 ≫ g ≫ eqToHom h3) ≫ eqToHom h4 := by
  subst h1; subst h2; subst h3; subst h4; simp

theorem fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (v : Fin 2) : P v :=
  match v with
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

theorem IsChain.cons {m : ℕ} {I : Type u} {cL cR : I → Fin m} {a b : Fin m} {x : I} {L : List I}
    (h1 : cL x = a) (h2 : IsChain cL cR (cR x) b L) : IsChain cL cR a b (x :: L) :=
  ⟨h1, h2⟩

theorem IsChain.congr_ends {m : ℕ} {I : Type u} {cL cR : I → Fin m} {a₁ a₂ b₁ b₂ : Fin m} {L : List I}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h : IsChain cL cR a₂ b₂ L) : IsChain cL cR a₁ b₁ L :=
  ha ▸ hb ▸ h

theorem IsChain.map {m₁ m₂ : ℕ} {I : Type u}
    {cL₁ cR₁ : I → Fin m₁} {cL₂ cR₂ : I → Fin m₂}
    (f : Fin m₁ → Fin m₂)
    (hL : ∀ r, cL₂ r = f (cL₁ r)) (hR : ∀ r, cR₂ r = f (cR₁ r))
    {a b : Fin m₁} {L : List I} (h : IsChain cL₁ cR₁ a b L) :
    IsChain cL₂ cR₂ (f a) (f b) L := by
  induction L generalizing a with
  | nil => exact congrArg f h
  | cons r rest ih =>
    exact ⟨(hL r).trans (congrArg f h.1), IsChain.congr_ends (hR r) rfl (ih h.2)⟩

theorem IsChain_flatMap {m n a b : ℕ}
    (lX rX : ULift.{u} (Fin m) → Fin (a + 2))
    (lY rY : ULift.{u} (Fin n) → Fin (b + 2))
    (φ : Fin (b + 2) → Fin (a + 2))
    (ord : ULift.{u} (Fin n) → List (ULift.{u} (Fin m)))
    (hf : ∀ j, IsChain lX rX (φ (lY j)) (φ (rY j)) (ord j)) :
    ∀ (L : List (ULift.{u} (Fin n))) (p q : Fin (b + 2)),
      IsChain lY rY p q L → IsChain lX rX (φ p) (φ q) (L.flatMap ord) := by
  intro L
  induction L with
  | nil => intro p q h; cases h; rfl
  | cons j rest ih =>
    intro p q ⟨hja, hrest⟩
    subst hja
    exact hChainAppend _ _ _ _ _ _ _ (hf j) (ih _ _ hrest)

structure ΔEndObj : Type u where
  down : ℕ

abbrev ΔEndHom (k' k : ℕ) : Type :=
  { f : ⦋k' + 1⦌ ⟶ ⦋k + 1⦌ // f.toOrderHom 0 = 0 ∧ f.toOrderHom (Fin.last _) = Fin.last _ }

def ΔEndComp {a b c : ℕ} (f : ΔEndHom a b) (g : ΔEndHom b c) : ΔEndHom a c :=
  ⟨f.1 ≫ g.1,
    ⟨by change g.1.toOrderHom (f.1.toOrderHom 0) = 0; rw [f.2.1, g.2.1],
     by change g.1.toOrderHom (f.1.toOrderHom (Fin.last _)) = Fin.last _; rw [f.2.2, g.2.2]⟩⟩

instance ΔEndCat : Category.{0, u} ΔEndObj.{u} where
  Hom k' k := ΔEndHom k'.down k.down
  id k := ⟨𝟙 ⦋k.down + 1⦌, ⟨rfl, rfl⟩⟩
  comp f g := ΔEndComp f g
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)
def TensObj : Type u :=
  Σ (S : FinitePointed.{u}) (k : ULift.{u} ℕ),
    { c : (ULift.{u} (Fin S.arity) → Fin (k.down + 2)) ×
          (ULift.{u} (Fin S.arity) → Fin (k.down + 2)) //
      ∀ i, c.1 i ≤ c.2 i ∧ (c.2 i).val ≤ (c.1 i).val + 1 }
instance TensEndCat : SmallCategory TensObj.{u} where
  Hom X Y :=
    { p : AssocHom X.1 Y.1 × ΔEndHom Y.2.1.down X.2.1.down //
      ∀ j, IsChain X.2.2.1.1 X.2.2.1.2 (p.2.1.toOrderHom (Y.2.2.1.1 j))
        (p.2.1.toOrderHom (Y.2.2.1.2 j)) (p.1.1.2 j) }
  id X := ⟨(assocId X.1, ⟨𝟙 ⦋X.2.1.down + 1⦌, ⟨rfl, rfl⟩⟩), fun _ ↦ ⟨rfl, rfl⟩⟩
  comp {X Y _} f g :=
    ⟨(assocComp f.1.1 g.1.1, ΔEndComp g.1.2 f.1.2),
      fun k ↦ IsChain_flatMap X.2.2.1.1 X.2.2.1.2 Y.2.2.1.1 Y.2.2.1.2
        (fun x ↦ f.1.2.1.toOrderHom x) f.1.1.1.2 f.2 (g.1.1.1.2 k) _ _ (g.2 k)⟩
  id_comp f := Subtype.ext (Prod.ext (assocComp_id_left f.1.1) (Subtype.ext (Category.comp_id f.1.2.1)))
  comp_id f := Subtype.ext (Prod.ext (assocComp_id_right f.1.1) (Subtype.ext (Category.id_comp f.1.2.1)))
  assoc f g h := Subtype.ext (Prod.ext (assocComp_assoc f.1.1 g.1.1 h.1.1)
    (Subtype.ext (Category.assoc h.1.2.1 g.1.2.1 f.1.2.1).symm))
abbrev ΔEndOpNerve : SSet.{u} := nerve ΔEndObj.{u}ᵒᵖ
abbrev TensEndNerve : SSet.{u} := nerve TensObj.{u}
def tensEndToDeltaF : TensObj.{u} ⥤ ΔEndObj.{u}ᵒᵖ where
  obj X := op ⟨X.2.1.down⟩
  map f := Quiver.Hom.op (X := (⟨_⟩ : ΔEndObj.{u})) (Y := ⟨_⟩) f.1.2
  map_id _ := rfl
  map_comp _ _ := rfl
def tensEndToDelta : TensEndNerve.{u} ⟶ ΔEndOpNerve.{u} :=
  { app _ := ↾fun X ↦ (tensEndToDeltaF.{u}.mapComposableArrows _).obj X
    naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
def tensEndToAssoc : TensEndNerve.{u} ⟶ AssocNerve.{u} :=
  nerveMap { obj := fun X ↦ ⟨X.1⟩, map := fun f ↦ f.1.1, map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
def assocToBM (cVal : Fin 2) : AssocObj.{u} ⥤ TensObj.{u} where
  obj S := ⟨S.val, ⟨0⟩, ⟨(fun _ ↦ cVal, fun _ ↦ cVal), fun _ ↦ by simp⟩⟩
  map {X Y} α := ⟨(α, ⟨𝟙 ⦋1⦌, ⟨rfl, rfl⟩⟩), fun j ↦ by
    have h : ∀ L : List (ULift.{u} (Fin X.val.arity)),
        IsChain (fun _ ↦ cVal) (fun _ ↦ cVal) cVal cVal L := by
      intro L; induction L with | nil => rfl | cons _ _ ih => exact ⟨rfl, ih⟩
    exact h (α.1.2 j)⟩
  map_id _ := Subtype.ext (Prod.ext rfl rfl)
  map_comp _ _ := Subtype.ext (Prod.ext rfl rfl)
def liftAssocEnd (isRight : Bool) {m : SimplexCategoryᵒᵖ} (b : ΔEndOpNerve.{u}.obj m)
    (t : AssocNerve.{u}.obj m) : TensEndNerve.{u}.obj m :=
  { obj i :=
      let k : ULift.{u} ℕ := ⟨(b.obj i).unop.down⟩
      let c : Fin (k.down + 2) := if isRight then Fin.last _ else 0
      ⟨(t.obj i).val, k, ⟨(fun _ ↦ c, fun _ ↦ c), fun _ ↦ by simp⟩⟩
    map {i j} g :=
      ⟨(t.map g, (b.map g).unop), fun s ↦ by
        let ki := (b.obj i).unop
        let kj := (b.obj j).unop
        let ci : Fin (ki.down + 2) := if isRight then Fin.last _ else 0
        let cj : Fin (kj.down + 2) := if isRight then Fin.last _ else 0
        have hc : (b.map g).unop.1.toOrderHom cj = ci := by
          cases isRight
          · exact (b.map g).unop.2.1
          · exact (b.map g).unop.2.2
        have hL : ∀ L : List (ULift.{u} (Fin (t.obj i).val.arity)),
            IsChain (fun _ ↦ ci) (fun _ ↦ ci) ci ci L := by
          intro L; induction L with | nil => rfl | cons _ _ ih => exact ⟨rfl, ih⟩
        change IsChain (fun _ ↦ ci) (fun _ ↦ ci) ((b.map g).unop.1.toOrderHom cj)
          ((b.map g).unop.1.toOrderHom cj) ((t.map g).1.2 s)
        rw [hc]
        exact hL ((t.map g).1.2 s)⟩
    map_id i := Subtype.ext (Prod.ext (t.map_id i) (congrArg Quiver.Hom.unop (b.map_id i)))
    map_comp f g := Subtype.ext (Prod.ext (t.map_comp f g)
      (congrArg Quiver.Hom.unop (b.map_comp f g))) }
theorem eqConstΔEnd {n : ℕ} (F G : ComposableArrows ΔEndObj.{u}ᵒᵖ n)
    (hF : ∀ i, F.obj i = op ⟨0⟩) (hG : ∀ i, G.obj i = op ⟨0⟩) : F = G := by
  refine CategoryTheory.Functor.ext (fun i ↦ (hF i).trans (hG i).symm) fun i j g ↦ ?_
  have hSub : ∀ (a b : (op (⟨0⟩ : ΔEndObj.{u})) ⟶ op ⟨0⟩), a = b := fun a b ↦
    Quiver.Hom.unop_inj (Subtype.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ by
      fin_cases t
      · exact a.unop.2.1.trans b.unop.2.1.symm
      · exact a.unop.2.2.trans b.unop.2.2.symm))))
  have hEq : ∀ {x y : ΔEndObj.{u}ᵒᵖ} (_ : x = op ⟨0⟩) (_ : y = op ⟨0⟩) (f₁ f₂ : x ⟶ y), f₁ = f₂ := by
    intro x y hx hy f₁ f₂; subst hx; subst hy; exact hSub f₁ f₂
  exact hEq (hF i) (hF j) _ _
def shiftTensEnd (k : ULift.{u} ℕ) (a : Fin (k.down + 1)) {m : SimplexCategoryᵒᵖ}
    (t : TensEndNerve.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩) : TensEndNerve.obj m :=
  { obj i := ⟨(t.obj i).1, k,
      ⟨(fun s ↦ if ((t.obj i).2.2.1.1 s).val = 0 then a.castSucc else a.succ,
        fun s ↦ if ((t.obj i).2.2.1.2 s).val = 0 then a.castSucc else a.succ),
       fun s ↦ by
        have hle := (t.obj i).2.2.2 s
        dsimp
        split_ifs with h1 h2 h2
        · exact ⟨le_rfl, Nat.le_succ _⟩
        · exact ⟨Fin.le_iff_val_le_val.2 (by simp), by simp⟩
        · exfalso; exact h1 (Nat.eq_zero_of_le_zero (h2 ▸ hle.1))
        · exact ⟨le_rfl, Nat.le_succ _⟩⟩⟩
    map {i j} g := ⟨((t.map g).1.1, ⟨𝟙 ⦋k.down + 1⦌, ⟨rfl, rfl⟩⟩), fun s ↦ by
      have hi : (t.obj i).2.1 = ⟨0⟩ := ht i
      have hj : (t.obj j).2.1 = ⟨0⟩ := ht j
      have hLift : ∀ (L : List (ULift.{u} (Fin (t.obj i).1.arity)))
          (p₀ q₀ : Fin ((t.obj i).2.1.down + 2)),
          IsChain (t.obj i).2.2.1.1 (t.obj i).2.2.1.2 p₀ q₀ L →
          IsChain (fun r ↦ if ((t.obj i).2.2.1.1 r).val = 0 then a.castSucc else a.succ)
            (fun r ↦ if ((t.obj i).2.2.1.2 r).val = 0 then a.castSucc else a.succ)
            (if p₀.val = 0 then a.castSucc else a.succ)
            (if q₀.val = 0 then a.castSucc else a.succ) L := by
        intro L
        induction L with
        | nil => intro p₀ q₀ h; cases h; rfl
        | cons r rest ih => intro p₀ q₀ ⟨h1, h2⟩; exact ⟨by dsimp only; rw [h1], ih _ _ h2⟩
      have hval : ∀ x : Fin ((t.obj j).2.1.down + 2),
          ((t.map g).1.2.1.toOrderHom x).val = x.val := by
        intro x
        have hx : x.val = 0 ∨ x.val = 1 := by
          have h1 := x.isLt; have h2 := congrArg ULift.down hj; dsimp only at h2; omega
        rcases hx with hx0 | hx1
        · have : x = 0 := Fin.ext hx0; subst this; rw [(t.map g).1.2.2.1]; rfl
        · have : x = Fin.last _ := Fin.ext (by have h2 := congrArg ULift.down hj; dsimp only at h2; simp [h2, hx1])
          subst this; rw [(t.map g).1.2.2.2]; simp [hi, hj]
      have hChain := hLift ((t.map g).1.1.1.2 s) _ _ ((t.map g).2 s)
      have hC := hChain; simp only [hval] at hC; exact hC⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := t.map_id i; exact congrArg (fun p ↦ p.1.1) h)) rfl)
    map_comp f g := Subtype.ext (Prod.ext ((by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) rfl) }
def d1_end : (⟨0⟩ : ΔEndObj.{u}) ⟶ ⟨1⟩ := ⟨SimplexCategory.δ (1 : Fin 3), ⟨by decide, by decide⟩⟩
def s0_end : (⟨1⟩ : ΔEndObj.{u}) ⟶ ⟨0⟩ := ⟨SimplexCategory.σ (0 : Fin 2), ⟨by decide, by decide⟩⟩
def s1_end : (⟨1⟩ : ΔEndObj.{u}) ⟶ ⟨0⟩ := ⟨SimplexCategory.σ (1 : Fin 2), ⟨by decide, by decide⟩⟩
def d13_end : (⟨1⟩ : ΔEndObj.{u}) ⟶ ⟨2⟩ := ⟨SimplexCategory.δ (1 : Fin 4), ⟨by decide, by decide⟩⟩
def d23_end : (⟨1⟩ : ΔEndObj.{u}) ⟶ ⟨2⟩ := ⟨SimplexCategory.δ (2 : Fin 4), ⟨by decide, by decide⟩⟩
def d12_end : (⟨0⟩ : ΔEndObj.{u}) ⟶ ⟨2⟩ := d1_end.{u} ≫ d13_end.{u}

theorem ΔEndHom_val_of_op_id {a b c : ℕ}
    (ha : (op (⟨c⟩ : ΔEndObj.{u})) = op ⟨a⟩)
    (hb : (op (⟨c⟩ : ΔEndObj.{u})) = op ⟨b⟩)
    (f : (⟨b⟩ : ΔEndObj.{u}) ⟶ ⟨a⟩)
    (h : (𝟙 (op (⟨c⟩ : ΔEndObj.{u}))) = eqToHom ha ≫ f.op ≫ eqToHom hb.symm)
    (y : Fin (b + 2)) :
    (f.1.toOrderHom y).val = y.val := by
  have ha' : c = a := congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) ha
  have hb' : c = b := congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hb
  subst ha'; subst hb'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  have hmf : (𝟙 (⟨c⟩ : ΔEndObj.{u})) = f := Quiver.Hom.op_inj h
  rw [← hmf]; rfl

theorem ΔEndHom_val_of_op_eq {a b a' b' : ℕ}
    (ha : (op (⟨a'⟩ : ΔEndObj.{u})) = op ⟨a⟩)
    (hb : (op (⟨b'⟩ : ΔEndObj.{u})) = op ⟨b⟩)
    (f : (⟨b⟩ : ΔEndObj.{u}) ⟶ ⟨a⟩) (m0 : (⟨b'⟩ : ΔEndObj.{u}) ⟶ ⟨a'⟩)
    (h : m0.op = eqToHom ha ≫ f.op ≫ eqToHom hb.symm)
    (y : Fin (b + 2)) :
    (f.1.toOrderHom y).val =
      (m0.1.toOrderHom ⟨y.val, by have hb' : b' = b := congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hb; exact hb'.symm ▸ y.isLt⟩).val := by
  have ha' : a' = a := congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) ha
  have hb' : b' = b := congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hb
  subst ha'; subst hb'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  have hmf : m0 = f := Quiver.Hom.op_inj h
  subst hmf; rfl

theorem ΔEndHom_val_of_mk₁_id {a b : ℕ} {x y : ΔEndObj.{u}ᵒᵖ} (m0 : x ⟶ y) (v : Fin 2)
    (ha : (ComposableArrows.mk₁ m0).obj v = op ⟨a⟩)
    (hb : (ComposableArrows.mk₁ m0).obj v = op ⟨b⟩)
    (f : (⟨b⟩ : ΔEndObj.{u}) ⟶ ⟨a⟩)
    (hle : v ≤ v)
    (h : (ComposableArrows.mk₁ m0).map (homOfLE hle) = eqToHom ha ≫ f.op ≫ eqToHom hb.symm)
    (z : Fin (b + 2)) :
    (f.1.toOrderHom z).val = z.val := by
  have h1 : (ComposableArrows.mk₁ m0).map (homOfLE hle) = 𝟙 ((ComposableArrows.mk₁ m0).obj v) :=
    (ComposableArrows.mk₁ m0).map_id v
  rw [h1] at h
  generalize (ComposableArrows.mk₁ m0).obj v = c at ha hb h
  rcases c with ⟨⟨c⟩⟩
  exact ΔEndHom_val_of_op_id ha hb f h z

theorem ΔEndHom_val_of_mk₁_01 {a b a' b' : ℕ} (m0 : (⟨b'⟩ : ΔEndObj.{u}) ⟶ ⟨a'⟩)
    (ha : (ComposableArrows.mk₁ m0.op).obj 0 = op ⟨a⟩)
    (hb : (ComposableArrows.mk₁ m0.op).obj 1 = op ⟨b⟩)
    (f : (⟨b⟩ : ΔEndObj.{u}) ⟶ ⟨a⟩)
    (hle : (0 : Fin 2) ≤ 1)
    (h : (ComposableArrows.mk₁ m0.op).map (homOfLE hle) = eqToHom ha ≫ f.op ≫ eqToHom hb.symm)
    (z : Fin (b + 2)) :
    (f.1.toOrderHom z).val =
      (m0.1.toOrderHom ⟨z.val, by
        have hb' : b' = b := congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hb
        exact hb'.symm ▸ z.isLt⟩).val :=
  ΔEndHom_val_of_op_eq ha hb f m0 h z

theorem col_s0_end (y : Fin 3) :
    (if (s0_end.{u}.1.toOrderHom y).val = 0 then (0 : Fin 2) else 1) = (if y.val ≤ 1 then 0 else 1) := by
  fin_cases y <;> decide
theorem col_s1_end (y : Fin 3) :
    (if (s1_end.{u}.1.toOrderHom y).val = 0 then (0 : Fin 2) else 1) = (if y.val = 0 then 0 else 1) := by
  fin_cases y <;> decide
theorem d23_d1_end (y : Fin 2) :
    (d23_end.{u}.1.toOrderHom y.succ).val = (d1_end.{u}.1.toOrderHom y).val + 1 := by
  fin_cases y <;> decide
theorem d13_d1_end (y : Fin 2) :
    (d13_end.{u}.1.toOrderHom y.castSucc).val = (d1_end.{u}.1.toOrderHom y).val := by
  fin_cases y <;> decide

def fk21 (v : Fin 2) : ULift.{u} ℕ := if v = 0 then ⟨2⟩ else ⟨1⟩

def fhomD23End {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) : ΔEndHom (fk21.{u} v₂).down (fk21.{u} v₁).down :=
  match v₁, v₂, h with
  | ⟨0, _⟩, ⟨0, _⟩, _ => ⟨𝟙 ⦋3⦌, ⟨rfl, rfl⟩⟩
  | ⟨0, _⟩, ⟨1, _⟩, _ => d23_end.{u}
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h)
  | ⟨1, _⟩, ⟨1, _⟩, _ => ⟨𝟙 ⦋2⦌, ⟨rfl, rfl⟩⟩

theorem fhomD23End_id (v : Fin 2) (h : v ≤ v) :
    fhomD23End.{u} h = ⟨𝟙 ⦋(fk21.{u} v).down + 1⦌, ⟨rfl, rfl⟩⟩ := by
  fin_cases v <;> rfl

theorem fhomD23End_comp {v₁ v₂ v₃ : Fin 2} (h₁ : v₁ ≤ v₂) (h₂ : v₂ ≤ v₃) (h₁₃ : v₁ ≤ v₃) :
    fhomD23End.{u} h₁₃ = ΔEndComp (fhomD23End.{u} h₂) (fhomD23End.{u} h₁) := by
  induction v₁ using fin2_cases <;> induction v₂ using fin2_cases <;> induction v₃ using fin2_cases <;>
    (try exact absurd h₁ (by decide)) <;>
    (try exact absurd h₂ (by decide)) <;>
    (apply Subtype.ext; dsimp [fk21, fhomD23End, ΔEndComp]; simp)

theorem eq_mk₁_d23_end_aux (vi vj : Fin 2) (h : vi ≤ vj) :
    (ComposableArrows.mk₁ d23_end.{u}.op).map (homOfLE h) =
    eqToHom (by induction vi using fin2_cases <;> rfl :
      (ComposableArrows.mk₁ d23_end.{u}.op).obj vi = op (⟨(fk21.{u} vi).down⟩ : ΔEndObj.{u})) ≫
      (Quiver.Hom.op (X := (⟨(fk21.{u} vj).down⟩ : ΔEndObj.{u})) (Y := ⟨(fk21.{u} vi).down⟩) (fhomD23End.{u} h)) ≫
      eqToHom (by induction vj using fin2_cases <;> rfl :
        op (⟨(fk21.{u} vj).down⟩ : ΔEndObj.{u}) = (ComposableArrows.mk₁ d23_end.{u}.op).obj vj) := by
  induction vi using fin2_cases <;> induction vj using fin2_cases
  · exact eq_eqToHom_comp_eqToHom rfl _ _
  · exact eq_eqToHom_comp_eqToHom rfl _ _
  · exact absurd h (by decide)
  · exact eq_eqToHom_comp_eqToHom rfl _ _

theorem eq_mk₁_d23_end {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌)
    (F : ComposableArrows ΔEndObj.{u}ᵒᵖ m.unop.len)
    (hobj : ∀ i, F.obj i = op (⟨(fk21.{u} (u.toOrderHom i)).down⟩ : ΔEndObj.{u}))
    (hmap : ∀ {i j} (g : i ⟶ j), F.map g =
      eqToHom (hobj i) ≫ (Quiver.Hom.op (X := (⟨(fk21.{u} (u.toOrderHom j)).down⟩ : ΔEndObj.{u})) (Y := ⟨(fk21.{u} (u.toOrderHom i)).down⟩) (fhomD23End.{u} (u.toOrderHom.monotone (leOfHom g)))) ≫ eqToHom (hobj j).symm) :
    ΔEndOpNerve.{u}.map u.op (ComposableArrows.mk₁ d23_end.{u}.op) = F := by
  have hobj' : ∀ i, (ComposableArrows.mk₁ d23_end.{u}.op).obj (u.toOrderHom i) = op (⟨(fk21.{u} (u.toOrderHom i)).down⟩ : ΔEndObj.{u}) := fun i ↦ by
    generalize u.toOrderHom i = vi; induction vi using fin2_cases <;> rfl
  refine CategoryTheory.Functor.ext (fun i ↦ (hobj' i).trans (hobj i).symm) (fun i j g ↦ ?_)
  change (ComposableArrows.mk₁ d23_end.{u}.op).map (homOfLE (u.toOrderHom.monotone (leOfHom g))) = _
  rw [hmap g, eq_mk₁_d23_end_aux (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone (leOfHom g))]
  exact eqToHom_conj_trans _ _ _ _ _

def fhomD13End {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) : ΔEndHom (fk21.{u} v₂).down (fk21.{u} v₁).down :=
  match v₁, v₂, h with
  | ⟨0, _⟩, ⟨0, _⟩, _ => ⟨𝟙 ⦋3⦌, ⟨rfl, rfl⟩⟩
  | ⟨0, _⟩, ⟨1, _⟩, _ => d13_end.{u}
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h)
  | ⟨1, _⟩, ⟨1, _⟩, _ => ⟨𝟙 ⦋2⦌, ⟨rfl, rfl⟩⟩

theorem fhomD13End_id (v : Fin 2) (h : v ≤ v) :
    fhomD13End.{u} h = ⟨𝟙 ⦋(fk21.{u} v).down + 1⦌, ⟨rfl, rfl⟩⟩ := by
  fin_cases v <;> rfl

theorem fhomD13End_comp {v₁ v₂ v₃ : Fin 2} (h₁ : v₁ ≤ v₂) (h₂ : v₂ ≤ v₃) (h₁₃ : v₁ ≤ v₃) :
    fhomD13End.{u} h₁₃ = ΔEndComp (fhomD13End.{u} h₂) (fhomD13End.{u} h₁) := by
  induction v₁ using fin2_cases <;> induction v₂ using fin2_cases <;> induction v₃ using fin2_cases <;>
    (try exact absurd h₁ (by decide)) <;>
    (try exact absurd h₂ (by decide)) <;>
    (apply Subtype.ext; dsimp [fk21, fhomD13End, ΔEndComp]; simp)

theorem eq_mk₁_d13_end_aux (vi vj : Fin 2) (h : vi ≤ vj) :
    (ComposableArrows.mk₁ d13_end.{u}.op).map (homOfLE h) =
    eqToHom (by induction vi using fin2_cases <;> rfl :
      (ComposableArrows.mk₁ d13_end.{u}.op).obj vi = op (⟨(fk21.{u} vi).down⟩ : ΔEndObj.{u})) ≫
      (Quiver.Hom.op (X := (⟨(fk21.{u} vj).down⟩ : ΔEndObj.{u})) (Y := ⟨(fk21.{u} vi).down⟩) (fhomD13End.{u} h)) ≫
      eqToHom (by induction vj using fin2_cases <;> rfl :
        op (⟨(fk21.{u} vj).down⟩ : ΔEndObj.{u}) = (ComposableArrows.mk₁ d13_end.{u}.op).obj vj) := by
  induction vi using fin2_cases <;> induction vj using fin2_cases
  · exact eq_eqToHom_comp_eqToHom rfl _ _
  · exact eq_eqToHom_comp_eqToHom rfl _ _
  · exact absurd h (by decide)
  · exact eq_eqToHom_comp_eqToHom rfl _ _

theorem eq_mk₁_d13_end {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌)
    (F : ComposableArrows ΔEndObj.{u}ᵒᵖ m.unop.len)
    (hobj : ∀ i, F.obj i = op (⟨(fk21.{u} (u.toOrderHom i)).down⟩ : ΔEndObj.{u}))
    (hmap : ∀ {i j} (g : i ⟶ j), F.map g =
      eqToHom (hobj i) ≫ (Quiver.Hom.op (X := (⟨(fk21.{u} (u.toOrderHom j)).down⟩ : ΔEndObj.{u})) (Y := ⟨(fk21.{u} (u.toOrderHom i)).down⟩) (fhomD13End.{u} (u.toOrderHom.monotone (leOfHom g)))) ≫ eqToHom (hobj j).symm) :
    ΔEndOpNerve.{u}.map u.op (ComposableArrows.mk₁ d13_end.{u}.op) = F := by
  have hobj' : ∀ i, (ComposableArrows.mk₁ d13_end.{u}.op).obj (u.toOrderHom i) = op (⟨(fk21.{u} (u.toOrderHom i)).down⟩ : ΔEndObj.{u}) := fun i ↦ by
    generalize u.toOrderHom i = vi; induction vi using fin2_cases <;> rfl
  refine CategoryTheory.Functor.ext (fun i ↦ (hobj' i).trans (hobj i).symm) (fun i j g ↦ ?_)
  change (ComposableArrows.mk₁ d13_end.{u}.op).map (homOfLE (u.toOrderHom.monotone (leOfHom g))) = _
  rw [hmap g, eq_mk₁_d13_end_aux (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone (leOfHom g))]
  exact eqToHom_conj_trans _ _ _ _ _

-- Canonical collapse of TensEnd over s0_end.op / s1_end.op down to TensEnd over op ⟨0⟩
def collapseDegEnd (isS1 : Bool) {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌)
    (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op
        (ComposableArrows.mk₁ (if isS1 then s1_end else s0_end).op) = tensEndToDelta.app m t) :
    TensEndNerve.obj m :=
  let col (v : Fin 2) (r : ℕ) : Fin 2 :=
    if isS1 then (if r = 0 then 0 else 1)
    else (if v = 0 then (if r = 0 then 0 else 1) else (if r ≤ 1 then 0 else 1))
  { obj i := ⟨(t.obj i).1, ⟨0⟩,
      ⟨(fun s ↦ col (u.toOrderHom i) ((t.obj i).2.2.1.1 s).val,
        fun s ↦ col (u.toOrderHom i) ((t.obj i).2.2.1.2 s).val),
       fun s ↦ by
        have hle : ((t.obj i).2.2.1.1 s).val ≤ ((t.obj i).2.2.1.2 s).val := Fin.le_iff_val_le_val.1 ((t.obj i).2.2.2 s).1
        cases isS1
        · dsimp only [col]; split_ifs <;> (try exact ⟨le_rfl, Nat.le_succ _⟩) <;> (try exact ⟨Fin.zero_le _, by decide⟩) <;> omega
        · dsimp only [col]; split_ifs <;> (try exact ⟨le_rfl, Nat.le_succ _⟩) <;> (try exact ⟨Fin.zero_le _, by decide⟩) <;> omega⟩⟩
    map {i j} g := ⟨((t.map g).1.1, ⟨𝟙 ⦋1⦌, ⟨rfl, rfl⟩⟩), fun s ↦ by
      have hLift : ∀ (L : List (ULift.{u} (Fin (t.obj i).1.arity)))
          (p₀ q₀ : Fin ((t.obj i).2.1.down + 2)),
          IsChain (t.obj i).2.2.1.1 (t.obj i).2.2.1.2 p₀ q₀ L →
          IsChain (fun r ↦ col (u.toOrderHom i) ((t.obj i).2.2.1.1 r).val)
            (fun r ↦ col (u.toOrderHom i) ((t.obj i).2.2.1.2 r).val)
            (col (u.toOrderHom i) p₀.val) (col (u.toOrderHom i) q₀.val) L := by
        intro L
        induction L with
        | nil => intro p₀ q₀ h; cases h; rfl
        | cons r rest ih => intro p₀ q₀ ⟨h1, h2⟩; exact ⟨by dsimp only; rw [h1], ih _ _ h2⟩
      have hval : ∀ x : Fin ((t.obj j).2.1.down + 2),
          col (u.toOrderHom i) ((t.map g).1.2.1.toOrderHom x).val =
            col (u.toOrderHom j) x.val := by
        intro x
        have hi := CategoryTheory.Functor.congr_obj ht i
        have hj := CategoryTheory.Functor.congr_obj ht j
        change (ComposableArrows.mk₁ (if isS1 then s1_end.{u} else s0_end.{u}).op).obj (u.toOrderHom i) = op (⟨(t.obj i).2.1.down⟩ : ΔEndObj.{u}) at hi
        change (ComposableArrows.mk₁ (if isS1 then s1_end.{u} else s0_end.{u}).op).obj (u.toOrderHom j) = op (⟨(t.obj j).2.1.down⟩ : ΔEndObj.{u}) at hj
        have hmap : (ComposableArrows.mk₁ (if isS1 then s1_end.{u} else s0_end.{u}).op).map (homOfLE (u.toOrderHom.monotone (leOfHom g))) =
            eqToHom hi ≫ (Quiver.Hom.op (X := (⟨(t.obj j).2.1.down⟩ : ΔEndObj.{u})) (Y := ⟨(t.obj i).2.1.down⟩) (t.map g).1.2) ≫ eqToHom hj.symm :=
          CategoryTheory.Functor.congr_hom ht g
        have hle : u.toOrderHom i ≤ u.toOrderHom j := u.toOrderHom.monotone (leOfHom g)
        generalize hle_eq : u.toOrderHom.monotone (leOfHom g) = hle' at hmap
        clear hle_eq
        generalize hui : u.toOrderHom i = vi at hle hle' hi hmap ⊢
        generalize huj : u.toOrderHom j = vj at hle hle' hj hmap ⊢
        fin_cases vi <;> fin_cases vj
        · have hi0 : (t.obj i).2.1 = ⟨0⟩ := ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hi.symm)
          have hj0 : (t.obj j).2.1 = ⟨0⟩ := ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hj.symm)
          have hx : x.val = 0 ∨ x.val = 1 := by have h1 := x.isLt; have h2 := congrArg ULift.down hj0; dsimp only at h2; omega
          rcases hx with hx0 | hx1
          · have : x = 0 := Fin.ext hx0; subst this; rw [(t.map g).1.2.2.1]; rfl
          · have : x = Fin.last _ := Fin.ext (by have h2 := congrArg ULift.down hj0; dsimp only at h2; simp [h2, hx1])
            subst this; rw [(t.map g).1.2.2.2]; simp [hi0, hj0]
        · have hi0 : (t.obj i).2.1 = ⟨0⟩ := ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hi.symm)
          have hj1 : (t.obj j).2.1 = ⟨1⟩ := ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hj.symm)
          have hx := ΔEndHom_val_of_mk₁_01 (if isS1 then s1_end.{u} else s0_end.{u}) hi hj (t.map g).1.2 _ hmap x
          rw [hx]
          cases isS1
          · dsimp only [col]; simpa using col_s0_end.{u} ⟨x.val, by have h1 := x.isLt; have h2 := congrArg ULift.down hj1; dsimp only at h2; omega⟩
          · dsimp only [col]; simpa using col_s1_end.{u} ⟨x.val, by have h1 := x.isLt; have h2 := congrArg ULift.down hj1; dsimp only at h2; omega⟩
        · exact absurd hle (by decide)
        · have hi1 : (t.obj i).2.1 = ⟨1⟩ := ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hi.symm)
          have hj1 : (t.obj j).2.1 = ⟨1⟩ := ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hj.symm)
          have hx := ΔEndHom_val_of_mk₁_id _ _ hi hj (t.map g).1.2 _ hmap x
          rw [hx]
      have hChain := hLift ((t.map g).1.1.1.2 s) _ _ ((t.map g).2 s)
      have hC := hChain; simp only [hval] at hC; exact hC⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := t.map_id i; exact congrArg (fun p ↦ p.1.1) h)) rfl)
    map_comp f g := Subtype.ext (Prod.ext ((by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) rfl) }
-- Sub-block embeddings into Δ[1] ×_{d23_end.op} TensEnd and Δ[1] ×_{d13_end.op} TensEnd
def embedD23Left {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩) : TensEndNerve.obj m :=
  let fc (v : Fin 2) (r : ℕ) : Fin ((fk21.{u} v).down + 2) :=
    if r = 0 then 0 else ⟨1, by dsimp [fk21]; split_ifs <;> omega⟩
  { obj i := ⟨(t.obj i).1, fk21.{u} (u.toOrderHom i),
      ⟨(fun s ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.1 s).val,
        fun s ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.2 s).val),
       fun s ↦ by
        have hle : ((t.obj i).2.2.1.1 s).val ≤ ((t.obj i).2.2.1.2 s).val := Fin.le_iff_val_le_val.1 ((t.obj i).2.2.2 s).1
        dsimp only [fc]
        split_ifs with h1 h2 h2
        · exact ⟨le_rfl, Nat.le_succ _⟩
        · exact ⟨Fin.le_iff_val_le_val.2 (by simp), by simp⟩
        · exfalso; omega
        · exact ⟨le_rfl, Nat.le_succ _⟩⟩⟩
    map {i j} g := ⟨((t.map g).1.1, fhomD23End.{u} (u.toOrderHom.monotone (leOfHom g))), fun s ↦ by
      have hi : (t.obj i).2.1 = ⟨0⟩ := ht i
      have hj : (t.obj j).2.1 = ⟨0⟩ := ht j
      have hLift : ∀ (L : List (ULift.{u} (Fin (t.obj i).1.arity)))
          (p₀ q₀ : Fin ((t.obj i).2.1.down + 2)),
          IsChain (t.obj i).2.2.1.1 (t.obj i).2.2.1.2 p₀ q₀ L →
          IsChain (fun r ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.1 r).val)
            (fun r ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.2 r).val)
            (fc (u.toOrderHom i) p₀.val) (fc (u.toOrderHom i) q₀.val) L := by
        intro L
        induction L with
        | nil => intro p₀ q₀ h; cases h; rfl
        | cons r rest ih => intro p₀ q₀ ⟨h1, h2⟩; exact ⟨by dsimp only; rw [h1], ih _ _ h2⟩
      have hval : ∀ x : Fin ((t.obj j).2.1.down + 2),
          ((t.map g).1.2.1.toOrderHom x).val = x.val := by
        intro x
        have hx : x.val = 0 ∨ x.val = 1 := by have h1 := x.isLt; have h2 := congrArg ULift.down hj; dsimp only at h2; omega
        rcases hx with hx0 | hx1
        · have : x = 0 := Fin.ext hx0; subst this; rw [(t.map g).1.2.2.1]; rfl
        · have : x = Fin.last _ := Fin.ext (by have h2 := congrArg ULift.down hj; dsimp only at h2; simp [h2, hx1])
          subst this; rw [(t.map g).1.2.2.2]; simp [hi, hj]
      have hf : ∀ r : ℕ, (fhomD23End.{u} (u.toOrderHom.monotone (leOfHom g))).1.toOrderHom
          (fc (u.toOrderHom j) r) = fc (u.toOrderHom i) r := by
        intro r
        generalize hle_eq : u.toOrderHom.monotone (leOfHom g) = hle
        clear hle_eq
        generalize u.toOrderHom i = vi at hle ⊢
        generalize u.toOrderHom j = vj at hle ⊢
        fin_cases vi <;> fin_cases vj
        · rfl
        · by_cases hr : r = 0
          · simp only [fhomD23End, fc, fk21, hr, ↓reduceIte]; exact d23_end.{u}.2.1
          · apply Fin.ext; simp only [fhomD23End, fc, fk21, d23_end, hr, ↓reduceIte]; decide
        · exact absurd hle (by decide)
        · rfl
      have hChain := hLift ((t.map g).1.1.1.2 s) _ _ ((t.map g).2 s)
      have hC := hChain; simp only [hval] at hC
      exact IsChain.congr_ends (hf _) (hf _) hC⟩
    map_id i := Subtype.ext (Prod.ext (by have h := t.map_id i; exact congrArg (fun p ↦ p.1.1) h) (fhomD23End_id _ _))
    map_comp f g := Subtype.ext (Prod.ext (by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.1) h) (fhomD23End_comp _ _ _)) }
theorem hki_d1_end {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.{u}.obj m)
    (ht : ΔEndOpNerve.{u}.map u.op (ComposableArrows.mk₁ d1_end.{u}.op) = tensEndToDelta.{u}.app m t)
    (i : Fin (m.unop.len + 1)) :
    (t.obj i).2.1.down + 2 = (fk21.{u} (u.toOrderHom i)).down + 1 := by
  have hi := CategoryTheory.Functor.congr_obj ht i
  have h' : (t.obj i).2.1 = if u.toOrderHom i = 0 then ⟨1⟩ else ⟨0⟩ := by
    change (ComposableArrows.mk₁ d1_end.{u}.op).obj (u.toOrderHom i) = op ⟨(t.obj i).2.1.down⟩ at hi
    have := congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hi.symm
    generalize u.toOrderHom i = vi at this ⊢; induction vi using fin2_cases <;> exact ULift.ext this
  rw [h']; generalize u.toOrderHom i = vi; induction vi using fin2_cases <;> rfl

theorem embedD23Right_hf_aux {ai aj : ℕ} (vi vj : Fin 2) (hle : vi ≤ vj)
    (hi : (ComposableArrows.mk₁ d1_end.{u}.op).obj vi = op (⟨ai⟩ : ΔEndObj.{u}))
    (hj : (ComposableArrows.mk₁ d1_end.{u}.op).obj vj = op (⟨aj⟩ : ΔEndObj.{u}))
    (f : (⟨aj⟩ : ΔEndObj.{u}) ⟶ ⟨ai⟩)
    (hmap : (ComposableArrows.mk₁ d1_end.{u}.op).map (homOfLE hle) =
      eqToHom hi ≫ f.op ≫ eqToHom hj.symm)
    (x : Fin (aj + 2))
    (hjLt : x.val + 1 < (fk21.{u} vj).down + 2)
    (hiLt : (f.1.toOrderHom x).val + 1 < (fk21.{u} vi).down + 2) :
    (fhomD23End.{u} hle).1.toOrderHom ⟨x.val + 1, hjLt⟩ = ⟨(f.1.toOrderHom x).val + 1, hiLt⟩ := by
  induction vi using fin2_cases <;> induction vj using fin2_cases
  · have hx := ΔEndHom_val_of_mk₁_id _ _ hi hj f _ hmap x
    exact Fin.ext (congrArg (· + 1) (hx.symm))
  · have hj0 : aj = 0 := congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hj.symm
    have hx := ΔEndHom_val_of_mk₁_01 d1_end.{u} hi hj f _ hmap x
    exact Fin.ext ((d23_d1_end.{u} ⟨x.val, by subst hj0; exact x.isLt⟩).trans (congrArg (· + 1) hx.symm))
  · exact absurd hle (by decide)
  · have hx := ΔEndHom_val_of_mk₁_id _ _ hi hj f _ hmap x
    exact Fin.ext (congrArg (· + 1) (hx.symm))

theorem embedD23Right_hf {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.{u}.obj m)
    (ht : ΔEndOpNerve.{u}.map u.op (ComposableArrows.mk₁ d1_end.{u}.op) = tensEndToDelta.{u}.app m t)
    {i j : Fin (m.unop.len + 1)} (g : i ⟶ j) (x : Fin ((t.obj j).2.1.down + 2))
    (hjLt : x.val + 1 < (fk21.{u} (u.toOrderHom j)).down + 2)
    (hiLt : ((t.map g).1.2.1.toOrderHom x).val + 1 < (fk21.{u} (u.toOrderHom i)).down + 2) :
    (fhomD23End.{u} (u.toOrderHom.monotone (leOfHom g))).1.toOrderHom ⟨x.val + 1, hjLt⟩ =
    ⟨((t.map g).1.2.1.toOrderHom x).val + 1, hiLt⟩ :=
  embedD23Right_hf_aux (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone (leOfHom g))
    (CategoryTheory.Functor.congr_obj ht i) (CategoryTheory.Functor.congr_obj ht j)
    (t.map g).1.2 (CategoryTheory.Functor.congr_hom ht g) x hjLt hiLt
theorem embedD13Left_hf_aux {ai aj : ℕ} (vi vj : Fin 2) (hle : vi ≤ vj)
    (hi : (ComposableArrows.mk₁ d1_end.{u}.op).obj vi = op (⟨ai⟩ : ΔEndObj.{u}))
    (hj : (ComposableArrows.mk₁ d1_end.{u}.op).obj vj = op (⟨aj⟩ : ΔEndObj.{u}))
    (f : (⟨aj⟩ : ΔEndObj.{u}) ⟶ ⟨ai⟩)
    (hmap : (ComposableArrows.mk₁ d1_end.{u}.op).map (homOfLE hle) =
      eqToHom hi ≫ f.op ≫ eqToHom hj.symm)
    (x : Fin (aj + 2))
    (hjLt : x.val < (fk21.{u} vj).down + 2)
    (hiLt : (f.1.toOrderHom x).val < (fk21.{u} vi).down + 2) :
    (fhomD13End.{u} hle).1.toOrderHom ⟨x.val, hjLt⟩ = ⟨(f.1.toOrderHom x).val, hiLt⟩ := by
  induction vi using fin2_cases <;> induction vj using fin2_cases
  · have hx := ΔEndHom_val_of_mk₁_id _ _ hi hj f _ hmap x
    exact Fin.ext hx.symm
  · have hj0 : aj = 0 := congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) hj.symm
    have hx := ΔEndHom_val_of_mk₁_01 d1_end.{u} hi hj f _ hmap x
    exact Fin.ext ((d13_d1_end.{u} ⟨x.val, by subst hj0; exact x.isLt⟩).trans hx.symm)
  · exact absurd hle (by decide)
  · have hx := ΔEndHom_val_of_mk₁_id _ _ hi hj f _ hmap x
    exact Fin.ext hx.symm

theorem embedD13Left_hf {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.{u}.obj m)
    (ht : ΔEndOpNerve.{u}.map u.op (ComposableArrows.mk₁ d1_end.{u}.op) = tensEndToDelta.{u}.app m t)
    {i j : Fin (m.unop.len + 1)} (g : i ⟶ j) (x : Fin ((t.obj j).2.1.down + 2))
    (hjLt : x.val < (fk21.{u} (u.toOrderHom j)).down + 2)
    (hiLt : ((t.map g).1.2.1.toOrderHom x).val < (fk21.{u} (u.toOrderHom i)).down + 2) :
    (fhomD13End.{u} (u.toOrderHom.monotone (leOfHom g))).1.toOrderHom ⟨x.val, hjLt⟩ =
    ⟨((t.map g).1.2.1.toOrderHom x).val, hiLt⟩ :=
  embedD13Left_hf_aux (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone (leOfHom g))
    (CategoryTheory.Functor.congr_obj ht i) (CategoryTheory.Functor.congr_obj ht j)
    (t.map g).1.2 (CategoryTheory.Functor.congr_hom ht g) x hjLt hiLt
def embedD23Right {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op (ComposableArrows.mk₁ d1_end.op) =
      tensEndToDelta.app m t) : TensEndNerve.obj m :=
  let fc (v : Fin 2) (r : ℕ) (hr : r < (fk21.{u} v).down + 1) : Fin ((fk21.{u} v).down + 2) :=
    ⟨r + 1, by omega⟩
  have hki := hki_d1_end.{u} u t ht
  { obj i := ⟨(t.obj i).1, fk21.{u} (u.toOrderHom i),
      ⟨(fun s ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.1 s).val (by rw [← hki i]; exact ((t.obj i).2.2.1.1 s).isLt),
        fun s ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.2 s).val (by rw [← hki i]; exact ((t.obj i).2.2.1.2 s).isLt)),
       fun s ↦ by
        have hle := (t.obj i).2.2.2 s
        exact ⟨Fin.le_iff_val_le_val.2 (by dsimp [fc]; omega), by dsimp [fc]; omega⟩⟩⟩
    map {i j} g := ⟨((t.map g).1.1, fhomD23End.{u} (u.toOrderHom.monotone (leOfHom g))), fun s ↦ by
      have hLift : ∀ (L : List (ULift.{u} (Fin (t.obj i).1.arity)))
          (p₀ q₀ : Fin ((t.obj i).2.1.down + 2)),
          IsChain (t.obj i).2.2.1.1 (t.obj i).2.2.1.2 p₀ q₀ L →
          IsChain (fun r ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.1 r).val (by rw [← hki i]; exact ((t.obj i).2.2.1.1 r).isLt))
            (fun r ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.2 r).val (by rw [← hki i]; exact ((t.obj i).2.2.1.2 r).isLt))
            (fc (u.toOrderHom i) p₀.val (by rw [← hki i]; exact p₀.isLt))
            (fc (u.toOrderHom i) q₀.val (by rw [← hki i]; exact q₀.isLt)) L := by
        intro L
        induction L with
        | nil => intro p₀ q₀ h; cases h; rfl
        | cons r rest ih => intro p₀ q₀ ⟨h1, h2⟩; exact ⟨by dsimp only; rw [h1], ih _ _ h2⟩
      have hf := embedD23Right_hf.{u} u t ht g
      have hChain := hLift ((t.map g).1.1.1.2 s) _ _ ((t.map g).2 s)
      exact IsChain.congr_ends (hf ((t.obj j).2.2.1.1 s) _ _) (hf ((t.obj j).2.2.1.2 s) _ _) hChain⟩
    map_id i := Subtype.ext (Prod.ext (by have h := t.map_id i; exact congrArg (fun p ↦ p.1.1) h) (fhomD23End_id _ _))
    map_comp f g := Subtype.ext (Prod.ext (by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.1) h) (fhomD23End_comp _ _ _)) }
def embedD13Left {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op (ComposableArrows.mk₁ d1_end.op) =
      tensEndToDelta.app m t) : TensEndNerve.obj m :=
  let fc (v : Fin 2) (r : ℕ) (hr : r < (fk21.{u} v).down + 1) : Fin ((fk21.{u} v).down + 2) :=
    ⟨r, by omega⟩
  have hki := hki_d1_end.{u} u t ht
  { obj i := ⟨(t.obj i).1, fk21.{u} (u.toOrderHom i),
      ⟨(fun s ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.1 s).val (by rw [← hki i]; exact ((t.obj i).2.2.1.1 s).isLt),
        fun s ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.2 s).val (by rw [← hki i]; exact ((t.obj i).2.2.1.2 s).isLt)),
       fun s ↦ by
        have hle := (t.obj i).2.2.2 s
        exact ⟨Fin.le_iff_val_le_val.2 (by dsimp [fc]; omega), by dsimp [fc]; omega⟩⟩⟩
    map {i j} g := ⟨((t.map g).1.1, fhomD13End.{u} (u.toOrderHom.monotone (leOfHom g))), fun s ↦ by
      have hLift : ∀ (L : List (ULift.{u} (Fin (t.obj i).1.arity)))
          (p₀ q₀ : Fin ((t.obj i).2.1.down + 2)),
          IsChain (t.obj i).2.2.1.1 (t.obj i).2.2.1.2 p₀ q₀ L →
          IsChain (fun r ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.1 r).val (by rw [← hki i]; exact ((t.obj i).2.2.1.1 r).isLt))
            (fun r ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.2 r).val (by rw [← hki i]; exact ((t.obj i).2.2.1.2 r).isLt))
            (fc (u.toOrderHom i) p₀.val (by rw [← hki i]; exact p₀.isLt))
            (fc (u.toOrderHom i) q₀.val (by rw [← hki i]; exact q₀.isLt)) L := by
        intro L
        induction L with
        | nil => intro p₀ q₀ h; cases h; rfl
        | cons r rest ih => intro p₀ q₀ ⟨h1, h2⟩; exact ⟨by dsimp only; rw [h1], ih _ _ h2⟩
      have hf := embedD13Left_hf.{u} u t ht g
      have hChain := hLift ((t.map g).1.1.1.2 s) _ _ ((t.map g).2 s)
      exact IsChain.congr_ends (hf ((t.obj j).2.2.1.1 s) _ _) (hf ((t.obj j).2.2.1.2 s) _ _) hChain⟩
    map_id i := Subtype.ext (Prod.ext (by have h := t.map_id i; exact congrArg (fun p ↦ p.1.1) h) (fhomD13End_id _ _))
    map_comp f g := Subtype.ext (Prod.ext (by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.1) h) (fhomD13End_comp _ _ _)) }
def embedD13Right {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩) : TensEndNerve.obj m :=
  let fc (v : Fin 2) (r : ℕ) : Fin ((fk21.{u} v).down + 2) :=
    if r = 0 then (Fin.last (fk21.{u} v).down).castSucc else Fin.last _
  { obj i := ⟨(t.obj i).1, fk21.{u} (u.toOrderHom i),
      ⟨(fun s ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.1 s).val,
        fun s ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.2 s).val),
       fun s ↦ by
        have hle : ((t.obj i).2.2.1.1 s).val ≤ ((t.obj i).2.2.1.2 s).val := Fin.le_iff_val_le_val.1 ((t.obj i).2.2.2 s).1
        dsimp only [fc]
        split_ifs with h1 h2 h2
        · exact ⟨le_rfl, Nat.le_succ _⟩
        · exact ⟨Fin.le_iff_val_le_val.2 (by simp), by simp⟩
        · exfalso; omega
        · exact ⟨le_rfl, Nat.le_succ _⟩⟩⟩
    map {i j} g := ⟨((t.map g).1.1, fhomD13End.{u} (u.toOrderHom.monotone (leOfHom g))), fun s ↦ by
      have hi : (t.obj i).2.1 = ⟨0⟩ := ht i
      have hj : (t.obj j).2.1 = ⟨0⟩ := ht j
      have hLift : ∀ (L : List (ULift.{u} (Fin (t.obj i).1.arity)))
          (p₀ q₀ : Fin ((t.obj i).2.1.down + 2)),
          IsChain (t.obj i).2.2.1.1 (t.obj i).2.2.1.2 p₀ q₀ L →
          IsChain (fun r ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.1 r).val)
            (fun r ↦ fc (u.toOrderHom i) ((t.obj i).2.2.1.2 r).val)
            (fc (u.toOrderHom i) p₀.val) (fc (u.toOrderHom i) q₀.val) L := by
        intro L
        induction L with
        | nil => intro p₀ q₀ h; cases h; rfl
        | cons r rest ih => intro p₀ q₀ ⟨h1, h2⟩; exact ⟨by dsimp only; rw [h1], ih _ _ h2⟩
      have hval : ∀ x : Fin ((t.obj j).2.1.down + 2),
          ((t.map g).1.2.1.toOrderHom x).val = x.val := by
        intro x
        have hx : x.val = 0 ∨ x.val = 1 := by have h1 := x.isLt; have h2 := congrArg ULift.down hj; dsimp only at h2; omega
        rcases hx with hx0 | hx1
        · have : x = 0 := Fin.ext hx0; subst this; rw [(t.map g).1.2.2.1]; rfl
        · have : x = Fin.last _ := Fin.ext (by have h2 := congrArg ULift.down hj; dsimp only at h2; simp [h2, hx1])
          subst this; rw [(t.map g).1.2.2.2]; simp [hi, hj]
      have hf : ∀ r : ℕ, (fhomD13End.{u} (u.toOrderHom.monotone (leOfHom g))).1.toOrderHom
          (fc (u.toOrderHom j) r) = fc (u.toOrderHom i) r := by
        intro r
        generalize hle_eq : u.toOrderHom.monotone (leOfHom g) = hle
        clear hle_eq
        generalize u.toOrderHom i = vi at hle ⊢
        generalize u.toOrderHom j = vj at hle ⊢
        fin_cases vi <;> fin_cases vj
        · rfl
        · by_cases hr : r = 0
          · apply Fin.ext; simp only [fhomD13End, fc, fk21, d13_end, hr, ↓reduceIte]; decide
          · simp only [fhomD13End, fc, fk21, hr, ↓reduceIte]; exact d13_end.{u}.2.2
        · exact absurd hle (by decide)
        · rfl
      have hChain := hLift ((t.map g).1.1.1.2 s) _ _ ((t.map g).2 s)
      have hC := hChain; simp only [hval] at hC
      exact IsChain.congr_ends (hf _) (hf _) hC⟩
    map_id i := Subtype.ext (Prod.ext (by have h := t.map_id i; exact congrArg (fun p ↦ p.1.1) h) (fhomD13End_id _ _))
    map_comp f g := Subtype.ext (Prod.ext (by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.1) h) (fhomD13End_comp _ _ _)) }
def mkBar {B O T E : SSet.{u}} (πΔ : T ⟶ B) (πO : T ⟶ O) (q : E ⟶ O) :
    Σ X : SSet.{u}, X ⟶ B :=
  let Bar : SSet.{u} :=
    { obj n :=
        { pair : Σ b : B.obj n,
            ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ n.unop) (t : T.obj m),
              B.map u.op b = πΔ.app m t → E.obj m //
          (∀ {m m'} (g : m ⟶ m') (u : m.unop ⟶ n.unop) (t : T.obj m)
            (ht : B.map u.op pair.1 = πΔ.app m t),
            E.map g (pair.2 m u t ht) =
              pair.2 m' (g.unop ≫ u) (T.map g t) (by
                change B.map (u.op ≫ g) pair.1 = _
                rw [ConcreteCategory.congr_hom (B.map_comp u.op g) pair.1]
                change B.map g (B.map u.op pair.1) = _
                rw [ht]
                exact (ConcreteCategory.congr_hom (πΔ.naturality g) t).symm)) ∧
          (∀ m u t ht, q.app m (pair.2 m u t ht) = πO.app m t) }
      map {n n'} f := ↾fun x ↦
        ⟨⟨B.map f x.1.1, fun m u t ht ↦ x.1.2 m (u ≫ f.unop) t (by
            change B.map (f ≫ u.op) x.1.1 = _
            rw [ConcreteCategory.congr_hom (B.map_comp f u.op) x.1.1]
            exact ht)⟩,
          ⟨fun {m m'} g u t ht ↦ by
            have hArg : ∀ (u₁ u₂ : m'.unop ⟶ n.unop) (_ : u₁ = u₂) (t' : T.obj m') h₁ h₂,
                x.1.2 m' u₁ t' h₁ = x.1.2 m' u₂ t' h₂ := by
              intro u₁ u₂ hu t' h₁ h₂; subst hu; rfl
            exact (x.2.1 g (u ≫ f.unop) t _).trans
              (hArg _ _ (Category.assoc g.unop u f.unop).symm _ _ _),
           fun m u t ht ↦ x.2.2 m (u ≫ f.unop) t _⟩⟩
      map_id n := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨b, φ⟩, hx⟩ ↦ ?_
        apply Subtype.ext
        have hb : B.map (𝟙 n) b = b := ConcreteCategory.congr_hom (B.map_id n) b
        refine Sigma.ext hb ?_
        have hGen : ∀ (b' : B.obj n) (_ : b' = b)
            (pf : ∀ m (u : m.unop ⟶ n.unop) t, B.map u.op b' = πΔ.app m t →
              B.map (u ≫ 𝟙 n.unop).op b = πΔ.app m t),
            HEq (fun m (u : m.unop ⟶ n.unop) t (ht : B.map u.op b' = πΔ.app m t) ↦
              φ m (u ≫ 𝟙 n.unop) t (pf m u t ht)) φ := by
          intro b' hb' pf; subst hb'
          exact heq_of_eq (by
            funext m u t ht
            have hArg : ∀ (u₁ u₂ : m.unop ⟶ n.unop) (_ : u₁ = u₂) h₁ h₂,
                φ m u₁ t h₁ = φ m u₂ t h₂ := by intro _ _ hu _ _; subst hu; rfl
            exact hArg _ _ (Category.comp_id u) _ _)
        exact hGen _ hb _
      map_comp f g := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨b, φ⟩, hx⟩ ↦ ?_
        apply Subtype.ext
        have hb : B.map (f ≫ g) b = B.map g (B.map f b) :=
          ConcreteCategory.congr_hom (B.map_comp f g) b
        refine Sigma.ext hb ?_
        have hGen : ∀ (b' : B.obj _) (_ : b' = B.map g (B.map f b))
            (pf₁ : ∀ m (u : m.unop ⟶ _) t, B.map u.op b' = πΔ.app m t →
              B.map (u ≫ (f ≫ g).unop).op b = πΔ.app m t)
            (pf₂ : ∀ m (u : m.unop ⟶ _) t, B.map u.op (B.map g (B.map f b)) = πΔ.app m t →
              B.map ((u ≫ g.unop) ≫ f.unop).op b = πΔ.app m t),
            HEq (fun m u t ht ↦ φ m (u ≫ (f ≫ g).unop) t (pf₁ m u t ht))
                (fun m u t ht ↦ φ m ((u ≫ g.unop) ≫ f.unop) t (pf₂ m u t ht)) := by
          intro b' hb' pf₁ pf₂; subst hb'
          exact heq_of_eq (by
            funext m u t ht
            have hArg : ∀ (u₁ u₂ : m.unop ⟶ _) (_ : u₁ = u₂) h₁ h₂,
                φ m u₁ t h₁ = φ m u₂ t h₂ := by intro _ _ hu _ _; subst hu; rfl
            exact hArg _ _ (Category.assoc u g.unop f.unop).symm _ _)
        exact hGen _ hb _ _ }
  let barProj : Bar ⟶ B := { app _ := ↾fun x ↦ x.1.1, naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  ⟨Bar, barProj⟩
def mkBim {B O T E : SSet.{u}} (πΔ : T ⟶ B) (πO : T ⟶ O) (rO : O ⟶ FinitePointed.nerve.{u})
    (q : E ⟶ O) : Σ X : SSet.{u}, X ⟶ B :=
  let barData := mkBar πΔ πO q
  let Bar := barData.1
  let barProj := barData.2
  let Sub : Bar.Subcomplex :=
    fullSubcategory Bar fun v ↦
      let x : Bar.obj (op ⦋0⦌) := HomotopyCategory.objEquiv v
      ∀ (t : T _⦋1⦌) (ht : B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x.1.1 = πΔ.app (op ⦋1⦌) t),
        (∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
          SSet.yonedaEquiv.symm t ≫ πO ≫ rO = nerveEdge f ∧ inert f) →
        inertEdge (q ≫ rO) (SSet.yonedaEquiv.symm
          (x.1.2 (op ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) t ht))
  ⟨(Sub : SSet.{u}), Sub.ι ≫ barProj⟩
abbrev ΔOp : SSet.{u} := nerve ((AsSmall.{u} SimplexCategory)ᵒᵖ)
def AdmitsGeoReal (D : SSet.{u}) : Prop :=
  ∀ d : ΔOp ⟶ D, ∃ dBar : simplicialRightCone ΔOp ⟶ D,
    simplicialRightConeDiagram.app ΔOp ≫ dBar = d ∧ IsColimitDiagram dBar
def PreservesGeoReal {D E : SSet.{u}} (F : D ⟶ E) : Prop :=
  ∀ dBar : simplicialRightCone ΔOp ⟶ D, IsColimitDiagram dBar → IsColimitDiagram (dBar ≫ F)
def IsFiberPushforward {E B : SSet.{u}} (π : E ⟶ B) {b₀ b₁ : B _⦋0⦌}
    (e : (Δ[1] : SSet.{u}) ⟶ B)
    (F : pullback π (SSet.const (X := (Δ[0] : SSet.{u})) b₀) ⟶ pullback π (SSet.const (X := (Δ[0] : SSet.{u})) b₁)) : Prop :=
  ∃ H : pullback π (SSet.const (X := (Δ[0] : SSet.{u})) b₀) ⊗ (Δ[1] : SSet.{u}) ⟶ E,
    (pullback π (SSet.const (X := (Δ[0] : SSet.{u})) b₀) ◁ stdSimplex.δ (1 : Fin 2) ≫ H =
      CartesianMonoidalCategory.fst _ _ ≫ pullback.fst π (SSet.const (X := (Δ[0] : SSet.{u})) b₀)) ∧
    (pullback π (SSet.const (X := (Δ[0] : SSet.{u})) b₀) ◁ stdSimplex.δ (0 : Fin 2) ≫ H =
      CartesianMonoidalCategory.fst _ _ ≫ F ≫ pullback.fst π (SSet.const (X := (Δ[0] : SSet.{u})) b₁)) ∧
    (H ≫ π = CartesianMonoidalCategory.snd _ _ ≫ e) ∧
    ∀ w : (pullback π (SSet.const (X := (Δ[0] : SSet.{u})) b₀)) _⦋0⦌,
      IsCocartesianEdge π
        (CartesianMonoidalCategory.lift (SSet.const w) (𝟙 (Δ[1] : SSet.{u})) ≫ H)
abbrev obj1 : FinitePointed.{u} := FinitePointed.obj 1
abbrev obj2 : FinitePointed.{u} := FinitePointed.obj 2
def ρ20 : (⟨obj2.{u}⟩ : AssocObj.{u}) ⟶ ⟨obj1.{u}⟩ :=
  ⟨(ρ obj2.{u} ⟨0⟩, fun _ ↦ [⟨0⟩]), ⟨fun _ ↦ List.nodup_singleton _, fun j i ↦ by
    rcases j with ⟨j⟩; rcases i with ⟨i⟩; fin_cases j; fin_cases i <;> simp [ρ, obj2, obj1]⟩⟩
def ρ21 : (⟨obj2.{u}⟩ : AssocObj.{u}) ⟶ ⟨obj1.{u}⟩ :=
  ⟨(ρ obj2.{u} ⟨1⟩, fun _ ↦ [⟨1⟩]), ⟨fun _ ↦ List.nodup_singleton _, fun j i ↦ by
    rcases j with ⟨j⟩; rcases i with ⟨i⟩; fin_cases j; fin_cases i <;> simp [ρ, obj2, obj1]⟩⟩
def μ2 : (⟨obj2.{u}⟩ : AssocObj.{u}) ⟶ ⟨obj1.{u}⟩ :=
  ⟨(⟨Option.map (fun _ ↦ ⟨0⟩), rfl⟩, fun _ ↦ [⟨0⟩, ⟨1⟩]),
    ⟨fun _ ↦ by simp, fun j i ↦ by
      rcases j with ⟨j⟩; rcases i with ⟨i⟩; fin_cases j; fin_cases i <;> simp [obj2, obj1]⟩⟩
abbrev pt1 : (Δ[0] : SSet.{u}) ⟶ AssocNerve.{u} := SSet.const (ComposableArrows.mk₀ (⟨obj1.{u}⟩ : AssocObj.{u}))
abbrev pt2 : (Δ[0] : SSet.{u}) ⟶ AssocNerve.{u} := SSet.const (ComposableArrows.mk₀ (⟨obj2.{u}⟩ : AssocObj.{u}))
def isBinaryTensor {CTens : SSet.{u}} (p : CTens ⟶ AssocNerve)
    (T : pullback p pt1 ⊗ pullback p pt1 ⟶ pullback p pt1) : Prop :=
  ∃ (P₀ P₁ M : pullback p pt2 ⟶ pullback p pt1),
    IsFiberPushforward p (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ρ20)) P₀ ∧
    IsFiberPushforward p (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ρ21)) P₁ ∧
    IsFiberPushforward p (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ μ2)) M ∧
    AreHomotopic (CartesianMonoidalCategory.lift P₀ P₁ ≫ T) M
structure ΔLastObj : Type u where
  down : ℕ

abbrev ΔLastHom (k' k : ℕ) : Type :=
  { f : ⦋k' + 1⦌ ⟶ ⦋k + 1⦌ // ∀ i, f.toOrderHom i = Fin.last _ ↔ i = Fin.last _ }

def ΔLastComp {a b c : ℕ} (f : ΔLastHom a b) (g : ΔLastHom b c) : ΔLastHom a c :=
  ⟨f.1 ≫ g.1, fun i ↦ by
    change g.1.toOrderHom (f.1.toOrderHom i) = Fin.last _ ↔ i = Fin.last _
    exact (g.2 _).trans (f.2 i)⟩

instance ΔLastCat : Category.{0, u} ΔLastObj.{u} where
  Hom k' k := ΔLastHom k'.down k.down
  id k := ⟨𝟙 ⦋k.down + 1⦌, fun _ ↦ Iff.rfl⟩
  comp f g := ΔLastComp f g
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

def TensLMObj : Type u := { X : TensObj.{u} // ∀ i, X.2.2.1.1 i ≠ Fin.last _ }
instance TensLMCat : SmallCategory TensLMObj.{u} where
  Hom X Y :=
    { p : AssocHom X.1.1 Y.1.1 × ΔLastHom Y.1.2.1.down X.1.2.1.down //
      ∀ j, IsChain X.1.2.2.1.1 X.1.2.2.1.2 (p.2.1.toOrderHom (Y.1.2.2.1.1 j))
        (p.2.1.toOrderHom (Y.1.2.2.1.2 j)) (p.1.1.2 j) }
  id X := ⟨(assocId X.1.1, ⟨𝟙 ⦋X.1.2.1.down + 1⦌, fun _ ↦ Iff.rfl⟩), fun _ ↦ ⟨rfl, rfl⟩⟩
  comp {X Y _} f g :=
    ⟨(assocComp f.1.1 g.1.1, ΔLastComp g.1.2 f.1.2),
      fun k ↦ IsChain_flatMap X.1.2.2.1.1 X.1.2.2.1.2 Y.1.2.2.1.1 Y.1.2.2.1.2
        (fun x ↦ f.1.2.1.toOrderHom x) f.1.1.1.2 f.2 (g.1.1.1.2 k) _ _ (g.2 k)⟩
  id_comp f := Subtype.ext (Prod.ext (assocComp_id_left f.1.1) (Subtype.ext (Category.comp_id f.1.2.1)))
  comp_id f := Subtype.ext (Prod.ext (assocComp_id_right f.1.1) (Subtype.ext (Category.id_comp f.1.2.1)))
  assoc f g h := Subtype.ext (Prod.ext (assocComp_assoc f.1.1 g.1.1 h.1.1)
    (Subtype.ext (Category.assoc h.1.2.1 g.1.2.1 f.1.2.1).symm))

def LMObj : Type u := { X : TensLMObj.{u} // X.1.2.1 = ⟨0⟩ }
instance lmCat : SmallCategory LMObj.{u} where
  Hom X Y := { f : X.1 ⟶ Y.1 //
    f.1.2.1 = eqToHom (congrArg (fun k : ULift.{u} ℕ ↦ ⦋k.down + 1⦌) (Y.2.trans X.2.symm)) }
  id X := ⟨𝟙 X.1, by simp only [eqToHom_refl]; rfl⟩
  comp f g := ⟨f.1 ≫ g.1,
    (congrArg (· ≫ f.1.1.2.1) g.2).trans <|
      (congrArg (eqToHom _ ≫ ·) f.2).trans (eqToHom_trans _ _)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)
def uLast (k : ULift.{u} ℕ) (x : Fin (k.down + 2)) : Fin 2 := if x = Fin.last _ then 1 else 0
theorem IsChain_uLast {m : ℕ} {k : ULift.{u} ℕ}
    (cL cR : ULift.{u} (Fin m) → Fin (k.down + 2))
    (hL : ∀ i, cL i ≠ Fin.last _) :
    ∀ (L : List (ULift.{u} (Fin m))) (a b : Fin (k.down + 2)),
      a ≠ Fin.last _ →
      IsChain cL cR a b L →
      IsChain (fun _ ↦ (0 : Fin 2)) (fun i ↦ uLast k (cR i)) 0 (uLast k b) L := by
  intro L
  induction L with
  | nil =>
    intro a b ha h
    cases h
    change (0 : Fin 2) = uLast k a
    simp [uLast, ha]
  | cons i rest ih =>
    intro a b _ ⟨_, hrest⟩
    refine IsChain.cons rfl ?_
    cases rest with
    | nil =>
      cases hrest
      rfl
    | cons i' rest' =>
      have hne : cR i ≠ Fin.last _ := hrest.1 ▸ hL i'
      have h0 : uLast k (cR i) = 0 := by simp [uLast, hne]
      rw [h0]
      exact ih _ _ hne hrest

def tensLMToLMObj (X : TensLMObj.{u}) : LMObj.{u} :=
  ⟨⟨⟨X.1.1, ⟨0⟩, ⟨(fun _ ↦ 0, fun i ↦ uLast X.1.2.1 (X.1.2.2.1.2 i)),
    fun i ↦ ⟨Fin.zero_le _, Nat.le_of_lt_succ (uLast X.1.2.1 (X.1.2.2.1.2 i)).isLt⟩⟩⟩, fun _ ↦ Fin.zero_ne_one⟩, rfl⟩

def tensLMToLMMap {X Y : TensLMObj.{u}} (f : X ⟶ Y) : tensLMToLMObj X ⟶ tensLMToLMObj Y :=
  ⟨⟨(f.1.1, ⟨𝟙 ⦋1⦌, fun _ ↦ Iff.rfl⟩), fun j ↦
    IsChain.congr_ends rfl
      (by simp only [uLast, f.1.2.2] :
        uLast Y.1.2.1 (Y.1.2.2.1.2 j) = uLast X.1.2.1 (f.1.2.1.toOrderHom (Y.1.2.2.1.2 j)))
      (IsChain_uLast X.1.2.2.1.1 X.1.2.2.1.2 X.2 (f.1.1.1.2 j) _ _
        (fun h ↦ Y.2 j ((f.1.2.2 _).1 h)) (f.2 j))⟩, rfl⟩

def tensLMToLM : TensLMObj.{u} ⥤ LMObj.{u} where
  obj := tensLMToLMObj.{u}
  map := tensLMToLMMap.{u}
  map_id _ := Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext rfl)))
  map_comp _ _ := Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (Category.comp_id _).symm)))
abbrev LMNerve : SSet.{u} := nerve LMObj.{u}
def lmToAssocF : LMObj.{u} ⥤ AssocObj.{u} where
  obj X := ⟨X.1.1.1⟩
  map f := f.1.1.1
  map_id _ := rfl
  map_comp _ _ := rfl
def lmMap : LMNerve.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap (lmToAssocF.{u} ⋙ assocProj.{u})
def assocToLMF : AssocObj.{u} ⥤ LMObj.{u} where
  obj S := ⟨⟨⟨S.val, ⟨0⟩, ⟨(fun _ ↦ 0, fun _ ↦ 0), fun _ ↦ by simp⟩⟩, fun _ ↦ Fin.zero_ne_one⟩, rfl⟩
  map {X Y} α := ⟨⟨(α, ⟨𝟙 ⦋1⦌, fun _ ↦ Iff.rfl⟩), fun j ↦ by
    have h : ∀ L : List (ULift.{u} (Fin X.val.arity)),
        IsChain (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (0 : Fin 2)) 0 0 L := by
      intro L; induction L with | nil => rfl | cons _ _ ih => exact ⟨rfl, ih⟩
    exact h (α.1.2 j)⟩, rfl⟩
  map_id _ := Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
  map_comp _ _ := Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
def assocToLM : AssocNerve.{u} ⟶ LMNerve.{u} := nerveMap assocToLMF.{u}
def assocToTensLMF : AssocObj.{u} ⥤ TensLMObj.{u} where
  obj S := (assocToLMF.{u}.obj S).1
  map α := (assocToLMF.{u}.map α).1
  map_id _ := Subtype.ext (Prod.ext rfl rfl)
  map_comp _ _ := Subtype.ext (Prod.ext rfl rfl)
abbrev ΔLastOpNerve : SSet.{u} := nerve ΔLastObj.{u}ᵒᵖ
abbrev TensLMNerve : SSet.{u} := nerve TensLMObj.{u}
def tensLMToDeltaF : TensLMObj.{u} ⥤ ΔLastObj.{u}ᵒᵖ where
  obj X := op ⟨X.1.2.1.down⟩
  map f := Quiver.Hom.op (X := (⟨_⟩ : ΔLastObj.{u})) (Y := ⟨_⟩) f.1.2
  map_id _ := rfl
  map_comp _ _ := rfl
def tensLMToDelta : TensLMNerve.{u} ⟶ ΔLastOpNerve.{u} :=
  { app _ := ↾fun X ↦ (tensLMToDeltaF.{u}.mapComposableArrows _).obj X
    naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
def tensLMToLMNerve : TensLMNerve.{u} ⟶ LMNerve.{u} := nerveMap tensLMToLM.{u}
def d1_last : (⟨0⟩ : ΔLastObj.{u}) ⟶ ⟨1⟩ :=
  ⟨SimplexCategory.δ (1 : Fin 3), fun i ↦ by fin_cases i <;> decide⟩
def s0_last : (⟨1⟩ : ΔLastObj.{u}) ⟶ ⟨0⟩ :=
  ⟨SimplexCategory.σ (0 : Fin 2), fun i ↦ by fin_cases i <;> decide⟩
def d13_last : (⟨1⟩ : ΔLastObj.{u}) ⟶ ⟨2⟩ :=
  ⟨SimplexCategory.δ (1 : Fin 4), fun i ↦ by fin_cases i <;> decide⟩
def d23_last : (⟨1⟩ : ΔLastObj.{u}) ⟶ ⟨2⟩ :=
  ⟨SimplexCategory.δ (2 : Fin 4), fun i ↦ by fin_cases i <;> decide⟩

theorem ΔLastHom_val_of_op_id {a b c : ℕ}
    (ha : (op (⟨c⟩ : ΔLastObj.{u})) = op ⟨a⟩)
    (hb : (op (⟨c⟩ : ΔLastObj.{u})) = op ⟨b⟩)
    (f : (⟨b⟩ : ΔLastObj.{u}) ⟶ ⟨a⟩)
    (h : (𝟙 (op (⟨c⟩ : ΔLastObj.{u}))) = eqToHom ha ≫ f.op ≫ eqToHom hb.symm)
    (y : Fin (b + 2)) :
    (f.1.toOrderHom y).val = y.val := by
  have ha' : c = a := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) ha
  have hb' : c = b := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) hb
  subst ha'; subst hb'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  have hmf : (𝟙 (⟨c⟩ : ΔLastObj.{u})) = f := Quiver.Hom.op_inj h
  rw [← hmf]; rfl

theorem ΔLastHom_val_of_op_eq {a b a' b' : ℕ}
    (ha : (op (⟨a'⟩ : ΔLastObj.{u})) = op ⟨a⟩)
    (hb : (op (⟨b'⟩ : ΔLastObj.{u})) = op ⟨b⟩)
    (f : (⟨b⟩ : ΔLastObj.{u}) ⟶ ⟨a⟩) (m0 : (⟨b'⟩ : ΔLastObj.{u}) ⟶ ⟨a'⟩)
    (h : m0.op = eqToHom ha ≫ f.op ≫ eqToHom hb.symm)
    (y : Fin (b + 2)) :
    (f.1.toOrderHom y).val =
      (m0.1.toOrderHom ⟨y.val, by have hb' : b' = b := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) hb; exact hb'.symm ▸ y.isLt⟩).val := by
  have ha' : a' = a := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) ha
  have hb' : b' = b := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) hb
  subst ha'; subst hb'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  have hmf : m0 = f := Quiver.Hom.op_inj h
  subst hmf; rfl

theorem ΔLastHom_val_of_mk₁_id {a b : ℕ} {x y : ΔLastObj.{u}ᵒᵖ} (m0 : x ⟶ y) (v : Fin 2)
    (ha : (ComposableArrows.mk₁ m0).obj v = op ⟨a⟩)
    (hb : (ComposableArrows.mk₁ m0).obj v = op ⟨b⟩)
    (f : (⟨b⟩ : ΔLastObj.{u}) ⟶ ⟨a⟩)
    (hle : v ≤ v)
    (h : (ComposableArrows.mk₁ m0).map (homOfLE hle) = eqToHom ha ≫ f.op ≫ eqToHom hb.symm)
    (z : Fin (b + 2)) :
    (f.1.toOrderHom z).val = z.val := by
  have h1 : (ComposableArrows.mk₁ m0).map (homOfLE hle) = 𝟙 ((ComposableArrows.mk₁ m0).obj v) :=
    (ComposableArrows.mk₁ m0).map_id v
  rw [h1] at h
  generalize (ComposableArrows.mk₁ m0).obj v = c at ha hb h
  rcases c with ⟨⟨c⟩⟩
  exact ΔLastHom_val_of_op_id ha hb f h z

theorem ΔLastHom_val_of_mk₁_01 {a b a' b' : ℕ} (m0 : (⟨b'⟩ : ΔLastObj.{u}) ⟶ ⟨a'⟩)
    (ha : (ComposableArrows.mk₁ m0.op).obj 0 = op ⟨a⟩)
    (hb : (ComposableArrows.mk₁ m0.op).obj 1 = op ⟨b⟩)
    (f : (⟨b⟩ : ΔLastObj.{u}) ⟶ ⟨a⟩)
    (hle : (0 : Fin 2) ≤ 1)
    (h : (ComposableArrows.mk₁ m0.op).map (homOfLE hle) = eqToHom ha ≫ f.op ≫ eqToHom hb.symm)
    (z : Fin (b + 2)) :
    (f.1.toOrderHom z).val =
      (m0.1.toOrderHom ⟨z.val, by
        have hb' : b' = b := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) hb
        exact hb'.symm ▸ z.isLt⟩).val :=
  ΔLastHom_val_of_op_eq ha hb f m0 h z

theorem col_s0_last (y : Fin 3) :
    (if (s0_last.{u}.1.toOrderHom y).val = 0 then (0 : Fin 2) else 1) = (if y.val ≤ 1 then 0 else 1) := by
  fin_cases y <;> decide
theorem d23_d1_last (y : Fin 2) :
    (d23_last.{u}.1.toOrderHom y.succ).val = (d1_last.{u}.1.toOrderHom y).val + 1 := by
  fin_cases y <;> decide

def fhomD23Last {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) : ΔLastHom (fk21.{u} v₂).down (fk21.{u} v₁).down :=
  match v₁, v₂, h with
  | ⟨0, _⟩, ⟨0, _⟩, _ => ⟨𝟙 ⦋3⦌, fun _ ↦ Iff.rfl⟩
  | ⟨0, _⟩, ⟨1, _⟩, _ => d23_last.{u}
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h)
  | ⟨1, _⟩, ⟨1, _⟩, _ => ⟨𝟙 ⦋2⦌, fun _ ↦ Iff.rfl⟩

theorem fhomD23Last_id (v : Fin 2) (h : v ≤ v) :
    fhomD23Last.{u} h = ⟨𝟙 ⦋(fk21.{u} v).down + 1⦌, fun _ ↦ Iff.rfl⟩ := by
  fin_cases v <;> rfl

theorem fhomD23Last_comp {v₁ v₂ v₃ : Fin 2} (h₁ : v₁ ≤ v₂) (h₂ : v₂ ≤ v₃) (h₁₃ : v₁ ≤ v₃) :
    fhomD23Last.{u} h₁₃ = ΔLastComp (fhomD23Last.{u} h₂) (fhomD23Last.{u} h₁) := by
  induction v₁ using fin2_cases <;> induction v₂ using fin2_cases <;> induction v₃ using fin2_cases <;>
    (try exact absurd h₁ (by decide)) <;>
    (try exact absurd h₂ (by decide)) <;>
    (apply Subtype.ext; dsimp [fk21, fhomD23Last, ΔLastComp]; simp)

def fhomD13Last {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) : ΔLastHom (fk21.{u} v₂).down (fk21.{u} v₁).down :=
  match v₁, v₂, h with
  | ⟨0, _⟩, ⟨0, _⟩, _ => ⟨𝟙 ⦋3⦌, fun _ ↦ Iff.rfl⟩
  | ⟨0, _⟩, ⟨1, _⟩, _ => d13_last.{u}
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h)
  | ⟨1, _⟩, ⟨1, _⟩, _ => ⟨𝟙 ⦋2⦌, fun _ ↦ Iff.rfl⟩

theorem eq_mk₁_d23_last_aux (vi vj : Fin 2) (h : vi ≤ vj) :
    (ComposableArrows.mk₁ d23_last.{u}.op).map (homOfLE h) =
    eqToHom (by induction vi using fin2_cases <;> rfl :
      (ComposableArrows.mk₁ d23_last.{u}.op).obj vi = op (⟨(fk21.{u} vi).down⟩ : ΔLastObj.{u})) ≫
      (Quiver.Hom.op (X := (⟨(fk21.{u} vj).down⟩ : ΔLastObj.{u})) (Y := ⟨(fk21.{u} vi).down⟩) (fhomD23Last.{u} h)) ≫
      eqToHom (by induction vj using fin2_cases <;> rfl :
        op (⟨(fk21.{u} vj).down⟩ : ΔLastObj.{u}) = (ComposableArrows.mk₁ d23_last.{u}.op).obj vj) := by
  induction vi using fin2_cases <;> induction vj using fin2_cases
  · exact eq_eqToHom_comp_eqToHom rfl _ _
  · exact eq_eqToHom_comp_eqToHom rfl _ _
  · exact absurd h (by decide)
  · exact eq_eqToHom_comp_eqToHom rfl _ _

theorem eq_mk₁_d23_last {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌)
    (F : ComposableArrows ΔLastObj.{u}ᵒᵖ m.unop.len)
    (hobj : ∀ i, F.obj i = op (⟨(fk21.{u} (u.toOrderHom i)).down⟩ : ΔLastObj.{u}))
    (hmap : ∀ {i j} (g : i ⟶ j),
      (eqToHom (hobj i).symm ≫ F.map g ≫ eqToHom (hobj j)).unop.1 =
        (fhomD23Last.{u} (u.toOrderHom.monotone (leOfHom g))).1) :
    ΔLastOpNerve.{u}.map u.op (ComposableArrows.mk₁ d23_last.{u}.op) = F := by
  have hobj' : ∀ i, (ComposableArrows.mk₁ d23_last.{u}.op).obj (u.toOrderHom i) = op (⟨(fk21.{u} (u.toOrderHom i)).down⟩ : ΔLastObj.{u}) := fun i ↦ by
    generalize u.toOrderHom i = vi; induction vi using fin2_cases <;> rfl
  refine CategoryTheory.Functor.ext (fun i ↦ (hobj' i).trans (hobj i).symm) (fun i j g ↦ ?_)
  change (ComposableArrows.mk₁ d23_last.{u}.op).map (homOfLE (u.toOrderHom.monotone (leOfHom g))) = _
  have hm : F.map g = eqToHom (hobj i) ≫ (Quiver.Hom.op (X := (⟨(fk21.{u} (u.toOrderHom j)).down⟩ : ΔLastObj.{u})) (Y := ⟨(fk21.{u} (u.toOrderHom i)).down⟩) (fhomD23Last.{u} (u.toOrderHom.monotone (leOfHom g)))) ≫ eqToHom (hobj j).symm := by
    have h1 : eqToHom (hobj i).symm ≫ F.map g ≫ eqToHom (hobj j) =
        Quiver.Hom.op (X := (⟨(fk21.{u} (u.toOrderHom j)).down⟩ : ΔLastObj.{u})) (Y := ⟨(fk21.{u} (u.toOrderHom i)).down⟩) (fhomD23Last.{u} (u.toOrderHom.monotone (leOfHom g))) :=
      Quiver.Hom.unop_inj (Subtype.ext (hmap g))
    calc F.map g = eqToHom (hobj i) ≫ (eqToHom (hobj i).symm ≫ F.map g ≫ eqToHom (hobj j)) ≫ eqToHom (hobj j).symm := by simp
      _ = _ := by rw [h1]
  rw [hm, eq_mk₁_d23_last_aux (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone (leOfHom g))]
  exact eqToHom_conj_trans _ _ _ _ _

theorem eq_mk₁_d13_last_aux (vi vj : Fin 2) (h : vi ≤ vj) :
    (ComposableArrows.mk₁ d13_last.{u}.op).map (homOfLE h) =
    eqToHom (by induction vi using fin2_cases <;> rfl :
      (ComposableArrows.mk₁ d13_last.{u}.op).obj vi = op (⟨(fk21.{u} vi).down⟩ : ΔLastObj.{u})) ≫
      (Quiver.Hom.op (X := (⟨(fk21.{u} vj).down⟩ : ΔLastObj.{u})) (Y := ⟨(fk21.{u} vi).down⟩) (fhomD13Last.{u} h)) ≫
      eqToHom (by induction vj using fin2_cases <;> rfl :
        op (⟨(fk21.{u} vj).down⟩ : ΔLastObj.{u}) = (ComposableArrows.mk₁ d13_last.{u}.op).obj vj) := by
  induction vi using fin2_cases <;> induction vj using fin2_cases
  · exact eq_eqToHom_comp_eqToHom rfl _ _
  · exact eq_eqToHom_comp_eqToHom rfl _ _
  · exact absurd h (by decide)
  · exact eq_eqToHom_comp_eqToHom rfl _ _

theorem eq_mk₁_d13_last {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌)
    (F : ComposableArrows ΔLastObj.{u}ᵒᵖ m.unop.len)
    (hobj : ∀ i, F.obj i = op (⟨(fk21.{u} (u.toOrderHom i)).down⟩ : ΔLastObj.{u}))
    (hmap : ∀ {i j} (g : i ⟶ j),
      (eqToHom (hobj i).symm ≫ F.map g ≫ eqToHom (hobj j)).unop.1 =
        (fhomD13Last.{u} (u.toOrderHom.monotone (leOfHom g))).1) :
    ΔLastOpNerve.{u}.map u.op (ComposableArrows.mk₁ d13_last.{u}.op) = F := by
  have hobj' : ∀ i, (ComposableArrows.mk₁ d13_last.{u}.op).obj (u.toOrderHom i) = op (⟨(fk21.{u} (u.toOrderHom i)).down⟩ : ΔLastObj.{u}) := fun i ↦ by
    generalize u.toOrderHom i = vi; induction vi using fin2_cases <;> rfl
  refine CategoryTheory.Functor.ext (fun i ↦ (hobj' i).trans (hobj i).symm) (fun i j g ↦ ?_)
  change (ComposableArrows.mk₁ d13_last.{u}.op).map (homOfLE (u.toOrderHom.monotone (leOfHom g))) = _
  have hm : F.map g = eqToHom (hobj i) ≫ (Quiver.Hom.op (X := (⟨(fk21.{u} (u.toOrderHom j)).down⟩ : ΔLastObj.{u})) (Y := ⟨(fk21.{u} (u.toOrderHom i)).down⟩) (fhomD13Last.{u} (u.toOrderHom.monotone (leOfHom g)))) ≫ eqToHom (hobj j).symm := by
    have h1 : eqToHom (hobj i).symm ≫ F.map g ≫ eqToHom (hobj j) =
        Quiver.Hom.op (X := (⟨(fk21.{u} (u.toOrderHom j)).down⟩ : ΔLastObj.{u})) (Y := ⟨(fk21.{u} (u.toOrderHom i)).down⟩) (fhomD13Last.{u} (u.toOrderHom.monotone (leOfHom g))) :=
      Quiver.Hom.unop_inj (Subtype.ext (hmap g))
    calc F.map g = eqToHom (hobj i) ≫ (eqToHom (hobj i).symm ≫ F.map g ≫ eqToHom (hobj j)) ≫ eqToHom (hobj j).symm := by simp
      _ = _ := by rw [h1]
  rw [hm, eq_mk₁_d13_last_aux (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone (leOfHom g))]
  exact eqToHom_conj_trans _ _ _ _ _

theorem fhomD13End_val_eq_last {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) :
    (fhomD13End.{u} h).1 = (fhomD13Last.{u} h).1 := by
  induction v₁ using fin2_cases <;> induction v₂ using fin2_cases <;> first | (exact absurd h (by decide)) | rfl
theorem fhomD23End_val_eq_last {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) :
    (fhomD23End.{u} h).1 = (fhomD23Last.{u} h).1 := by
  induction v₁ using fin2_cases <;> induction v₂ using fin2_cases <;> first | (exact absurd h (by decide)) | rfl

theorem eqConstΔLast {n : ℕ} (F G : ComposableArrows ΔLastObj.{u}ᵒᵖ n)
    (hF : ∀ i, F.obj i = op ⟨0⟩) (hG : ∀ i, G.obj i = op ⟨0⟩) : F = G := by
  refine CategoryTheory.Functor.ext (fun i ↦ (hF i).trans (hG i).symm) fun i j g ↦ ?_
  have hSub : ∀ (a b : (op (⟨0⟩ : ΔLastObj.{u})) ⟶ op ⟨0⟩), a = b := fun a b ↦
    Quiver.Hom.unop_inj (Subtype.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ by
      fin_cases t
      · have ha : a.unop.1.toOrderHom 0 ≠ 1 := fun h ↦ absurd ((a.unop.2 0).1 h) (by decide)
        have hb : b.unop.1.toOrderHom 0 ≠ 1 := fun h ↦ absurd ((b.unop.2 0).1 h) (by decide)
        have ha0 : a.unop.1.toOrderHom 0 = 0 := Fin.ext (by
          have hlt : (a.unop.1.toOrderHom 0).val < 2 := (a.unop.1.toOrderHom 0).isLt
          have hne : (a.unop.1.toOrderHom 0).val ≠ 1 := fun hv ↦ ha (Fin.ext hv); change (a.unop.1.toOrderHom 0).val = 0; omega)
        have hb0 : b.unop.1.toOrderHom 0 = 0 := Fin.ext (by
          have hlt : (b.unop.1.toOrderHom 0).val < 2 := (b.unop.1.toOrderHom 0).isLt
          have hne : (b.unop.1.toOrderHom 0).val ≠ 1 := fun hv ↦ hb (Fin.ext hv); change (b.unop.1.toOrderHom 0).val = 0; omega)
        exact ha0.trans hb0.symm
      · exact ((a.unop.2 1).2 rfl).trans ((b.unop.2 1).2 rfl).symm))))
  have hEq : ∀ {x y : ΔLastObj.{u}ᵒᵖ} (_ : x = op ⟨0⟩) (_ : y = op ⟨0⟩) (f₁ f₂ : x ⟶ y), f₁ = f₂ := by
    intro x y hx hy f₁ f₂; subst hx; subst hy; exact hSub f₁ f₂
  exact hEq (hF i) (hF j) _ _
def shiftTensEndToLM (k : ULift.{u} ℕ) (a : Fin (k.down + 1)) (ha : a.val < k.down)
    {m : SimplexCategoryᵒᵖ} (t : TensEndNerve.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩) : TensLMNerve.obj m :=
  let tE := shiftTensEnd k a t ht
  { obj i := ⟨tE.obj i, fun s ↦ by
      dsimp [tE, shiftTensEnd]; split_ifs <;> (intro h; have := congrArg Fin.val h; simp at this; omega)⟩
    map {i j} g := ⟨((tE.map g).1.1, ⟨𝟙 ⦋k.down + 1⦌, fun _ ↦ Iff.rfl⟩), (tE.map g).2⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.1) h)) rfl)
    map_comp f g := Subtype.ext (Prod.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) rfl) }
def shiftTensLM (k : ULift.{u} ℕ) {m : SimplexCategoryᵒᵖ} (t : TensLMNerve.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).1.2.1 = ⟨0⟩) : TensLMNerve.obj m :=
  { obj i := ⟨⟨(t.obj i).1.1, k,
      ⟨(fun _ ↦ (Fin.last k.down).castSucc,
        fun s ↦ if ((t.obj i).1.2.2.1.2 s).val = 0 then (Fin.last k.down).castSucc
          else Fin.last _),
       fun s ↦ by dsimp only; split_ifs <;> exact ⟨Fin.le_iff_val_le_val.2 (by simp), by simp⟩⟩⟩,
      fun _ ↦ Fin.castSucc_ne_last _⟩
    map {i j} g := ⟨((t.map g).1.1, ⟨𝟙 ⦋k.down + 1⦌, fun _ ↦ Iff.rfl⟩), fun s ↦ by
      have hi : (t.obj i).1.2.1 = ⟨0⟩ := ht i
      have hj : (t.obj j).1.2.1 = ⟨0⟩ := ht j
      have hc0 : ∀ r, ((t.obj i).1.2.2.1.1 r).val = 0 := fun r ↦ by
        have hne := (t.obj i).2 r; have hlt := ((t.obj i).1.2.2.1.1 r).isLt; have hi_d := congrArg ULift.down hi; dsimp only at hi_d
        by_contra h0; exact hne (Fin.ext (by simp [hi_d]; omega))
      have hLift : ∀ (L : List (ULift.{u} (Fin (t.obj i).1.1.arity)))
          (p₀ q₀ : Fin ((t.obj i).1.2.1.down + 2)),
          IsChain (t.obj i).1.2.2.1.1 (t.obj i).1.2.2.1.2 p₀ q₀ L →
          IsChain (fun _ ↦ (Fin.last k.down).castSucc)
            (fun r ↦ if ((t.obj i).1.2.2.1.2 r).val = 0 then (Fin.last k.down).castSucc
              else Fin.last _)
            (if p₀.val = 0 then (Fin.last k.down).castSucc else Fin.last _)
            (if q₀.val = 0 then (Fin.last k.down).castSucc else Fin.last _) L :=
        fun _ _ _ h ↦ IsChain.map
          (fun x : Fin ((t.obj i).1.2.1.down + 2) ↦ if x.val = 0 then (Fin.last k.down).castSucc else Fin.last _)
          (fun r ↦ by simp [hc0 r]) (fun _ ↦ rfl) h
      have hval : ∀ x : Fin ((t.obj j).1.2.1.down + 2),
          ((t.map g).1.2.1.toOrderHom x).val = x.val := by
        intro x
        have hx : x.val = 0 ∨ x.val = 1 := by have h1 := x.isLt; have h2 := congrArg ULift.down hj; dsimp only at h2; omega
        rcases hx with hx0 | hx1
        · have hne : x ≠ Fin.last _ := fun h ↦ by
            have hv := congrArg Fin.val h; have hj_d := congrArg ULift.down hj; dsimp only at hj_d; simp only [Fin.val_last, hj_d] at hv; omega
          have hfne : (t.map g).1.2.1.toOrderHom x ≠ Fin.last _ :=
            fun h ↦ hne ((t.map g).1.2.2 x |>.1 h)
          have hlt : ((t.map g).1.2.1.toOrderHom x).val < (t.obj i).1.2.1.down + 2 := ((t.map g).1.2.1.toOrderHom x).isLt
          have hi_d := congrArg ULift.down hi; dsimp only at hi_d
          by_contra hnz; exact hfne (Fin.ext (by change ((t.map g).1.2.1.toOrderHom x).val = (t.obj i).1.2.1.down + 1; omega))
        · have hxlast : x = Fin.last _ := Fin.ext (by have h2 := congrArg ULift.down hj; dsimp only at h2; simp [h2, hx1])
          subst hxlast; rw [(t.map g).1.2.2 (Fin.last _) |>.2 rfl]; simp [hi, hj]
      have hj0 : ((t.obj j).1.2.2.1.1 s).val = 0 := by
        have hne := (t.obj j).2 s; have hlt := ((t.obj j).1.2.2.1.1 s).isLt; have hj_d := congrArg ULift.down hj; dsimp only at hj_d
        by_contra h0; exact hne (Fin.ext (by have hj_d := congrArg ULift.down hj; dsimp only at hj_d; simp only [Fin.val_last, hj_d]; omega))
      have hChain := hLift ((t.map g).1.1.1.2 s) _ _ ((t.map g).2 s)
      exact IsChain.congr_ends (by simp [hval, hj0]) (by simp [hval]) hChain⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := t.map_id i; exact congrArg (fun p ↦ p.1.1) h)) rfl)
    map_comp f g := Subtype.ext (Prod.ext ((by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) rfl) }
def collapseS0LastCol (v : Fin 2) (r : ℕ) : Fin 2 :=
  if v = 0 then (if r = 0 then 0 else 1) else (if r ≤ 1 then 0 else 1)

theorem collapseS0Last_hcol0_aux {a : ℕ} (v : Fin 2)
    (hq : (ComposableArrows.mk₁ s0_last.{u}.op).obj v = op (⟨a⟩ : ΔLastObj.{u}))
    (x : Fin (a + 2)) (hne : x ≠ Fin.last _) :
    collapseS0LastCol v x.val = 0 := by
  induction v using fin2_cases
  · have h0 : a = 0 := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) hq.symm
    have hrv : x.val = 0 := by
      have hlt : x.val < a + 2 := x.isLt
      by_contra hnz; exact hne (Fin.ext (by simp only [Fin.val_last, h0]; omega))
    simp [collapseS0LastCol, hrv]
  · have h1 : a = 1 := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) hq.symm
    have hrv : x.val ≤ 1 := by
      have hlt : x.val < a + 2 := x.isLt
      by_contra hgt; exact hne (Fin.ext (by simp only [Fin.val_last, h1]; omega))
    simp [collapseS0LastCol, hrv]

theorem collapseS0Last_hval_aux {ai aj : ℕ} (vi vj : Fin 2) (hle : vi ≤ vj)
    (hi : (ComposableArrows.mk₁ s0_last.{u}.op).obj vi = op (⟨ai⟩ : ΔLastObj.{u}))
    (hj : (ComposableArrows.mk₁ s0_last.{u}.op).obj vj = op (⟨aj⟩ : ΔLastObj.{u}))
    (f : (⟨aj⟩ : ΔLastObj.{u}) ⟶ ⟨ai⟩)
    (hmap : (ComposableArrows.mk₁ s0_last.{u}.op).map (homOfLE hle) =
      eqToHom hi ≫ f.op ≫ eqToHom hj.symm)
    (x : Fin (aj + 2)) :
    collapseS0LastCol vi (f.1.toOrderHom x).val = collapseS0LastCol vj x.val := by
  induction vi using fin2_cases <;> induction vj using fin2_cases
  · rw [ΔLastHom_val_of_mk₁_id _ _ hi hj f _ hmap x]
  · have hj1 : aj = 1 := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) hj.symm
    rw [ΔLastHom_val_of_mk₁_01 s0_last.{u} hi hj f _ hmap x]
    dsimp only [collapseS0LastCol]
    exact col_s0_last.{u} ⟨x.val, by subst hj1; exact x.isLt⟩
  · exact absurd hle (by decide)
  · rw [ΔLastHom_val_of_mk₁_id _ _ hi hj f _ hmap x]

def collapseS0Last {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensLMNerve.obj m)
    (ht : ΔLastOpNerve.map u.op (ComposableArrows.mk₁ s0_last.op) =
      tensLMToDelta.app m t) : TensLMNerve.obj m :=
  { obj i := ⟨⟨(t.obj i).1.1, ⟨0⟩,
      ⟨(fun _ ↦ 0, fun s ↦ collapseS0LastCol (u.toOrderHom i) ((t.obj i).1.2.2.1.2 s).val),
       fun _ ↦ ⟨Fin.zero_le _, Nat.le_of_lt_succ (collapseS0LastCol _ _).isLt⟩⟩⟩, fun _ ↦ Fin.zero_ne_one⟩
    map {i j} g := ⟨((t.map g).1.1, ⟨𝟙 ⦋1⦌, fun _ ↦ Iff.rfl⟩), fun s ↦ by
      have hcol0 : ∀ (q : Fin (m.unop.len + 1)) (r : ULift.{u} (Fin (t.obj q).1.1.arity)),
          collapseS0LastCol (u.toOrderHom q) ((t.obj q).1.2.2.1.1 r).val = 0 := fun q r ↦
        collapseS0Last_hcol0_aux (u.toOrderHom q) (CategoryTheory.Functor.congr_obj ht q)
          ((t.obj q).1.2.2.1.1 r) ((t.obj q).2 r)
      have hLift : ∀ (L : List (ULift.{u} (Fin (t.obj i).1.1.arity)))
          (p₀ q₀ : Fin ((t.obj i).1.2.1.down + 2)),
          IsChain (t.obj i).1.2.2.1.1 (t.obj i).1.2.2.1.2 p₀ q₀ L →
          IsChain (fun _ ↦ (0 : Fin 2)) (fun r ↦ collapseS0LastCol (u.toOrderHom i) ((t.obj i).1.2.2.1.2 r).val)
            (collapseS0LastCol (u.toOrderHom i) p₀.val) (collapseS0LastCol (u.toOrderHom i) q₀.val) L :=
        fun _ _ _ h ↦ IsChain.map (fun x ↦ collapseS0LastCol (u.toOrderHom i) x.val) (fun r ↦ (hcol0 i r).symm) (fun _ ↦ rfl) h
      have hval : ∀ x : Fin ((t.obj j).1.2.1.down + 2),
          collapseS0LastCol (u.toOrderHom i) ((t.map g).1.2.1.toOrderHom x).val =
            collapseS0LastCol (u.toOrderHom j) x.val :=
        collapseS0Last_hval_aux (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone (leOfHom g))
          (CategoryTheory.Functor.congr_obj ht i) (CategoryTheory.Functor.congr_obj ht j)
          (t.map g).1.2 (CategoryTheory.Functor.congr_hom ht g)
      have hChain := hLift ((t.map g).1.1.1.2 s) _ _ ((t.map g).2 s)
      exact IsChain.congr_ends ((hcol0 j s).symm.trans (hval _).symm) (hval _).symm hChain⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := t.map_id i; exact congrArg (fun p ↦ p.1.1) h)) rfl)
    map_comp f g := Subtype.ext (Prod.ext ((by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) rfl) }
theorem fhomD13End_preserves_last {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) :
    ∀ r, (fhomD13End.{u} h).1.toOrderHom r = Fin.last _ ↔ r = Fin.last _ := by
  fin_cases v₁ <;> fin_cases v₂
  · intro _; exact Iff.rfl
  · exact d13_last.{u}.2
  · exact absurd h (by decide)
  · intro _; exact Iff.rfl

theorem fhomD23End_preserves_last {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) :
    ∀ r, (fhomD23End.{u} h).1.toOrderHom r = Fin.last _ ↔ r = Fin.last _ := by
  fin_cases v₁ <;> fin_cases v₂
  · intro _; exact Iff.rfl
  · exact d23_last.{u}.2
  · exact absurd h (by decide)
  · intro _; exact Iff.rfl

def embedD13LeftL {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op (ComposableArrows.mk₁ d1_end.op) =
      tensEndToDelta.app m t) : TensLMNerve.obj m :=
  let tE := embedD13Left u t ht
  { obj i := ⟨tE.obj i, fun s h ↦ by
      have hlt := ((t.obj i).2.2.1.1 s).isLt
      have hki := hki_d1_end.{u} u t ht i
      have hv : ((t.obj i).2.2.1.1 s).val = (fk21.{u} (u.toOrderHom i)).down + 1 := congrArg Fin.val h
      omega⟩
    map {i j} g := ⟨((tE.map g).1.1, ⟨(tE.map g).1.2.1, fhomD13End_preserves_last.{u} (u.toOrderHom.monotone (leOfHom g))⟩), (tE.map g).2⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.2.1) h))))
    map_comp f g := Subtype.ext (Prod.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.2.1) h)))) }
def embedD13RightL {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensLMNerve.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).1.2.1 = ⟨0⟩) : TensLMNerve.obj m :=
  let tE := embedD13Right u
    { obj i := (t.obj i).1
      map {i j} g := ⟨((t.map g).1.1, ⟨(t.map g).1.2.1, by
        have hi := ht i; have hj := ht j
        refine ⟨?_, (t.map g).1.2.2 (Fin.last _) |>.2 rfl⟩
        have hne : (0 : Fin ((t.obj j).1.2.1.down + 2)) ≠ Fin.last _ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hfne : (t.map g).1.2.1.toOrderHom 0 ≠ Fin.last _ :=
          fun h ↦ hne ((t.map g).1.2.2 0 |>.1 h)
        have hlt : ((t.map g).1.2.1.toOrderHom 0).val < (t.obj i).1.2.1.down + 2 := ((t.map g).1.2.1.toOrderHom 0).isLt
        have hi' := congrArg ULift.down hi; dsimp only at hi'
        by_contra h0
        have hne0 : ((t.map g).1.2.1.toOrderHom 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        exact hfne (Fin.ext (by change ((t.map g).1.2.1.toOrderHom 0).val = (t.obj i).1.2.1.down + 1; omega))⟩), (t.map g).2⟩
      map_id i := Subtype.ext (Prod.ext ((by have h := t.map_id i; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := t.map_id i; exact congrArg (fun p ↦ p.1.2.1) h))))
      map_comp f g := Subtype.ext (Prod.ext ((by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.2.1) h)))) } ht
  { obj i := ⟨tE.obj i, fun s ↦ by
      have hi := ht i
      have h0 : ((t.obj i).1.2.2.1.1 s).val = 0 := by
        have hne := (t.obj i).2 s; have hlt := ((t.obj i).1.2.2.1.1 s).isLt; have hi' := congrArg ULift.down hi; dsimp only at hi'
        by_contra hnz; exact hne (Fin.ext (by simp [hi']; omega))
      dsimp [tE, embedD13Right]; simp [h0, Fin.ext_iff]⟩
    map {i j} g := ⟨((tE.map g).1.1, ⟨(tE.map g).1.2.1, fhomD13End_preserves_last.{u} (u.toOrderHom.monotone (leOfHom g))⟩), (tE.map g).2⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.2.1) h))))
    map_comp f g := Subtype.ext (Prod.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.2.1) h)))) }
def embedD23LeftL {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩) : TensLMNerve.obj m :=
  let tE := embedD23Left u t ht
  { obj i := ⟨tE.obj i, fun s ↦ by
      dsimp only [tE, embedD23Left]
      have hpos : 0 < (fk21.{u} (u.toOrderHom i)).down := by dsimp [fk21]; split_ifs <;> decide
      split_ifs
      · intro h; have := congrArg Fin.val h; simp at this
      · intro h; have := congrArg Fin.val h; simp at this; omega⟩
    map {i j} g := ⟨((tE.map g).1.1, ⟨(tE.map g).1.2.1, fhomD23End_preserves_last.{u} (u.toOrderHom.monotone (leOfHom g))⟩), (tE.map g).2⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.2.1) h))))
    map_comp f g := Subtype.ext (Prod.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.2.1) h)))) }
theorem hki_d1_last {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensLMNerve.{u}.obj m)
    (ht : ΔLastOpNerve.{u}.map u.op (ComposableArrows.mk₁ d1_last.{u}.op) = tensLMToDelta.{u}.app m t)
    (i : Fin (m.unop.len + 1)) :
    (t.obj i).1.2.1.down + 2 = (fk21.{u} (u.toOrderHom i)).down + 1 := by
  have hi := CategoryTheory.Functor.congr_obj ht i
  have h' : (t.obj i).1.2.1 = if u.toOrderHom i = 0 then ⟨1⟩ else ⟨0⟩ := by
    change (ComposableArrows.mk₁ d1_last.{u}.op).obj (u.toOrderHom i) = op ⟨(t.obj i).1.2.1.down⟩ at hi
    have := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) hi.symm
    generalize u.toOrderHom i = vi at this ⊢; induction vi using fin2_cases <;> exact ULift.ext this
  rw [h']; generalize u.toOrderHom i = vi; induction vi using fin2_cases <;> rfl

theorem embedD23RightL_hf_aux {ai aj : ℕ} (vi vj : Fin 2) (hle : vi ≤ vj)
    (hi : (ComposableArrows.mk₁ d1_last.{u}.op).obj vi = op (⟨ai⟩ : ΔLastObj.{u}))
    (hj : (ComposableArrows.mk₁ d1_last.{u}.op).obj vj = op (⟨aj⟩ : ΔLastObj.{u}))
    (f : (⟨aj⟩ : ΔLastObj.{u}) ⟶ ⟨ai⟩)
    (hmap : (ComposableArrows.mk₁ d1_last.{u}.op).map (homOfLE hle) =
      eqToHom hi ≫ f.op ≫ eqToHom hj.symm)
    (x : Fin (aj + 2))
    (hjLt : x.val + 1 < (fk21.{u} vj).down + 2)
    (hiLt : (f.1.toOrderHom x).val + 1 < (fk21.{u} vi).down + 2) :
    (fhomD23Last.{u} hle).1.toOrderHom ⟨x.val + 1, hjLt⟩ = ⟨(f.1.toOrderHom x).val + 1, hiLt⟩ := by
  induction vi using fin2_cases <;> induction vj using fin2_cases
  · have hx := ΔLastHom_val_of_mk₁_id _ _ hi hj f _ hmap x
    exact Fin.ext (congrArg (· + 1) (hx.symm))
  · have hj0 : aj = 0 := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) hj.symm
    have hx := ΔLastHom_val_of_mk₁_01 d1_last.{u} hi hj f _ hmap x
    exact Fin.ext ((d23_d1_last.{u} ⟨x.val, by subst hj0; exact x.isLt⟩).trans (congrArg (· + 1) hx.symm))
  · exact absurd hle (by decide)
  · have hx := ΔLastHom_val_of_mk₁_id _ _ hi hj f _ hmap x
    exact Fin.ext (congrArg (· + 1) (hx.symm))

theorem embedD23RightL_hf {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensLMNerve.{u}.obj m)
    (ht : ΔLastOpNerve.{u}.map u.op (ComposableArrows.mk₁ d1_last.{u}.op) = tensLMToDelta.{u}.app m t)
    {i j : Fin (m.unop.len + 1)} (g : i ⟶ j) (x : Fin ((t.obj j).1.2.1.down + 2))
    (hjLt : x.val + 1 < (fk21.{u} (u.toOrderHom j)).down + 2)
    (hiLt : ((t.map g).1.2.1.toOrderHom x).val + 1 < (fk21.{u} (u.toOrderHom i)).down + 2) :
    (fhomD23Last.{u} (u.toOrderHom.monotone (leOfHom g))).1.toOrderHom ⟨x.val + 1, hjLt⟩ =
    ⟨((t.map g).1.2.1.toOrderHom x).val + 1, hiLt⟩ :=
  embedD23RightL_hf_aux (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone (leOfHom g))
    (CategoryTheory.Functor.congr_obj ht i) (CategoryTheory.Functor.congr_obj ht j)
    (t.map g).1.2 (CategoryTheory.Functor.congr_hom ht g) x hjLt hiLt
def fcSucc (v : Fin 2) (r : ℕ) (hr : r < (fk21.{u} v).down + 1) : Fin ((fk21.{u} v).down + 2) :=
  ⟨r + 1, Nat.succ_lt_succ hr⟩

def embedD23RightLObj {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensLMNerve.{u}.obj m)
    (ht : ΔLastOpNerve.{u}.map u.op (ComposableArrows.mk₁ d1_last.{u}.op) = tensLMToDelta.{u}.app m t)
    (i : Fin (m.unop.len + 1)) : TensLMObj.{u} :=
  let hki := hki_d1_last.{u} u t ht i
  ⟨⟨(t.obj i).1.1, fk21.{u} (u.toOrderHom i),
    ⟨(fun s ↦ fcSucc.{u} (u.toOrderHom i) ((t.obj i).1.2.2.1.1 s).val (Nat.lt_of_lt_of_eq ((t.obj i).1.2.2.1.1 s).isLt hki),
      fun s ↦ fcSucc.{u} (u.toOrderHom i) ((t.obj i).1.2.2.1.2 s).val (Nat.lt_of_lt_of_eq ((t.obj i).1.2.2.1.2 s).isLt hki)),
     fun s ↦
      ⟨Fin.le_iff_val_le_val.2 (Nat.succ_le_succ (Fin.le_iff_val_le_val.1 ((t.obj i).1.2.2.2 s).1)),
       Nat.succ_le_succ ((t.obj i).1.2.2.2 s).2⟩⟩⟩,
    fun s h ↦ by
      have hne := (t.obj i).2 s
      have hv := congrArg Fin.val h
      dsimp [fcSucc] at hv
      exact hne (Fin.ext (by simp only [Fin.val_last]; omega))⟩

def embedD23RightLMap {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensLMNerve.{u}.obj m)
    (ht : ΔLastOpNerve.{u}.map u.op (ComposableArrows.mk₁ d1_last.{u}.op) = tensLMToDelta.{u}.app m t)
    {i j : Fin (m.unop.len + 1)} (g : i ⟶ j) :
    embedD23RightLObj u t ht i ⟶ embedD23RightLObj u t ht j :=
  ⟨((t.map g).1.1, fhomD23Last.{u} (u.toOrderHom.monotone (leOfHom g))), fun s ↦
    let hki := hki_d1_last.{u} u t ht i
    let hChain := IsChain.map
      (fun x : Fin ((t.obj i).1.2.1.down + 2) ↦ fcSucc.{u} (u.toOrderHom i) x.val (Nat.lt_of_lt_of_eq x.isLt hki))
      (fun _ ↦ rfl) (fun _ ↦ rfl) ((t.map g).2 s)
    IsChain.congr_ends
      (embedD23RightL_hf.{u} u t ht g ((t.obj j).1.2.2.1.1 s) _ _)
      (embedD23RightL_hf.{u} u t ht g ((t.obj j).1.2.2.1.2 s) _ _)
      hChain⟩

def embedD23RightL {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensLMNerve.obj m)
    (ht : ΔLastOpNerve.map u.op (ComposableArrows.mk₁ d1_last.op) =
      tensLMToDelta.app m t) : TensLMNerve.obj m :=
  { obj i := embedD23RightLObj u t ht i
    map g := embedD23RightLMap u t ht g
    map_id i := Subtype.ext (Prod.ext (congrArg (fun p : t.obj i ⟶ t.obj i ↦ p.1.1) (t.map_id i)) (fhomD23Last_id _ _))
    map_comp f g := Subtype.ext (Prod.ext (congrArg (fun p : t.obj _ ⟶ t.obj _ ↦ p.1.1) (t.map_comp f g)) (fhomD23Last_comp _ _ _)) }
def objA_LM : LMObj.{u} := assocToLMF.{u}.obj ⟨obj1.{u}⟩
def objM_LM : LMObj.{u} :=
  ⟨⟨⟨obj1.{u}, ⟨0⟩, ⟨(fun _ ↦ 0, fun _ ↦ 1), fun _ ↦ by simp⟩⟩, fun _ ↦ Fin.zero_ne_one⟩, rfl⟩
def objAM_LM : LMObj.{u} :=
  ⟨⟨⟨obj2.{u}, ⟨0⟩, ⟨(fun _ ↦ 0, fun i ↦ if i = ⟨0⟩ then 0 else 1), fun i ↦ by
    rcases i with ⟨i⟩; fin_cases i <;> simp⟩⟩, fun _ ↦ Fin.zero_ne_one⟩, rfl⟩
def ρAM_A : objAM_LM.{u} ⟶ objA_LM.{u} :=
  ⟨⟨(ρ20.{u}, ⟨𝟙 ⦋1⦌, fun _ ↦ Iff.rfl⟩), fun _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩
def ρAM_M : objAM_LM.{u} ⟶ objM_LM.{u} :=
  ⟨⟨(ρ21.{u}, ⟨𝟙 ⦋1⦌, fun _ ↦ Iff.rfl⟩), fun _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩
def actAM : objAM_LM.{u} ⟶ objM_LM.{u} :=
  ⟨⟨(μ2.{u}, ⟨𝟙 ⦋1⦌, fun _ ↦ Iff.rfl⟩), fun _ ↦ ⟨rfl, rfl, rfl⟩⟩, rfl⟩
def isLeftAction {MTens : SSet.{u}} (q : MTens ⟶ LMNerve)
    (T : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objA_LM)) ⊗
         pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_LM)) ⟶
         pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_LM))) : Prop :=
  ∃ (PA : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objAM_LM)) ⟶
          pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objA_LM)))
    (PM L : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objAM_LM)) ⟶
          pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_LM))),
    IsFiberPushforward q (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ρAM_A)) PA ∧
    IsFiberPushforward q (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ρAM_M)) PM ∧
    IsFiberPushforward q (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ actAM)) L ∧
    AreHomotopic (CartesianMonoidalCategory.lift PA PM ≫ T) L
structure ΔFirstObj : Type u where
  down : ℕ

abbrev ΔFirstHom (k' k : ℕ) : Type :=
  { f : ⦋k' + 1⦌ ⟶ ⦋k + 1⦌ // ∀ i, f.toOrderHom i = 0 ↔ i = 0 }

def ΔFirstComp {a b c : ℕ} (f : ΔFirstHom a b) (g : ΔFirstHom b c) : ΔFirstHom a c :=
  ⟨f.1 ≫ g.1, fun i ↦ by
    change g.1.toOrderHom (f.1.toOrderHom i) = 0 ↔ i = 0
    exact (g.2 _).trans (f.2 i)⟩

instance ΔFirstCat : Category.{0, u} ΔFirstObj.{u} where
  Hom k' k := ΔFirstHom k'.down k.down
  id k := ⟨𝟙 ⦋k.down + 1⦌, fun _ ↦ Iff.rfl⟩
  comp f g := ΔFirstComp f g
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

def TensRMObj : Type u := { X : TensObj.{u} // ∀ i, X.2.2.1.2 i ≠ 0 }
instance TensRMCat : SmallCategory TensRMObj.{u} where
  Hom X Y :=
    { p : AssocHom X.1.1 Y.1.1 × ΔFirstHom Y.1.2.1.down X.1.2.1.down //
      ∀ j, IsChain X.1.2.2.1.1 X.1.2.2.1.2 (p.2.1.toOrderHom (Y.1.2.2.1.1 j))
        (p.2.1.toOrderHom (Y.1.2.2.1.2 j)) (p.1.1.2 j) }
  id X := ⟨(assocId X.1.1, ⟨𝟙 ⦋X.1.2.1.down + 1⦌, fun _ ↦ Iff.rfl⟩), fun _ ↦ ⟨rfl, rfl⟩⟩
  comp {X Y _} f g :=
    ⟨(assocComp f.1.1 g.1.1, ΔFirstComp g.1.2 f.1.2),
      fun k ↦ IsChain_flatMap X.1.2.2.1.1 X.1.2.2.1.2 Y.1.2.2.1.1 Y.1.2.2.1.2
        (fun x ↦ f.1.2.1.toOrderHom x) f.1.1.1.2 f.2 (g.1.1.1.2 k) _ _ (g.2 k)⟩
  id_comp f := Subtype.ext (Prod.ext (assocComp_id_left f.1.1) (Subtype.ext (Category.comp_id f.1.2.1)))
  comp_id f := Subtype.ext (Prod.ext (assocComp_id_right f.1.1) (Subtype.ext (Category.id_comp f.1.2.1)))
  assoc f g h := Subtype.ext (Prod.ext (assocComp_assoc f.1.1 g.1.1 h.1.1)
    (Subtype.ext (Category.assoc h.1.2.1 g.1.2.1 f.1.2.1).symm))

def RMObj : Type u := { X : TensRMObj.{u} // X.1.2.1 = ⟨0⟩ }
instance rmCat : SmallCategory RMObj.{u} where
  Hom X Y := { f : X.1 ⟶ Y.1 //
    f.1.2.1 = eqToHom (congrArg (fun k : ULift.{u} ℕ ↦ ⦋k.down + 1⦌) (Y.2.trans X.2.symm)) }
  id X := ⟨𝟙 X.1, by simp only [eqToHom_refl]; rfl⟩
  comp f g := ⟨f.1 ≫ g.1,
    (congrArg (· ≫ f.1.1.2.1) g.2).trans <|
      (congrArg (eqToHom _ ≫ ·) f.2).trans (eqToHom_trans _ _)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)
def uFirst (k : ULift.{u} ℕ) (x : Fin (k.down + 2)) : Fin 2 := if x = 0 then 0 else 1
theorem IsChain_uFirst {m : ℕ} {k : ULift.{u} ℕ}
    (cL cR : ULift.{u} (Fin m) → Fin (k.down + 2))
    (hR : ∀ i, cR i ≠ 0) :
    ∀ (L : List (ULift.{u} (Fin m))) (a b : Fin (k.down + 2)),
      b ≠ 0 →
      IsChain cL cR a b L →
      IsChain (fun i ↦ uFirst k (cL i)) (fun _ ↦ (1 : Fin 2)) (uFirst k a) 1 L := by
  intro L
  induction L with
  | nil =>
    intro a b hb h
    cases h
    change uFirst k a = 1
    simp [uFirst, hb]
  | cons i rest ih =>
    intro a b hb ⟨hia, hrest⟩
    refine IsChain.cons (by rw [hia]) ?_
    cases rest with
    | nil =>
      cases hrest
      rfl
    | cons i' rest' =>
      have h1 : uFirst k (cR i) = 1 := by simp [uFirst, hR i]
      exact IsChain.congr_ends h1.symm rfl (ih _ _ hb hrest)

def tensRMToRMObj (X : TensRMObj.{u}) : RMObj.{u} :=
  ⟨⟨⟨X.1.1, ⟨0⟩, ⟨(fun i ↦ uFirst X.1.2.1 (X.1.2.2.1.1 i), fun _ ↦ 1),
    fun _ ↦ ⟨Fin.le_last _, Nat.le_add_left 1 _⟩⟩⟩, fun _ ↦ Fin.zero_ne_one.symm⟩, rfl⟩

def tensRMToRMMap {X Y : TensRMObj.{u}} (f : X ⟶ Y) : tensRMToRMObj X ⟶ tensRMToRMObj Y :=
  ⟨⟨(f.1.1, ⟨𝟙 ⦋1⦌, fun _ ↦ Iff.rfl⟩), fun j ↦
    IsChain.congr_ends
      (by simp only [uFirst, f.1.2.2] :
        uFirst Y.1.2.1 (Y.1.2.2.1.1 j) = uFirst X.1.2.1 (f.1.2.1.toOrderHom (Y.1.2.2.1.1 j)))
      rfl
      (IsChain_uFirst X.1.2.2.1.1 X.1.2.2.1.2 X.2 (f.1.1.1.2 j) _ _
        (fun h ↦ Y.2 j ((f.1.2.2 _).1 h)) (f.2 j))⟩, rfl⟩

def tensRMToRM : TensRMObj.{u} ⥤ RMObj.{u} where
  obj := tensRMToRMObj.{u}
  map := tensRMToRMMap.{u}
  map_id _ := Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext rfl)))
  map_comp _ _ := Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (Category.comp_id _).symm)))
abbrev RMNerve : SSet.{u} := nerve RMObj.{u}
def rmToAssocF : RMObj.{u} ⥤ AssocObj.{u} where
  obj X := ⟨X.1.1.1⟩
  map f := f.1.1.1
  map_id _ := rfl
  map_comp _ _ := rfl
def rmToAssoc : RMNerve.{u} ⟶ AssocNerve.{u} := nerveMap rmToAssocF.{u}
def rmMap : RMNerve.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap (rmToAssocF.{u} ⋙ assocProj.{u})
def assocToRMF : AssocObj.{u} ⥤ RMObj.{u} where
  obj S := ⟨⟨⟨S.val, ⟨0⟩, ⟨(fun _ ↦ 1, fun _ ↦ 1), fun _ ↦ by simp⟩⟩, fun _ ↦ Fin.zero_ne_one.symm⟩, rfl⟩
  map {X Y} α := ⟨⟨(α, ⟨𝟙 ⦋1⦌, fun _ ↦ Iff.rfl⟩), fun j ↦ by
    have h : ∀ L : List (ULift.{u} (Fin X.val.arity)),
        IsChain (fun _ ↦ (1 : Fin 2)) (fun _ ↦ (1 : Fin 2)) 1 1 L := by
      intro L; induction L with | nil => rfl | cons _ _ ih => exact ⟨rfl, ih⟩
    exact h (α.1.2 j)⟩, rfl⟩
  map_id _ := Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
  map_comp _ _ := Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
def assocToRM : AssocNerve.{u} ⟶ RMNerve.{u} := nerveMap assocToRMF.{u}
def assocToTensRMF : AssocObj.{u} ⥤ TensRMObj.{u} where
  obj S := (assocToRMF.{u}.obj S).1
  map α := (assocToRMF.{u}.map α).1
  map_id _ := Subtype.ext (Prod.ext rfl rfl)
  map_comp _ _ := Subtype.ext (Prod.ext rfl rfl)
abbrev ΔFirstOpNerve : SSet.{u} := nerve ΔFirstObj.{u}ᵒᵖ
abbrev TensRMNerve : SSet.{u} := nerve TensRMObj.{u}
def tensRMToDeltaF : TensRMObj.{u} ⥤ ΔFirstObj.{u}ᵒᵖ where
  obj X := op ⟨X.1.2.1.down⟩
  map f := Quiver.Hom.op (X := (⟨_⟩ : ΔFirstObj.{u})) (Y := ⟨_⟩) f.1.2
  map_id _ := rfl
  map_comp _ _ := rfl
def tensRMToDelta : TensRMNerve.{u} ⟶ ΔFirstOpNerve.{u} :=
  { app _ := ↾fun X ↦ (tensRMToDeltaF.{u}.mapComposableArrows _).obj X
    naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
def tensRMToRMNerve : TensRMNerve.{u} ⟶ RMNerve.{u} := nerveMap tensRMToRM.{u}
def d1_first : (⟨0⟩ : ΔFirstObj.{u}) ⟶ ⟨1⟩ :=
  ⟨SimplexCategory.δ (1 : Fin 3), fun i ↦ by fin_cases i <;> decide⟩
def s1_first : (⟨1⟩ : ΔFirstObj.{u}) ⟶ ⟨0⟩ :=
  ⟨SimplexCategory.σ (1 : Fin 2), fun i ↦ by fin_cases i <;> decide⟩
def d13_first : (⟨1⟩ : ΔFirstObj.{u}) ⟶ ⟨2⟩ :=
  ⟨SimplexCategory.δ (1 : Fin 4), fun i ↦ by fin_cases i <;> decide⟩
def d23_first : (⟨1⟩ : ΔFirstObj.{u}) ⟶ ⟨2⟩ :=
  ⟨SimplexCategory.δ (2 : Fin 4), fun i ↦ by fin_cases i <;> decide⟩

theorem ΔFirstHom_val_of_op_id {a b c : ℕ}
    (ha : (op (⟨c⟩ : ΔFirstObj.{u})) = op ⟨a⟩)
    (hb : (op (⟨c⟩ : ΔFirstObj.{u})) = op ⟨b⟩)
    (f : (⟨b⟩ : ΔFirstObj.{u}) ⟶ ⟨a⟩)
    (h : (𝟙 (op (⟨c⟩ : ΔFirstObj.{u}))) = eqToHom ha ≫ f.op ≫ eqToHom hb.symm)
    (y : Fin (b + 2)) :
    (f.1.toOrderHom y).val = y.val := by
  have ha' : c = a := congrArg (fun z : ΔFirstObj.{u}ᵒᵖ ↦ z.unop.down) ha
  have hb' : c = b := congrArg (fun z : ΔFirstObj.{u}ᵒᵖ ↦ z.unop.down) hb
  subst ha'; subst hb'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  have hmf : (𝟙 (⟨c⟩ : ΔFirstObj.{u})) = f := Quiver.Hom.op_inj h
  rw [← hmf]; rfl

theorem ΔFirstHom_val_of_op_eq {a b a' b' : ℕ}
    (ha : (op (⟨a'⟩ : ΔFirstObj.{u})) = op ⟨a⟩)
    (hb : (op (⟨b'⟩ : ΔFirstObj.{u})) = op ⟨b⟩)
    (f : (⟨b⟩ : ΔFirstObj.{u}) ⟶ ⟨a⟩) (m0 : (⟨b'⟩ : ΔFirstObj.{u}) ⟶ ⟨a'⟩)
    (h : m0.op = eqToHom ha ≫ f.op ≫ eqToHom hb.symm)
    (y : Fin (b + 2)) :
    (f.1.toOrderHom y).val =
      (m0.1.toOrderHom ⟨y.val, by have hb' : b' = b := congrArg (fun z : ΔFirstObj.{u}ᵒᵖ ↦ z.unop.down) hb; exact hb'.symm ▸ y.isLt⟩).val := by
  have ha' : a' = a := congrArg (fun z : ΔFirstObj.{u}ᵒᵖ ↦ z.unop.down) ha
  have hb' : b' = b := congrArg (fun z : ΔFirstObj.{u}ᵒᵖ ↦ z.unop.down) hb
  subst ha'; subst hb'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  have hmf : m0 = f := Quiver.Hom.op_inj h
  subst hmf; rfl

theorem ΔFirstHom_val_of_mk₁_id {a b : ℕ} {x y : ΔFirstObj.{u}ᵒᵖ} (m0 : x ⟶ y) (v : Fin 2)
    (ha : (ComposableArrows.mk₁ m0).obj v = op ⟨a⟩)
    (hb : (ComposableArrows.mk₁ m0).obj v = op ⟨b⟩)
    (f : (⟨b⟩ : ΔFirstObj.{u}) ⟶ ⟨a⟩)
    (hle : v ≤ v)
    (h : (ComposableArrows.mk₁ m0).map (homOfLE hle) = eqToHom ha ≫ f.op ≫ eqToHom hb.symm)
    (z : Fin (b + 2)) :
    (f.1.toOrderHom z).val = z.val := by
  have h1 : (ComposableArrows.mk₁ m0).map (homOfLE hle) = 𝟙 ((ComposableArrows.mk₁ m0).obj v) :=
    (ComposableArrows.mk₁ m0).map_id v
  rw [h1] at h
  generalize (ComposableArrows.mk₁ m0).obj v = c at ha hb h
  rcases c with ⟨⟨c⟩⟩
  exact ΔFirstHom_val_of_op_id ha hb f h z

theorem ΔFirstHom_val_of_mk₁_01 {a b a' b' : ℕ} (m0 : (⟨b'⟩ : ΔFirstObj.{u}) ⟶ ⟨a'⟩)
    (ha : (ComposableArrows.mk₁ m0.op).obj 0 = op ⟨a⟩)
    (hb : (ComposableArrows.mk₁ m0.op).obj 1 = op ⟨b⟩)
    (f : (⟨b⟩ : ΔFirstObj.{u}) ⟶ ⟨a⟩)
    (hle : (0 : Fin 2) ≤ 1)
    (h : (ComposableArrows.mk₁ m0.op).map (homOfLE hle) = eqToHom ha ≫ f.op ≫ eqToHom hb.symm)
    (z : Fin (b + 2)) :
    (f.1.toOrderHom z).val =
      (m0.1.toOrderHom ⟨z.val, by
        have hb' : b' = b := congrArg (fun z : ΔFirstObj.{u}ᵒᵖ ↦ z.unop.down) hb
        exact hb'.symm ▸ z.isLt⟩).val :=
  ΔFirstHom_val_of_op_eq ha hb f m0 h z

theorem col_s1_first (y : Fin 3) :
    (if (s1_first.{u}.1.toOrderHom y).val = 0 then (0 : Fin 2) else 1) = (if y.val = 0 then 0 else 1) := by
  fin_cases y <;> decide
theorem d13_d1_first (y : Fin 2) :
    (d13_first.{u}.1.toOrderHom y.castSucc).val = (d1_first.{u}.1.toOrderHom y).val := by
  fin_cases y <;> decide

def fhomD13First {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) : ΔFirstHom (fk21.{u} v₂).down (fk21.{u} v₁).down :=
  match v₁, v₂, h with
  | ⟨0, _⟩, ⟨0, _⟩, _ => ⟨𝟙 ⦋3⦌, fun _ ↦ Iff.rfl⟩
  | ⟨0, _⟩, ⟨1, _⟩, _ => d13_first.{u}
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h)
  | ⟨1, _⟩, ⟨1, _⟩, _ => ⟨𝟙 ⦋2⦌, fun _ ↦ Iff.rfl⟩

theorem fhomD13First_id (v : Fin 2) (h : v ≤ v) :
    fhomD13First.{u} h = ⟨𝟙 ⦋(fk21.{u} v).down + 1⦌, fun _ ↦ Iff.rfl⟩ := by
  fin_cases v <;> rfl

theorem fhomD13First_comp {v₁ v₂ v₃ : Fin 2} (h₁ : v₁ ≤ v₂) (h₂ : v₂ ≤ v₃) (h₁₃ : v₁ ≤ v₃) :
    fhomD13First.{u} h₁₃ = ΔFirstComp (fhomD13First.{u} h₂) (fhomD13First.{u} h₁) := by
  induction v₁ using fin2_cases <;> induction v₂ using fin2_cases <;> induction v₃ using fin2_cases <;>
    (try exact absurd h₁ (by decide)) <;>
    (try exact absurd h₂ (by decide)) <;>
    (apply Subtype.ext; dsimp [fk21, fhomD13First, ΔFirstComp]; simp)

def fhomD23First {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) : ΔFirstHom (fk21.{u} v₂).down (fk21.{u} v₁).down :=
  match v₁, v₂, h with
  | ⟨0, _⟩, ⟨0, _⟩, _ => ⟨𝟙 ⦋3⦌, fun _ ↦ Iff.rfl⟩
  | ⟨0, _⟩, ⟨1, _⟩, _ => d23_first.{u}
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h)
  | ⟨1, _⟩, ⟨1, _⟩, _ => ⟨𝟙 ⦋2⦌, fun _ ↦ Iff.rfl⟩

theorem eq_mk₁_d23_first_aux (vi vj : Fin 2) (h : vi ≤ vj) :
    (ComposableArrows.mk₁ d23_first.{u}.op).map (homOfLE h) =
    eqToHom (by induction vi using fin2_cases <;> rfl :
      (ComposableArrows.mk₁ d23_first.{u}.op).obj vi = op (⟨(fk21.{u} vi).down⟩ : ΔFirstObj.{u})) ≫
      (Quiver.Hom.op (X := (⟨(fk21.{u} vj).down⟩ : ΔFirstObj.{u})) (Y := ⟨(fk21.{u} vi).down⟩) (fhomD23First.{u} h)) ≫
      eqToHom (by induction vj using fin2_cases <;> rfl :
        op (⟨(fk21.{u} vj).down⟩ : ΔFirstObj.{u}) = (ComposableArrows.mk₁ d23_first.{u}.op).obj vj) := by
  induction vi using fin2_cases <;> induction vj using fin2_cases
  · exact eq_eqToHom_comp_eqToHom rfl _ _
  · exact eq_eqToHom_comp_eqToHom rfl _ _
  · exact absurd h (by decide)
  · exact eq_eqToHom_comp_eqToHom rfl _ _

theorem eq_mk₁_d23_first {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌)
    (F : ComposableArrows ΔFirstObj.{u}ᵒᵖ m.unop.len)
    (hobj : ∀ i, F.obj i = op (⟨(fk21.{u} (u.toOrderHom i)).down⟩ : ΔFirstObj.{u}))
    (hmap : ∀ {i j} (g : i ⟶ j),
      (eqToHom (hobj i).symm ≫ F.map g ≫ eqToHom (hobj j)).unop.1 =
        (fhomD23First.{u} (u.toOrderHom.monotone (leOfHom g))).1) :
    ΔFirstOpNerve.{u}.map u.op (ComposableArrows.mk₁ d23_first.{u}.op) = F := by
  have hobj' : ∀ i, (ComposableArrows.mk₁ d23_first.{u}.op).obj (u.toOrderHom i) = op (⟨(fk21.{u} (u.toOrderHom i)).down⟩ : ΔFirstObj.{u}) := fun i ↦ by
    generalize u.toOrderHom i = vi; induction vi using fin2_cases <;> rfl
  refine CategoryTheory.Functor.ext (fun i ↦ (hobj' i).trans (hobj i).symm) (fun i j g ↦ ?_)
  change (ComposableArrows.mk₁ d23_first.{u}.op).map (homOfLE (u.toOrderHom.monotone (leOfHom g))) = _
  have hm : F.map g = eqToHom (hobj i) ≫ (Quiver.Hom.op (X := (⟨(fk21.{u} (u.toOrderHom j)).down⟩ : ΔFirstObj.{u})) (Y := ⟨(fk21.{u} (u.toOrderHom i)).down⟩) (fhomD23First.{u} (u.toOrderHom.monotone (leOfHom g)))) ≫ eqToHom (hobj j).symm := by
    have h1 : eqToHom (hobj i).symm ≫ F.map g ≫ eqToHom (hobj j) =
        Quiver.Hom.op (X := (⟨(fk21.{u} (u.toOrderHom j)).down⟩ : ΔFirstObj.{u})) (Y := ⟨(fk21.{u} (u.toOrderHom i)).down⟩) (fhomD23First.{u} (u.toOrderHom.monotone (leOfHom g))) :=
      Quiver.Hom.unop_inj (Subtype.ext (hmap g))
    calc F.map g = eqToHom (hobj i) ≫ (eqToHom (hobj i).symm ≫ F.map g ≫ eqToHom (hobj j)) ≫ eqToHom (hobj j).symm := by simp
      _ = _ := by rw [h1]
  rw [hm, eq_mk₁_d23_first_aux (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone (leOfHom g))]
  exact eqToHom_conj_trans _ _ _ _ _

theorem eq_mk₁_d13_first_aux (vi vj : Fin 2) (h : vi ≤ vj) :
    (ComposableArrows.mk₁ d13_first.{u}.op).map (homOfLE h) =
    eqToHom (by induction vi using fin2_cases <;> rfl :
      (ComposableArrows.mk₁ d13_first.{u}.op).obj vi = op (⟨(fk21.{u} vi).down⟩ : ΔFirstObj.{u})) ≫
      (Quiver.Hom.op (X := (⟨(fk21.{u} vj).down⟩ : ΔFirstObj.{u})) (Y := ⟨(fk21.{u} vi).down⟩) (fhomD13First.{u} h)) ≫
      eqToHom (by induction vj using fin2_cases <;> rfl :
        op (⟨(fk21.{u} vj).down⟩ : ΔFirstObj.{u}) = (ComposableArrows.mk₁ d13_first.{u}.op).obj vj) := by
  induction vi using fin2_cases <;> induction vj using fin2_cases
  · exact eq_eqToHom_comp_eqToHom rfl _ _
  · exact eq_eqToHom_comp_eqToHom rfl _ _
  · exact absurd h (by decide)
  · exact eq_eqToHom_comp_eqToHom rfl _ _

theorem eq_mk₁_d13_first {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌)
    (F : ComposableArrows ΔFirstObj.{u}ᵒᵖ m.unop.len)
    (hobj : ∀ i, F.obj i = op (⟨(fk21.{u} (u.toOrderHom i)).down⟩ : ΔFirstObj.{u}))
    (hmap : ∀ {i j} (g : i ⟶ j),
      (eqToHom (hobj i).symm ≫ F.map g ≫ eqToHom (hobj j)).unop.1 =
        (fhomD13First.{u} (u.toOrderHom.monotone (leOfHom g))).1) :
    ΔFirstOpNerve.{u}.map u.op (ComposableArrows.mk₁ d13_first.{u}.op) = F := by
  have hobj' : ∀ i, (ComposableArrows.mk₁ d13_first.{u}.op).obj (u.toOrderHom i) = op (⟨(fk21.{u} (u.toOrderHom i)).down⟩ : ΔFirstObj.{u}) := fun i ↦ by
    generalize u.toOrderHom i = vi; induction vi using fin2_cases <;> rfl
  refine CategoryTheory.Functor.ext (fun i ↦ (hobj' i).trans (hobj i).symm) (fun i j g ↦ ?_)
  change (ComposableArrows.mk₁ d13_first.{u}.op).map (homOfLE (u.toOrderHom.monotone (leOfHom g))) = _
  have hm : F.map g = eqToHom (hobj i) ≫ (Quiver.Hom.op (X := (⟨(fk21.{u} (u.toOrderHom j)).down⟩ : ΔFirstObj.{u})) (Y := ⟨(fk21.{u} (u.toOrderHom i)).down⟩) (fhomD13First.{u} (u.toOrderHom.monotone (leOfHom g)))) ≫ eqToHom (hobj j).symm := by
    have h1 : eqToHom (hobj i).symm ≫ F.map g ≫ eqToHom (hobj j) =
        Quiver.Hom.op (X := (⟨(fk21.{u} (u.toOrderHom j)).down⟩ : ΔFirstObj.{u})) (Y := ⟨(fk21.{u} (u.toOrderHom i)).down⟩) (fhomD13First.{u} (u.toOrderHom.monotone (leOfHom g))) :=
      Quiver.Hom.unop_inj (Subtype.ext (hmap g))
    calc F.map g = eqToHom (hobj i) ≫ (eqToHom (hobj i).symm ≫ F.map g ≫ eqToHom (hobj j)) ≫ eqToHom (hobj j).symm := by simp
      _ = _ := by rw [h1]
  rw [hm, eq_mk₁_d13_first_aux (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone (leOfHom g))]
  exact eqToHom_conj_trans _ _ _ _ _

theorem fhomD23End_val_eq_first {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) :
    (fhomD23End.{u} h).1 = (fhomD23First.{u} h).1 := by
  induction v₁ using fin2_cases <;> induction v₂ using fin2_cases <;> first | (exact absurd h (by decide)) | rfl
theorem fhomD13End_val_eq_first {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) :
    (fhomD13End.{u} h).1 = (fhomD13First.{u} h).1 := by
  induction v₁ using fin2_cases <;> induction v₂ using fin2_cases <;> first | (exact absurd h (by decide)) | rfl

theorem eqConstΔFirst {n : ℕ} (F G : ComposableArrows ΔFirstObj.{u}ᵒᵖ n)
    (hF : ∀ i, F.obj i = op ⟨0⟩) (hG : ∀ i, G.obj i = op ⟨0⟩) : F = G := by
  refine CategoryTheory.Functor.ext (fun i ↦ (hF i).trans (hG i).symm) fun i j g ↦ ?_
  have hSub : ∀ (a b : (op (⟨0⟩ : ΔFirstObj.{u})) ⟶ op ⟨0⟩), a = b := fun a b ↦
    Quiver.Hom.unop_inj (Subtype.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ by
      fin_cases t
      · exact ((a.unop.2 0).2 rfl).trans ((b.unop.2 0).2 rfl).symm
      · have ha : a.unop.1.toOrderHom 1 ≠ 0 := fun h ↦ absurd ((a.unop.2 1).1 h) (by decide)
        have hb : b.unop.1.toOrderHom 1 ≠ 0 := fun h ↦ absurd ((b.unop.2 1).1 h) (by decide)
        have ha1 : a.unop.1.toOrderHom 1 = 1 := Fin.ext (by
          have hlt : (a.unop.1.toOrderHom 1).val < 2 := (a.unop.1.toOrderHom 1).isLt
          have hne : (a.unop.1.toOrderHom 1).val ≠ 0 := fun hv ↦ ha (Fin.ext hv); change (a.unop.1.toOrderHom 1).val = 1; omega)
        have hb1 : b.unop.1.toOrderHom 1 = 1 := Fin.ext (by
          have hlt : (b.unop.1.toOrderHom 1).val < 2 := (b.unop.1.toOrderHom 1).isLt
          have hne : (b.unop.1.toOrderHom 1).val ≠ 0 := fun hv ↦ hb (Fin.ext hv); change (b.unop.1.toOrderHom 1).val = 1; omega)
        exact ha1.trans hb1.symm))))
  have hEq : ∀ {x y : ΔFirstObj.{u}ᵒᵖ} (_ : x = op ⟨0⟩) (_ : y = op ⟨0⟩) (f₁ f₂ : x ⟶ y), f₁ = f₂ := by
    intro x y hx hy f₁ f₂; subst hx; subst hy; exact hSub f₁ f₂
  exact hEq (hF i) (hF j) _ _
def shiftTensEndToRM (k : ULift.{u} ℕ) (a : Fin (k.down + 1)) (ha : 0 < a.val)
    {m : SimplexCategoryᵒᵖ} (t : TensEndNerve.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩) : TensRMNerve.obj m :=
  let tE := shiftTensEnd k a t ht
  { obj i := ⟨tE.obj i, fun s h ↦ by
      have hv : (if ((t.obj i).2.2.1.2 s).val = 0 then a.castSucc else a.succ).val = 0 := congrArg Fin.val h
      split_ifs at hv <;> (simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega)⟩
    map {i j} g := ⟨((tE.map g).1.1, ⟨𝟙 ⦋k.down + 1⦌, fun _ ↦ Iff.rfl⟩), (tE.map g).2⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.1) h)) rfl)
    map_comp f g := Subtype.ext (Prod.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) rfl) }
def oneFin (k : ℕ) : Fin (k + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩

def shiftTensRM (k : ULift.{u} ℕ) {m : SimplexCategoryᵒᵖ} (t : TensRMNerve.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).1.2.1 = ⟨0⟩) : TensRMNerve.obj m :=
  { obj i := ⟨⟨(t.obj i).1.1, k,
      ⟨(fun s ↦ if ((t.obj i).1.2.2.1.1 s).val = 0 then 0 else oneFin k.down,
        fun _ ↦ oneFin k.down),
       fun s ↦ by dsimp only; split_ifs <;> exact ⟨Fin.le_iff_val_le_val.2 (by simp [oneFin]), by simp [oneFin]⟩⟩⟩,
      fun _ h ↦ by have := congrArg Fin.val h; simp [oneFin] at this⟩
    map {i j} g := ⟨((t.map g).1.1, ⟨𝟙 ⦋k.down + 1⦌, fun _ ↦ Iff.rfl⟩), fun s ↦ by
      have hi : (t.obj i).1.2.1 = ⟨0⟩ := ht i
      have hj : (t.obj j).1.2.1 = ⟨0⟩ := ht j
      have hc1 : ∀ r, ((t.obj i).1.2.2.1.2 r).val ≠ 0 := fun r h ↦ (t.obj i).2 r (Fin.ext h)
      have hLift : ∀ (L : List (ULift.{u} (Fin (t.obj i).1.1.arity)))
          (p₀ q₀ : Fin ((t.obj i).1.2.1.down + 2)),
          IsChain (t.obj i).1.2.2.1.1 (t.obj i).1.2.2.1.2 p₀ q₀ L →
          IsChain (fun r ↦ if ((t.obj i).1.2.2.1.1 r).val = 0 then 0 else oneFin k.down)
            (fun _ ↦ oneFin k.down)
            (if p₀.val = 0 then 0 else oneFin k.down)
            (if q₀.val = 0 then 0 else oneFin k.down) L :=
        fun _ _ _ h ↦ IsChain.map
          (fun x : Fin ((t.obj i).1.2.1.down + 2) ↦ if x.val = 0 then 0 else oneFin k.down)
          (fun _ ↦ rfl) (fun r ↦ by simp [hc1 r]) h
      have hval : ∀ x : Fin ((t.obj j).1.2.1.down + 2),
          ((t.map g).1.2.1.toOrderHom x).val = x.val := by
        intro x
        have hx : x.val = 0 ∨ x.val = 1 := by have h1 := x.isLt; have h2 := congrArg ULift.down hj; dsimp only at h2; omega
        rcases hx with hx0 | hx1
        · have hx0' : x = 0 := Fin.ext hx0; subst hx0'
          rw [(t.map g).1.2.2 0 |>.2 rfl]; rfl
        · have hne : x ≠ 0 := fun h ↦ by rw [h] at hx1; exact Nat.zero_ne_one hx1
          have hfne : (t.map g).1.2.1.toOrderHom x ≠ 0 := fun h ↦ hne ((t.map g).1.2.2 x |>.1 h)
          have hlt : ((t.map g).1.2.1.toOrderHom x).val < (t.obj i).1.2.1.down + 2 := ((t.map g).1.2.1.toOrderHom x).isLt
          have hi_d := congrArg ULift.down hi; dsimp only at hi_d
          have hpos : ((t.map g).1.2.1.toOrderHom x).val ≠ 0 := fun h ↦ hfne (Fin.ext h)
          omega
      have hj1 : ((t.obj j).1.2.2.1.2 s).val ≠ 0 := fun h ↦ (t.obj j).2 s (Fin.ext h)
      have hChain := hLift ((t.map g).1.1.1.2 s) _ _ ((t.map g).2 s)
      exact IsChain.congr_ends (by simp [hval]) (by simp [hval, hj1]) hChain⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := t.map_id i; exact congrArg (fun p ↦ p.1.1) h)) rfl)
    map_comp f g := Subtype.ext (Prod.ext ((by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) rfl) }
theorem collapseS1First_hval_aux {ai aj : ℕ} (vi vj : Fin 2) (hle : vi ≤ vj)
    (hi : (ComposableArrows.mk₁ s1_first.{u}.op).obj vi = op (⟨ai⟩ : ΔFirstObj.{u}))
    (hj : (ComposableArrows.mk₁ s1_first.{u}.op).obj vj = op (⟨aj⟩ : ΔFirstObj.{u}))
    (f : (⟨aj⟩ : ΔFirstObj.{u}) ⟶ ⟨ai⟩)
    (hmap : (ComposableArrows.mk₁ s1_first.{u}.op).map (homOfLE hle) =
      eqToHom hi ≫ f.op ≫ eqToHom hj.symm)
    (x : Fin (aj + 2)) :
    (if (f.1.toOrderHom x).val = 0 then (0 : Fin 2) else 1) = (if x.val = 0 then 0 else 1) := by
  induction vi using fin2_cases <;> induction vj using fin2_cases
  · rw [ΔFirstHom_val_of_mk₁_id _ _ hi hj f _ hmap x]
  · have hj1 : aj = 1 := congrArg (fun z : ΔFirstObj.{u}ᵒᵖ ↦ z.unop.down) hj.symm
    rw [ΔFirstHom_val_of_mk₁_01 s1_first.{u} hi hj f _ hmap x]
    exact col_s1_first.{u} ⟨x.val, by subst hj1; exact x.isLt⟩
  · exact absurd hle (by decide)
  · rw [ΔFirstHom_val_of_mk₁_id _ _ hi hj f _ hmap x]

def collapseS1First {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensRMNerve.obj m)
    (ht : ΔFirstOpNerve.map u.op (ComposableArrows.mk₁ s1_first.op) =
      tensRMToDelta.app m t) : TensRMNerve.obj m :=
  let col (r : ℕ) : Fin 2 := if r = 0 then 0 else 1
  { obj i := ⟨⟨(t.obj i).1.1, ⟨0⟩,
      ⟨(fun s ↦ col ((t.obj i).1.2.2.1.1 s).val, fun _ ↦ 1),
       fun _ ↦ ⟨Fin.le_last _, Nat.le_add_left 1 _⟩⟩⟩, fun _ ↦ Fin.zero_ne_one.symm⟩
    map {i j} g := ⟨((t.map g).1.1, ⟨𝟙 ⦋1⦌, fun _ ↦ Iff.rfl⟩), fun s ↦ by
      have hcol1 : ∀ (q : Fin (m.unop.len + 1)) (r : ULift.{u} (Fin (t.obj q).1.1.arity)),
          col ((t.obj q).1.2.2.1.2 r).val = 1 := fun q r ↦ by
        have hne : ((t.obj q).1.2.2.1.2 r).val ≠ 0 := fun h ↦ (t.obj q).2 r (Fin.ext h)
        simp [col, hne]
      have hLift : ∀ (L : List (ULift.{u} (Fin (t.obj i).1.1.arity)))
          (p₀ q₀ : Fin ((t.obj i).1.2.1.down + 2)),
          IsChain (t.obj i).1.2.2.1.1 (t.obj i).1.2.2.1.2 p₀ q₀ L →
          IsChain (fun r ↦ col ((t.obj i).1.2.2.1.1 r).val) (fun _ ↦ (1 : Fin 2))
            (col p₀.val) (col q₀.val) L :=
        fun _ _ _ h ↦ IsChain.map (fun x ↦ col x.val) (fun _ ↦ rfl) (fun r ↦ (hcol1 i r).symm) h
      have hval : ∀ x : Fin ((t.obj j).1.2.1.down + 2),
          col ((t.map g).1.2.1.toOrderHom x).val = col x.val :=
        collapseS1First_hval_aux (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone (leOfHom g))
          (CategoryTheory.Functor.congr_obj ht i) (CategoryTheory.Functor.congr_obj ht j)
          (t.map g).1.2 (CategoryTheory.Functor.congr_hom ht g)
      have hChain := hLift ((t.map g).1.1.1.2 s) _ _ ((t.map g).2 s)
      exact IsChain.congr_ends (hval _).symm ((hcol1 j s).symm.trans (hval _).symm) hChain⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := t.map_id i; exact congrArg (fun p ↦ p.1.1) h)) rfl)
    map_comp f g := Subtype.ext (Prod.ext ((by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) rfl) }
theorem fhomD23End_preserves_zero {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) :
    ∀ r, (fhomD23End.{u} h).1.toOrderHom r = 0 ↔ r = 0 := by
  fin_cases v₁ <;> fin_cases v₂
  · intro _; exact Iff.rfl
  · exact d23_first.{u}.2
  · exact absurd h (by decide)
  · intro _; exact Iff.rfl

theorem fhomD13End_preserves_zero {v₁ v₂ : Fin 2} (h : v₁ ≤ v₂) :
    ∀ r, (fhomD13End.{u} h).1.toOrderHom r = 0 ↔ r = 0 := by
  fin_cases v₁ <;> fin_cases v₂
  · intro _; exact Iff.rfl
  · exact d13_first.{u}.2
  · exact absurd h (by decide)
  · intro _; exact Iff.rfl

def embedD23LeftR {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensRMNerve.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).1.2.1 = ⟨0⟩) : TensRMNerve.obj m :=
  let tE := embedD23Left u
    { obj i := (t.obj i).1
      map {i j} g := ⟨((t.map g).1.1, ⟨(t.map g).1.2.1, by
        have hi := ht i; have hj := ht j
        refine ⟨(t.map g).1.2.2 0 |>.2 rfl, ?_⟩
        have hne : (Fin.last _ : Fin ((t.obj j).1.2.1.down + 2)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        have hfne : (t.map g).1.2.1.toOrderHom (Fin.last _) ≠ 0 :=
          fun h ↦ hne ((t.map g).1.2.2 (Fin.last _) |>.1 h)
        have hlt : ((t.map g).1.2.1.toOrderHom (Fin.last _)).val < (t.obj i).1.2.1.down + 2 :=
          ((t.map g).1.2.1.toOrderHom (Fin.last _)).isLt
        have hi' := congrArg ULift.down hi; dsimp only at hi'
        have hpos : ((t.map g).1.2.1.toOrderHom (Fin.last _)).val ≠ 0 := fun h ↦ hfne (Fin.ext h)
        exact Fin.ext (by change ((t.map g).1.2.1.toOrderHom (Fin.last _)).val = (t.obj i).1.2.1.down + 1; omega)⟩), (t.map g).2⟩
      map_id i := Subtype.ext (Prod.ext ((by have h := t.map_id i; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := t.map_id i; exact congrArg (fun p ↦ p.1.2.1) h))))
      map_comp f g := Subtype.ext (Prod.ext ((by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := t.map_comp f g; exact congrArg (fun p ↦ p.1.2.1) h)))) } ht
  { obj i := ⟨tE.obj i, fun s ↦ by
      have hnz : ((t.obj i).1.2.2.1.2 s).val ≠ 0 := fun h ↦ (t.obj i).2 s (Fin.ext h)
      dsimp [tE, embedD23Left]; simp only [hnz, ↓reduceIte]; exact Fin.zero_ne_one.symm⟩
    map {i j} g := ⟨((tE.map g).1.1, ⟨(tE.map g).1.2.1, fhomD23End_preserves_zero.{u} (u.toOrderHom.monotone (leOfHom g))⟩), (tE.map g).2⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.2.1) h))))
    map_comp f g := Subtype.ext (Prod.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.2.1) h)))) }
def embedD23RightR {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op (ComposableArrows.mk₁ d1_end.op) =
      tensEndToDelta.app m t) : TensRMNerve.obj m :=
  let tE := embedD23Right u t ht
  { obj i := ⟨tE.obj i, fun s h ↦ by
      have := congrArg Fin.val h; dsimp [tE, embedD23Right] at this; omega⟩
    map {i j} g := ⟨((tE.map g).1.1, ⟨(tE.map g).1.2.1, fhomD23End_preserves_zero.{u} (u.toOrderHom.monotone (leOfHom g))⟩), (tE.map g).2⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.2.1) h))))
    map_comp f g := Subtype.ext (Prod.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.2.1) h)))) }
theorem hki_d1_first {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensRMNerve.{u}.obj m)
    (ht : ΔFirstOpNerve.{u}.map u.op (ComposableArrows.mk₁ d1_first.{u}.op) = tensRMToDelta.{u}.app m t)
    (i : Fin (m.unop.len + 1)) :
    (t.obj i).1.2.1.down + 2 = (fk21.{u} (u.toOrderHom i)).down + 1 := by
  have hi := CategoryTheory.Functor.congr_obj ht i
  have h' : (t.obj i).1.2.1 = if u.toOrderHom i = 0 then ⟨1⟩ else ⟨0⟩ := by
    change (ComposableArrows.mk₁ d1_first.{u}.op).obj (u.toOrderHom i) = op ⟨(t.obj i).1.2.1.down⟩ at hi
    have := congrArg (fun z : ΔFirstObj.{u}ᵒᵖ ↦ z.unop.down) hi.symm
    generalize u.toOrderHom i = vi at this ⊢; induction vi using fin2_cases <;> exact ULift.ext this
  rw [h']; generalize u.toOrderHom i = vi; induction vi using fin2_cases <;> rfl

theorem embedD13LeftR_hf_aux {ai aj : ℕ} (vi vj : Fin 2) (hle : vi ≤ vj)
    (hi : (ComposableArrows.mk₁ d1_first.{u}.op).obj vi = op (⟨ai⟩ : ΔFirstObj.{u}))
    (hj : (ComposableArrows.mk₁ d1_first.{u}.op).obj vj = op (⟨aj⟩ : ΔFirstObj.{u}))
    (f : (⟨aj⟩ : ΔFirstObj.{u}) ⟶ ⟨ai⟩)
    (hmap : (ComposableArrows.mk₁ d1_first.{u}.op).map (homOfLE hle) =
      eqToHom hi ≫ f.op ≫ eqToHom hj.symm)
    (x : Fin (aj + 2))
    (hjLt : x.val < (fk21.{u} vj).down + 2)
    (hiLt : (f.1.toOrderHom x).val < (fk21.{u} vi).down + 2) :
    (fhomD13First.{u} hle).1.toOrderHom ⟨x.val, hjLt⟩ = ⟨(f.1.toOrderHom x).val, hiLt⟩ := by
  induction vi using fin2_cases <;> induction vj using fin2_cases
  · have hx := ΔFirstHom_val_of_mk₁_id _ _ hi hj f _ hmap x
    exact Fin.ext hx.symm
  · have hj0 : aj = 0 := congrArg (fun z : ΔFirstObj.{u}ᵒᵖ ↦ z.unop.down) hj.symm
    have hx := ΔFirstHom_val_of_mk₁_01 d1_first.{u} hi hj f _ hmap x
    exact Fin.ext ((d13_d1_first.{u} ⟨x.val, by subst hj0; exact x.isLt⟩).trans hx.symm)
  · exact absurd hle (by decide)
  · have hx := ΔFirstHom_val_of_mk₁_id _ _ hi hj f _ hmap x
    exact Fin.ext hx.symm

theorem embedD13LeftR_hf {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensRMNerve.{u}.obj m)
    (ht : ΔFirstOpNerve.{u}.map u.op (ComposableArrows.mk₁ d1_first.{u}.op) = tensRMToDelta.{u}.app m t)
    {i j : Fin (m.unop.len + 1)} (g : i ⟶ j) (x : Fin ((t.obj j).1.2.1.down + 2))
    (hjLt : x.val < (fk21.{u} (u.toOrderHom j)).down + 2)
    (hiLt : ((t.map g).1.2.1.toOrderHom x).val < (fk21.{u} (u.toOrderHom i)).down + 2) :
    (fhomD13First.{u} (u.toOrderHom.monotone (leOfHom g))).1.toOrderHom ⟨x.val, hjLt⟩ =
    ⟨((t.map g).1.2.1.toOrderHom x).val, hiLt⟩ :=
  embedD13LeftR_hf_aux (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone (leOfHom g))
    (CategoryTheory.Functor.congr_obj ht i) (CategoryTheory.Functor.congr_obj ht j)
    (t.map g).1.2 (CategoryTheory.Functor.congr_hom ht g) x hjLt hiLt
def fcCast (v : Fin 2) (r : ℕ) (hr : r < (fk21.{u} v).down + 1) : Fin ((fk21.{u} v).down + 2) :=
  ⟨r, Nat.lt_succ_of_lt hr⟩

def embedD13LeftRObj {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensRMNerve.{u}.obj m)
    (ht : ΔFirstOpNerve.{u}.map u.op (ComposableArrows.mk₁ d1_first.{u}.op) = tensRMToDelta.{u}.app m t)
    (i : Fin (m.unop.len + 1)) : TensRMObj.{u} :=
  let hki := hki_d1_first.{u} u t ht i
  ⟨⟨(t.obj i).1.1, fk21.{u} (u.toOrderHom i),
    ⟨(fun s ↦ fcCast.{u} (u.toOrderHom i) ((t.obj i).1.2.2.1.1 s).val (Nat.lt_of_lt_of_eq ((t.obj i).1.2.2.1.1 s).isLt hki),
      fun s ↦ fcCast.{u} (u.toOrderHom i) ((t.obj i).1.2.2.1.2 s).val (Nat.lt_of_lt_of_eq ((t.obj i).1.2.2.1.2 s).isLt hki)),
     fun s ↦
      ⟨Fin.le_iff_val_le_val.2 (Fin.le_iff_val_le_val.1 ((t.obj i).1.2.2.2 s).1),
       ((t.obj i).1.2.2.2 s).2⟩⟩⟩,
    fun s h ↦ (t.obj i).2 s (Fin.ext (show ((t.obj i).1.2.2.1.2 s).val = 0 from congrArg Fin.val h))⟩

def embedD13LeftRMap {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensRMNerve.{u}.obj m)
    (ht : ΔFirstOpNerve.{u}.map u.op (ComposableArrows.mk₁ d1_first.{u}.op) = tensRMToDelta.{u}.app m t)
    {i j : Fin (m.unop.len + 1)} (g : i ⟶ j) :
    embedD13LeftRObj u t ht i ⟶ embedD13LeftRObj u t ht j :=
  ⟨((t.map g).1.1, fhomD13First.{u} (u.toOrderHom.monotone (leOfHom g))), fun s ↦
    let hki := hki_d1_first.{u} u t ht i
    let hChain := IsChain.map
      (fun x : Fin ((t.obj i).1.2.1.down + 2) ↦ fcCast.{u} (u.toOrderHom i) x.val (Nat.lt_of_lt_of_eq x.isLt hki))
      (fun _ ↦ rfl) (fun _ ↦ rfl) ((t.map g).2 s)
    IsChain.congr_ends
      (embedD13LeftR_hf.{u} u t ht g ((t.obj j).1.2.2.1.1 s) _ _)
      (embedD13LeftR_hf.{u} u t ht g ((t.obj j).1.2.2.1.2 s) _ _)
      hChain⟩

def embedD13LeftR {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensRMNerve.obj m)
    (ht : ΔFirstOpNerve.map u.op (ComposableArrows.mk₁ d1_first.op) =
      tensRMToDelta.app m t) : TensRMNerve.obj m :=
  { obj i := embedD13LeftRObj u t ht i
    map g := embedD13LeftRMap u t ht g
    map_id i := Subtype.ext (Prod.ext (congrArg (fun p : t.obj i ⟶ t.obj i ↦ p.1.1) (t.map_id i)) (fhomD13First_id _ _))
    map_comp f g := Subtype.ext (Prod.ext (congrArg (fun p : t.obj _ ⟶ t.obj _ ↦ p.1.1) (t.map_comp f g)) (fhomD13First_comp _ _ _)) }
def embedD13RightR {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩) : TensRMNerve.obj m :=
  let tE := embedD13Right u t ht
  { obj i := ⟨tE.obj i, fun s ↦ by
      dsimp only [tE, embedD13Right]
      have hpos : 0 < (fk21.{u} (u.toOrderHom i)).down := by dsimp [fk21]; split_ifs <;> decide
      split_ifs
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · intro h; have := congrArg Fin.val h; simp at this⟩
    map {i j} g := ⟨((tE.map g).1.1, ⟨(tE.map g).1.2.1, fhomD13End_preserves_zero.{u} (u.toOrderHom.monotone (leOfHom g))⟩), (tE.map g).2⟩
    map_id i := Subtype.ext (Prod.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := tE.map_id i; exact congrArg (fun p ↦ p.1.2.1) h))))
    map_comp f g := Subtype.ext (Prod.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.1) h)) (Subtype.ext ((by have h := tE.map_comp f g; exact congrArg (fun p ↦ p.1.2.1) h)))) }
def objA_RM : RMObj.{u} := assocToRMF.{u}.obj ⟨obj1.{u}⟩
def objM_RM : RMObj.{u} :=
  ⟨⟨⟨obj1.{u}, ⟨0⟩, ⟨(fun _ ↦ 0, fun _ ↦ 1), fun _ ↦ by simp⟩⟩, fun _ ↦ Fin.zero_ne_one.symm⟩, rfl⟩
def objMA_RM : RMObj.{u} :=
  ⟨⟨⟨obj2.{u}, ⟨0⟩, ⟨(fun i ↦ if i = ⟨0⟩ then 0 else 1, fun _ ↦ 1), fun i ↦ by
    rcases i with ⟨i⟩; fin_cases i <;> simp⟩⟩, fun _ ↦ Fin.zero_ne_one.symm⟩, rfl⟩
def ρMA_M : objMA_RM.{u} ⟶ objM_RM.{u} :=
  ⟨⟨(ρ20.{u}, ⟨𝟙 ⦋1⦌, fun _ ↦ Iff.rfl⟩), fun _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩
def ρMA_A : objMA_RM.{u} ⟶ objA_RM.{u} :=
  ⟨⟨(ρ21.{u}, ⟨𝟙 ⦋1⦌, fun _ ↦ Iff.rfl⟩), fun _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩
def actMA : objMA_RM.{u} ⟶ objM_RM.{u} :=
  ⟨⟨(μ2.{u}, ⟨𝟙 ⦋1⦌, fun _ ↦ Iff.rfl⟩), fun _ ↦ ⟨rfl, rfl, rfl⟩⟩, rfl⟩
def isRightAction {NTens : SSet.{u}} (q : NTens ⟶ RMNerve)
    (T : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_RM)) ⊗
         pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objA_RM)) ⟶
         pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_RM))) : Prop :=
  ∃ (PM L : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objMA_RM)) ⟶
          pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_RM)))
    (PA : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objMA_RM)) ⟶
          pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objA_RM))),
    IsFiberPushforward q (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ρMA_M)) PM ∧
    IsFiberPushforward q (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ρMA_A)) PA ∧
    IsFiberPushforward q (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ actMA)) L ∧
    AreHomotopic (CartesianMonoidalCategory.lift PM PA ≫ T) L

theorem eqToHom_unop_strip {C : Type u} [Category C] {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y)).unop = f.unop := by
  simp

theorem eq_eqToHom_refl_conj {C : Type u} [Category C] {X Y : C} (f : X ⟶ Y) :
    f = eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y) := by
  simp

def sectionVertexEquiv {S : SSet.{u}} (X Y : Over S) :
    (overMappingSpace X Y) _⦋0⦌ ≃ (X ⟶ Y) := by
  let t : X.left ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from X.left
  let s : X.left ⟶ X.left ⊗ (Δ[0] : SSet.{u}) := CartesianMonoidalCategory.lift (𝟙 X.left) t
  have hs : CartesianMonoidalCategory.fst X.left Δ[0] ≫ s = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [s]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine SSet.yonedaEquiv.symm.trans ((sectionSpaceHomEquiv Y.hom X.hom Δ[0]).trans
    { toFun := fun f ↦ Over.homMk (s ≫ f.val) (by
        rw [Category.assoc, f.property, ← Category.assoc]
        simp [s])
      invFun := fun g ↦ ⟨CartesianMonoidalCategory.fst X.left Δ[0] ≫ g.left, by
        rw [Category.assoc, Over.w]⟩
      left_inv := fun f ↦ Subtype.ext (by
        change CartesianMonoidalCategory.fst X.left Δ[0] ≫ s ≫ f.val = f.val
        rw [← Category.assoc, hs, Category.id_comp])
      right_inv := fun g ↦ Over.OverMorphism.ext (by
        change s ≫ CartesianMonoidalCategory.fst X.left Δ[0] ≫ g.left = g.left
        simp [s]) })

theorem sectionVertexEquiv_symm_apply {S : SSet.{u}} (X Y : Over S) (g : X ⟶ Y) :
    (sectionSpaceHomEquiv Y.hom X.hom Δ[0]
        (SSet.yonedaEquiv.symm ((sectionVertexEquiv X Y).symm g))).val =
      CartesianMonoidalCategory.fst X.left Δ[0] ≫ g.left := by
  simp [sectionVertexEquiv]

theorem mkBar_ext {B O T E : SSet.{u}} {πΔ : T ⟶ B} {πO : T ⟶ O} {q : E ⟶ O}
    {n : SimplexCategoryᵒᵖ} {x y : (mkBar πΔ πO q).1.obj n}
    (hb : x.1.1 = y.1.1)
    (hφ : ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ n.unop) (t : T.obj m)
      (hx : B.map u.op x.1.1 = πΔ.app m t) (hy : B.map u.op y.1.1 = πΔ.app m t),
      x.1.2 m u t hx = y.1.2 m u t hy) : x = y := by
  rcases x with ⟨⟨bx, φx⟩, hx⟩
  rcases y with ⟨⟨by_, φy⟩, hy⟩
  dsimp only at hb hφ
  subst hb
  apply Subtype.ext
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext m u t ht
  exact hφ m u t ht ht

section Bimodule

variable {CTens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u})

def bimData := mkBim tensEndToDelta tensEndToAssoc assocMap p


def Bim := (bimData p).1


def bimProj : (Bim p) ⟶ ΔEndOpNerve := (bimData p).2


abbrev ptΔ (k : ULift.{u} ℕ) : (Δ[0] : SSet.{u}) ⟶ ΔEndOpNerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (op (⟨k.down⟩ : ΔEndObj.{u})))

def BModC := pullback (bimProj p) (ptΔ ⟨0⟩)


def Bim2 := pullback (bimProj p) (ptΔ ⟨1⟩)


def Bim3 := pullback (bimProj p) (ptΔ ⟨2⟩)


def AlgCSub : (overMappingSpace (Over.mk (𝟙 AssocNerve)) (Over.mk p)).Subcomplex :=
  fullSubcategory (overMappingSpace (Over.mk (𝟙 AssocNerve)) (Over.mk p)) fun F ↦
    isOperadMap assocMap (p ≫ assocMap)
      (sectionVertexEquiv (Over.mk (𝟙 AssocNerve)) (Over.mk p)
        (HomotopyCategory.objEquiv F)).left

def AlgC : SSet.{u} := ((AlgCSub p) : SSet.{u})
-- Outer left/right algebra restriction on all of (Bim p)

def bimEndOver (isRight : Bool) :
    (Bim p) ⟶ overMappingSpace (Over.mk (𝟙 AssocNerve)) (Over.mk p) :=
  let Φ : AssocNerve ⊗ (Bim p) ⟶ CTens :=
    { app m := ↾fun pair ↦
        pair.2.1.1.2 m (𝟙 m.unop) (liftAssocEnd isRight pair.2.1.1.1 pair.1) (by
          rw [op_id, ConcreteCategory.congr_hom (ΔEndOpNerve.map_id m) _]
          refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_eqToHom_refl_conj _))
      naturality {m m'} g := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨t, x⟩ ↦ ?_; dsimp
        refine ((x.1.2.1 g (𝟙 m.unop) (liftAssocEnd isRight x.1.1.1 t) _).trans ?_).symm
        have hEq : ∀ (t₁ t₂ : TensEndNerve.obj m') (_ : t₁ = t₂) h₁ h₂,
            x.1.1.2 m' (g.unop ≫ 𝟙 m.unop) t₁ h₁ =
            ((Bim p).map g x).1.1.2 m' (𝟙 m'.unop) t₂ h₂ := by
          intro t₁ t₂ hteq h₁ h₂; subst hteq
          change x.1.1.2 m' (g.unop ≫ 𝟙 m.unop) t₁ h₁ =
            x.1.1.2 m' (𝟙 m'.unop ≫ g.unop) t₁ _
          have hArg : ∀ (u₁ u₂ : m'.unop ⟶ m.unop) (_ : u₁ = u₂) h₁' h₂',
              x.1.1.2 m' u₁ t₁ h₁' = x.1.1.2 m' u₂ t₁ h₂' := by
            intro u₁ u₂ hu h₁' h₂'; subst hu; rfl
          exact hArg _ _ (by simp) _ _
        have hlift : TensEndNerve.map g (liftAssocEnd isRight x.1.1.1 t) =
            liftAssocEnd isRight ((Bim p).map g x).1.1.1 (AssocNerve.map g t) :=
          CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_eqToHom_refl_conj _)
        have h2 : ΔEndOpNerve.map (𝟙 m'.unop).op ((Bim p).map g x).1.1.1 =
            tensEndToDelta.app m' (liftAssocEnd isRight ((Bim p).map g x).1.1.1 (AssocNerve.map g t)) := by
          rw [op_id, ConcreteCategory.congr_hom (ΔEndOpNerve.map_id m') _]
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_eqToHom_refl_conj _)
        exact hEq _ _ hlift _ h2 }
  (sectionSpaceHomEquiv p (𝟙 AssocNerve) (Bim p)).symm
    ⟨Φ, by
      apply NatTrans.ext; funext m; refine ConcreteCategory.hom_ext _ _ fun ⟨t, x⟩ ↦ ?_
      exact x.1.2.2 m (𝟙 m.unop) (liftAssocEnd isRight x.1.1.1 t) _⟩

def bimToOver (cVal : Fin 2) :
    (BModC p) ⟶ overMappingSpace (Over.mk (𝟙 AssocNerve)) (Over.mk p) :=
  let inc := nerveMap (assocToBM cVal)
  let Φ : AssocNerve ⊗ (BModC p) ⟶ CTens :=
    { app m := ↾fun pair ↦
        let bx := (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app m pair.2
        bx.1.1.2 m (𝟙 m.unop) (inc.app m pair.1) (by
          have hcond := ConcreteCategory.congr_hom
            (congr_app (pullback.condition (f := (bimProj p)) (g := ptΔ ⟨0⟩)) m) pair.2
          rw [op_id, ConcreteCategory.congr_hom (ΔEndOpNerve.map_id m) _]
          refine eqConstΔEnd _ _ (fun i ↦ ?_) (fun _ ↦ rfl)
          exact congrArg (fun F : ComposableArrows ΔEndObj.{u}ᵒᵖ _ ↦ F.obj i) hcond)
      naturality {m m'} g := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨t, x⟩ ↦ ?_; dsimp
        let bx := (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app m x
        let bx' := (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app m' ((BModC p).map g x)
        have hbx : bx' = (Bim p).map g bx :=
          NatTrans.naturality_apply (pullback.fst (bimProj p) (ptΔ ⟨0⟩)) g x
        have hinc : TensEndNerve.map g (inc.app m t) = inc.app m' (AssocNerve.map g t) :=
          ConcreteCategory.congr_hom (inc.naturality g) t
        refine ((bx.1.2.1 g (𝟙 m.unop) (inc.app m t) _).trans ?_).symm
        have hEq : ∀ (y : (Bim p).obj m') (_ : y = (Bim p).map g bx)
            (t₁ t₂ : TensEndNerve.obj m') (_ : t₁ = t₂) h₁ h₂,
            bx.1.1.2 m' (g.unop ≫ 𝟙 m.unop) t₁ h₁ = y.1.1.2 m' (𝟙 m'.unop) t₂ h₂ := by
          intro y hy t₁ t₂ ht h₁ h₂; subst hy; subst ht
          change bx.1.1.2 m' (g.unop ≫ 𝟙 m.unop) t₁ h₁ =
            bx.1.1.2 m' (𝟙 m'.unop ≫ g.unop) t₁ _
          have hArg : ∀ (u₁ u₂ : m'.unop ⟶ m.unop) (_ : u₁ = u₂) h₁' h₂',
              bx.1.1.2 m' u₁ t₁ h₁' = bx.1.1.2 m' u₂ t₁ h₂' := by
            intro u₁ u₂ hu h₁' h₂'; subst hu; rfl
          exact hArg _ _ (by simp) _ _
        exact hEq bx' hbx _ _ hinc _ _ }
  (sectionSpaceHomEquiv p (𝟙 AssocNerve) (BModC p)).symm
    ⟨Φ, by
      apply NatTrans.ext; funext m; refine ConcreteCategory.hom_ext _ _ fun ⟨t, x⟩ ↦ ?_
      exact ((pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app m x).1.2.2 m (𝟙 m.unop) (inc.app m t) _⟩

def bimToAlg (cVal : Fin 2) : (BModC p) ⟶ (AlgC p) :=
  let inc := nerveMap (assocToBM cVal)
  SSet.Subcomplex.lift (bimToOver p cVal) (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
    let v := (bimToOver p cVal).app (op ⦋0⦌) x
    let F := (sectionVertexEquiv (Over.mk (𝟙 AssocNerve)) (Over.mk p) v).left
    refine ⟨by
      change F ≫ p ≫ assocMap = assocMap
      have hw : F ≫ p = 𝟙 AssocNerve :=
        (sectionVertexEquiv (Over.mk (𝟙 AssocNerve)) (Over.mk p) v).w
      rw [← Category.assoc, hw]; exact Category.id_comp assocMap,
      fun e he ↦ ?_⟩
    let bx := (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app (op ⦋0⦌) x
    have hbx := (mem_fullSubcategory_obj_zero _ _).1 bx.2
    have ht : ΔEndOpNerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op bx.1.1.1 =
        tensEndToDelta.app (op ⦋1⦌) (inc.app (op ⦋1⦌) (SSet.yonedaEquiv e)) := by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := (bimProj p)) (g := ptΔ ⟨0⟩)) (op ⦋0⦌)) x
      refine eqConstΔEnd _ _ (fun i ↦ ?_) (fun _ ↦ rfl)
      exact congrArg (fun F : ComposableArrows ΔEndObj.{u}ᵒᵖ _ ↦ F.obj _) hcond
    have hInert : inertEdge (p ≫ assocMap)
        (SSet.yonedaEquiv.symm
          (bx.1.1.2 (op ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
            (inc.app (op ⦋1⦌) (SSet.yonedaEquiv e)) ht)) :=
      hbx (inc.app (op ⦋1⦌) (SSet.yonedaEquiv e)) ht (by
        rcases he.1 with ⟨M, N, f, hf, hfi⟩
        refine ⟨M, N, f, ?_, hfi⟩
        rw [← hf]
        apply SSet.yonedaEquiv.injective
        simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl)
    have hFe : e ≫ F = SSet.yonedaEquiv.symm
        (bx.1.1.2 (op ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          (inc.app (op ⦋1⦌) (SSet.yonedaEquiv e)) ht) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      have hΦ : F = CartesianMonoidalCategory.lift (𝟙 AssocNerve)
          (SSet.stdSimplex.isTerminalObj₀.from AssocNerve ≫ SSet.yonedaEquiv.symm x) ≫
          (sectionSpaceHomEquiv p (𝟙 AssocNerve) (BModC p)
            (bimToOver p cVal)).val := by
        have h1 : (sectionSpaceHomEquiv p (𝟙 AssocNerve) (Δ[0] : SSet.{u})
            (SSet.yonedaEquiv.symm v)).val =
            CartesianMonoidalCategory.fst AssocNerve (Δ[0] : SSet.{u}) ≫ F := by
          have h0 := sectionVertexEquiv_symm_apply
            (Over.mk (𝟙 AssocNerve)) (Over.mk p)
            (sectionVertexEquiv (Over.mk (𝟙 AssocNerve)) (Over.mk p) v)
          dsimp only [Over.mk_left, Over.mk_hom] at h0
          simpa only [Equiv.symm_apply_apply] using h0
        have h2 : F = CartesianMonoidalCategory.lift (𝟙 AssocNerve)
            (SSet.stdSimplex.isTerminalObj₀.from AssocNerve) ≫
            (sectionSpaceHomEquiv p (𝟙 AssocNerve) (Δ[0] : SSet.{u})
              (SSet.yonedaEquiv.symm v)).val := by
          rw [h1, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
        rw [h2]
        have hv : SSet.yonedaEquiv.symm v = SSet.yonedaEquiv.symm x ≫ bimToOver p cVal := by
          apply SSet.yonedaEquiv.injective
          simp [v]
        rw [hv, sectionSpaceHomEquiv_comp_parameter, ← Category.assoc]
        congr 1
      have happ := ConcreteCategory.congr_hom (congr_app hΦ (op ⦋1⦌)) (SSet.yonedaEquiv e)
      rw [happ]
      dsimp only [bimToOver]
      rw [Equiv.apply_symm_apply]
      change ((pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app (op ⦋1⦌)
        ((SSet.stdSimplex.isTerminalObj₀.from AssocNerve ≫ SSet.yonedaEquiv.symm x).app
          (op ⦋1⦌) (SSet.yonedaEquiv e))).1.1.2 (op ⦋1⦌) (𝟙 ⦋1⦌)
          (inc.app (op ⦋1⦌) (SSet.yonedaEquiv e)) _ = _
      have hx1 : (SSet.stdSimplex.isTerminalObj₀.from AssocNerve ≫ SSet.yonedaEquiv.symm x).app
          (op ⦋1⦌) (SSet.yonedaEquiv e) = (BModC p).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x := by
        have hΔ0 : ∀ (a b : (Δ[0] : SSet.{u}) _⦋1⦌), a = b := fun a b ↦
          SSet.stdSimplex.objEquiv.injective
            (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))
        have h0 : (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = x :=
          SSet.yonedaEquiv.apply_symm_apply x
        have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm x)
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        rw [h0] at hnat
        rw [← hnat]
        exact congrArg ((SSet.yonedaEquiv.symm x).app (op ⦋1⦌)) (hΔ0 _ _)
      have hbx1 : (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app (op ⦋1⦌)
          ((SSet.stdSimplex.isTerminalObj₀.from AssocNerve ≫ SSet.yonedaEquiv.symm x).app
            (op ⦋1⦌) (SSet.yonedaEquiv e)) =
          (Bim p).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op bx := by
        rw [hx1]
        exact NatTrans.naturality_apply (pullback.fst (bimProj p) (ptΔ ⟨0⟩)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
      have hEq : ∀ (y : (Bim p).obj (op ⦋1⦌))
          (_ : y = (Bim p).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op bx) h₁,
          y.1.1.2 (op ⦋1⦌) (𝟙 ⦋1⦌) (inc.app (op ⦋1⦌) (SSet.yonedaEquiv e)) h₁ =
            bx.1.1.2 (op ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
              (inc.app (op ⦋1⦌) (SSet.yonedaEquiv e)) ht := by
        intro y hy h₁; subst hy
        have hid : 𝟙 ⦋1⦌ ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 :=
          Category.id_comp _
        have hArg : ∀ (u₁ u₂ : ⦋1⦌ ⟶ ⦋0⦌) (_ : u₁ = u₂) ha hb,
            bx.1.1.2 (op ⦋1⦌) u₁ (inc.app (op ⦋1⦌) (SSet.yonedaEquiv e)) ha =
            bx.1.1.2 (op ⦋1⦌) u₂ (inc.app (op ⦋1⦌) (SSet.yonedaEquiv e)) hb := by
          intro u₁ u₂ hu ha hb; subst hu; rfl
        exact hArg _ _ hid _ _
      exact hEq _ hbx1 _
    change inertEdge (p ≫ assocMap) (e ≫ F)
    rwa [hFe])

def bimToAlgs : (BModC p) ⟶ (AlgC p) ⊗ (AlgC p) :=
  CartesianMonoidalCategory.lift (bimToAlg p 0) (bimToAlg p 1)

/-- The ∞-category `_A BMod_B(C)`, as the strict fibre of `BMod(C) ⟶ Alg(C) × Alg(C)` over the
vertex `(A, B)`.

Convention: the two algebras of a bimodule have the same value at the object `⟨0⟩` of `Assoc⊗`,
as an equality of vertices of `C⊗`. Hence this simplicial set is empty unless `A` and `B` have
equal values at `⟨0⟩`, and for other pairs a statement about all vertices of `ABModB p A B` says
nothing. Nothing is lost up to equivalence: the fibre `C⊗_{⟨0⟩}` is a contractible Kan complex,
so each of the two algebras can be replaced by an equivalent one with the required value. -/
def ABModB (A B : (AlgC p) _⦋0⦌) : SSet.{u} := pullback (bimToAlgs p) (SSet.const (X := (Δ[0] : SSet.{u})) (A, B))


def incBMod (A B : (AlgC p) _⦋0⦌) : ABModB p A B ⟶ (BModC p) :=
  pullback.fst (bimToAlgs p) (SSet.const (X := (Δ[0] : SSet.{u})) (A, B))

def incBim (A B : (AlgC p) _⦋0⦌) : ABModB p A B ⟶ (Bim p) :=
  incBMod p A B ≫ pullback.fst (bimProj p) (ptΔ ⟨0⟩)

def restrictBimApp (k : ULift.{u} ℕ) (a : Fin (k.down + 1)) (n : SimplexCategoryᵒᵖ)
    (x : (pullback (bimProj p) (ptΔ k)).obj n) :
    (mkBar tensEndToDelta tensEndToAssoc p).1.obj n :=
  let bx := (pullback.fst (bimProj p) (ptΔ k)).app n x
  let b₀ := (ptΔ ⟨0⟩).app n ((pullback.snd (bimProj p) (ptΔ k)).app n x)
  let mkHt0 {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ n.unop) (t : TensEndNerve.obj m)
      (ht : ΔEndOpNerve.map u.op b₀ = tensEndToDelta.app m t) :
      ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩ := fun i ↦ by
    have h := CategoryTheory.Functor.congr_obj ht i
    exact ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) (by simpa [b₀, ptΔ, tensEndToDelta, tensEndToDeltaF] using h.symm))
  ⟨⟨b₀, fun m u t ht ↦
    bx.1.1.2 m u (shiftTensEnd k a t (mkHt0 u t ht)) (by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := (bimProj p)) (g := ptΔ k)) n) x
      have h1 : ΔEndOpNerve.map u.op bx.1.1.1 =
          ΔEndOpNerve.map u.op ((ptΔ k).app n ((pullback.snd (bimProj p) (ptΔ k)).app n x)) :=
        congrArg (ΔEndOpNerve.map u.op) hcond
      rw [h1]
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦
        ((ComposableArrows.mk₀ _).map_id 0).trans (eq_eqToHom_refl_conj _)))⟩,
    ⟨fun {m m'} g u t ht ↦ by
      have ht0 := mkHt0 u t ht
      have ht0' : ∀ i, ((TensEndNerve.map g t).obj i).2.1 = ⟨0⟩ := fun i ↦ ht0 (g.unop.toOrderHom i)
      refine (bx.1.2.1 g u (shiftTensEnd k a t ht0) _).trans ?_
      have hsh : TensEndNerve.map g (shiftTensEnd k a t ht0) =
          shiftTensEnd k a (TensEndNerve.map g t) ht0' := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_eqToHom_refl_conj _)
      have hArg : ∀ (t₁ t₂ : TensEndNerve.obj m') (_ : t₁ = t₂) h₁ h₂,
          bx.1.1.2 m' (g.unop ≫ u) t₁ h₁ = bx.1.1.2 m' (g.unop ≫ u) t₂ h₂ := by
        intro t₁ t₂ hteq h₁ h₂; subst hteq; rfl
      exact hArg _ _ hsh _ _,
     fun m u t ht ↦ bx.1.2.2 m u (shiftTensEnd k a t (mkHt0 u t ht)) _⟩⟩

def restrictBim (k : ULift.{u} ℕ) (a : Fin (k.down + 1)) :
    pullback (bimProj p) (ptΔ k) ⟶ (BModC p) :=
  let toBar : pullback (bimProj p) (ptΔ k) ⟶ (mkBar tensEndToDelta tensEndToAssoc p).1 :=
    { app n := ↾(restrictBimApp p k a n)
      naturality {n n'} f :=
        TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦
          mkBar_ext
            (NatTrans.naturality_apply (pullback.snd (bimProj p) (ptΔ k) ≫ ptΔ ⟨0⟩) f x)
            fun m u t _ _ ↦ by
              have hbx := NatTrans.naturality_apply (pullback.fst (bimProj p) (ptΔ k)) f x
              have hEq : ∀ (y : (Bim p).obj n') (_ : y = (Bim p).map f ((pullback.fst (bimProj p) (ptΔ k)).app n x))
                  (pf₁ pf₂ : ∀ i, (t.obj i).2.1 = ⟨0⟩) h₁ h₂,
                  y.1.1.2 m u (shiftTensEnd k a t pf₁) h₁ =
                  ((pullback.fst (bimProj p) (ptΔ k)).app n x).1.1.2 m (u ≫ f.unop) (shiftTensEnd k a t pf₂) h₂ := by
                intro y hye pf₁ pf₂ h₁ h₂; subst hye; rfl
              exact hEq _ hbx _ _ _ _)) }
  let toBim : pullback (bimProj p) (ptΔ k) ⟶ (Bim p) :=
    SSet.Subcomplex.lift toBar (range_le_fullSubcategory_of_vertices _ _ fun x t ht he ↦ by
      have hbx := (mem_fullSubcategory_obj_zero _ _).1
        ((pullback.fst (bimProj p) (ptΔ k)).app (op ⦋0⦌) x).2
      exact hbx (shiftTensEnd k a t _) _ he)
  pullback.lift toBim (pullback.snd (bimProj p) (ptΔ k)) (by apply NatTrans.ext; funext n; exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
-- Canonical degeneracy pushforward edge s0_end / s1_end in (Bim p) (zero twist freedom)

def canonDegEnd (isS1 : Bool) (x : (BModC p) _⦋0⦌) : (Bim p) _⦋1⦌ :=
  let bx := (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app (op ⦋0⦌) x
  let b₁ : ΔEndOpNerve _⦋1⦌ :=
    ComposableArrows.mk₁ (if isS1 then s1_end else s0_end).op
  let barE : (mkBar tensEndToDelta tensEndToAssoc p).1 _⦋1⦌ :=
    ⟨⟨b₁, fun m u t ht ↦
      bx.1.1.2 m (SimplexCategory.const m.unop ⦋0⦌ 0) (collapseDegEnd isS1 u t ht) (by
        have hcond := ConcreteCategory.congr_hom
          (congr_app (pullback.condition (f := (bimProj p)) (g := ptΔ ⟨0⟩)) (op ⦋0⦌)) x
        refine eqConstΔEnd _ _ (fun i ↦ ?_) (fun _ ↦ rfl)
        exact congrArg (fun F : ComposableArrows ΔEndObj.{u}ᵒᵖ _ ↦ F.obj _) hcond)⟩,
     ⟨fun {m m'} g u t ht ↦ by
        refine (bx.1.2.1 g (SimplexCategory.const m.unop ⦋0⦌ 0)
          (collapseDegEnd isS1 u t ht) _).trans ?_
        have hArg : ∀ (u₁ u₂ : m'.unop ⟶ ⦋0⦌) (_ : u₁ = u₂)
            (t₁ t₂ : TensEndNerve.obj m') (_ : t₁ = t₂) h₁ h₂,
            bx.1.1.2 m' u₁ t₁ h₁ = bx.1.1.2 m' u₂ t₂ h₂ := by
          intro u₁ u₂ hu t₁ t₂ hteq h₁ h₂; subst hu; subst hteq; rfl
        have hu : g.unop ≫ SimplexCategory.const m.unop ⦋0⦌ 0 =
            SimplexCategory.const m'.unop ⦋0⦌ 0 :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
        exact hArg _ _ hu _ _ rfl _ _,
      fun m u t ht ↦ bx.1.2.2 m (SimplexCategory.const m.unop ⦋0⦌ 0)
        (collapseDegEnd isS1 u t ht) _⟩⟩
  ⟨barE, fun v t ht he ↦ by
    have hbx := (mem_fullSubcategory_obj_zero _ _).1 bx.2
    exact hbx (collapseDegEnd isS1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ v) t _) _ he⟩
-- Exact sub-block edge restriction predicates for hd₁ (d13_end) and hd₂ (d23_end)

def isOverConstAlgs (e : (Bim p) _⦋1⦌) (A L : (AlgC p) _⦋0⦌) : Prop :=
  (bimEndOver p false).app (op ⦋1⦌) e = (AlgCSub p).ι.app (op ⦋1⦌) (Edge.id A).edge ∧
  (bimEndOver p true).app (op ⦋1⦌) e = (AlgCSub p).ι.app (op ⦋1⦌) (Edge.id L).edge

def is2OverConstAlgs (σ : (Δ[2] : SSet.{u}) ⟶ (Bim p)) (A L : (AlgC p) _⦋0⦌) : Prop :=
  σ ≫ bimEndOver p false = constMap (Δ[2] : SSet.{u}) ((AlgCSub p).ι.app (op ⦋0⦌) A) ∧
  σ ≫ bimEndOver p true = constMap (Δ[2] : SSet.{u}) ((AlgCSub p).ι.app (op ⦋0⦌) L)

def restrictD23Left (e : (Bim p) _⦋1⦌)
    (he : (bimProj p).app (op ⦋1⦌) e = ComposableArrows.mk₁ d23_end.op)
    (e₀ : (BModC p) _⦋1⦌) : Prop :=
  let be₀ := (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app (op ⦋1⦌) e₀
  ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op be₀.1.1.1 = tensEndToDelta.app m t),
    let ht0 : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩ := fun i ↦ by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := (bimProj p)) (g := ptΔ ⟨0⟩)) (op ⦋1⦌)) e₀
      have h := CategoryTheory.Functor.congr_obj ht i
      have h0 : (ΔEndOpNerve.map u.op be₀.1.1.1).obj i = op ⟨0⟩ := by
        exact congrArg (fun F : ComposableArrows ΔEndObj.{u}ᵒᵖ _ ↦ F.obj _) hcond
      exact ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) (h.symm.trans h0))
    e.1.1.2 m u (embedD23Left u t ht0) (by
      have he' : e.1.1.1 = ComposableArrows.mk₁ d23_end.op := he
      rw [he']
      exact eq_mk₁_d23_end u _ (fun _ ↦ rfl) (fun _ ↦ eq_eqToHom_refl_conj _)) =
      be₀.1.1.2 m u t ht

def restrictD23Right (e e₁ : (Bim p) _⦋1⦌)
    (he : (bimProj p).app (op ⦋1⦌) e = ComposableArrows.mk₁ d23_end.op)
    (he₁ : (bimProj p).app (op ⦋1⦌) e₁ = ComposableArrows.mk₁ d1_end.op) : Prop :=
  ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op e₁.1.1.1 = tensEndToDelta.app m t),
    have ht1 : ΔEndOpNerve.map u.op (ComposableArrows.mk₁ d1_end.op) =
        tensEndToDelta.app m t := by
      have h1 : e₁.1.1.1 = ComposableArrows.mk₁ d1_end.op := he₁
      rwa [← h1]
    e.1.1.2 m u (embedD23Right u t ht1) (by
      have he' : e.1.1.1 = ComposableArrows.mk₁ d23_end.op := he
      rw [he']
      exact eq_mk₁_d23_end u _ (fun _ ↦ rfl) (fun _ ↦ eq_eqToHom_refl_conj _)) =
      e₁.1.1.2 m u t ht

def restrictD13Left (e e₁ : (Bim p) _⦋1⦌)
    (he : (bimProj p).app (op ⦋1⦌) e = ComposableArrows.mk₁ d13_end.op)
    (he₁ : (bimProj p).app (op ⦋1⦌) e₁ = ComposableArrows.mk₁ d1_end.op) : Prop :=
  ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op e₁.1.1.1 = tensEndToDelta.app m t),
    have ht1 : ΔEndOpNerve.map u.op (ComposableArrows.mk₁ d1_end.op) =
        tensEndToDelta.app m t := by
      have h1 : e₁.1.1.1 = ComposableArrows.mk₁ d1_end.op := he₁
      rwa [← h1]
    e.1.1.2 m u (embedD13Left u t ht1) (by
      have he' : e.1.1.1 = ComposableArrows.mk₁ d13_end.op := he
      rw [he']
      exact eq_mk₁_d13_end u _ (fun _ ↦ rfl) (fun _ ↦ eq_eqToHom_refl_conj _)) =
      e₁.1.1.2 m u t ht

def restrictD13Right (e : (Bim p) _⦋1⦌)
    (he : (bimProj p).app (op ⦋1⦌) e = ComposableArrows.mk₁ d13_end.op)
    (e₀ : (BModC p) _⦋1⦌) : Prop :=
  let be₀ := (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app (op ⦋1⦌) e₀
  ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op be₀.1.1.1 = tensEndToDelta.app m t),
    let ht0 : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩ := fun i ↦ by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := (bimProj p)) (g := ptΔ ⟨0⟩)) (op ⦋1⦌)) e₀
      have h := CategoryTheory.Functor.congr_obj ht i
      have h0 : (ΔEndOpNerve.map u.op be₀.1.1.1).obj i = op ⟨0⟩ := by
        exact congrArg (fun F : ComposableArrows ΔEndObj.{u}ᵒᵖ _ ↦ F.obj _) hcond
      exact ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) (h.symm.trans h0))
    e.1.1.2 m u (embedD13Right u t ht0) (by
      have he' : e.1.1.1 = ComposableArrows.mk₁ d13_end.op := he
      rw [he']
      exact eq_mk₁_d13_end u _ (fun _ ↦ rfl) (fun _ ↦ eq_eqToHom_refl_conj _)) =
      be₀.1.1.2 m u t ht

def isRegBimod (x : (BModC p) _⦋0⦌) (A : (AlgC p) _⦋0⦌) : Prop :=
  let aMap := (sectionVertexEquiv (Over.mk (𝟙 AssocNerve)) (Over.mk p)
    ((AlgCSub p).ι.app (op ⦋0⦌) A)).left
  let bx := (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app (op ⦋0⦌) x
  ∀ (m : SimplexCategoryᵒᵖ) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map (SimplexCategory.const m.unop ⦋0⦌ 0).op bx.1.1.1 =
      tensEndToDelta.app m t),
    bx.1.1.2 m (SimplexCategory.const m.unop ⦋0⦌ 0) t ht =
      aMap.app m (tensEndToAssoc.app m t)

def edgeOverΔ {x y : (Bim p) _⦋0⦌} (e : Edge x y)
    {k₁ k₂ : ΔEndObj.{u}} (f : k₂ ⟶ k₁) : Prop :=
  (bimProj p).app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f.op

def simplex2OverΔ (σ : (Δ[2] : SSet.{u}) ⟶ Bim p)
    {k₁ k₂ k₃ : ΔEndObj.{u}} (f : k₂ ⟶ k₁) (g : k₃ ⟶ k₂) : Prop :=
  SSet.yonedaEquiv (σ ≫ bimProj p) = ComposableArrows.mk₂ f.op g.op

def inc2 : (Bim2 p) ⟶ (Bim p) := pullback.fst (bimProj p) (ptΔ ⟨1⟩)


def inc3 : (Bim3 p) ⟶ (Bim p) := pullback.fst (bimProj p) (ptΔ ⟨2⟩)

/-- The data that exhibit `YX ∈ _B BMod_D(C)` as the relative tensor product `Y ⊗_A X` of
`Y ∈ _B BMod_A(C)` and `X ∈ _A BMod_D(C)`: a composable pair with components `Y` and `X`, and a
coCartesian edge from this pair to `YX` over the inner face map, whose restriction to the two
outer algebras is the identity of `B` and of `D`.

The witness matters: composing `edge` with an automorphism of `YX` gives another witness for the
same `Y`, `X` and `YX`, so a condition on a morphism into `Y ⊗_A X` must name the witness. -/
structure TensorWitness {B A D : (AlgC p) _⦋0⦌} (Y : (ABModB p B A) _⦋0⦌)
    (X : (ABModB p A D) _⦋0⦌) (YX : (ABModB p B D) _⦋0⦌) where
  /-- The composable pair `(Y, X)`. -/
  pair : (Bim2 p) _⦋0⦌
  /-- The edge `(Y, X) ⟶ Y ⊗_A X`. -/
  edge : Edge ((inc2 p).app (op ⦋0⦌) pair) ((incBim p B D).app (op ⦋0⦌) YX)
  /-- The first component of the pair is `Y`. -/
  restrict_left : (restrictBim p ⟨1⟩ 0).app (op ⦋0⦌) pair = (incBMod p B A).app (op ⦋0⦌) Y
  /-- The second component of the pair is `X`. -/
  restrict_right : (restrictBim p ⟨1⟩ 1).app (op ⦋0⦌) pair = (incBMod p A D).app (op ⦋0⦌) X
  /-- The edge lies over the inner face map `d¹`. -/
  edge_over : edgeOverΔ p edge d1_end
  /-- The edge is constant on the outer algebras `B` and `D`. -/
  edge_constAlgs : isOverConstAlgs p edge.edge B D
  /-- The edge is coCartesian. -/
  edge_cocartesian : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm edge.edge)

/-- Condition (1) of Proposition 4.6.2.1 for a morphism `c : B ⟶ Y ⊗_A X`, where the witness `w`
exhibits `YX` as `Y ⊗_A X`: there is a morphism `e : X ⊗_B Y ⟶ A` such that both triangle
composites are the identity. The tensor product `X ⊗_B Y` is defined up to equivalence only, and
the condition is stated for each of its witnesses. -/
def ExhibitsDualityCond1
    (A B : (AlgC p) _⦋0⦌) (X : (ABModB p A B) _⦋0⦌) (Y : (ABModB p B A) _⦋0⦌)
    (regA : (ABModB p A A) _⦋0⦌) (regB : (ABModB p B B) _⦋0⦌)
    (YX : (ABModB p B B) _⦋0⦌) (w : TensorWitness p Y X YX) (c : Edge regB YX) : Prop :=
  ∀ (XY : (ABModB p A A) _⦋0⦌) (w' : TensorWitness p X Y XY),
    ∃ e : Edge XY regA,
      (∀ (XB AX X_YX XY_X : (Bim2 p) _⦋0⦌) (tripXYX : (Bim3 p) _⦋0⦌)
        (X_B_t A_X_t X_YX_t XY_X_t : (ABModB p A B) _⦋0⦌)
        (hs₁ : Edge ((incBim p A B).app (op ⦋0⦌) X) ((inc2 p).app (op ⦋0⦌) XB))
        (hs₀ : Edge ((incBim p A B).app (op ⦋0⦌) X) ((inc2 p).app (op ⦋0⦌) AX))
        (hd_XB : Edge ((inc2 p).app (op ⦋0⦌) XB) ((incBim p A B).app (op ⦋0⦌) X_B_t))
        (hd_AX : Edge ((inc2 p).app (op ⦋0⦌) AX) ((incBim p A B).app (op ⦋0⦌) A_X_t))
        (hd₂ : Edge ((inc3 p).app (op ⦋0⦌) tripXYX) ((inc2 p).app (op ⦋0⦌) X_YX))
        (hd₁ : Edge ((inc3 p).app (op ⦋0⦌) tripXYX) ((inc2 p).app (op ⦋0⦌) XY_X))
        (hd_XYX : Edge ((inc2 p).app (op ⦋0⦌) X_YX) ((incBim p A B).app (op ⦋0⦌) X_YX_t))
        (hd_XY_X : Edge ((inc2 p).app (op ⦋0⦌) XY_X) ((incBim p A B).app (op ⦋0⦌) XY_X_t))
        (id_c : Edge XB X_YX) (e_id : Edge XY_X AX)
        (runInv : Edge X X_B_t) (lunInv : Edge X A_X_t)
        (id_c_t : Edge X_B_t X_YX_t) (assocX : Edge X_YX_t XY_X_t) (e_id_t : Edge XY_X_t A_X_t)
        (_ : hs₁.edge = canonDegEnd p true ((incBMod p A B).app (op ⦋0⦌) X))
        (_ : hs₀.edge = canonDegEnd p false ((incBMod p A B).app (op ⦋0⦌) X))
        (_ : edgeOverΔ p hd_XB d1_end)
        (_ : isOverConstAlgs p hd_XB.edge A B)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hd_XB.edge))
        (_ : edgeOverΔ p hd_AX d1_end)
        (_ : isOverConstAlgs p hd_AX.edge A B)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hd_AX.edge))
        (hhd₂ : edgeOverΔ p hd₂ d23_end)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hd₂.edge))
        (_ : restrictD23Left p hd₂.edge hhd₂ ((incBMod p A B).app (op ⦋1⦌) (Edge.id X).edge))
        (_ : restrictD23Right p hd₂.edge w.edge.edge hhd₂ w.edge_over)
        (hhd₁ : edgeOverΔ p hd₁ d13_end)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hd₁.edge))
        (_ : restrictD13Left p hd₁.edge w'.edge.edge hhd₁ w'.edge_over)
        (_ : restrictD13Right p hd₁.edge hhd₁ ((incBMod p A B).app (op ⦋1⦌) (Edge.id X).edge))
        (_ : edgeOverΔ p hd_XYX d1_end)
        (_ : isOverConstAlgs p hd_XYX.edge A B)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hd_XYX.edge))
        (_ : edgeOverΔ p hd_XY_X d1_end)
        (_ : isOverConstAlgs p hd_XY_X.edge A B)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hd_XY_X.edge))
        (_ : (restrictBim p ⟨1⟩ 0).app (op ⦋1⦌) id_c.edge =
          (incBMod p A B).app (op ⦋1⦌) (Edge.id X).edge)
        (_ : (restrictBim p ⟨1⟩ 1).app (op ⦋1⦌) id_c.edge =
          (incBMod p B B).app (op ⦋1⦌) c.edge)
        (_ : (restrictBim p ⟨1⟩ 0).app (op ⦋1⦌) e_id.edge =
          (incBMod p A A).app (op ⦋1⦌) e.edge)
        (_ : (restrictBim p ⟨1⟩ 1).app (op ⦋1⦌) e_id.edge =
          (incBMod p A B).app (op ⦋1⦌) (Edge.id X).edge),
        (∃ σ_r : (Δ[2] : SSet.{u}) ⟶ (Bim p), simplex2OverΔ p σ_r s1_end d1_end ∧
          is2OverConstAlgs p σ_r A B ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ_r = SSet.yonedaEquiv.symm hs₁.edge ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ_r = SSet.yonedaEquiv.symm hd_XB.edge ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ_r = SSet.yonedaEquiv.symm runInv.edge ≫ incBim p A B) →
        (∃ σ_l : (Δ[2] : SSet.{u}) ⟶ (Bim p), simplex2OverΔ p σ_l s0_end d1_end ∧
          is2OverConstAlgs p σ_l A B ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ_l = SSet.yonedaEquiv.symm hs₀.edge ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ_l = SSet.yonedaEquiv.symm hd_AX.edge ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ_l = SSet.yonedaEquiv.symm lunInv.edge ≫ incBim p A B) →
        (∃ (σ₁ σ₂ : (Δ[2] : SSet.{u}) ⟶ (Bim p)),
          simplex2OverΔ p σ₁ (𝟙 (⟨1⟩ : ΔEndObj.{u})) d1_end ∧
          simplex2OverΔ p σ₂ d1_end (𝟙 (⟨0⟩ : ΔEndObj.{u})) ∧
          is2OverConstAlgs p σ₁ A B ∧ is2OverConstAlgs p σ₂ A B ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm id_c.edge ≫ (inc2 p) ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd_XYX.edge ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm hd_XB.edge ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm id_c_t.edge ≫ incBim p A B ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ₁ = stdSimplex.δ (1 : Fin 3) ≫ σ₂) →
        (∃ (σ₁ σ₂ σ₃ : (Δ[2] : SSet.{u}) ⟶ (Bim p)),
          simplex2OverΔ p σ₁ d23_end d1_end ∧
          simplex2OverΔ p σ₂ d13_end d1_end ∧
          simplex2OverΔ p σ₃ d12_end (𝟙 (⟨0⟩ : ΔEndObj.{u})) ∧
          is2OverConstAlgs p σ₁ A B ∧ is2OverConstAlgs p σ₂ A B ∧ is2OverConstAlgs p σ₃ A B ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd₂.edge ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd_XYX.edge ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm hd₁.edge ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm hd_XY_X.edge ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₃ = stdSimplex.δ (1 : Fin 3) ≫ σ₁ ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ₃ = stdSimplex.δ (1 : Fin 3) ≫ σ₂ ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₃ = SSet.yonedaEquiv.symm assocX.edge ≫ incBim p A B) →
        (∃ (σ₁ σ₂ : (Δ[2] : SSet.{u}) ⟶ (Bim p)),
          simplex2OverΔ p σ₁ (𝟙 (⟨1⟩ : ΔEndObj.{u})) d1_end ∧
          simplex2OverΔ p σ₂ d1_end (𝟙 (⟨0⟩ : ΔEndObj.{u})) ∧
          is2OverConstAlgs p σ₁ A B ∧ is2OverConstAlgs p σ₂ A B ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm e_id.edge ≫ (inc2 p) ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd_AX.edge ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm hd_XY_X.edge ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm e_id_t.edge ≫ incBim p A B ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ₁ = stdSimplex.δ (1 : Fin 3) ≫ σ₂) →
        homMk runInv ≫ homMk id_c_t ≫ homMk assocX ≫ homMk e_id_t = homMk lunInv) ∧
      (∀ (BY YA YX_Y Y_XY : (Bim2 p) _⦋0⦌) (tripYXY : (Bim3 p) _⦋0⦌)
        (B_Y_t Y_A_t YX_Y_t Y_XY_t : (ABModB p B A) _⦋0⦌)
        (hs₀ : Edge ((incBim p B A).app (op ⦋0⦌) Y) ((inc2 p).app (op ⦋0⦌) BY))
        (hs₁ : Edge ((incBim p B A).app (op ⦋0⦌) Y) ((inc2 p).app (op ⦋0⦌) YA))
        (hd_BY : Edge ((inc2 p).app (op ⦋0⦌) BY) ((incBim p B A).app (op ⦋0⦌) B_Y_t))
        (hd_YA : Edge ((inc2 p).app (op ⦋0⦌) YA) ((incBim p B A).app (op ⦋0⦌) Y_A_t))
        (hd₁ : Edge ((inc3 p).app (op ⦋0⦌) tripYXY) ((inc2 p).app (op ⦋0⦌) YX_Y))
        (hd₂ : Edge ((inc3 p).app (op ⦋0⦌) tripYXY) ((inc2 p).app (op ⦋0⦌) Y_XY))
        (hd_YXY : Edge ((inc2 p).app (op ⦋0⦌) YX_Y) ((incBim p B A).app (op ⦋0⦌) YX_Y_t))
        (hd_Y_XY : Edge ((inc2 p).app (op ⦋0⦌) Y_XY) ((incBim p B A).app (op ⦋0⦌) Y_XY_t))
        (c_id : Edge BY YX_Y) (id_e : Edge Y_XY YA)
        (lunInv : Edge Y B_Y_t) (runInv : Edge Y Y_A_t)
        (c_id_t : Edge B_Y_t YX_Y_t) (assocY : Edge YX_Y_t Y_XY_t) (id_e_t : Edge Y_XY_t Y_A_t)
        (_ : hs₀.edge = canonDegEnd p false ((incBMod p B A).app (op ⦋0⦌) Y))
        (_ : hs₁.edge = canonDegEnd p true ((incBMod p B A).app (op ⦋0⦌) Y))
        (_ : edgeOverΔ p hd_BY d1_end)
        (_ : isOverConstAlgs p hd_BY.edge B A)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hd_BY.edge))
        (_ : edgeOverΔ p hd_YA d1_end)
        (_ : isOverConstAlgs p hd_YA.edge B A)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hd_YA.edge))
        (hhd₁ : edgeOverΔ p hd₁ d13_end)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hd₁.edge))
        (_ : restrictD13Left p hd₁.edge w.edge.edge hhd₁ w.edge_over)
        (_ : restrictD13Right p hd₁.edge hhd₁ ((incBMod p B A).app (op ⦋1⦌) (Edge.id Y).edge))
        (hhd₂ : edgeOverΔ p hd₂ d23_end)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hd₂.edge))
        (_ : restrictD23Left p hd₂.edge hhd₂ ((incBMod p B A).app (op ⦋1⦌) (Edge.id Y).edge))
        (_ : restrictD23Right p hd₂.edge w'.edge.edge hhd₂ w'.edge_over)
        (_ : edgeOverΔ p hd_YXY d1_end)
        (_ : isOverConstAlgs p hd_YXY.edge B A)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hd_YXY.edge))
        (_ : edgeOverΔ p hd_Y_XY d1_end)
        (_ : isOverConstAlgs p hd_Y_XY.edge B A)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hd_Y_XY.edge))
        (_ : (restrictBim p ⟨1⟩ 0).app (op ⦋1⦌) c_id.edge =
          (incBMod p B B).app (op ⦋1⦌) c.edge)
        (_ : (restrictBim p ⟨1⟩ 1).app (op ⦋1⦌) c_id.edge =
          (incBMod p B A).app (op ⦋1⦌) (Edge.id Y).edge)
        (_ : (restrictBim p ⟨1⟩ 0).app (op ⦋1⦌) id_e.edge =
          (incBMod p B A).app (op ⦋1⦌) (Edge.id Y).edge)
        (_ : (restrictBim p ⟨1⟩ 1).app (op ⦋1⦌) id_e.edge =
          (incBMod p A A).app (op ⦋1⦌) e.edge),
        (∃ σ_l : (Δ[2] : SSet.{u}) ⟶ (Bim p), simplex2OverΔ p σ_l s0_end d1_end ∧
          is2OverConstAlgs p σ_l B A ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ_l = SSet.yonedaEquiv.symm hs₀.edge ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ_l = SSet.yonedaEquiv.symm hd_BY.edge ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ_l = SSet.yonedaEquiv.symm lunInv.edge ≫ incBim p B A) →
        (∃ σ_r : (Δ[2] : SSet.{u}) ⟶ (Bim p), simplex2OverΔ p σ_r s1_end d1_end ∧
          is2OverConstAlgs p σ_r B A ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ_r = SSet.yonedaEquiv.symm hs₁.edge ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ_r = SSet.yonedaEquiv.symm hd_YA.edge ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ_r = SSet.yonedaEquiv.symm runInv.edge ≫ incBim p B A) →
        (∃ (σ₁ σ₂ : (Δ[2] : SSet.{u}) ⟶ (Bim p)),
          simplex2OverΔ p σ₁ (𝟙 (⟨1⟩ : ΔEndObj.{u})) d1_end ∧
          simplex2OverΔ p σ₂ d1_end (𝟙 (⟨0⟩ : ΔEndObj.{u})) ∧
          is2OverConstAlgs p σ₁ B A ∧ is2OverConstAlgs p σ₂ B A ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm c_id.edge ≫ (inc2 p) ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd_YXY.edge ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm hd_BY.edge ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm c_id_t.edge ≫ incBim p B A ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ₁ = stdSimplex.δ (1 : Fin 3) ≫ σ₂) →
        (∃ (σ₁ σ₂ σ₃ : (Δ[2] : SSet.{u}) ⟶ (Bim p)),
          simplex2OverΔ p σ₁ d13_end d1_end ∧
          simplex2OverΔ p σ₂ d23_end d1_end ∧
          simplex2OverΔ p σ₃ d12_end (𝟙 (⟨0⟩ : ΔEndObj.{u})) ∧
          is2OverConstAlgs p σ₁ B A ∧ is2OverConstAlgs p σ₂ B A ∧ is2OverConstAlgs p σ₃ B A ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd₁.edge ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd_YXY.edge ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm hd₂.edge ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm hd_Y_XY.edge ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₃ = stdSimplex.δ (1 : Fin 3) ≫ σ₁ ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ₃ = stdSimplex.δ (1 : Fin 3) ≫ σ₂ ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₃ = SSet.yonedaEquiv.symm assocY.edge ≫ incBim p B A) →
        (∃ (σ₁ σ₂ : (Δ[2] : SSet.{u}) ⟶ (Bim p)),
          simplex2OverΔ p σ₁ (𝟙 (⟨1⟩ : ΔEndObj.{u})) d1_end ∧
          simplex2OverΔ p σ₂ d1_end (𝟙 (⟨0⟩ : ΔEndObj.{u})) ∧
          is2OverConstAlgs p σ₁ B A ∧ is2OverConstAlgs p σ₂ B A ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm id_e.edge ≫ (inc2 p) ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd_YA.edge ∧
          stdSimplex.δ (2 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm hd_Y_XY.edge ∧
          stdSimplex.δ (0 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm id_e_t.edge ≫ incBim p B A ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ₁ = stdSimplex.δ (1 : Fin 3) ≫ σ₂) →
        homMk lunInv ≫ homMk c_id_t ≫ homMk assocY ≫ homMk id_e_t = homMk runInv)

/-- The morphism `c : B ⟶ Y ⊗_A X` exhibits `X` as the right dual of `Y`, equivalently `Y` as the
left dual of `X` (Definition 4.6.2.3). Here `w` exhibits `YX` as `Y ⊗_A X`, and `regA`, `regB` are
the regular bimodules `A` and `B`. The witness `w` is a parameter, so the condition concerns `c`
itself and not only `c` up to an automorphism of `Y ⊗_A X`. -/
def ExhibitsDuality
    {A B : (AlgC p) _⦋0⦌} (X : (ABModB p A B) _⦋0⦌) (Y : (ABModB p B A) _⦋0⦌)
    (regA : (ABModB p A A) _⦋0⦌) (regB : (ABModB p B B) _⦋0⦌)
    (YX : (ABModB p B B) _⦋0⦌) (w : TensorWitness p Y X YX) (c : Edge regB YX) : Prop :=
  isRegBimod p ((incBMod p A A).app (op ⦋0⦌) regA) A ∧
  isRegBimod p ((incBMod p B B).app (op ⦋0⦌) regB) B ∧
  ExhibitsDualityCond1 p A B X Y regA regB YX w c

/-- `X ∈ _A BMod_B(C)` is left dualizable: there are `Y ∈ _B BMod_A(C)`, a tensor product
`Y ⊗_A X` with its witness, and a morphism `c : B ⟶ Y ⊗_A X` that exhibits `Y` as a left dual
of `X`. -/
def IsLeftDualizable {A B : (AlgC p) _⦋0⦌} (X : (ABModB p A B) _⦋0⦌) : Prop :=
  ∃ (Y : (ABModB p B A) _⦋0⦌) (regA : (ABModB p A A) _⦋0⦌)
    (regB : (ABModB p B B) _⦋0⦌) (YX : (ABModB p B B) _⦋0⦌)
    (w : TensorWitness p Y X YX) (c : Edge regB YX), ExhibitsDuality p X Y regA regB YX w c

/-- `Y ∈ _B BMod_A(C)` is right dualizable: there are `X ∈ _A BMod_B(C)`, a tensor product
`Y ⊗_A X` with its witness, and a morphism `c : B ⟶ Y ⊗_A X` that exhibits `X` as a right dual
of `Y`. -/
def IsRightDualizable {A B : (AlgC p) _⦋0⦌} (Y : (ABModB p B A) _⦋0⦌) : Prop :=
  ∃ (X : (ABModB p A B) _⦋0⦌) (regA : (ABModB p A A) _⦋0⦌)
    (regB : (ABModB p B B) _⦋0⦌) (YX : (ABModB p B B) _⦋0⦌)
    (w : TensorWitness p Y X YX) (c : Edge regB YX), ExhibitsDuality p X Y regA regB YX w c

end Bimodule

theorem lmHom_eqToHom_conj {X₁ X₂ Y₁ Y₂ : LMObj.{u}} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hfg : HEq f.1.1.1 g.1.1.1) :
    f = eqToHom hX ≫ g ≫ eqToHom hY.symm := by
  subst hX; subst hY; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Subtype.ext (Subtype.ext (Prod.ext (eq_of_heq hfg) (Subtype.ext (f.2.trans g.2.symm))))

theorem rmHom_eqToHom_conj {X₁ X₂ Y₁ Y₂ : RMObj.{u}} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hfg : HEq f.1.1.1 g.1.1.1) :
    f = eqToHom hX ≫ g ≫ eqToHom hY.symm := by
  subst hX; subst hY; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Subtype.ext (Subtype.ext (Prod.ext (eq_of_heq hfg) (Subtype.ext (f.2.trans g.2.symm))))

theorem inertEdge_lmMap_of_eq {t₁ t₂ : TensLMNerve.{u} _⦋1⦌}
    (h : tensLMToLMNerve.app (op ⦋1⦌) t₁ = tensLMToLMNerve.app (op ⦋1⦌) t₂)
    (he : ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), SSet.yonedaEquiv.symm t₂ ≫ tensLMToLMNerve ≫ lmMap = nerveEdge f ∧ inert f) :
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), SSet.yonedaEquiv.symm t₁ ≫ tensLMToLMNerve ≫ lmMap = nerveEdge f ∧ inert f := by
  rcases he with ⟨M, N, f, hf, hfi⟩
  refine ⟨M, N, f, ?_, hfi⟩
  rw [← hf, ← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h

theorem inertEdge_rmMap_of_eq {t₁ t₂ : TensRMNerve.{u} _⦋1⦌}
    (h : tensRMToRMNerve.app (op ⦋1⦌) t₁ = tensRMToRMNerve.app (op ⦋1⦌) t₂)
    (he : ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), SSet.yonedaEquiv.symm t₂ ≫ tensRMToRMNerve ≫ rmMap = nerveEdge f ∧ inert f) :
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), SSet.yonedaEquiv.symm t₁ ≫ tensRMToRMNerve ≫ rmMap = nerveEdge f ∧ inert f := by
  rcases he with ⟨M, N, f, hf, hfi⟩
  refine ⟨M, N, f, ?_, hfi⟩
  rw [← hf, ← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h

theorem canonS0L_uLast_aux {a : ℕ} (vi : Fin 2)
    (hi : (ComposableArrows.mk₁ s0_last.{u}.op).obj vi = op (⟨a⟩ : ΔLastObj.{u}))
    (x : Fin (a + 2)) :
    (if collapseS0LastCol vi x.val = Fin.last 1 then (1 : Fin 2) else 0) =
      (if x = Fin.last (a + 1) then 1 else 0) := by
  induction vi using fin2_cases
  · have h0 : a = 0 := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) hi.symm
    have hlt : x.val < a + 2 := x.isLt
    dsimp only [collapseS0LastCol]
    by_cases hv : x.val = 0
    · have hne : x ≠ Fin.last (a + 1) := fun h ↦ by have hv' := congrArg Fin.val h; simp only [Fin.val_last, h0] at hv'; omega
      simp [hv, hne]
    · have hlast : x = Fin.last (a + 1) := Fin.ext (by simp only [Fin.val_last, h0]; omega)
      simp [hlast, h0]
  · have h1 : a = 1 := congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) hi.symm
    have hlt : x.val < a + 2 := x.isLt
    dsimp only [collapseS0LastCol]
    by_cases hv : x.val ≤ 1
    · have hne : x ≠ Fin.last (a + 1) := fun h ↦ by have hv' := congrArg Fin.val h; simp only [Fin.val_last, h1] at hv'; omega
      simp [hv, hne]
    · have hlast : x = Fin.last (a + 1) := Fin.ext (by simp only [Fin.val_last, h1]; omega)
      simp [hlast, h1]

theorem tensLMToLMNerve_shiftTensEndToLM (k : ULift.{u} ℕ) (a : Fin (k.down + 1)) (ha : a.val < k.down)
    {m : SimplexCategoryᵒᵖ} (t : TensEndNerve.{u}.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩) :
    tensLMToLMNerve.app m (shiftTensEndToLM k a ha t ht) =
      (tensEndToAssoc ≫ assocToLM).app m t := by
  have hobj : ∀ i, (tensLMToLMNerve.app m (shiftTensEndToLM k a ha t ht)).obj i =
      ((tensEndToAssoc ≫ assocToLM).app m t).obj i := fun i ↦ Subtype.ext (Subtype.ext (by
    change (tensLMToLMObj ((shiftTensEndToLM k a ha t ht).obj i)).1.1 =
      (assocToLMF.obj ⟨(t.obj i).1⟩).1.1
    dsimp [tensLMToLMObj, shiftTensEndToLM, shiftTensEnd, assocToLMF]
    congr 1; congr 1
    apply Subtype.ext; apply Prod.ext
    · rfl
    · funext s; dsimp [uLast]
      split_ifs with h1 h2 h3
      · exfalso; have := congrArg Fin.val h2; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
      · rfl
      · exfalso; have := congrArg Fin.val h3; simp only [Fin.val_succ, Fin.val_last] at this; omega
      · rfl))
  exact CategoryTheory.Functor.ext hobj (fun _ _ g ↦ lmHom_eqToHom_conj (hobj _) (hobj _) _ _
    (by change (t.map g).1.1 ≍ (t.map g).1.1; exact HEq.rfl))

theorem tensLMToLMNerve_shiftTensLM (k : ULift.{u} ℕ)
    {m : SimplexCategoryᵒᵖ} (t : TensLMNerve.{u}.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).1.2.1 = ⟨0⟩) :
    tensLMToLMNerve.app m (shiftTensLM k t ht) = tensLMToLMNerve.app m t := by
  have hobj : ∀ i, (tensLMToLMNerve.app m (shiftTensLM k t ht)).obj i =
      (tensLMToLMNerve.app m t).obj i := fun i ↦ Subtype.ext (Subtype.ext (by
    change (tensLMToLMObj ((shiftTensLM k t ht).obj i)).1.1 =
      (tensLMToLMObj (t.obj i)).1.1
    dsimp [tensLMToLMObj, shiftTensLM]
    congr 1; congr 1; apply Subtype.ext; apply Prod.ext
    · rfl
    · funext s; dsimp [uLast]
      have hi_d : (t.obj i).1.2.1.down = 0 := congrArg ULift.down (ht i)
      by_cases hv : ((t.obj i).1.2.2.1.2 s).val = 0
      · have hne : (t.obj i).1.2.2.1.2 s ≠ Fin.last _ := fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_last, hi_d] at this; omega
        simp [hv, hne, Fin.castSucc_ne_last]
      · have hlast : (t.obj i).1.2.2.1.2 s = Fin.last _ := by
          have hlt := ((t.obj i).1.2.2.1.2 s).isLt
          exact Fin.ext (by simp only [Fin.val_last, hi_d]; omega)
        simp [hlast]))
  exact CategoryTheory.Functor.ext hobj (fun _ _ g ↦ lmHom_eqToHom_conj (hobj _) (hobj _) _ _
    (by change (t.map g).1.1 ≍ (t.map g).1.1; exact HEq.rfl))

theorem tensLMToLMNerve_collapseS0Last {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌)
    (t : TensLMNerve.{u}.obj m)
    (ht : ΔLastOpNerve.map u.op (ComposableArrows.mk₁ s0_last.op) = tensLMToDelta.app m t) :
    tensLMToLMNerve.app m (collapseS0Last u t ht) = tensLMToLMNerve.app m t := by
  have hobj : ∀ i, (tensLMToLMNerve.app m (collapseS0Last u t ht)).obj i =
      (tensLMToLMNerve.app m t).obj i := fun i ↦ Subtype.ext (Subtype.ext (by
    change (tensLMToLMObj ((collapseS0Last u t ht).obj i)).1.1 =
      (tensLMToLMObj (t.obj i)).1.1
    dsimp [tensLMToLMObj, collapseS0Last]
    congr 1; congr 1; apply Subtype.ext; apply Prod.ext
    · rfl
    · funext s; dsimp [uLast]
      exact canonS0L_uLast_aux (u.toOrderHom i) (CategoryTheory.Functor.congr_obj ht i) ((t.obj i).1.2.2.1.2 s)))
  exact CategoryTheory.Functor.ext hobj (fun _ _ g ↦ lmHom_eqToHom_conj (hobj _) (hobj _) _ _
    (by change (t.map g).1.1 ≍ (t.map g).1.1; exact HEq.rfl))

theorem tensRMToRMNerve_shiftTensEndToRM (k : ULift.{u} ℕ) (a : Fin (k.down + 1)) (ha : 0 < a.val)
    {m : SimplexCategoryᵒᵖ} (t : TensEndNerve.{u}.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩) :
    tensRMToRMNerve.app m (shiftTensEndToRM k a ha t ht) =
      (tensEndToAssoc ≫ assocToRM).app m t := by
  have hobj : ∀ i, (tensRMToRMNerve.app m (shiftTensEndToRM k a ha t ht)).obj i =
      ((tensEndToAssoc ≫ assocToRM).app m t).obj i := fun i ↦ Subtype.ext (Subtype.ext (by
    change (tensRMToRMObj ((shiftTensEndToRM k a ha t ht).obj i)).1.1 =
      (assocToRMF.obj ⟨(t.obj i).1⟩).1.1
    dsimp [tensRMToRMObj, shiftTensEndToRM, shiftTensEnd, assocToRMF]
    congr 1; congr 1
    apply Subtype.ext; apply Prod.ext
    · funext s; dsimp [uFirst]
      split_ifs with h1 h2 h3
      · exfalso; have := congrArg Fin.val h2; simp only [Fin.val_castSucc, Fin.val_zero] at this; omega
      · rfl
      · exfalso; have := congrArg Fin.val h3; simp only [Fin.val_succ, Fin.val_zero] at this; omega
      · rfl
    · rfl))
  exact CategoryTheory.Functor.ext hobj (fun _ _ g ↦ rmHom_eqToHom_conj (hobj _) (hobj _) _ _
    (by change (t.map g).1.1 ≍ (t.map g).1.1; exact HEq.rfl))

theorem tensRMToRMNerve_shiftTensRM (k : ULift.{u} ℕ)
    {m : SimplexCategoryᵒᵖ} (t : TensRMNerve.{u}.obj m)
    (ht : ∀ i : Fin (m.unop.len + 1), (t.obj i).1.2.1 = ⟨0⟩) :
    tensRMToRMNerve.app m (shiftTensRM k t ht) = tensRMToRMNerve.app m t := by
  have hobj : ∀ i, (tensRMToRMNerve.app m (shiftTensRM k t ht)).obj i =
      (tensRMToRMNerve.app m t).obj i := fun i ↦ Subtype.ext (Subtype.ext (by
    change (tensRMToRMObj ((shiftTensRM k t ht).obj i)).1.1 =
      (tensRMToRMObj (t.obj i)).1.1
    dsimp [tensRMToRMObj, shiftTensRM]
    congr 1; congr 1; apply Subtype.ext; apply Prod.ext
    · funext s; dsimp [uFirst]
      by_cases hv : ((t.obj i).1.2.2.1.1 s).val = 0
      · have h0 : (t.obj i).1.2.2.1.1 s = 0 := Fin.ext hv
        simp [h0]
      · have hne : (t.obj i).1.2.2.1.1 s ≠ 0 := fun h ↦ hv (congrArg Fin.val h)
        have hone : oneFin k.down ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; simp [oneFin] at this
        simp [hv, hne, hone]
    · rfl))
  exact CategoryTheory.Functor.ext hobj (fun _ _ g ↦ rmHom_eqToHom_conj (hobj _) (hobj _) _ _
    (by change (t.map g).1.1 ≍ (t.map g).1.1; exact HEq.rfl))

theorem tensRMToRMNerve_collapseS1First {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ ⦋1⦌)
    (t : TensRMNerve.{u}.obj m)
    (ht : ΔFirstOpNerve.map u.op (ComposableArrows.mk₁ s1_first.op) = tensRMToDelta.app m t) :
    tensRMToRMNerve.app m (collapseS1First u t ht) = tensRMToRMNerve.app m t := by
  have hobj : ∀ i, (tensRMToRMNerve.app m (collapseS1First u t ht)).obj i =
      (tensRMToRMNerve.app m t).obj i := fun i ↦ Subtype.ext (Subtype.ext (by
    change (tensRMToRMObj ((collapseS1First u t ht).obj i)).1.1 =
      (tensRMToRMObj (t.obj i)).1.1
    dsimp [tensRMToRMObj, collapseS1First]
    congr 1; congr 1; apply Subtype.ext; apply Prod.ext
    · funext s; dsimp [uFirst]
      by_cases hv : ((t.obj i).1.2.2.1.1 s).val = 0
      · have h0 : (t.obj i).1.2.2.1.1 s = 0 := Fin.ext hv; simp [h0]
      · have hne : (t.obj i).1.2.2.1.1 s ≠ 0 := fun h ↦ hv (congrArg Fin.val h)
        simp [hv, hne]
    · rfl))
  exact CategoryTheory.Functor.ext hobj (fun _ _ g ↦ rmHom_eqToHom_conj (hobj _) (hobj _) _ _
    (by change (t.map g).1.1 ≍ (t.map g).1.1; exact HEq.rfl))

section LeftMod

variable {CTens MTens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u}) (q : MTens ⟶ LMNerve.{u})

def lbimData := mkBim tensLMToDelta tensLMToLMNerve lmMap q


def LBim := (lbimData q).1


def lbimProj : (LBim q) ⟶ ΔLastOpNerve := (lbimData q).2


abbrev ptL (k : ULift.{u} ℕ) : (Δ[0] : SSet.{u}) ⟶ ΔLastOpNerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (op (⟨k.down⟩ : ΔLastObj.{u})))

def LModM := pullback (lbimProj q) (ptL ⟨0⟩)


def LBim2 := pullback (lbimProj q) (ptL ⟨1⟩)


def LBim3 := pullback (lbimProj q) (ptL ⟨2⟩)


def incL2 : (LBim2 q) ⟶ (LBim q) := pullback.fst (lbimProj q) (ptL ⟨1⟩)


def incL3 : (LBim3 q) ⟶ (LBim q) := pullback.fst (lbimProj q) (ptL ⟨2⟩)
-- Explicit projection LMod(M) ⟶ Fun_{LM⊗}(Assoc⊗, M⊗) and strict fibers LMod_A(M), LMod_B(M)

def lmodToOver : (LModM q) ⟶ overMappingSpace (Over.mk assocToLM) (Over.mk q) :=
  let inc := nerveMap assocToTensLMF
  let Φ : AssocNerve ⊗ (LModM q) ⟶ MTens :=
    { app m := ↾fun pair ↦
        let bx := (pullback.fst (lbimProj q) (ptL ⟨0⟩)).app m pair.2
        bx.1.1.2 m (𝟙 m.unop) (inc.app m pair.1) (by
          have hcond := ConcreteCategory.congr_hom
            (congr_app (pullback.condition (f := (lbimProj q)) (g := ptL ⟨0⟩)) m) pair.2
          rw [op_id, ConcreteCategory.congr_hom (ΔLastOpNerve.map_id m) _]
          refine eqConstΔLast _ _ (fun i ↦ ?_) (fun _ ↦ rfl)
          exact congrArg (fun F : ComposableArrows ΔLastObj.{u}ᵒᵖ _ ↦ F.obj i) hcond)
      naturality {m m'} g := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨t, x⟩ ↦ ?_; dsimp
        let bx := (pullback.fst (lbimProj q) (ptL ⟨0⟩)).app m x
        let bx' := (pullback.fst (lbimProj q) (ptL ⟨0⟩)).app m' ((LModM q).map g x)
        have hbx : bx' = (LBim q).map g bx :=
          NatTrans.naturality_apply (pullback.fst (lbimProj q) (ptL ⟨0⟩)) g x
        have hinc : TensLMNerve.map g (inc.app m t) = inc.app m' (AssocNerve.map g t) :=
          ConcreteCategory.congr_hom (inc.naturality g) t
        refine ((bx.1.2.1 g (𝟙 m.unop) (inc.app m t) _).trans ?_).symm
        have hEq : ∀ (y : (LBim q).obj m') (_ : y = (LBim q).map g bx)
            (t₁ t₂ : TensLMNerve.obj m') (_ : t₁ = t₂) h₁ h₂,
            bx.1.1.2 m' (g.unop ≫ 𝟙 m.unop) t₁ h₁ = y.1.1.2 m' (𝟙 m'.unop) t₂ h₂ := by
          intro y hy t₁ t₂ ht h₁ h₂; subst hy; subst ht
          change bx.1.1.2 m' (g.unop ≫ 𝟙 m.unop) t₁ h₁ =
            bx.1.1.2 m' (𝟙 m'.unop ≫ g.unop) t₁ _
          have hArg : ∀ (u₁ u₂ : m'.unop ⟶ m.unop) (_ : u₁ = u₂) h₁' h₂',
              bx.1.1.2 m' u₁ t₁ h₁' = bx.1.1.2 m' u₂ t₁ h₂' := by
            intro u₁ u₂ hu h₁' h₂'; subst hu; rfl
          exact hArg _ _ (by simp) _ _
        exact hEq bx' hbx _ _ hinc _ _ }
  (sectionSpaceHomEquiv q assocToLM (LModM q)).symm
    ⟨Φ, by
      apply NatTrans.ext; funext m; refine ConcreteCategory.hom_ext _ _ fun ⟨t, x⟩ ↦ ?_
      exact ((pullback.fst (lbimProj q) (ptL ⟨0⟩)).app m x).1.2.2 m (𝟙 m.unop) (inc.app m t) _⟩

def algVertL (α : CTens ⟶ pullback q assocToLM) (hα : α ≫ pullback.snd q assocToLM = p) (R : (AlgC p) _⦋0⦌) :
    (overMappingSpace (Over.mk assocToLM) (Over.mk q)) _⦋0⦌ :=
  let rMap := (sectionVertexEquiv (Over.mk (𝟙 AssocNerve)) (Over.mk p)
    ((AlgCSub p).ι.app (op ⦋0⦌) R)).left
  (sectionVertexEquiv (Over.mk assocToLM) (Over.mk q)).symm
    (Over.homMk (rMap ≫ α ≫ pullback.fst q assocToLM) (by
      have hrw : rMap ≫ p = 𝟙 AssocNerve :=
        (sectionVertexEquiv (Over.mk (𝟙 AssocNerve)) (Over.mk p)
          ((AlgCSub p).ι.app (op ⦋0⦌) R)).w
      dsimp only [Over.mk_hom]; rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc α,
        hα, ← Category.assoc, hrw]; exact Category.id_comp _))


def LModOf (α : CTens ⟶ pullback q assocToLM) (hα : α ≫ pullback.snd q assocToLM = p)
    (R : (AlgC p) _⦋0⦌) : SSet.{u} :=
  pullback (lmodToOver q) (SSet.const (X := (Δ[0] : SSet.{u})) (algVertL p q α hα R))

def incLMod (α : CTens ⟶ pullback q assocToLM) (hα : α ≫ pullback.snd q assocToLM = p)
    (R : (AlgC p) _⦋0⦌) : LModOf p q α hα R ⟶ LModM q :=
  pullback.fst (lmodToOver q) (SSet.const (X := (Δ[0] : SSet.{u})) (algVertL p q α hα R))

def incL (α : CTens ⟶ pullback q assocToLM) (hα : α ≫ pullback.snd q assocToLM = p)
    (R : (AlgC p) _⦋0⦌) : LModOf p q α hα R ⟶ LBim q :=
  incLMod p q α hα R ≫ pullback.fst (lbimProj q) (ptL ⟨0⟩)

def barLMData := mkBar tensEndToDelta (tensEndToAssoc ≫ assocToLM) q


def BarLM := pullback (barLMData q).2 (ptΔ ⟨0⟩)


def αBarL (α : CTens ⟶ pullback q assocToLM) (hα : α ≫ pullback.snd q assocToLM = p) : (BModC p) ⟶ (BarLM q) :=
  let toBar : (BModC p) ⟶ (barLMData q).1 :=
    { app n := ↾fun x ↦
        let bx := (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app n x
        ⟨⟨bx.1.1.1, fun m u t ht ↦
          (α ≫ pullback.fst q assocToLM).app m (bx.1.1.2 m u t ht)⟩,
         ⟨fun g u t ht ↦ by
            change (MTens.map g) ((α ≫ pullback.fst q assocToLM).app _ _) = _
            rw [← NatTrans.naturality_apply (α ≫ pullback.fst q assocToLM) g,
              bx.1.2.1 g u t ht],
          fun m u t ht ↦ by
            have hq := ConcreteCategory.congr_hom
              (congr_app (by
                rw [Category.assoc, pullback.condition, ← Category.assoc,
                  hα] :
                  (α ≫ pullback.fst q assocToLM) ≫ q = p ≫ assocToLM) m)
              (bx.1.1.2 m u t ht)
            change ((α ≫ pullback.fst q assocToLM) ≫ q).app m (bx.1.1.2 m u t ht) = _
            rw [hq]
            exact congrArg (assocToLM.app m) (bx.1.2.2 m u t ht)⟩⟩
      naturality {n n'} f :=
        TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦ by
          have hbx := NatTrans.naturality_apply (pullback.fst (bimProj p) (ptΔ ⟨0⟩)) f x
          exact mkBar_ext (congrArg (fun y : (Bim p).obj n' ↦ y.1.1.1) hbx) fun m u t _ _ ↦ by
            have hEq : ∀ (y : (Bim p).obj n') (_ : y = (Bim p).map f ((pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app n x)) h₁ h₂,
                (α ≫ pullback.fst q assocToLM).app m (y.1.1.2 m u t h₁) =
                (α ≫ pullback.fst q assocToLM).app m (((pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app n x).1.1.2 m (u ≫ f.unop) t h₂) := by
              intro y hye h₁ h₂; subst hye; rfl
            exact hEq _ hbx _ _)) }
  pullback.lift toBar (pullback.snd (bimProj p) (ptΔ ⟨0⟩)) (by
    exact pullback.condition (f := (bimProj p)) (g := ptΔ ⟨0⟩))

def lbimToBarLMApp (k : ULift.{u} ℕ) (a : Fin (k.down + 1)) (ha : a.val < k.down) (n : SimplexCategoryᵒᵖ)
    (x : (pullback (lbimProj q) (ptL k)).obj n) :
    (barLMData q).1.obj n :=
  let bx := (pullback.fst (lbimProj q) (ptL k)).app n x
  let b₀ := (ptΔ ⟨0⟩).app n ((pullback.snd (lbimProj q) (ptL k)).app n x)
  let mkHt0 {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ n.unop) (t : TensEndNerve.obj m)
      (ht : ΔEndOpNerve.map u.op b₀ = tensEndToDelta.app m t) :
      ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩ := fun i ↦ by
    have h := CategoryTheory.Functor.congr_obj ht i
    exact ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) (by simpa [b₀, ptΔ, tensEndToDelta, tensEndToDeltaF] using h.symm))
  ⟨⟨b₀, fun m u t ht ↦
    bx.1.1.2 m u (shiftTensEndToLM k a ha t (mkHt0 u t ht)) (by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := (lbimProj q)) (g := ptL k)) n) x
      have h1 : ΔLastOpNerve.map u.op bx.1.1.1 =
          ΔLastOpNerve.map u.op ((ptL k).app n ((pullback.snd (lbimProj q) (ptL k)).app n x)) :=
        congrArg (ΔLastOpNerve.map u.op) hcond
      rw [h1]
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦
        ((ComposableArrows.mk₀ _).map_id 0).trans (eq_eqToHom_refl_conj _)))⟩,
   ⟨fun {m m'} g u t ht ↦ by
      have ht0 := mkHt0 u t ht
      have ht0' : ∀ i, ((TensEndNerve.map g t).obj i).2.1 = ⟨0⟩ := fun i ↦ ht0 (g.unop.toOrderHom i)
      refine (bx.1.2.1 g u (shiftTensEndToLM k a ha t ht0) _).trans ?_
      have hsh : TensLMNerve.map g (shiftTensEndToLM k a ha t ht0) =
          shiftTensEndToLM k a ha (TensEndNerve.map g t) ht0' := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_eqToHom_refl_conj _)
      have hArg : ∀ (t₁ t₂ : TensLMNerve.obj m') (_ : t₁ = t₂) h₁ h₂,
          bx.1.1.2 m' (g.unop ≫ u) t₁ h₁ = bx.1.1.2 m' (g.unop ≫ u) t₂ h₂ := by
        intro t₁ t₂ hteq h₁ h₂; subst hteq; rfl
      exact hArg _ _ hsh _ _,
    fun m u t ht ↦
      (bx.1.2.2 m u (shiftTensEndToLM k a ha t (mkHt0 u t ht)) _).trans
        (tensLMToLMNerve_shiftTensEndToLM k a ha t (mkHt0 u t ht))⟩⟩

def lbimToBarLM (k : ULift.{u} ℕ) (a : Fin (k.down + 1)) (ha : a.val < k.down) :
    pullback (lbimProj q) (ptL k) ⟶ (BarLM q) :=
  let toBar : pullback (lbimProj q) (ptL k) ⟶ (barLMData q).1 :=
    { app n := ↾(lbimToBarLMApp q k a ha n)
      naturality {n n'} f :=
        TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦
          mkBar_ext
            (NatTrans.naturality_apply (pullback.snd (lbimProj q) (ptL k) ≫ ptΔ ⟨0⟩) f x)
            fun m u t _ _ ↦ by
              have hbx := NatTrans.naturality_apply (pullback.fst (lbimProj q) (ptL k)) f x
              have hEq : ∀ (y : (LBim q).obj n') (_ : y = (LBim q).map f ((pullback.fst (lbimProj q) (ptL k)).app n x))
                  (pf₁ pf₂ : ∀ i, (t.obj i).2.1 = ⟨0⟩) h₁ h₂,
                  y.1.1.2 m u (shiftTensEndToLM k a ha t pf₁) h₁ =
                  ((pullback.fst (lbimProj q) (ptL k)).app n x).1.1.2 m (u ≫ f.unop) (shiftTensEndToLM k a ha t pf₂) h₂ := by
                intro y hye pf₁ pf₂ h₁ h₂; subst hye; rfl
              exact hEq _ hbx _ _ _ _)) }
  pullback.lift toBar (pullback.snd (lbimProj q) (ptL k)) (by apply NatTrans.ext; funext n; exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

def lbimToLModApp (k : ULift.{u} ℕ) (n : SimplexCategoryᵒᵖ)
    (x : (pullback (lbimProj q) (ptL k)).obj n) :
    (mkBar tensLMToDelta tensLMToLMNerve q).1.obj n :=
  let bx := (pullback.fst (lbimProj q) (ptL k)).app n x
  let b₀ := (ptL ⟨0⟩).app n ((pullback.snd (lbimProj q) (ptL k)).app n x)
  let mkHt0 {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ n.unop) (t : TensLMNerve.obj m)
      (ht : ΔLastOpNerve.map u.op b₀ = tensLMToDelta.app m t) :
      ∀ i : Fin (m.unop.len + 1), (t.obj i).1.2.1 = ⟨0⟩ := fun i ↦ by
    have h := CategoryTheory.Functor.congr_obj ht i
    exact ULift.ext (congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) (by simpa [b₀, ptL, tensLMToDelta, tensLMToDeltaF] using h.symm))
  ⟨⟨b₀, fun m u t ht ↦
    bx.1.1.2 m u (shiftTensLM k t (mkHt0 u t ht)) (by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := (lbimProj q)) (g := ptL k)) n) x
      have h1 : ΔLastOpNerve.map u.op bx.1.1.1 =
          ΔLastOpNerve.map u.op ((ptL k).app n ((pullback.snd (lbimProj q) (ptL k)).app n x)) :=
        congrArg (ΔLastOpNerve.map u.op) hcond
      rw [h1]
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦
        ((ComposableArrows.mk₀ _).map_id 0).trans (eq_eqToHom_refl_conj _)))⟩,
   ⟨fun {m m'} g u t ht ↦ by
      have ht0 := mkHt0 u t ht
      have ht0' : ∀ i, ((TensLMNerve.map g t).obj i).1.2.1 = ⟨0⟩ := fun i ↦ ht0 (g.unop.toOrderHom i)
      refine (bx.1.2.1 g u (shiftTensLM k t ht0) _).trans ?_
      have hsh : TensLMNerve.map g (shiftTensLM k t ht0) =
          shiftTensLM k (TensLMNerve.map g t) ht0' := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_eqToHom_refl_conj _)
      have hArg : ∀ (t₁ t₂ : TensLMNerve.obj m') (_ : t₁ = t₂) h₁ h₂,
          bx.1.1.2 m' (g.unop ≫ u) t₁ h₁ = bx.1.1.2 m' (g.unop ≫ u) t₂ h₂ := by
        intro t₁ t₂ hteq h₁ h₂; subst hteq; rfl
      exact hArg _ _ hsh _ _,
    fun m u t ht ↦
      (bx.1.2.2 m u (shiftTensLM k t (mkHt0 u t ht)) _).trans
        (tensLMToLMNerve_shiftTensLM k t (mkHt0 u t ht))⟩⟩

def lbimToLMod (k : ULift.{u} ℕ) : pullback (lbimProj q) (ptL k) ⟶ (LModM q) :=
  let toBar : pullback (lbimProj q) (ptL k) ⟶ (mkBar tensLMToDelta tensLMToLMNerve q).1 :=
    { app n := ↾(lbimToLModApp q k n)
      naturality {n n'} f :=
        TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦
          mkBar_ext
            (NatTrans.naturality_apply (pullback.snd (lbimProj q) (ptL k) ≫ ptL ⟨0⟩) f x)
            fun m u t _ _ ↦ by
              have hbx := NatTrans.naturality_apply (pullback.fst (lbimProj q) (ptL k)) f x
              have hEq : ∀ (y : (LBim q).obj n') (_ : y = (LBim q).map f ((pullback.fst (lbimProj q) (ptL k)).app n x))
                  (pf₁ pf₂ : ∀ i, (t.obj i).1.2.1 = ⟨0⟩) h₁ h₂,
                  y.1.1.2 m u (shiftTensLM k t pf₁) h₁ =
                  ((pullback.fst (lbimProj q) (ptL k)).app n x).1.1.2 m (u ≫ f.unop) (shiftTensLM k t pf₂) h₂ := by
                intro y hye pf₁ pf₂ h₁ h₂; subst hye; rfl
              exact hEq _ hbx _ _ _ _)) }
  let toLBim : pullback (lbimProj q) (ptL k) ⟶ (LBim q) :=
    SSet.Subcomplex.lift toBar (range_le_fullSubcategory_of_vertices _ _ fun x t ht he ↦ by
      have hbx := (mem_fullSubcategory_obj_zero _ _).1
        ((pullback.fst (lbimProj q) (ptL k)).app (op ⦋0⦌) x).2
      exact hbx (shiftTensLM k t _) _ (inertEdge_lmMap_of_eq (tensLMToLMNerve_shiftTensLM k t _) he))
  pullback.lift toLBim (pullback.snd (lbimProj q) (ptL k)) (by apply NatTrans.ext; funext n; exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

def isLBimOverConstAlg (α : CTens ⟶ pullback q assocToLM) (hα : α ≫ pullback.snd q assocToLM = p) {Z : SSet.{u}} (z : Z ⟶ (LBim q)) (R : (AlgC p) _⦋0⦌) : Prop :=
  let aMap := (sectionVertexEquiv (Over.mk assocToLM) (Over.mk q) (algVertL p q α hα R)).left
  ∀ (m : SimplexCategoryᵒᵖ) (x : Z.obj m) (t : TensLMNerve.obj m)
    (ht : ΔLastOpNerve.map (𝟙 m.unop).op (z.app m x).1.1.1 = tensLMToDelta.app m t),
    (∀ i s, (t.obj i).1.2.2.1.1 s = 0 ∧ (t.obj i).1.2.2.1.2 s = 0) →
    (z.app m x).1.1.2 m (𝟙 m.unop) t ht =
      aMap.app m ((nerveMap ({ obj := fun X ↦ ⟨X.1.1⟩, map := fun f ↦ f.1.1, map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl } : TensLMObj.{u} ⥤ AssocObj.{u})).app m t)

def canonS0L (x : (LModM q) _⦋0⦌) : (LBim q) _⦋1⦌ :=
  let bx := (pullback.fst (lbimProj q) (ptL ⟨0⟩)).app (op ⦋0⦌) x
  let b₁ : ΔLastOpNerve _⦋1⦌ :=
    ComposableArrows.mk₁ s0_last.op
  let barE : (mkBar tensLMToDelta tensLMToLMNerve q).1 _⦋1⦌ :=
    ⟨⟨b₁, fun m u t ht ↦
      bx.1.1.2 m (SimplexCategory.const m.unop ⦋0⦌ 0) (collapseS0Last u t ht) (by
        have hcond := ConcreteCategory.congr_hom
          (congr_app (pullback.condition (f := (lbimProj q)) (g := ptL ⟨0⟩)) (op ⦋0⦌)) x
        refine eqConstΔLast _ _ (fun i ↦ ?_) (fun _ ↦ rfl)
        exact congrArg (fun F : ComposableArrows ΔLastObj.{u}ᵒᵖ _ ↦ F.obj _) hcond)⟩,
     ⟨fun {m m'} g u t ht ↦ by
        refine (bx.1.2.1 g (SimplexCategory.const m.unop ⦋0⦌ 0)
          (collapseS0Last u t ht) _).trans ?_
        have hArg : ∀ (u₁ u₂ : m'.unop ⟶ ⦋0⦌) (_ : u₁ = u₂)
            (t₁ t₂ : TensLMNerve.obj m') (_ : t₁ = t₂) h₁ h₂,
            bx.1.1.2 m' u₁ t₁ h₁ = bx.1.1.2 m' u₂ t₂ h₂ := by
          intro u₁ u₂ hu t₁ t₂ hteq h₁ h₂; subst hu; subst hteq; rfl
        have hu : g.unop ≫ SimplexCategory.const m.unop ⦋0⦌ 0 =
            SimplexCategory.const m'.unop ⦋0⦌ 0 :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
        exact hArg _ _ hu _ _ rfl _ _,
      fun m u t ht ↦
        (bx.1.2.2 m (SimplexCategory.const m.unop ⦋0⦌ 0) (collapseS0Last u t ht) _).trans
          (tensLMToLMNerve_collapseS0Last u t ht)⟩⟩
  ⟨barE, fun v t ht he ↦ by
    have hbx := (mem_fullSubcategory_obj_zero _ _).1 bx.2
    exact hbx (collapseS0Last (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ v) t _) _ (inertEdge_lmMap_of_eq (tensLMToLMNerve_collapseS0Last _ t _) he)⟩

def restrictD13LeftL (α : CTens ⟶ pullback q assocToLM) (e : (LBim q) _⦋1⦌) (e₁ : (Bim p) _⦋1⦌)
    (he : (lbimProj q).app (op ⦋1⦌) e = ComposableArrows.mk₁ d13_last.op)
    (he₁ : (bimProj p).app (op ⦋1⦌) e₁ = ComposableArrows.mk₁ d1_end.op) : Prop :=
  ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op e₁.1.1.1 = tensEndToDelta.app m t),
    have ht1 : ΔEndOpNerve.map u.op (ComposableArrows.mk₁ d1_end.op) =
        tensEndToDelta.app m t := by
      have h1 : e₁.1.1.1 = ComposableArrows.mk₁ d1_end.op := he₁
      rwa [← h1]
    e.1.1.2 m u (embedD13LeftL u t ht1) (by
      have he' : e.1.1.1 = ComposableArrows.mk₁ d13_last.op := he
      rw [he']
      exact eq_mk₁_d13_last u _ (fun _ ↦ rfl) (fun _ ↦ (congrArg Subtype.val (eqToHom_unop_strip _)).trans (fhomD13End_val_eq_last _))) =
      (α ≫ pullback.fst q assocToLM).app m (e₁.1.1.2 m u t ht)

def restrictD13RightL (e : (LBim q) _⦋1⦌)
    (he : (lbimProj q).app (op ⦋1⦌) e = ComposableArrows.mk₁ d13_last.op)
    (e₀ : (LModM q) _⦋1⦌) : Prop :=
  let be₀ := (pullback.fst (lbimProj q) (ptL ⟨0⟩)).app (op ⦋1⦌) e₀
  ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ ⦋1⦌) (t : TensLMNerve.obj m)
    (ht : ΔLastOpNerve.map u.op be₀.1.1.1 = tensLMToDelta.app m t),
    let ht0 : ∀ i : Fin (m.unop.len + 1), (t.obj i).1.2.1 = ⟨0⟩ := fun i ↦ by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := (lbimProj q)) (g := ptL ⟨0⟩)) (op ⦋1⦌)) e₀
      have h := CategoryTheory.Functor.congr_obj ht i
      have h0 : (ΔLastOpNerve.map u.op be₀.1.1.1).obj i = op ⟨0⟩ := by
        exact congrArg (fun F : ComposableArrows ΔLastObj.{u}ᵒᵖ _ ↦ F.obj _) hcond
      exact ULift.ext (congrArg (fun z : ΔLastObj.{u}ᵒᵖ ↦ z.unop.down) (h.symm.trans h0))
    e.1.1.2 m u (embedD13RightL u t ht0) (by
      have he' : e.1.1.1 = ComposableArrows.mk₁ d13_last.op := he
      rw [he']
      exact eq_mk₁_d13_last u _ (fun _ ↦ rfl) (fun _ ↦ (congrArg Subtype.val (eqToHom_unop_strip _)).trans (fhomD13End_val_eq_last _))) =
      be₀.1.1.2 m u t ht

def restrictD23LeftL (α : CTens ⟶ pullback q assocToLM) (e : (LBim q) _⦋1⦌)
    (he : (lbimProj q).app (op ⦋1⦌) e = ComposableArrows.mk₁ d23_last.op)
    (e₀ : (BModC p) _⦋1⦌) : Prop :=
  let be₀ := (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app (op ⦋1⦌) e₀
  ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op be₀.1.1.1 = tensEndToDelta.app m t),
    let ht0 : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩ := fun i ↦ by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := (bimProj p)) (g := ptΔ ⟨0⟩)) (op ⦋1⦌)) e₀
      have h := CategoryTheory.Functor.congr_obj ht i
      have h0 : (ΔEndOpNerve.map u.op be₀.1.1.1).obj i = op ⟨0⟩ := by
        exact congrArg (fun F : ComposableArrows ΔEndObj.{u}ᵒᵖ _ ↦ F.obj _) hcond
      exact ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) (h.symm.trans h0))
    e.1.1.2 m u (embedD23LeftL u t ht0) (by
      have he' : e.1.1.1 = ComposableArrows.mk₁ d23_last.op := he
      rw [he']
      exact eq_mk₁_d23_last u _ (fun _ ↦ rfl) (fun _ ↦ (congrArg Subtype.val (eqToHom_unop_strip _)).trans (fhomD23End_val_eq_last _))) =
      (α ≫ pullback.fst q assocToLM).app m (be₀.1.1.2 m u t ht)

def restrictD23RightL (e e₁ : (LBim q) _⦋1⦌)
    (he : (lbimProj q).app (op ⦋1⦌) e = ComposableArrows.mk₁ d23_last.op)
    (he₁ : (lbimProj q).app (op ⦋1⦌) e₁ = ComposableArrows.mk₁ d1_last.op) : Prop :=
  ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ ⦋1⦌) (t : TensLMNerve.obj m)
    (ht : ΔLastOpNerve.map u.op e₁.1.1.1 = tensLMToDelta.app m t),
    have ht1 : ΔLastOpNerve.map u.op (ComposableArrows.mk₁ d1_last.op) =
        tensLMToDelta.app m t := by
      have h1 : e₁.1.1.1 = ComposableArrows.mk₁ d1_last.op := he₁
      rwa [← h1]
    e.1.1.2 m u (embedD23RightL u t ht1) (by
      have he' : e.1.1.1 = ComposableArrows.mk₁ d23_last.op := he
      rw [he']
      exact eq_mk₁_d23_last u _ (fun _ ↦ rfl) (fun _ ↦ congrArg Subtype.val (eqToHom_unop_strip _))) =
      e₁.1.1.2 m u t ht


def Cond2LMod
    (A B : (AlgC p) _⦋0⦌) (X : (ABModB p A B) _⦋0⦌) (Y : (ABModB p B A) _⦋0⦌)
    (regB : (ABModB p B B) _⦋0⦌) (YX : (ABModB p B B) _⦋0⦌)
    (w : TensorWitness p Y X YX) (c : Edge regB YX) : Prop :=
  ∀ (MTens : SSet.{u}) [MTens.Quasicategory] (q : MTens ⟶ LMNerve.{u})
    (α : CTens ⟶ pullback q assocToLM),
    isOperadCocartesianFibration lmMap q →
    ∀ (hα : α ≫ pullback.snd q assocToLM = p),
    SSet.categoricalEquivalences α →
    let M := pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_LM.{u}))
    AdmitsGeoReal M →
    (∃ T : pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objA_LM.{u})) ⊗ M ⟶ M,
      isLeftAction q T ∧ PreservesGeoReal T) →
    ∀ (F : (LModOf p q α hα B) ⟶ (LModOf p q α hα A)) (G : (LModOf p q α hα A) ⟶ (LModOf p q α hα B))
      (liftF : (LModOf p q α hα B) ⟶ (LBim2 q)) (liftG : (LModOf p q α hα A) ⟶ (LBim2 q))
      (HF : (LModOf p q α hα B) ⊗ (Δ[1] : SSet.{u}) ⟶ (LBim q))
      (HG : (LModOf p q α hα A) ⊗ (Δ[1] : SSet.{u}) ⟶ (LBim q))
      (_ : liftF ≫ lbimToBarLM q ⟨1⟩ 0 (by decide) =
        constMap (LModOf p q α hα B) ((αBarL p q α hα).app (op ⦋0⦌) ((incBMod p A B).app (op ⦋0⦌) X)))
      (_ : liftF ≫ lbimToLMod q ⟨1⟩ = (incLMod p q α hα B))
      (_ : (LModOf p q α hα B) ◁ stdSimplex.δ (1 : Fin 2) ≫ HF =
        CartesianMonoidalCategory.fst _ _ ≫ liftF ≫ (incL2 q))
      (_ : (LModOf p q α hα B) ◁ stdSimplex.δ (0 : Fin 2) ≫ HF =
        CartesianMonoidalCategory.fst _ _ ≫ F ≫ (incL p q α hα A))
      (hHFp : HF ≫ (lbimProj q) = CartesianMonoidalCategory.snd _ _ ≫
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ d1_last.op))
      (_ : isLBimOverConstAlg p q α hα HF A)
      (_ : ∀ m : (LModOf p q α hα B) _⦋0⦌,
        IsCocartesianEdge (lbimProj q)
          (CartesianMonoidalCategory.lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ HF))
      (_ : liftG ≫ lbimToBarLM q ⟨1⟩ 0 (by decide) =
        constMap (LModOf p q α hα A) ((αBarL p q α hα).app (op ⦋0⦌) ((incBMod p B A).app (op ⦋0⦌) Y)))
      (_ : liftG ≫ lbimToLMod q ⟨1⟩ = (incLMod p q α hα A))
      (_ : (LModOf p q α hα A) ◁ stdSimplex.δ (1 : Fin 2) ≫ HG =
        CartesianMonoidalCategory.fst _ _ ≫ liftG ≫ (incL2 q))
      (_ : (LModOf p q α hα A) ◁ stdSimplex.δ (0 : Fin 2) ≫ HG =
        CartesianMonoidalCategory.fst _ _ ≫ G ≫ (incL p q α hα B))
      (_ : HG ≫ (lbimProj q) = CartesianMonoidalCategory.snd _ _ ≫
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ d1_last.op))
      (_ : isLBimOverConstAlg p q α hα HG B)
      (_ : ∀ m : (LModOf p q α hα A) _⦋0⦌,
        IsCocartesianEdge (lbimProj q)
          (CartesianMonoidalCategory.lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ HG)),
      ∀ [(LModOf p q α hα B).Quasicategory] (u : AdjunctionUnitTransformation F G),
        (∀ (m : (LModOf p q α hα B) _⦋0⦌) (Bm YXm : (LBim2 q) _⦋0⦌) (tripYXm : (LBim3 q) _⦋0⦌)
          (B_m_t YX_m_t : (LModOf p q α hα B) _⦋0⦌)
          (hs₀ : Edge ((incL p q α hα B).app (op ⦋0⦌) m) ((incL2 q).app (op ⦋0⦌) Bm))
          (hd_Bm : Edge ((incL2 q).app (op ⦋0⦌) Bm) ((incL p q α hα B).app (op ⦋0⦌) B_m_t))
          (hd₁ : Edge ((incL3 q).app (op ⦋0⦌) tripYXm) ((incL2 q).app (op ⦋0⦌) YXm))
          (hd₂ : Edge ((incL3 q).app (op ⦋0⦌) tripYXm)
            ((incL2 q).app (op ⦋0⦌) (liftG.app (op ⦋0⦌) (F.app (op ⦋0⦌) m))))
          (hd_YXm : Edge ((incL2 q).app (op ⦋0⦌) YXm) ((incL p q α hα B).app (op ⦋0⦌) YX_m_t))
          (c_m : Edge Bm YXm)
          (lunInv : Edge m B_m_t) (c_m_t : Edge B_m_t YX_m_t)
          (assocM : Edge YX_m_t ((F ≫ G).app (op ⦋0⦌) m))
          (_ : hs₀.edge = canonS0L q ((incLMod p q α hα B).app (op ⦋0⦌) m))
          (_ : (lbimProj q).app (op ⦋1⦌) hd_Bm.edge =
            ComposableArrows.mk₁ d1_last.op)
          (_ : isLBimOverConstAlg p q α hα (SSet.yonedaEquiv.symm hd_Bm.edge) B)
          (_ : IsCocartesianEdge (lbimProj q) (SSet.yonedaEquiv.symm hd_Bm.edge))
          (hhd₁ : (lbimProj q).app (op ⦋1⦌) hd₁.edge =
            ComposableArrows.mk₁ d13_last.op)
          (_ : IsCocartesianEdge (lbimProj q) (SSet.yonedaEquiv.symm hd₁.edge))
          (_ : restrictD13LeftL p q α hd₁.edge w.edge.edge hhd₁ w.edge_over)
          (_ : restrictD13RightL q hd₁.edge hhd₁ ((incLMod p q α hα B).app (op ⦋1⦌) (Edge.id m).edge))
          (hhd₂ : (lbimProj q).app (op ⦋1⦌) hd₂.edge =
            ComposableArrows.mk₁ d23_last.op)
          (_ : IsCocartesianEdge (lbimProj q) (SSet.yonedaEquiv.symm hd₂.edge))
          (_ : restrictD23LeftL p q α hd₂.edge hhd₂ ((incBMod p B A).app (op ⦋1⦌) (Edge.id Y).edge))
          (_ : restrictD23RightL q hd₂.edge
            (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const m)
              (𝟙 (Δ[1] : SSet.{u})) ≫ HF)) hhd₂ (by
                rw [← SSet.yonedaEquiv_comp, Category.assoc, hHFp, ← Category.assoc,
                  CartesianMonoidalCategory.lift_snd, Category.id_comp]
                exact Equiv.apply_symm_apply (SSet.yonedaEquiv (X := ΔLastOpNerve.{u})) (ComposableArrows.mk₁ d1_last.op : ΔLastOpNerve.{u} _⦋1⦌)))
          (_ : (lbimProj q).app (op ⦋1⦌) hd_YXm.edge =
            ComposableArrows.mk₁ d1_last.op)
          (_ : isLBimOverConstAlg p q α hα (SSet.yonedaEquiv.symm hd_YXm.edge) B)
          (_ : IsCocartesianEdge (lbimProj q) (SSet.yonedaEquiv.symm hd_YXm.edge))
          (_ : (lbimToBarLM q ⟨1⟩ 0 (by decide)).app (op ⦋1⦌) c_m.edge =
            (αBarL p q α hα).app (op ⦋1⦌) ((incBMod p B B).app (op ⦋1⦌) c.edge))
          (_ : (lbimToLMod q ⟨1⟩).app (op ⦋1⦌) c_m.edge =
            (incLMod p q α hα B).app (op ⦋1⦌) (Edge.id m).edge),
          (∃ σ_l : (Δ[2] : SSet.{u}) ⟶ (LBim q),
            SSet.yonedaEquiv (σ_l ≫ (lbimProj q)) =
              ComposableArrows.mk₂ s0_last.op d1_last.op ∧
            isLBimOverConstAlg p q α hα σ_l B ∧
            stdSimplex.δ (2 : Fin 3) ≫ σ_l = SSet.yonedaEquiv.symm hs₀.edge ∧
            stdSimplex.δ (0 : Fin 3) ≫ σ_l = SSet.yonedaEquiv.symm hd_Bm.edge ∧
            stdSimplex.δ (1 : Fin 3) ≫ σ_l = SSet.yonedaEquiv.symm lunInv.edge ≫ (incL p q α hα B)) →
          (∃ (σ₁ σ₂ : (Δ[2] : SSet.{u}) ⟶ (LBim q)),
            SSet.yonedaEquiv (σ₁ ≫ (lbimProj q)) =
              ComposableArrows.mk₂ (𝟙 (⟨1⟩ : ΔLastObj.{u})).op d1_last.op ∧
            SSet.yonedaEquiv (σ₂ ≫ (lbimProj q)) =
              ComposableArrows.mk₂ d1_last.op (𝟙 (⟨0⟩ : ΔLastObj.{u})).op ∧
            isLBimOverConstAlg p q α hα σ₁ B ∧ isLBimOverConstAlg p q α hα σ₂ B ∧
            stdSimplex.δ (2 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm c_m.edge ≫ (incL2 q) ∧
            stdSimplex.δ (0 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd_YXm.edge ∧
            stdSimplex.δ (2 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm hd_Bm.edge ∧
            stdSimplex.δ (0 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm c_m_t.edge ≫ (incL p q α hα B) ∧
            stdSimplex.δ (1 : Fin 3) ≫ σ₁ = stdSimplex.δ (1 : Fin 3) ≫ σ₂) →
          (∃ (σ₁ σ₂ σ₃ : (Δ[2] : SSet.{u}) ⟶ (LBim q)),
            SSet.yonedaEquiv (σ₁ ≫ (lbimProj q)) =
              ComposableArrows.mk₂ d13_last.op d1_last.op ∧
            SSet.yonedaEquiv (σ₂ ≫ (lbimProj q)) =
              ComposableArrows.mk₂ d23_last.op d1_last.op ∧
            SSet.yonedaEquiv (σ₃ ≫ (lbimProj q)) =
              ComposableArrows.mk₂ ((d1_last ≫ d13_last).op)
                (𝟙 (⟨0⟩ : ΔLastObj.{u})).op ∧
            isLBimOverConstAlg p q α hα σ₁ B ∧ isLBimOverConstAlg p q α hα σ₂ B ∧ isLBimOverConstAlg p q α hα σ₃ B ∧
            stdSimplex.δ (2 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd₁.edge ∧
            stdSimplex.δ (0 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd_YXm.edge ∧
            stdSimplex.δ (2 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm hd₂.edge ∧
            stdSimplex.δ (0 : Fin 3) ≫ σ₂ =
              CartesianMonoidalCategory.lift (SSet.const (F.app (op ⦋0⦌) m))
                (𝟙 (Δ[1] : SSet.{u})) ≫ HG ∧
            stdSimplex.δ (2 : Fin 3) ≫ σ₃ = stdSimplex.δ (1 : Fin 3) ≫ σ₁ ∧
            stdSimplex.δ (1 : Fin 3) ≫ σ₃ = stdSimplex.δ (1 : Fin 3) ≫ σ₂ ∧
            stdSimplex.δ (0 : Fin 3) ≫ σ₃ = SSet.yonedaEquiv.symm assocM.edge ≫ (incL p q α hα B)) →
          homMk (u.component m) = homMk lunInv ≫ homMk c_m_t ≫ homMk assocM) →
        u.IsUnit

end LeftMod

section RightMod

variable {CTens NTens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u}) (q : NTens ⟶ RMNerve.{u})

def rbimData := mkBim tensRMToDelta tensRMToRMNerve rmMap q


def RBim := (rbimData q).1


def rbimProj : (RBim q) ⟶ ΔFirstOpNerve := (rbimData q).2


abbrev ptR (k : ULift.{u} ℕ) : (Δ[0] : SSet.{u}) ⟶ ΔFirstOpNerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (op (⟨k.down⟩ : ΔFirstObj.{u})))

def RModN := pullback (rbimProj q) (ptR ⟨0⟩)


def RBim2 := pullback (rbimProj q) (ptR ⟨1⟩)


def RBim3 := pullback (rbimProj q) (ptR ⟨2⟩)


def incR2 : (RBim2 q) ⟶ (RBim q) := pullback.fst (rbimProj q) (ptR ⟨1⟩)


def incR3 : (RBim3 q) ⟶ (RBim q) := pullback.fst (rbimProj q) (ptR ⟨2⟩)


def rmodToOver : (RModN q) ⟶ overMappingSpace (Over.mk assocToRM) (Over.mk q) :=
  let inc := nerveMap assocToTensRMF
  let Φ : AssocNerve ⊗ (RModN q) ⟶ NTens :=
    { app m := ↾fun pair ↦
        let bx := (pullback.fst (rbimProj q) (ptR ⟨0⟩)).app m pair.2
        bx.1.1.2 m (𝟙 m.unop) (inc.app m pair.1) (by
          have hcond := ConcreteCategory.congr_hom
            (congr_app (pullback.condition (f := (rbimProj q)) (g := ptR ⟨0⟩)) m) pair.2
          rw [op_id, ConcreteCategory.congr_hom (ΔFirstOpNerve.map_id m) _]
          refine eqConstΔFirst _ _ (fun i ↦ ?_) (fun _ ↦ rfl)
          exact congrArg (fun F : ComposableArrows ΔFirstObj.{u}ᵒᵖ _ ↦ F.obj i) hcond)
      naturality {m m'} g := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨t, x⟩ ↦ ?_; dsimp
        let bx := (pullback.fst (rbimProj q) (ptR ⟨0⟩)).app m x
        let bx' := (pullback.fst (rbimProj q) (ptR ⟨0⟩)).app m' ((RModN q).map g x)
        have hbx : bx' = (RBim q).map g bx :=
          NatTrans.naturality_apply (pullback.fst (rbimProj q) (ptR ⟨0⟩)) g x
        have hinc : TensRMNerve.map g (inc.app m t) = inc.app m' (AssocNerve.map g t) :=
          ConcreteCategory.congr_hom (inc.naturality g) t
        refine ((bx.1.2.1 g (𝟙 m.unop) (inc.app m t) _).trans ?_).symm
        have hEq : ∀ (y : (RBim q).obj m') (_ : y = (RBim q).map g bx)
            (t₁ t₂ : TensRMNerve.obj m') (_ : t₁ = t₂) h₁ h₂,
            bx.1.1.2 m' (g.unop ≫ 𝟙 m.unop) t₁ h₁ = y.1.1.2 m' (𝟙 m'.unop) t₂ h₂ := by
          intro y hy t₁ t₂ ht h₁ h₂; subst hy; subst ht
          change bx.1.1.2 m' (g.unop ≫ 𝟙 m.unop) t₁ h₁ =
            bx.1.1.2 m' (𝟙 m'.unop ≫ g.unop) t₁ _
          have hArg : ∀ (u₁ u₂ : m'.unop ⟶ m.unop) (_ : u₁ = u₂) h₁' h₂',
              bx.1.1.2 m' u₁ t₁ h₁' = bx.1.1.2 m' u₂ t₁ h₂' := by
            intro u₁ u₂ hu h₁' h₂'; subst hu; rfl
          exact hArg _ _ (by simp) _ _
        exact hEq bx' hbx _ _ hinc _ _ }
  (sectionSpaceHomEquiv q assocToRM (RModN q)).symm
    ⟨Φ, by
      apply NatTrans.ext; funext m; refine ConcreteCategory.hom_ext _ _ fun ⟨t, x⟩ ↦ ?_
      exact ((pullback.fst (rbimProj q) (ptR ⟨0⟩)).app m x).1.2.2 m (𝟙 m.unop) (inc.app m t) _⟩

def algVertR (α : CTens ⟶ pullback q assocToRM) (hα : α ≫ pullback.snd q assocToRM = p) (R : (AlgC p) _⦋0⦌) :
    (overMappingSpace (Over.mk assocToRM) (Over.mk q)) _⦋0⦌ :=
  let rMap := (sectionVertexEquiv (Over.mk (𝟙 AssocNerve)) (Over.mk p)
    ((AlgCSub p).ι.app (op ⦋0⦌) R)).left
  (sectionVertexEquiv (Over.mk assocToRM) (Over.mk q)).symm
    (Over.homMk (rMap ≫ α ≫ pullback.fst q assocToRM) (by
      have hrw : rMap ≫ p = 𝟙 AssocNerve :=
        (sectionVertexEquiv (Over.mk (𝟙 AssocNerve)) (Over.mk p)
          ((AlgCSub p).ι.app (op ⦋0⦌) R)).w
      dsimp only [Over.mk_hom]; rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc α,
        hα, ← Category.assoc, hrw]; exact Category.id_comp _))


def RModOf (α : CTens ⟶ pullback q assocToRM) (hα : α ≫ pullback.snd q assocToRM = p)
    (R : (AlgC p) _⦋0⦌) : SSet.{u} :=
  pullback (rmodToOver q) (SSet.const (X := (Δ[0] : SSet.{u})) (algVertR p q α hα R))

def incRMod (α : CTens ⟶ pullback q assocToRM) (hα : α ≫ pullback.snd q assocToRM = p)
    (R : (AlgC p) _⦋0⦌) : RModOf p q α hα R ⟶ RModN q :=
  pullback.fst (rmodToOver q) (SSet.const (X := (Δ[0] : SSet.{u})) (algVertR p q α hα R))

def incR (α : CTens ⟶ pullback q assocToRM) (hα : α ≫ pullback.snd q assocToRM = p)
    (R : (AlgC p) _⦋0⦌) : RModOf p q α hα R ⟶ RBim q :=
  incRMod p q α hα R ≫ pullback.fst (rbimProj q) (ptR ⟨0⟩)

def barRMData := mkBar tensEndToDelta (tensEndToAssoc ≫ assocToRM) q


def BarRM := pullback (barRMData q).2 (ptΔ ⟨0⟩)


def αBarR (α : CTens ⟶ pullback q assocToRM) (hα : α ≫ pullback.snd q assocToRM = p) : (BModC p) ⟶ (BarRM q) :=
  let toBar : (BModC p) ⟶ (barRMData q).1 :=
    { app n := ↾fun x ↦
        let bx := (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app n x
        ⟨⟨bx.1.1.1, fun m u t ht ↦
          (α ≫ pullback.fst q assocToRM).app m (bx.1.1.2 m u t ht)⟩,
         ⟨fun g u t ht ↦ by
            change (NTens.map g) ((α ≫ pullback.fst q assocToRM).app _ _) = _
            rw [← NatTrans.naturality_apply (α ≫ pullback.fst q assocToRM) g,
              bx.1.2.1 g u t ht],
          fun m u t ht ↦ by
            have hq := ConcreteCategory.congr_hom
              (congr_app (by
                rw [Category.assoc, pullback.condition, ← Category.assoc,
                  hα] :
                  (α ≫ pullback.fst q assocToRM) ≫ q = p ≫ assocToRM) m)
              (bx.1.1.2 m u t ht)
            change ((α ≫ pullback.fst q assocToRM) ≫ q).app m (bx.1.1.2 m u t ht) = _
            rw [hq]
            exact congrArg (assocToRM.app m) (bx.1.2.2 m u t ht)⟩⟩
      naturality {n n'} f :=
        TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦ by
          have hbx := NatTrans.naturality_apply (pullback.fst (bimProj p) (ptΔ ⟨0⟩)) f x
          exact mkBar_ext (congrArg (fun y : (Bim p).obj n' ↦ y.1.1.1) hbx) fun m u t _ _ ↦ by
            have hEq : ∀ (y : (Bim p).obj n') (_ : y = (Bim p).map f ((pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app n x)) h₁ h₂,
                (α ≫ pullback.fst q assocToRM).app m (y.1.1.2 m u t h₁) =
                (α ≫ pullback.fst q assocToRM).app m (((pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app n x).1.1.2 m (u ≫ f.unop) t h₂) := by
              intro y hye h₁ h₂; subst hye; rfl
            exact hEq _ hbx _ _)) }
  pullback.lift toBar (pullback.snd (bimProj p) (ptΔ ⟨0⟩)) (by
    exact pullback.condition (f := (bimProj p)) (g := ptΔ ⟨0⟩))

def rbimToBarRMApp (k : ULift.{u} ℕ) (a : Fin (k.down + 1)) (ha : 0 < a.val) (n : SimplexCategoryᵒᵖ)
    (x : (pullback (rbimProj q) (ptR k)).obj n) :
    (barRMData q).1.obj n :=
  let bx := (pullback.fst (rbimProj q) (ptR k)).app n x
  let b₀ := (ptΔ ⟨0⟩).app n ((pullback.snd (rbimProj q) (ptR k)).app n x)
  let mkHt0 {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ n.unop) (t : TensEndNerve.obj m)
      (ht : ΔEndOpNerve.map u.op b₀ = tensEndToDelta.app m t) :
      ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩ := fun i ↦ by
    have h := CategoryTheory.Functor.congr_obj ht i
    exact ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) (by simpa [b₀, ptΔ, tensEndToDelta, tensEndToDeltaF] using h.symm))
  ⟨⟨b₀, fun m u t ht ↦
    bx.1.1.2 m u (shiftTensEndToRM k a ha t (mkHt0 u t ht)) (by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := (rbimProj q)) (g := ptR k)) n) x
      have h1 : ΔFirstOpNerve.map u.op bx.1.1.1 =
          ΔFirstOpNerve.map u.op ((ptR k).app n ((pullback.snd (rbimProj q) (ptR k)).app n x)) :=
        congrArg (ΔFirstOpNerve.map u.op) hcond
      rw [h1]
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦
        ((ComposableArrows.mk₀ _).map_id 0).trans (eq_eqToHom_refl_conj _)))⟩,
   ⟨fun {m m'} g u t ht ↦ by
      have ht0 := mkHt0 u t ht
      have ht0' : ∀ i, ((TensEndNerve.map g t).obj i).2.1 = ⟨0⟩ := fun i ↦ ht0 (g.unop.toOrderHom i)
      refine (bx.1.2.1 g u (shiftTensEndToRM k a ha t ht0) _).trans ?_
      have hsh : TensRMNerve.map g (shiftTensEndToRM k a ha t ht0) =
          shiftTensEndToRM k a ha (TensEndNerve.map g t) ht0' := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_eqToHom_refl_conj _)
      have hArg : ∀ (t₁ t₂ : TensRMNerve.obj m') (_ : t₁ = t₂) h₁ h₂,
          bx.1.1.2 m' (g.unop ≫ u) t₁ h₁ = bx.1.1.2 m' (g.unop ≫ u) t₂ h₂ := by
        intro t₁ t₂ hteq h₁ h₂; subst hteq; rfl
      exact hArg _ _ hsh _ _,
    fun m u t ht ↦
      (bx.1.2.2 m u (shiftTensEndToRM k a ha t (mkHt0 u t ht)) _).trans
        (tensRMToRMNerve_shiftTensEndToRM k a ha t (mkHt0 u t ht))⟩⟩

def rbimToBarRM (k : ULift.{u} ℕ) (a : Fin (k.down + 1)) (ha : 0 < a.val) :
    pullback (rbimProj q) (ptR k) ⟶ (BarRM q) :=
  let toBar : pullback (rbimProj q) (ptR k) ⟶ (barRMData q).1 :=
    { app n := ↾(rbimToBarRMApp q k a ha n)
      naturality {n n'} f :=
        TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦
          mkBar_ext
            (NatTrans.naturality_apply (pullback.snd (rbimProj q) (ptR k) ≫ ptΔ ⟨0⟩) f x)
            fun m u t _ _ ↦ by
              have hbx := NatTrans.naturality_apply (pullback.fst (rbimProj q) (ptR k)) f x
              have hEq : ∀ (y : (RBim q).obj n') (_ : y = (RBim q).map f ((pullback.fst (rbimProj q) (ptR k)).app n x))
                  (pf₁ pf₂ : ∀ i, (t.obj i).2.1 = ⟨0⟩) h₁ h₂,
                  y.1.1.2 m u (shiftTensEndToRM k a ha t pf₁) h₁ =
                  ((pullback.fst (rbimProj q) (ptR k)).app n x).1.1.2 m (u ≫ f.unop) (shiftTensEndToRM k a ha t pf₂) h₂ := by
                intro y hye pf₁ pf₂ h₁ h₂; subst hye; rfl
              exact hEq _ hbx _ _ _ _)) }
  pullback.lift toBar (pullback.snd (rbimProj q) (ptR k)) (by apply NatTrans.ext; funext n; exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

def rbimToRModApp (k : ULift.{u} ℕ) (n : SimplexCategoryᵒᵖ)
    (x : (pullback (rbimProj q) (ptR k)).obj n) :
    (mkBar tensRMToDelta tensRMToRMNerve q).1.obj n :=
  let bx := (pullback.fst (rbimProj q) (ptR k)).app n x
  let b₀ := (ptR ⟨0⟩).app n ((pullback.snd (rbimProj q) (ptR k)).app n x)
  let mkHt0 {m : SimplexCategoryᵒᵖ} (u : m.unop ⟶ n.unop) (t : TensRMNerve.obj m)
      (ht : ΔFirstOpNerve.map u.op b₀ = tensRMToDelta.app m t) :
      ∀ i : Fin (m.unop.len + 1), (t.obj i).1.2.1 = ⟨0⟩ := fun i ↦ by
    have h := CategoryTheory.Functor.congr_obj ht i
    exact ULift.ext (congrArg (fun z : ΔFirstObj.{u}ᵒᵖ ↦ z.unop.down) (by simpa [b₀, ptR, tensRMToDelta, tensRMToDeltaF] using h.symm))
  ⟨⟨b₀, fun m u t ht ↦
    bx.1.1.2 m u (shiftTensRM k t (mkHt0 u t ht)) (by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := (rbimProj q)) (g := ptR k)) n) x
      have h1 : ΔFirstOpNerve.map u.op bx.1.1.1 =
          ΔFirstOpNerve.map u.op ((ptR k).app n ((pullback.snd (rbimProj q) (ptR k)).app n x)) :=
        congrArg (ΔFirstOpNerve.map u.op) hcond
      rw [h1]
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦
        ((ComposableArrows.mk₀ _).map_id 0).trans (eq_eqToHom_refl_conj _)))⟩,
   ⟨fun {m m'} g u t ht ↦ by
      have ht0 := mkHt0 u t ht
      have ht0' : ∀ i, ((TensRMNerve.map g t).obj i).1.2.1 = ⟨0⟩ := fun i ↦ ht0 (g.unop.toOrderHom i)
      refine (bx.1.2.1 g u (shiftTensRM k t ht0) _).trans ?_
      have hsh : TensRMNerve.map g (shiftTensRM k t ht0) =
          shiftTensRM k (TensRMNerve.map g t) ht0' := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_eqToHom_refl_conj _)
      have hArg : ∀ (t₁ t₂ : TensRMNerve.obj m') (_ : t₁ = t₂) h₁ h₂,
          bx.1.1.2 m' (g.unop ≫ u) t₁ h₁ = bx.1.1.2 m' (g.unop ≫ u) t₂ h₂ := by
        intro t₁ t₂ hteq h₁ h₂; subst hteq; rfl
      exact hArg _ _ hsh _ _,
    fun m u t ht ↦
      (bx.1.2.2 m u (shiftTensRM k t (mkHt0 u t ht)) _).trans
        (tensRMToRMNerve_shiftTensRM k t (mkHt0 u t ht))⟩⟩

def rbimToRMod (k : ULift.{u} ℕ) : pullback (rbimProj q) (ptR k) ⟶ (RModN q) :=
  let toBar : pullback (rbimProj q) (ptR k) ⟶ (mkBar tensRMToDelta tensRMToRMNerve q).1 :=
    { app n := ↾(rbimToRModApp q k n)
      naturality {n n'} f :=
        TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦
          mkBar_ext
            (NatTrans.naturality_apply (pullback.snd (rbimProj q) (ptR k) ≫ ptR ⟨0⟩) f x)
            fun m u t _ _ ↦ by
              have hbx := NatTrans.naturality_apply (pullback.fst (rbimProj q) (ptR k)) f x
              have hEq : ∀ (y : (RBim q).obj n') (_ : y = (RBim q).map f ((pullback.fst (rbimProj q) (ptR k)).app n x))
                  (pf₁ pf₂ : ∀ i, (t.obj i).1.2.1 = ⟨0⟩) h₁ h₂,
                  y.1.1.2 m u (shiftTensRM k t pf₁) h₁ =
                  ((pullback.fst (rbimProj q) (ptR k)).app n x).1.1.2 m (u ≫ f.unop) (shiftTensRM k t pf₂) h₂ := by
                intro y hye pf₁ pf₂ h₁ h₂; subst hye; rfl
              exact hEq _ hbx _ _ _ _)) }
  let toRBim : pullback (rbimProj q) (ptR k) ⟶ (RBim q) :=
    SSet.Subcomplex.lift toBar (range_le_fullSubcategory_of_vertices _ _ fun x t ht he ↦ by
      have hbx := (mem_fullSubcategory_obj_zero _ _).1
        ((pullback.fst (rbimProj q) (ptR k)).app (op ⦋0⦌) x).2
      exact hbx (shiftTensRM k t _) _ (inertEdge_rmMap_of_eq (tensRMToRMNerve_shiftTensRM k t _) he))
  pullback.lift toRBim (pullback.snd (rbimProj q) (ptR k)) (by apply NatTrans.ext; funext n; exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

def isRBimOverConstAlg (α : CTens ⟶ pullback q assocToRM) (hα : α ≫ pullback.snd q assocToRM = p) {Z : SSet.{u}} (z : Z ⟶ (RBim q)) (R : (AlgC p) _⦋0⦌) : Prop :=
  let aMap := (sectionVertexEquiv (Over.mk assocToRM) (Over.mk q) (algVertR p q α hα R)).left
  ∀ (m : SimplexCategoryᵒᵖ) (x : Z.obj m) (t : TensRMNerve.obj m)
    (ht : ΔFirstOpNerve.map (𝟙 m.unop).op (z.app m x).1.1.1 = tensRMToDelta.app m t),
    (∀ i s, (t.obj i).1.2.2.1.1 s = Fin.last _ ∧ (t.obj i).1.2.2.1.2 s = Fin.last _) →
    (z.app m x).1.1.2 m (𝟙 m.unop) t ht =
      aMap.app m ((nerveMap ({ obj := fun X ↦ ⟨X.1.1⟩, map := fun f ↦ f.1.1, map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl } : TensRMObj.{u} ⥤ AssocObj.{u})).app m t)

def canonS1R (x : (RModN q) _⦋0⦌) : (RBim q) _⦋1⦌ :=
  let bx := (pullback.fst (rbimProj q) (ptR ⟨0⟩)).app (op ⦋0⦌) x
  let b₁ : ΔFirstOpNerve _⦋1⦌ :=
    ComposableArrows.mk₁ s1_first.op
  let barE : (mkBar tensRMToDelta tensRMToRMNerve q).1 _⦋1⦌ :=
    ⟨⟨b₁, fun m u t ht ↦
      bx.1.1.2 m (SimplexCategory.const m.unop ⦋0⦌ 0) (collapseS1First u t ht) (by
        have hcond := ConcreteCategory.congr_hom
          (congr_app (pullback.condition (f := (rbimProj q)) (g := ptR ⟨0⟩)) (op ⦋0⦌)) x
        refine eqConstΔFirst _ _ (fun i ↦ ?_) (fun _ ↦ rfl)
        exact congrArg (fun F : ComposableArrows ΔFirstObj.{u}ᵒᵖ _ ↦ F.obj _) hcond)⟩,
     ⟨fun {m m'} g u t ht ↦ by
        refine (bx.1.2.1 g (SimplexCategory.const m.unop ⦋0⦌ 0)
          (collapseS1First u t ht) _).trans ?_
        have hArg : ∀ (u₁ u₂ : m'.unop ⟶ ⦋0⦌) (_ : u₁ = u₂)
            (t₁ t₂ : TensRMNerve.obj m') (_ : t₁ = t₂) h₁ h₂,
            bx.1.1.2 m' u₁ t₁ h₁ = bx.1.1.2 m' u₂ t₂ h₂ := by
          intro u₁ u₂ hu t₁ t₂ hteq h₁ h₂; subst hu; subst hteq; rfl
        have hu : g.unop ≫ SimplexCategory.const m.unop ⦋0⦌ 0 =
            SimplexCategory.const m'.unop ⦋0⦌ 0 :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
        exact hArg _ _ hu _ _ rfl _ _,
      fun m u t ht ↦
        (bx.1.2.2 m (SimplexCategory.const m.unop ⦋0⦌ 0) (collapseS1First u t ht) _).trans
          (tensRMToRMNerve_collapseS1First u t ht)⟩⟩
  ⟨barE, fun v t ht he ↦ by
    have hbx := (mem_fullSubcategory_obj_zero _ _).1 bx.2
    exact hbx (collapseS1First (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ v) t _) _ (inertEdge_rmMap_of_eq (tensRMToRMNerve_collapseS1First _ t _) he)⟩

def restrictD23LeftR (e : (RBim q) _⦋1⦌)
    (he : (rbimProj q).app (op ⦋1⦌) e = ComposableArrows.mk₁ d23_first.op)
    (e₀ : (RModN q) _⦋1⦌) : Prop :=
  let be₀ := (pullback.fst (rbimProj q) (ptR ⟨0⟩)).app (op ⦋1⦌) e₀
  ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ ⦋1⦌) (t : TensRMNerve.obj m)
    (ht : ΔFirstOpNerve.map u.op be₀.1.1.1 = tensRMToDelta.app m t),
    let ht0 : ∀ i : Fin (m.unop.len + 1), (t.obj i).1.2.1 = ⟨0⟩ := fun i ↦ by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := (rbimProj q)) (g := ptR ⟨0⟩)) (op ⦋1⦌)) e₀
      have h := CategoryTheory.Functor.congr_obj ht i
      have h0 : (ΔFirstOpNerve.map u.op be₀.1.1.1).obj i = op ⟨0⟩ := by
        exact congrArg (fun F : ComposableArrows ΔFirstObj.{u}ᵒᵖ _ ↦ F.obj _) hcond
      exact ULift.ext (congrArg (fun z : ΔFirstObj.{u}ᵒᵖ ↦ z.unop.down) (h.symm.trans h0))
    e.1.1.2 m u (embedD23LeftR u t ht0) (by
      have he' : e.1.1.1 = ComposableArrows.mk₁ d23_first.op := he
      rw [he']
      exact eq_mk₁_d23_first u _ (fun _ ↦ rfl) (fun _ ↦ (congrArg Subtype.val (eqToHom_unop_strip _)).trans (fhomD23End_val_eq_first _))) =
      be₀.1.1.2 m u t ht

def restrictD23RightR (α : CTens ⟶ pullback q assocToRM) (e : (RBim q) _⦋1⦌) (e₁ : (Bim p) _⦋1⦌)
    (he : (rbimProj q).app (op ⦋1⦌) e = ComposableArrows.mk₁ d23_first.op)
    (he₁ : (bimProj p).app (op ⦋1⦌) e₁ = ComposableArrows.mk₁ d1_end.op) : Prop :=
  ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op e₁.1.1.1 = tensEndToDelta.app m t),
    have ht1 : ΔEndOpNerve.map u.op (ComposableArrows.mk₁ d1_end.op) =
        tensEndToDelta.app m t := by
      have h1 : e₁.1.1.1 = ComposableArrows.mk₁ d1_end.op := he₁
      rwa [← h1]
    e.1.1.2 m u (embedD23RightR u t ht1) (by
      have he' : e.1.1.1 = ComposableArrows.mk₁ d23_first.op := he
      rw [he']
      exact eq_mk₁_d23_first u _ (fun _ ↦ rfl) (fun _ ↦ (congrArg Subtype.val (eqToHom_unop_strip _)).trans (fhomD23End_val_eq_first _))) =
      (α ≫ pullback.fst q assocToRM).app m (e₁.1.1.2 m u t ht)

def restrictD13LeftR (e e₁ : (RBim q) _⦋1⦌)
    (he : (rbimProj q).app (op ⦋1⦌) e = ComposableArrows.mk₁ d13_first.op)
    (he₁ : (rbimProj q).app (op ⦋1⦌) e₁ = ComposableArrows.mk₁ d1_first.op) : Prop :=
  ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ ⦋1⦌) (t : TensRMNerve.obj m)
    (ht : ΔFirstOpNerve.map u.op e₁.1.1.1 = tensRMToDelta.app m t),
    have ht1 : ΔFirstOpNerve.map u.op (ComposableArrows.mk₁ d1_first.op) =
        tensRMToDelta.app m t := by
      have h1 : e₁.1.1.1 = ComposableArrows.mk₁ d1_first.op := he₁
      rwa [← h1]
    e.1.1.2 m u (embedD13LeftR u t ht1) (by
      have he' : e.1.1.1 = ComposableArrows.mk₁ d13_first.op := he
      rw [he']
      exact eq_mk₁_d13_first u _ (fun _ ↦ rfl) (fun _ ↦ congrArg Subtype.val (eqToHom_unop_strip _))) =
      e₁.1.1.2 m u t ht

def restrictD13RightR (α : CTens ⟶ pullback q assocToRM) (e : (RBim q) _⦋1⦌)
    (he : (rbimProj q).app (op ⦋1⦌) e = ComposableArrows.mk₁ d13_first.op)
    (e₀ : (BModC p) _⦋1⦌) : Prop :=
  let be₀ := (pullback.fst (bimProj p) (ptΔ ⟨0⟩)).app (op ⦋1⦌) e₀
  ∀ (m : SimplexCategoryᵒᵖ) (u : m.unop ⟶ ⦋1⦌) (t : TensEndNerve.obj m)
    (ht : ΔEndOpNerve.map u.op be₀.1.1.1 = tensEndToDelta.app m t),
    let ht0 : ∀ i : Fin (m.unop.len + 1), (t.obj i).2.1 = ⟨0⟩ := fun i ↦ by
      have hcond := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := (bimProj p)) (g := ptΔ ⟨0⟩)) (op ⦋1⦌)) e₀
      have h := CategoryTheory.Functor.congr_obj ht i
      have h0 : (ΔEndOpNerve.map u.op be₀.1.1.1).obj i = op ⟨0⟩ := by
        exact congrArg (fun F : ComposableArrows ΔEndObj.{u}ᵒᵖ _ ↦ F.obj _) hcond
      exact ULift.ext (congrArg (fun z : ΔEndObj.{u}ᵒᵖ ↦ z.unop.down) (h.symm.trans h0))
    e.1.1.2 m u (embedD13RightR u t ht0) (by
      have he' : e.1.1.1 = ComposableArrows.mk₁ d13_first.op := he
      rw [he']
      exact eq_mk₁_d13_first u _ (fun _ ↦ rfl) (fun _ ↦ (congrArg Subtype.val (eqToHom_unop_strip _)).trans (fhomD13End_val_eq_first _))) =
      (α ≫ pullback.fst q assocToRM).app m (be₀.1.1.2 m u t ht)


def Cond3RModAt
    (α : CTens ⟶ pullback q assocToRM) (hα : α ≫ pullback.snd q assocToRM = p)
    (A B : (AlgC p) _⦋0⦌) (X : (ABModB p A B) _⦋0⦌) (Y : (ABModB p B A) _⦋0⦌)
    (regB : (ABModB p B B) _⦋0⦌) (YX : (ABModB p B B) _⦋0⦌)
    (w : TensorWitness p Y X YX) (c : Edge regB YX) : Prop :=
    ∀ (F : (RModOf p q α hα B) ⟶ (RModOf p q α hα A)) (G : (RModOf p q α hα A) ⟶ (RModOf p q α hα B))
      (liftF : (RModOf p q α hα B) ⟶ (RBim2 q)) (liftG : (RModOf p q α hα A) ⟶ (RBim2 q))
      (HF : (RModOf p q α hα B) ⊗ (Δ[1] : SSet.{u}) ⟶ (RBim q))
      (HG : (RModOf p q α hα A) ⊗ (Δ[1] : SSet.{u}) ⟶ (RBim q))
      (_ : liftF ≫ rbimToRMod q ⟨1⟩ = (incRMod p q α hα B))
      (_ : liftF ≫ rbimToBarRM q ⟨1⟩ 1 (by decide) =
        constMap (RModOf p q α hα B) ((αBarR p q α hα).app (op ⦋0⦌) ((incBMod p B A).app (op ⦋0⦌) Y)))
      (_ : (RModOf p q α hα B) ◁ stdSimplex.δ (1 : Fin 2) ≫ HF =
        CartesianMonoidalCategory.fst _ _ ≫ liftF ≫ (incR2 q))
      (_ : (RModOf p q α hα B) ◁ stdSimplex.δ (0 : Fin 2) ≫ HF =
        CartesianMonoidalCategory.fst _ _ ≫ F ≫ (incR p q α hα A))
      (hHFp : HF ≫ (rbimProj q) = CartesianMonoidalCategory.snd _ _ ≫
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ d1_first.op))
      (_ : isRBimOverConstAlg p q α hα HF A)
      (_ : ∀ n : (RModOf p q α hα B) _⦋0⦌,
        IsCocartesianEdge (rbimProj q)
          (CartesianMonoidalCategory.lift (SSet.const n) (𝟙 (Δ[1] : SSet.{u})) ≫ HF))
      (_ : liftG ≫ rbimToRMod q ⟨1⟩ = (incRMod p q α hα A))
      (_ : liftG ≫ rbimToBarRM q ⟨1⟩ 1 (by decide) =
        constMap (RModOf p q α hα A) ((αBarR p q α hα).app (op ⦋0⦌) ((incBMod p A B).app (op ⦋0⦌) X)))
      (_ : (RModOf p q α hα A) ◁ stdSimplex.δ (1 : Fin 2) ≫ HG =
        CartesianMonoidalCategory.fst _ _ ≫ liftG ≫ (incR2 q))
      (_ : (RModOf p q α hα A) ◁ stdSimplex.δ (0 : Fin 2) ≫ HG =
        CartesianMonoidalCategory.fst _ _ ≫ G ≫ (incR p q α hα B))
      (_ : HG ≫ (rbimProj q) = CartesianMonoidalCategory.snd _ _ ≫
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ d1_first.op))
      (_ : isRBimOverConstAlg p q α hα HG B)
      (_ : ∀ n : (RModOf p q α hα A) _⦋0⦌,
        IsCocartesianEdge (rbimProj q)
          (CartesianMonoidalCategory.lift (SSet.const n) (𝟙 (Δ[1] : SSet.{u})) ≫ HG)),
      ∀ [(RModOf p q α hα B).Quasicategory] (u : AdjunctionUnitTransformation F G),
        (∀ (n : (RModOf p q α hα B) _⦋0⦌) (nB nYX : (RBim2 q) _⦋0⦌) (tripnYX : (RBim3 q) _⦋0⦌)
          (n_B_t n_YX_t : (RModOf p q α hα B) _⦋0⦌)
          (hs₁ : Edge ((incR p q α hα B).app (op ⦋0⦌) n) ((incR2 q).app (op ⦋0⦌) nB))
          (hd_nB : Edge ((incR2 q).app (op ⦋0⦌) nB) ((incR p q α hα B).app (op ⦋0⦌) n_B_t))
          (hd₂ : Edge ((incR3 q).app (op ⦋0⦌) tripnYX) ((incR2 q).app (op ⦋0⦌) nYX))
          (hd₁ : Edge ((incR3 q).app (op ⦋0⦌) tripnYX)
            ((incR2 q).app (op ⦋0⦌) (liftG.app (op ⦋0⦌) (F.app (op ⦋0⦌) n))))
          (hd_nYX : Edge ((incR2 q).app (op ⦋0⦌) nYX) ((incR p q α hα B).app (op ⦋0⦌) n_YX_t))
          (n_c : Edge nB nYX)
          (runInv : Edge n n_B_t) (n_c_t : Edge n_B_t n_YX_t)
          (assocN : Edge n_YX_t ((F ≫ G).app (op ⦋0⦌) n))
          (_ : hs₁.edge = canonS1R q ((incRMod p q α hα B).app (op ⦋0⦌) n))
          (_ : (rbimProj q).app (op ⦋1⦌) hd_nB.edge =
            ComposableArrows.mk₁ d1_first.op)
          (_ : isRBimOverConstAlg p q α hα (SSet.yonedaEquiv.symm hd_nB.edge) B)
          (_ : IsCocartesianEdge (rbimProj q) (SSet.yonedaEquiv.symm hd_nB.edge))
          (hhd₂ : (rbimProj q).app (op ⦋1⦌) hd₂.edge =
            ComposableArrows.mk₁ d23_first.op)
          (_ : IsCocartesianEdge (rbimProj q) (SSet.yonedaEquiv.symm hd₂.edge))
          (_ : restrictD23LeftR q hd₂.edge hhd₂ ((incRMod p q α hα B).app (op ⦋1⦌) (Edge.id n).edge))
          (_ : restrictD23RightR p q α hd₂.edge w.edge.edge hhd₂ w.edge_over)
          (hhd₁ : (rbimProj q).app (op ⦋1⦌) hd₁.edge =
            ComposableArrows.mk₁ d13_first.op)
          (_ : IsCocartesianEdge (rbimProj q) (SSet.yonedaEquiv.symm hd₁.edge))
          (_ : restrictD13LeftR q hd₁.edge
            (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const n)
              (𝟙 (Δ[1] : SSet.{u})) ≫ HF)) hhd₁ (by
                rw [← SSet.yonedaEquiv_comp, Category.assoc, hHFp, ← Category.assoc,
                  CartesianMonoidalCategory.lift_snd, Category.id_comp]
                exact Equiv.apply_symm_apply (SSet.yonedaEquiv (X := ΔFirstOpNerve.{u})) (ComposableArrows.mk₁ d1_first.op : ΔFirstOpNerve.{u} _⦋1⦌)))
          (_ : restrictD13RightR p q α hd₁.edge hhd₁ ((incBMod p A B).app (op ⦋1⦌) (Edge.id X).edge))
          (_ : (rbimProj q).app (op ⦋1⦌) hd_nYX.edge =
            ComposableArrows.mk₁ d1_first.op)
          (_ : isRBimOverConstAlg p q α hα (SSet.yonedaEquiv.symm hd_nYX.edge) B)
          (_ : IsCocartesianEdge (rbimProj q) (SSet.yonedaEquiv.symm hd_nYX.edge))
          (_ : (rbimToRMod q ⟨1⟩).app (op ⦋1⦌) n_c.edge =
            (incRMod p q α hα B).app (op ⦋1⦌) (Edge.id n).edge)
          (_ : (rbimToBarRM q ⟨1⟩ 1 (by decide)).app (op ⦋1⦌) n_c.edge =
            (αBarR p q α hα).app (op ⦋1⦌) ((incBMod p B B).app (op ⦋1⦌) c.edge)),
          (∃ σ_r : (Δ[2] : SSet.{u}) ⟶ (RBim q),
            SSet.yonedaEquiv (σ_r ≫ (rbimProj q)) =
              ComposableArrows.mk₂ s1_first.op d1_first.op ∧
            isRBimOverConstAlg p q α hα σ_r B ∧
            stdSimplex.δ (2 : Fin 3) ≫ σ_r = SSet.yonedaEquiv.symm hs₁.edge ∧
            stdSimplex.δ (0 : Fin 3) ≫ σ_r = SSet.yonedaEquiv.symm hd_nB.edge ∧
            stdSimplex.δ (1 : Fin 3) ≫ σ_r = SSet.yonedaEquiv.symm runInv.edge ≫ (incR p q α hα B)) →
          (∃ (σ₁ σ₂ : (Δ[2] : SSet.{u}) ⟶ (RBim q)),
            SSet.yonedaEquiv (σ₁ ≫ (rbimProj q)) =
              ComposableArrows.mk₂ (𝟙 (⟨1⟩ : ΔFirstObj.{u})).op d1_first.op ∧
            SSet.yonedaEquiv (σ₂ ≫ (rbimProj q)) =
              ComposableArrows.mk₂ d1_first.op (𝟙 (⟨0⟩ : ΔFirstObj.{u})).op ∧
            isRBimOverConstAlg p q α hα σ₁ B ∧ isRBimOverConstAlg p q α hα σ₂ B ∧
            stdSimplex.δ (2 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm n_c.edge ≫ (incR2 q) ∧
            stdSimplex.δ (0 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd_nYX.edge ∧
            stdSimplex.δ (2 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm hd_nB.edge ∧
            stdSimplex.δ (0 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm n_c_t.edge ≫ (incR p q α hα B) ∧
            stdSimplex.δ (1 : Fin 3) ≫ σ₁ = stdSimplex.δ (1 : Fin 3) ≫ σ₂) →
          (∃ (σ₁ σ₂ σ₃ : (Δ[2] : SSet.{u}) ⟶ (RBim q)),
            SSet.yonedaEquiv (σ₁ ≫ (rbimProj q)) =
              ComposableArrows.mk₂ d23_first.op d1_first.op ∧
            SSet.yonedaEquiv (σ₂ ≫ (rbimProj q)) =
              ComposableArrows.mk₂ d13_first.op d1_first.op ∧
            SSet.yonedaEquiv (σ₃ ≫ (rbimProj q)) =
              ComposableArrows.mk₂ ((d1_first ≫ d13_first).op)
                (𝟙 (⟨0⟩ : ΔFirstObj.{u})).op ∧
            isRBimOverConstAlg p q α hα σ₁ B ∧ isRBimOverConstAlg p q α hα σ₂ B ∧ isRBimOverConstAlg p q α hα σ₃ B ∧
            stdSimplex.δ (2 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd₂.edge ∧
            stdSimplex.δ (0 : Fin 3) ≫ σ₁ = SSet.yonedaEquiv.symm hd_nYX.edge ∧
            stdSimplex.δ (2 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm hd₁.edge ∧
            stdSimplex.δ (0 : Fin 3) ≫ σ₂ =
              CartesianMonoidalCategory.lift (SSet.const (F.app (op ⦋0⦌) n))
                (𝟙 (Δ[1] : SSet.{u})) ≫ HG ∧
            stdSimplex.δ (2 : Fin 3) ≫ σ₃ = stdSimplex.δ (1 : Fin 3) ≫ σ₁ ∧
            stdSimplex.δ (1 : Fin 3) ≫ σ₃ = stdSimplex.δ (1 : Fin 3) ≫ σ₂ ∧
            stdSimplex.δ (0 : Fin 3) ≫ σ₃ = SSet.yonedaEquiv.symm assocN.edge ≫ (incR p q α hα B)) →
          homMk (u.component n) = homMk runInv ≫ homMk n_c_t ≫ homMk assocN) →
        u.IsUnit


def Cond3RMod
    (A B : (AlgC p) _⦋0⦌) (X : (ABModB p A B) _⦋0⦌) (Y : (ABModB p B A) _⦋0⦌)
    (regB : (ABModB p B B) _⦋0⦌) (YX : (ABModB p B B) _⦋0⦌)
    (w : TensorWitness p Y X YX) (c : Edge regB YX) : Prop :=
  ∀ (NTens : SSet.{u}) [NTens.Quasicategory] (q : NTens ⟶ RMNerve.{u})
    (α : CTens ⟶ pullback q assocToRM),
    isOperadCocartesianFibration rmMap q →
    ∀ (hα : α ≫ pullback.snd q assocToRM = p),
    SSet.categoricalEquivalences α →
    let N := pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objM_RM.{u}))
    AdmitsGeoReal N →
    (∃ T : N ⊗ pullback q (SSet.const (X := (Δ[0] : SSet.{u})) (ComposableArrows.mk₀ objA_RM.{u})) ⟶ N,
      isRightAction q T ∧ PreservesGeoReal T) →
    Cond3RModAt p q α hα A B X Y regB YX w c
end RightMod

end

end BimoduleSpec

open BimoduleSpec

/-- Higher Algebra, Proposition 4.6.2.1 (September 18, 2017, pp. 620–621).

Let `p : C⊗ ⟶ Assoc⊗` be a monoidal ∞-category such that `C = C⊗_{⟨1⟩}` admits geometric
realizations of simplicial objects and the tensor product `⊗ : C × C ⟶ C` preserves geometric
realizations. Let `A, B ∈ Alg(C)`, `X ∈ _A BMod_B(C)`, `Y ∈ _B BMod_A(C)`, and let
`c : B ⟶ Y ⊗_A X` be a morphism in `_B BMod_B(C)`. Then the following three conditions are
equivalent:

1. There exists a morphism `e : X ⊗_B Y ⟶ A` in `_A BMod_A(C)` such that the composites
   `X ≃ X ⊗_B B —(id ⊗ c)→ X ⊗_B Y ⊗_A X —(e ⊗ id)→ A ⊗_A X ≃ X`
   and
   `Y ≃ B ⊗_B Y —(c ⊗ id)→ Y ⊗_A X ⊗_B Y —(id ⊗ e)→ Y ⊗_A A ≃ Y`
   are homotopic to `id_X` and `id_Y` in `_A BMod_B(C)` and `_B BMod_A(C)`, respectively.
2. For every ∞-category `M` left-tensored over `C` such that `M` admits geometric realizations
   and the action `C × M ⟶ M` preserves geometric realizations, the natural transformation
   `u : id ⟶ G ∘ F` induced by `c` between `F = (X ⊗_B -) : LMod_B(M) ⟶ LMod_A(M)` and
   `G = (Y ⊗_A -) : LMod_A(M) ⟶ LMod_B(M)` exhibits `F` as left adjoint to `G`.
3. For every ∞-category `N` right-tensored over `C` such that `N` admits geometric realizations
   and the action `N × C ⟶ N` preserves geometric realizations (note: the September 2017 PDF has a
   minor typographical slip on p. 621 printing `N × C ⟶ C`), the natural transformation
   `u : id ⟶ G ∘ F` induced by `c` between `F = (- ⊗_B Y) : RMod_B(N) ⟶ RMod_A(N)` and
   `G = (- ⊗_A X) : RMod_A(N) ⟶ RMod_B(N)` exhibits `F` as left adjoint to `G`.

Relative tensor products, unitors, and associators are expressed canonically via coCartesian
pushforwards, explicit degeneracy pushforwards, and total simplicial sub-block restriction maps
in `BimEnd(C) ⟶ ΔEnd^op`, `LBim(M) ⟶ ΔLast^op`, and `RBim(N) ⟶ ΔFirst^op` (HA §4.4.1–4.4.3).
The morphism `c` is given together with a witness that exhibits its target as `Y ⊗_A X`
(`TensorWitness`), and the three conditions are compared for this witness.

The first clause records that such witnesses exist: every composable pair of bimodules
`Y ∈ _B BMod_A(C)`, `X ∈ _A BMod_D(C)` has a relative tensor product with a strict witness. The
book uses this without comment (HA Example 4.4.2.11, Theorem 4.4.2.8 and Remark 4.4.2.6). With it, neither the
quantification over the witness of `Y ⊗_A X` nor the one over the witness of `X ⊗_B Y` in
condition (1) is vacuous.

The bimodule ∞-category `ABModB p A B` is a strict fibre and is empty unless `A` and `B` have
equal values at `⟨0⟩`, so for other pairs `(A, B)` the statement says nothing. Nothing is lost up
to equivalence, because the fibre of `C⊗` over `⟨0⟩` is contractible. -/
def bimoduleDualityEquiv : Prop :=
  ∀ (CTens : SSet.{u}) [CTens.Quasicategory] (p : CTens ⟶ AssocNerve.{u}),
    isOperadCocartesianFibration assocMap p →
    let C := pullback p pt1
    AdmitsGeoReal C →
    (∃ T : C ⊗ C ⟶ C, isBinaryTensor p T ∧ PreservesGeoReal T) →
    -- Existence of relative tensor products
    (∀ (A B D : (AlgC p) _⦋0⦌) (Y : (ABModB p B A) _⦋0⦌) (X : (ABModB p A D) _⦋0⦌),
      ∃ YX : (ABModB p B D) _⦋0⦌, Nonempty (TensorWitness p Y X YX)) ∧
    -- Equivalence of the three conditions
    ∀ (A B : (AlgC p) _⦋0⦌) (X : (ABModB p A B) _⦋0⦌) (Y : (ABModB p B A) _⦋0⦌)
      (regA : (ABModB p A A) _⦋0⦌) (regB : (ABModB p B B) _⦋0⦌)
      (YX : (ABModB p B B) _⦋0⦌) (w : TensorWitness p Y X YX) (c : Edge regB YX)
      (_ : isRegBimod p ((incBMod p A A).app (op ⦋0⦌) regA) A)
      (_ : isRegBimod p ((incBMod p B B).app (op ⦋0⦌) regB) B),
      (ExhibitsDualityCond1 p A B X Y regA regB YX w c ↔
        Cond2LMod p A B X Y regB YX w c) ∧
      (ExhibitsDualityCond1 p A B X Y regA regB YX w c ↔
        Cond3RMod p A B X Y regB YX w c)

end HASpec
