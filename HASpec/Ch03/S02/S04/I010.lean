module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge nerveProdComparison)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 3.2.4.10 (p. 372). Let `p : C ⟶ N(Fin∗)` be an ∞-operad. Then
the ∞-operad `CAlg(C)^⊗` of Example 3.2.4.4 (obtained from Construction 3.2.4.1 applied to the
smash product bifunctor `∧ : N(Fin∗) ⊗ N(Fin∗) ⟶ N(Fin∗)` and `p : C ⟶ N(Fin∗)`) is a
coCartesian ∞-operad (Definition 2.4.3.7: equivalent as an ∞-operad to `E^∐` for some
∞-category `E`). -/
def commutativeAlgebrasOperadCoCartesian : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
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
  let smashFunctor : FinitePointed.{u} × FinitePointed.{u} ⥤ FinitePointed.{u} :=
    { obj := fun P ↦ FinitePointed.obj (P.1.arity * P.2.arity)
      map := fun {P Q} fg ↦
        ⟨fun x ↦ x.bind fun k ↦
          let p := finProdFinEquiv.symm k.down
          (fg.1.toFun (some ⟨p.1⟩)).bind fun a ↦
            (fg.2.toFun (some ⟨p.2⟩)).map fun b ↦ ⟨finProdFinEquiv (a.down, b.down)⟩, rfl⟩
      map_id := fun P ↦ Pointed.Hom.ext (funext fun x ↦ by
        cases x with
        | none => rfl
        | some k =>
          change some ⟨finProdFinEquiv (finProdFinEquiv.symm k.down)⟩ = some k
          rw [Equiv.apply_symm_apply])
      map_comp := fun {P Q R} fg₁ fg₂ ↦ Pointed.Hom.ext (funext fun x ↦ by
        cases x with
        | none => rfl
        | some k =>
          change ((fg₂.1.toFun (fg₁.1.toFun (some (ULift.up (finProdFinEquiv.symm k.down).1)))).bind fun a ↦
              (fg₂.2.toFun (fg₁.2.toFun (some (ULift.up (finProdFinEquiv.symm k.down).2)))).map fun b ↦
                ULift.up (finProdFinEquiv (a.down, b.down))) =
            (((fg₁.1.toFun (some (ULift.up (finProdFinEquiv.symm k.down).1))).bind fun a ↦
              (fg₁.2.toFun (some (ULift.up (finProdFinEquiv.symm k.down).2))).map fun b ↦
                ULift.up (finProdFinEquiv (a.down, b.down))).bind fun m ↦
              (fg₂.1.toFun (some (ULift.up (finProdFinEquiv.symm m.down).1))).bind fun a ↦
                (fg₂.2.toFun (some (ULift.up (finProdFinEquiv.symm m.down).2))).map fun b ↦
                  ULift.up (finProdFinEquiv (a.down, b.down)))
          cases h1 : fg₁.1.toFun (some (ULift.up (finProdFinEquiv.symm k.down).1)) with
          | none => simp [fg₂.1.map_point]
          | some a =>
            cases h2 : fg₁.2.toFun (some (ULift.up (finProdFinEquiv.symm k.down).2)) with
            | none => simp [fg₂.2.map_point]
            | some b => simp only [Option.bind_some, Option.map_some, Equiv.symm_apply_apply]) }
  let smashNerve : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u} :=
    nerveProdComparison FinitePointed.{u} FinitePointed.{u} ≫ nerveMap smashFunctor
  let Γ : Type u := Σ M : FinitePointed.{u}, ULift.{u} (Fin M.arity)
  letI : SmallCategory Γ :=
    { Hom := fun a b ↦ {α : a.1 ⟶ b.1 // α.toFun (some a.2) = some b.2}
      id := fun a ↦ ⟨𝟙 a.1, rfl⟩
      comp := fun f g ↦ ⟨f.1 ≫ g.1, by
        change g.1.toFun (f.1.toFun (some _)) = _
        rw [f.2, g.2]⟩
      id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
      comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let γForget : Γ ⥤ FinitePointed.{u} :=
    { obj := fun a ↦ a.1
      map := fun f ↦ f.1
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let πΓ : nerve Γ ⟶ FinitePointed.nerve.{u} := nerveMap γForget
  let isCoCartModel (E Y : SSet.{u}) (q : Y ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ e : ∀ (K : SSet.{u}) (k : K ⟶ FinitePointed.nerve.{u}),
        {h : K ⟶ Y // h ≫ q = k} ≃ (pullback k πΓ ⟶ E),
      ∀ {K₁ K₂ : SSet.{u}} (g : K₁ ⟶ K₂) (k : K₂ ⟶ FinitePointed.nerve.{u})
        (h : {h : K₂ ⟶ Y // h ≫ q = k}),
        e K₁ (g ≫ k) ⟨g ≫ h.1, by rw [Category.assoc, h.2]⟩ =
          pullback.lift (pullback.fst (g ≫ k) πΓ ≫ g) (pullback.snd (g ≫ k) πΓ)
            (by rw [Category.assoc, pullback.condition]) ≫ e K₂ k h
  ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}), isInfinityOperad C p →
    let isAdmissible {K : SSet.{u}} (k : K ⟶ FinitePointed.nerve.{u})
        (F : K ⊗ FinitePointed.nerve.{u} ⟶ C) : Prop :=
      F ≫ p = (k ▷ FinitePointed.nerve.{u}) ≫ smashNerve ∧
        ∀ (v : K _⦋0⦌) (α : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}),
          inertEdge (𝟙 FinitePointed.nerve.{u}) α → inertEdge p (lift (SSet.const v) α ≫ F)
    let isCAlgOperad (A : SSet.{u}) (π : A ⟶ FinitePointed.nerve.{u}) : Prop :=
      ∃ e : ∀ (K : SSet.{u}) (k : K ⟶ FinitePointed.nerve.{u}),
          {h : K ⟶ A // h ≫ π = k} ≃ {F : K ⊗ FinitePointed.nerve.{u} ⟶ C // isAdmissible k F},
        ∀ {K₁ K₂ : SSet.{u}} (g : K₁ ⟶ K₂) (k : K₂ ⟶ FinitePointed.nerve.{u})
          (h : {h : K₂ ⟶ A // h ≫ π = k}),
          (e K₁ (g ≫ k) ⟨g ≫ h.1, by rw [Category.assoc, h.2]⟩).1 =
            (g ▷ FinitePointed.nerve.{u}) ≫ (e K₂ k h).1
    (∃ (A : SSet.{u}) (π : A ⟶ FinitePointed.nerve.{u}), isCAlgOperad A π) ∧
      ∀ (A : SSet.{u}) (π : A ⟶ FinitePointed.nerve.{u}), isCAlgOperad A π →
        ∃ (_ : A.Quasicategory), isInfinityOperad A π ∧
          ∃ (E Y : SSet.{u}) (_ : E.Quasicategory) (_ : Y.Quasicategory)
            (q : Y ⟶ FinitePointed.nerve.{u}) (e : A ⟶ Y),
            isCoCartModel E Y q ∧ isOperadMap π q e ∧ IsCategoricalEquivalence e

end HASpec
