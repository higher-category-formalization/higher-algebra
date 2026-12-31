module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.4.3.7 (p. 299). An ∞-operad `O^⊗ → N(Fin∗)`
is coCartesian if it is equivalent (as an ∞-operad) to `C^⨿` for some
quasicategory `C`, where `C^⨿` is Construction 2.4.3.1.

The definition prints no standalone theorem; the three structural clauses check
that every `C^⨿` is coCartesian, that being coCartesian is invariant under
equivalence of ∞-operads, and that every coCartesian ∞-operad is equivalent to
the coproduct operad of its own underlying fiber over `⟨1⟩`. -/
def cocartesianOperad : Prop :=
  let Γ : Type u := Σ X : FinitePointed.{u}, ULift.{u} (Fin X.arity)
  letI : SmallCategory Γ :=
    { Hom := fun A B ↦ {f : A.1 ⟶ B.1 // f.toFun (some A.2) = some B.2}
      id := fun A ↦ ⟨𝟙 A.1, rfl⟩
      comp := fun f g ↦ ⟨f.1 ≫ g.1, by
        change g.1.toFun (f.1.toFun (some _)) = some _
        rw [f.2, g.2]⟩
      id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
      comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let πΓ : Γ ⥤ FinitePointed.{u} := { obj := fun A ↦ A.1, map := fun f ↦ f.1 }
  let IsCoproductOperad (C X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ e : ∀ (K : Over FinitePointed.nerve.{u}),
        (K ⟶ Over.mk p) ≃ (pullback K.hom (nerveMap πΓ) ⟶ C),
      ∀ {K L : Over FinitePointed.nerve.{u}} (α : K ⟶ L) (g : L ⟶ Over.mk p),
        e K (α ≫ g) =
          pullback.lift (pullback.fst _ _ ≫ α.left) (pullback.snd _ _)
            (by rw [Category.assoc, α.w, pullback.condition]) ≫ e L g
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
  let isCocartesianOperad (O : SSet.{u}) [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}) : Prop :=
    isInfinityOperad O r ∧
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (X : SSet.{u}) (q : X ⟶ FinitePointed.nerve.{u}),
      IsCoproductOperad C X q ∧
      ∃ F : O ⟶ X, isOperadMap r q F ∧ IsCategoricalEquivalence F
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  (∀ (C X : SSet.{u}) [C.Quasicategory] [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    IsCoproductOperad C X p → isCocartesianOperad X p) ∧
  (∀ (O O' : SSet.{u}) [O.Quasicategory] [O'.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (r' : O' ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad O r → isInfinityOperad O' r' →
    ∀ F : O ⟶ O', isOperadMap r r' F → IsCategoricalEquivalence F →
      (isCocartesianOperad O r ↔ isCocartesianOperad O' r')) ∧
  ∀ (O : SSet.{u}) [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}),
    isCocartesianOperad O r →
    let O₁ : SSet.{u} := pullback r (SSet.const one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
    ∃ (X : SSet.{u}) (q : X ⟶ FinitePointed.nerve.{u}),
      IsCoproductOperad O₁ X q ∧
      ∃ F : O ⟶ X, isOperadMap r q F ∧ IsCategoricalEquivalence F

end HASpec
