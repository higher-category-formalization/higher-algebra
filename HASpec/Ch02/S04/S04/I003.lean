module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CocartesianSliceExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory (IsCocartesianEdge MarkedSSet MarkedSSetOver nerveEdge
  simplicialGeometricWeakEquivalences)
open HigherToposTheory.CocartesianSliceExponentials
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Theorem 2.4.4.3, p. 305. The map from the product to the wreath product
of two ∞-operads is a weak equivalence of ∞-preoperads. The slice transpose repeats the
second variable at all ordinary inputs of the first. With the lexicographic block order
in 2.4.4.1 the resulting projection on the product is the smash product of 2.2.5.1.
The markings are the product marking of 2.2.5.5 and the wreath marking of 2.4.4.1.
The test is precomposition on sharp mapping spaces into every naturally marked
∞-operad, as in 2.1.4.6.

The term “inclusion” refers to the canonical map of 2.4.4.2. Its asserted injectivity
there fails already at arity zero, where the empty sequence forgets the second variable.
Here only the stated weak equivalence is required. As in 2.4.4.1 the first component
of a marked edge is inert in the first operad. -/
def wreathProductWeakEquivalence : Prop :=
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
  let idx (M : FinitePointed.{u}) := ULift.{u} (Fin M.arity)
  let Γ := Σ M : FinitePointed.{u}, idx M
  letI : SmallCategory Γ :=
    { Hom := fun A B ↦ {α : A.1 ⟶ B.1 // α.toFun (some A.2) = some B.2}
      id := fun _ ↦ ⟨𝟙 _, rfl⟩
      comp := fun {A B D} f g ↦ ⟨f.1 ≫ g.1, by
        change g.1.toFun (f.1.toFun (some A.2)) = some D.2
        rw [f.2, g.2]⟩
      id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
      comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let U : Γ ⥤ FinitePointed.{u} := { obj := fun A ↦ A.1, map := fun f ↦ f.1 }
  let r := nerveMap U
  let B := FinitePointed.nerve.{u}
  let Q (Y : SSet.{u}) := exponential r Y
  let Obj (J : Type u) := Σ M : FinitePointed.{u}, idx M → J
  let Mor {J : Type u} [SmallCategory J] (A D : Obj J) :=
    Σ α : A.1 ⟶ D.1, ∀ (i : idx A.1) (j : idx D.1), α.toFun (some i) = some j → (A.2 i ⟶ D.2 j)
  let vertex {J : Type u} [SmallCategory J] (A : Obj J)
      (x : (Δ[0] : SSet.{u}) ⟶ (Q (nerve J)).left) : Prop :=
    x ≫ (Q (nerve J)).hom = SSet.const (ComposableArrows.mk₀ A.1) ∧
    ∀ (i : idx A.1) (z : (Δ[0] : SSet.{u}) ⟶ pullback r (x ≫ (Q (nerve J)).hom)),
      z ≫ pullback.fst _ _ = SSet.const (ComposableArrows.mk₀ (⟨A.1, i⟩ : Γ)) →
      z ≫ simplexTranspose r x = SSet.const (ComposableArrows.mk₀ (A.2 i))
  let arrow {J : Type u} [SmallCategory J] {A D : Obj J} (f : Mor A D)
      (e : (Δ[1] : SSet.{u}) ⟶ (Q (nerve J)).left) : Prop :=
    e ≫ (Q (nerve J)).hom = nerveEdge f.1 ∧
    vertex A (stdSimplex.δ 1 ≫ e) ∧ vertex D (stdSimplex.δ 0 ≫ e) ∧
    ∀ (i : idx A.1) (j : idx D.1) (h : f.1.toFun (some i) = some j)
      (z : (Δ[1] : SSet.{u}) ⟶ pullback r (e ≫ (Q (nerve J)).hom)),
      z ≫ pullback.snd _ _ = 𝟙 _ →
      z ≫ pullback.fst _ _ =
        nerveEdge (⟨f.1, h⟩ : (⟨A.1, i⟩ : Γ) ⟶ (⟨D.1, j⟩ : Γ)) →
      z ≫ simplexTranspose r e = nerveEdge (f.2 i j h)
  let total (A : Obj FinitePointed.{u}) :=
    FinitePointed.obj.{u} (∑ i : idx A.1, (A.2 i).arity)
  let position (A : Obj FinitePointed.{u}) (i : idx A.1) (x : idx (A.2 i)) :=
    (∑ j : idx A.1, if j.down < i.down then (A.2 j).arity else 0) + x.down.val
  let flatten (Φ : (Q B).left ⟶ B) : Prop :=
    (∀ (A : Obj FinitePointed.{u}) x, vertex A x →
      x ≫ Φ = SSet.const (ComposableArrows.mk₀ (total A))) ∧
    ∀ (A D : Obj FinitePointed.{u}) (f : Mor A D) e, arrow f e →
      ∃ g : total A ⟶ total D, e ≫ Φ = nerveEdge g ∧
        ∀ (x : idx (total A)) (y : idx (total D)), g.toFun (some x) = some y ↔
          ∃ (i : idx A.1) (j : idx D.1) (h : f.1.toFun (some i) = some j)
            (a : idx (A.2 i)) (b : idx (D.2 j)), (f.2 i j h).toFun (some a) = some b ∧
            position A i a = x.down.val ∧ position D j b = y.down.val
  let wr {X : SSet.{u}} (p : X ⟶ B) (Y : SSet.{u}) := pullback p (Q Y).hom
  let proj (Φ : (Q B).left ⟶ B) {X Y : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B) : wr p Y ⟶ B :=
    pullback.snd p (Q Y).hom ≫ postcompose r q ≫ Φ
  let marked {X Y : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B) (e : (Δ[1] : SSet.{u}) ⟶ wr p Y) : Prop :=
    inertEdge p (e ≫ pullback.fst _ _) ∧
    let g := e ≫ pullback.snd p (Q Y).hom
    ∀ t : (Δ[1] : SSet.{u}) ⟶ pullback r (g ≫ (Q Y).hom),
      t ≫ pullback.snd _ _ = 𝟙 _ → inertEdge q (t ≫ simplexTranspose r g)
  let natural {X : SSet.{u}} (p : X ⟶ B) :=
    MarkedSSetOver.mk (MarkedSSet.ofEdges X {e | inertEdge p e}) p
  let preoperad (Z : MarkedSSetOver B) : Prop :=
    ∀ e ∈ Z.left.marked, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ Z.hom.hom = nerveEdge f ∧ inert f
  ∀ (Φ : (Q B).left ⟶ B), flatten Φ →
    ∀ (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ B) (q : Y ⟶ B),
      isInfinityOperad X p → isInfinityOperad Y q →
      let k := fst X Y ≫ p
      let repeatY : Over.mk k ⟶ Q Y :=
        (transposeEquiv r k Y).symm (pullback.snd r k ≫ snd X Y)
      let χ : X ⊗ Y ⟶ wr p Y :=
        pullback.lift (fst X Y) repeatY.left (Over.w repeatY).symm
      let target := MarkedSSetOver.mk (MarkedSSet.ofEdges (wr p Y) {e | marked p q e}) (proj Φ p q)
      let source := MarkedSSetOver.mk (MarkedSSet.ofEdges (X ⊗ Y)
        {e | inertEdge p (e ≫ fst X Y) ∧ inertEdge q (e ≫ snd X Y)}) (χ ≫ proj Φ p q)
      preoperad source ∧ preoperad target ∧
        ∃ f : source ⟶ target, f.left.hom = χ ∧
          ∀ (O : SSet.{u}) [O.Quasicategory] (s : O ⟶ B), isInfinityOperad O s →
            simplicialGeometricWeakEquivalences (MarkedSSet.sharpMapOverPrecomp f (natural s))

end HASpec
