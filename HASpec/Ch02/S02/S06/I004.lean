module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.2.6.4 (September 2017, p. 226).

Let `p : C ⟶ O` be a coCartesian fibration of ∞-operads, let `qC : Ct ⟶ C` and `qO : Ot ⟶ O` be
fibrations of ∞-operads, and let `α : Ot ×_O C ⟶ Ct` exhibit `Ot` as a norm of `Ct` along `p`.
Then for every object `X` of the underlying ∞-category of `O` (i.e., lying over `⟨1⟩`), the
induced map `α_X : Ot_X × C_X ⟶ Ct_X` over `C_X` induces a categorical equivalence
`θ : Ot_X ⟶ Fun_{C_X}(C_X, Ct_X)`. -/
def operadNormFiber : Prop :=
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
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (Fun α p).Subcomplex :=
    fullSubcategory (Fun α p) fun F ↦
      isOperadMap (α ≫ r) (p ≫ r) (map (HomotopyCategory.objEquiv F))
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let compFun {O C Ct Ot O' : SSet.{u}} (p : C ⟶ O) (qC : Ct ⟶ C) (qO : Ot ⟶ O)
      (α : pullback qO p ⟶ Ct) (hα : α ≫ qC = pullback.snd qO p) (f : O' ⟶ O) :
      Fun f qO ⟶ Fun (pullback.snd f p) qC :=
    let ev := overMappingSpaceHomEquiv (Over.mk f) (Over.mk qO) (Fun f qO) (𝟙 _)
    let toPb : pullback f p ⊗ Fun f qO ⟶ pullback qO p :=
      pullback.lift ((pullback.fst f p ▷ Fun f qO) ≫ ev.val)
        (fst (pullback f p) (Fun f qO) ≫ pullback.snd f p) (by
          have hev : ev.val ≫ qO = fst O' (Fun f qO) ≫ f := ev.property
          rw [Category.assoc, hev, ← Category.assoc,
            CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, Category.assoc,
            pullback.condition])
    (overMappingSpaceHomEquiv (Over.mk (pullback.snd f p)) (Over.mk qC) (Fun f qO)).symm
      ⟨toPb ≫ α, by
        dsimp only [Over.mk_left, Over.mk_hom]
        rw [Category.assoc, hα, pullback.lift_snd]⟩
  let isNorm {O C Ct Ot : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O) (qC : Ct ⟶ C)
      (qO : Ot ⟶ O) (α : pullback qO p ⟶ Ct) : Prop :=
    ∃ hα : α ≫ qC = pullback.snd qO p,
      isOperadMap (pullback.snd qO p ≫ p ≫ r) (qC ≫ p ≫ r) α ∧
      ∀ (O' : SSet.{u}) [O'.Quasicategory] (f : O' ⟶ O),
        isInfinityOperad O' (f ≫ r) → isOperadMap (f ≫ r) r f →
        ∃ Φ : (AlgOver r f qO : SSet.{u}) ⟶ (AlgOver (p ≫ r) (pullback.snd f p) qC : SSet.{u}),
          Φ ≫ (AlgOver (p ≫ r) (pullback.snd f p) qC).ι =
            (AlgOver r f qO).ι ≫ compFun p qC qO α hα f ∧
          categoricalEquivalences Φ
  ∀ (O C Ct Ot : SSet.{u}) [O.Quasicategory] [C.Quasicategory] [Ct.Quasicategory]
    [Ot.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O) (qC : Ct ⟶ C) (qO : Ot ⟶ O)
    (α : pullback qO p ⟶ Ct),
    isInfinityOperad O r → isOperadCocartesianFibration r p →
    isInfinityOperad Ct (qC ≫ p ≫ r) → isOperadFibration (qC ≫ p ≫ r) (p ≫ r) qC →
    isInfinityOperad Ot (qO ≫ r) → isOperadFibration (qO ≫ r) r qO →
    isNorm r p qC qO α →
      ∀ (hα : α ≫ qC = pullback.snd qO p) (X : O _⦋0⦌),
        r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        let CX : SSet.{u} := fiber p X
        let OtX : SSet.{u} := fiber qO X
        let CtX : SSet.{u} := fiber (qC ≫ p) X
        let qCX : CtX ⟶ CX :=
          pullback.lift (pullback.fst (qC ≫ p) _ ≫ qC) (pullback.snd (qC ≫ p) _) (by
            rw [Category.assoc, pullback.condition])
        let toPbX : OtX ⊗ CX ⟶ pullback qO p :=
          pullback.lift (fst OtX CX ≫ pullback.fst qO _) (snd OtX CX ≫ pullback.fst p _) (by
            rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition,
              ← Category.assoc, ← Category.assoc,
              stdSimplex.isTerminalObj₀.hom_ext (fst OtX CX ≫ pullback.snd qO _)
                (snd OtX CX ≫ pullback.snd p _)])
        let αX : OtX ⊗ CX ⟶ CtX :=
          pullback.lift (toPbX ≫ α) (snd OtX CX ≫ pullback.snd p _) (by
            dsimp only [toPbX]
            rw [Category.assoc, ← Category.assoc α qC p, hα, ← Category.assoc,
              pullback.lift_snd, Category.assoc, pullback.condition, ← Category.assoc])
        let θ : OtX ⟶ Fun (𝟙 CX) qCX :=
          (overMappingSpaceHomEquiv (Over.mk (𝟙 CX)) (Over.mk qCX) OtX).symm
            ⟨(β_ CX OtX).hom ≫ αX, by
              dsimp only [Over.mk_left, Over.mk_hom, qCX, αX, toPbX]
              apply pullback.hom_ext
              · rw [Category.assoc, Category.assoc, pullback.lift_fst,
                  ← Category.assoc (pullback.lift _ _ _), pullback.lift_fst, Category.assoc, hα,
                  pullback.lift_snd, ← Category.assoc,
                  CartesianMonoidalCategory.braiding_hom_snd, Category.comp_id]
              · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
                  ← Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, Category.comp_id]⟩
        categoricalEquivalences θ

end HASpec
