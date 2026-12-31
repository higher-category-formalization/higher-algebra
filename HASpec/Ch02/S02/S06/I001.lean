module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.JoinExtensions
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.SimplicialJoin

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  fullSubcategory nerveEdge overMappingSpace overMappingSpaceHomEquiv
  overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse leftJoinExtensions
  leftJoinExtensionsProjection leftJoinExtensionsSimplexEquiv rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.2.6.1 (September 2017, p. 226), together with the unnumbered
uniqueness claim immediately following it.

Let `p : C ⟶ O` be a coCartesian fibration of ∞-operads, and let `qC : Ct ⟶ C` and `qO : Ot ⟶ O`
be fibrations of ∞-operads. A morphism of ∞-operads `α : Ot ×_O C ⟶ Ct` over `C` exhibits `Ot` as
a norm of `Ct` along `p` (`isNorm`) if for every ∞-operad `O'` and map of ∞-operads `f : O' ⟶ O`,
pullback along `p` and composition with `α` induces a categorical equivalence
`Alg_{O'/O}(Ot) ⟶ Alg_{(O' ×_O C)/C}(Ct)`.

The uniqueness statement asserts that if `(qO₁, α₁)` and `(qO₂, α₂)` both exhibit norms of `Ct`
along `p`, then the space of choices of a map of ∞-operads `e : Ot₁ ⟶ Ot₂` over `O` together with
an equivalence `Φ₂(e) ≃ α₁` in `Alg_{(Ot₁ ×_O C)/C}(Ct)` is a contractible Kan complex, and every
such map `e` is a categorical equivalence `Ot₁ ⟶ Ot₂`. Here the space of choices is formed as the
pullback of `Φ₂ : Alg_{Ot₁/O}(Ot₂) ⟶ Alg_{(Ot₁ ×_O C)/C}(Ct)` along the full subcomplex of the
overcategory `(Alg_{(Ot₁ ×_O C)/C}(Ct))_{/α₁}` spanned by equivalence edges. -/
def operadNorm : Prop :=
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
  ∀ (O C Ct Ot₁ Ot₂ : SSet.{u}) [O.Quasicategory] [C.Quasicategory] [Ct.Quasicategory]
    [Ot₁.Quasicategory] [Ot₂.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O)
    (qC : Ct ⟶ C) (qO₁ : Ot₁ ⟶ O) (qO₂ : Ot₂ ⟶ O) (α₁ : pullback qO₁ p ⟶ Ct)
    (α₂ : pullback qO₂ p ⟶ Ct),
    isInfinityOperad O r → isOperadCocartesianFibration r p →
    isInfinityOperad Ct (qC ≫ p ≫ r) → isOperadFibration (qC ≫ p ≫ r) (p ≫ r) qC →
    isInfinityOperad Ot₁ (qO₁ ≫ r) → isOperadFibration (qO₁ ≫ r) r qO₁ →
    isInfinityOperad Ot₂ (qO₂ ≫ r) → isOperadFibration (qO₂ ≫ r) r qO₂ →
    isNorm r p qC qO₁ α₁ → isNorm r p qC qO₂ α₂ →
      ∀ (hα₂ : α₂ ≫ qC = pullback.snd qO₂ p)
        (Φ₂ : (AlgOver r qO₁ qO₂ : SSet.{u}) ⟶
          (AlgOver (p ≫ r) (pullback.snd qO₁ p) qC : SSet.{u})),
        Φ₂ ≫ (AlgOver (p ≫ r) (pullback.snd qO₁ p) qC).ι =
          (AlgOver r qO₁ qO₂).ι ≫ compFun p qC qO₂ α₂ hα₂ qO₁ →
        ∀ vα₁ : (AlgOver (p ≫ r) (pullback.snd qO₁ p) qC : SSet.{u}) _⦋0⦌,
          map vα₁.1 = α₁ →
          let overα₁ : SSet.{u} := leftJoinExtensions (SSet.const vα₁)
          let equivOverα₁ : overα₁.Subcomplex :=
            fullSubcategory overα₁ fun z ↦
              IsEquivalenceEdge ((simplicialJoinStdIso 0 0).inv ≫
                (leftJoinExtensionsSimplexEquiv (SSet.const vα₁) ⦋0⦌
                  (HomotopyCategory.objEquiv z)).val)
          let choices : SSet.{u} :=
            pullback Φ₂ (equivOverα₁.ι ≫ leftJoinExtensionsProjection (SSet.const vα₁))
          SSet.KanComplex choices ∧
          HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from choices) ∧
          ∀ c : choices _⦋0⦌,
            categoricalEquivalences
              (map ((pullback.fst Φ₂
                (equivOverα₁.ι ≫ leftJoinExtensionsProjection (SSet.const vα₁))).app (op ⦋0⦌) c).1)

end HASpec
