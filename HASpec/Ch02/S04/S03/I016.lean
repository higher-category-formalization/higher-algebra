module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.RelativeColimitBaseChange
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.PointFatJoinComparison
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsRelativeInitial
  fullSubcategory nerveEdge overMappingSpace overMappingSpaceVertexEquiv simplicialLeftCone)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse cylinderToPrefixJoin
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinInl)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.4.3.16 (p. 300). Let `O^⊗` be a unital
generalized ∞-operad (Definition 2.3.2.10, Definition 2.4.3.13, Remark 2.4.3.15)
and let `C^⊗` be a coCartesian ∞-operad (Definition 2.4.3.7). Then the
restriction functor `Alg_O(C) → Fun(O, C)` to the underlying fibers over `⟨1⟩`
is a categorical equivalence.

Following Remark 2.4.3.15, a unital generalized ∞-operad `r : O ⟶ N(Fin∗)` is
characterized via a categorical equivalence over `N(Fin∗)` (preserving inert
edges) to a unital `B`-family of ∞-operads `q : O' ⟶ B × N(Fin∗)` (Definition
2.3.2.10 and Definition 2.4.3.13, where every object of `O'` over `⟨0⟩` is
`q`-initial). -/
def unitalGeneralizedOperadAlgebras : Prop :=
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
  let zero : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 0)
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let coneEdge (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
      (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) :=
    CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (ComposableArrows.mk₀ (Discrete.mk i))) ≫ cylinderToPrefixJoin _
  let isCFamilyOfOperads (B O' : SSet.{u}) [B.Quasicategory] [O'.Quasicategory]
      (q : O' ⟶ B ⊗ FinitePointed.nerve.{u}) : Prop :=
    IsCategoricalFibration q ∧
    (∀ (b : B _⦋0⦌) (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x : O' _⦋0⦌, q.app (op ⦋0⦌) x = (b, ComposableArrows.mk₀ M) →
        ∃ e : (Δ[1] : SSet.{u}) ⟶ O',
          e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
          e ≫ q = CartesianMonoidalCategory.lift (SSet.const b) (nerveEdge f) ∧
          IsCocartesianEdge q e) ∧
    (∀ (b : B _⦋0⦌) (N : FinitePointed.{u})
      (c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ O'),
      (simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫ c ≫ q).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = (b, ComposableArrows.mk₀ N) →
      (∀ i : ULift.{u} (Fin N.arity),
        IsCocartesianEdge q (coneEdge N i ≫ c) ∧
        coneEdge N i ≫ c ≫ q =
          CartesianMonoidalCategory.lift (SSet.const b) (nerveEdge (ρ N i))) →
      IsRelativeLimitDiagram q c) ∧
    (∀ b : B _⦋0⦌,
      let fiberB : SSet.{u} :=
        pullback q (CartesianMonoidalCategory.lift (SSet.const b) (𝟙 FinitePointed.nerve.{u}))
      ∃ (_ : fiberB.Quasicategory), isInfinityOperad fiberB (pullback.snd _ _))
  let isUnitalGeneralizedOperad (O : SSet.{u}) [O.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ (B O' : SSet.{u}) (_ : B.Quasicategory) (_ : O'.Quasicategory)
      (q : O' ⟶ B ⊗ FinitePointed.nerve.{u}),
      isCFamilyOfOperads B O' q ∧
      (∀ x : O' _⦋0⦌, (q ≫ CartesianMonoidalCategory.snd B FinitePointed.nerve.{u}).app
        (op ⦋0⦌) x = zero → IsRelativeInitial q x) ∧
      ∃ e : O ⟶ O',
        isOperadMap r (q ≫ CartesianMonoidalCategory.snd B FinitePointed.nerve.{u}) e ∧
        IsCategoricalEquivalence e
  let isCocartesianOperad (O : SSet.{u}) [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}) : Prop :=
    isInfinityOperad O r ∧
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (X : SSet.{u}) (q : X ⟶ FinitePointed.nerve.{u}),
      IsCoproductOperad C X q ∧
      ∃ F : O ⟶ X, isOperadMap r q F ∧ IsCategoricalEquivalence F
  let Fun {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      SSet.{u} :=
    overMappingSpace (Over.mk s) (Over.mk q)
  let map {P X : SSet.{u}} {s : P ⟶ FinitePointed.nerve.{u}} {q : X ⟶ FinitePointed.nerve.{u}}
      (F : (Fun s q) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk s) (Over.mk q) F).left
  let Alg {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      (Fun s q).Subcomplex :=
    fullSubcategory (Fun s q) fun F ↦ isOperadMap s q (map (HomotopyCategory.objEquiv F))
  ∀ (O C_op : SSet.{u}) [O.Quasicategory] [C_op.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C_op ⟶ FinitePointed.nerve.{u}),
    isUnitalGeneralizedOperad O r → isCocartesianOperad C_op q →
    let O₁ : SSet.{u} := pullback r (SSet.const one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
    let C₁ : SSet.{u} := pullback q (SSet.const one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
    ∃ res : (Alg r q : SSet.{u}) ⟶ (ihom O₁).obj C₁,
      res ≫ (ihom O₁).map (pullback.fst q (SSet.const one)) =
        (Alg r q).ι ≫ pullback.fst _ _ ≫ (pre (pullback.fst r (SSet.const one))).app C_op ∧
      IsCategoricalEquivalence res

end HASpec
