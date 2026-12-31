module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory EnrichedCategory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsQuasicategoryLeftAdjoint
  IsWeaklyContractible MarkedSSet MarkedSSetOver fullSubcategory
  horn22LeftConeIsoSquare nerveEdge overMappingSpace overMappingSpaceHomEquiv
  overMappingSpaceVertexEquiv simplicialNerveVertexEquiv simplicialOvercategory
  simplicialOvercategoryProjection)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.MarkedSSet (sharpMapOver sharpMapOverComp sharpMapOverId
  sharpMapOverUnitEquiv sharpMapOverUnitEquiv_comp sharpMapOverUnitEquiv_id)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge squareRightEdge
  squareTopEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinInr)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Theorem 2.3.4.4 (September 2017, p. 275). Let `Op_∞^{gn}` denote the ∞-category
of small generalized ∞-operads (Notation 2.3.2.7), let `Op_∞ ⊆ Op_∞^{gn}` denote the full
subcategory spanned by the ∞-operads, and let `Op_∞^{gn,rd} ⊆ Op_∞^{gn}` denote the full
subcategory spanned by the reduced generalized ∞-operads (Definition 2.3.4.2). Then the assembly
functor `Assem : Op_∞^{gn} ⟶ Op_∞` (left adjoint to the inclusion `Op_∞ ⊆ Op_∞^{gn}`, Remark
2.3.3.3) exists and induces a categorical equivalence from `Op_∞^{gn,rd}` to the full subcategory
of `Op_∞` spanned by those unital ∞-operads `O⊗` whose underlying ∞-category `O` is a Kan complex.

Note on the printed text: the statement of Theorem 2.3.4.4 on p. 275 contains the slip "such that
the underlying Kan complex of `O` is a Kan complex", while the immediately following sentence, the
introduction to §2.3.4 (p. 274), and the first sentence of the proof of Theorem 2.3.4.4 (p. 275)
all state the intended condition "such that `O` is a Kan complex" (i.e., the underlying ∞-category
`O = O⊗_{⟨1⟩}` is a Kan complex). We formalize the intended condition.

`OpGn` is built directly as the simplicial nerve `SimplicialNerve GenOperads` of the fibrant
simplicial category of small generalized ∞-operads `O^{⊗,♮}` (in universe `u`) with hom simplicial
sets `sharpMapOver` from the simplicial category of ∞-preoperads (Remark 2.1.4.4, Remark 2.3.2.4,
Notation 2.3.2.7). `OpInf`, `OpGnRd`, and `OpUnitalKan` are the respective full subcategories. -/
def assemblyReducedEquivalence : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let zero : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 0)
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let mapOver {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
      (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
      (rightMappingSpace x y).Subcomplex :=
    { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
        p.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)).edge =
          ComposableArrows.mk₁ f}
      map g s hs v := by simpa using hs (v ≫ g.unop) }
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver p x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver p x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver p x (z i) (f ≫ ρ N i)).ι =
          (mapOver p x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let c1 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let c2 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let c3 : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    c1 ∧ c2 ∧ c3
  let isInertPushoutSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ (M N M' N' : FinitePointed.{u}) (a : M ⟶ N) (b : M ⟶ M') (c : N ⟶ N') (d : M' ⟶ N'),
      a ≫ c = b ≫ d ∧ inert a ∧ inert b ∧ inert c ∧ inert d ∧
      squareTopEdge σ = nerveEdge a ∧ squareLeftEdge σ = nerveEdge b ∧
      squareRightEdge σ = nerveEdge c ∧ squareBottomEdge σ = nerveEdge d ∧
      (∀ x : ULift.{u} (Fin M.arity), a.toFun (some x) ≠ none ∨ b.toFun (some x) ≠ none) ∧
      ∀ x : ULift.{u} (Fin M.arity), a.toFun (some x) ≠ none → b.toFun (some x) ≠ none →
        (a ≫ c).toFun (some x) ≠ none
  let K : SSet.{u} := (horn 2 (2 : Fin 3) : SSet.{u})
  let incK : K ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ horn22LeftConeIsoSquare.hom
  let isGeneralizedInfinityOperad (X : SSet.{u}) [X.Quasicategory]
      (q : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let g1 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x : X _⦋0⦌, q.app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
        ∃ (y : X _⦋0⦌) (e : Edge x y), q.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f ∧
          IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)
    let g2 : Prop := ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u},
      isInertPushoutSquare σ →
        let sqSpace := overMappingSpace (Over.mk σ) (Over.mk q)
        let kSpace := overMappingSpace (Over.mk (incK ≫ σ)) (Over.mk q)
        let sqCocart : sqSpace.Subcomplex := fullSubcategory sqSpace fun F ↦
          ∀ e : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1],
            IsCocartesianEdge q
              (e ≫ (overMappingSpaceVertexEquiv (Over.mk σ) (Over.mk q)
                (HomotopyCategory.objEquiv F)).left)
        let kCocart : kSpace.Subcomplex := fullSubcategory kSpace fun F ↦
          ∀ e : (Δ[1] : SSet.{u}) ⟶ K,
            IsCocartesianEdge q
              (e ≫ (overMappingSpaceVertexEquiv (Over.mk (incK ≫ σ)) (Over.mk q)
                (HomotopyCategory.objEquiv F)).left)
        let resAll : sqSpace ⟶ kSpace :=
          (overMappingSpaceHomEquiv (Over.mk (incK ≫ σ)) (Over.mk q) sqSpace).symm
            ⟨incK ▷ sqSpace ≫ (overMappingSpaceHomEquiv (Over.mk σ) (Over.mk q) sqSpace (𝟙 _)).val,
              by
                rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property,
                  ← Category.assoc]
                simp [CartesianMonoidalCategory.whiskerRight_fst]⟩
        ∃ res : (sqCocart : SSet.{u}) ⟶ (kCocart : SSet.{u}),
          res ≫ kCocart.ι = sqCocart.ι ≫ resAll ∧ categoricalEquivalences res
    let g3 : Prop := ∀ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})
      (σbar : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X),
      isInertPushoutSquare σ → σbar ≫ q = σ →
        (∀ e : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1], IsCocartesianEdge q (e ≫ σbar)) →
          IsRelativeLimitDiagram q (horn22LeftConeIsoSquare.hom ≫ σbar)
    g1 ∧ g2 ∧ g3
  let inertEdge {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ q = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge q e
  let isUnital (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∀ (s x : X _⦋0⦌), p.app (op ⦋0⦌) s = zero → p.app (op ⦋0⦌) x = one →
      IsWeaklyContractible (mapOver p s x (β (FinitePointed.obj 0)) : SSet.{u})
  let isReducedOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    isUnital X p ∧ (fiber p one).KanComplex ∧ IsWeaklyContractible (fiber p one)
  let isReducedGeneralized (X : SSet.{u}) [X.Quasicategory]
      (q : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    (fiber q zero).KanComplex ∧
    ∀ X₀ : X _⦋0⦌, q.app (op ⦋0⦌) X₀ = zero →
      let OX : SSet.{u} := simplicialOvercategory (SSet.const X₀ : (Δ[0] : SSet.{u}) ⟶ X)
      let qX : OX ⟶ FinitePointed.nerve.{u} := simplicialOvercategoryProjection _ ≫ q
      ∃ _ : OX.Quasicategory, isReducedOperad OX qX
  let GenOperads : Type (u + 1) :=
    {P : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u} //
      ∃ _ : P.1.Quasicategory, isGeneralizedInfinityOperad P.1 P.2}
  let natural (P : GenOperads) : MarkedSSetOver FinitePointed.nerve.{u} :=
    MarkedSSetOver.mk (MarkedSSet.ofEdges P.1.1 {e | inertEdge P.1.2 e}) P.1.2
  letI : Category.{u} GenOperads :=
    { Hom := fun P Q ↦ natural P ⟶ natural Q
      id := fun P ↦ 𝟙 (natural P)
      comp := fun f g ↦ f ≫ g }
  letI : EnrichedOrdinaryCategory SSet.{u} GenOperads :=
    { Hom := fun P Q ↦ sharpMapOver (natural P) (natural Q)
      id := fun P ↦ sharpMapOverId (natural P)
      comp := fun P Q R ↦ sharpMapOverComp (natural P) (natural Q) (natural R)
      id_comp := fun P Q ↦ e_id_comp SSet.{u} (natural P) (natural Q)
      comp_id := fun P Q ↦ e_comp_id SSet.{u} (natural P) (natural Q)
      assoc := fun W X Y Z ↦ e_assoc SSet.{u} (natural W) (natural X) (natural Y) (natural Z)
      homEquiv := fun {P Q} ↦ sharpMapOverUnitEquiv (natural P) (natural Q)
      homEquiv_id := fun P ↦ sharpMapOverUnitEquiv_id (natural P)
      homEquiv_comp := fun f g ↦ sharpMapOverUnitEquiv_comp f g }
  let OpGn : SSet.{u + 1} := SimplicialNerve GenOperads
  let toGen (v : OpGn.HomotopyCategory) : GenOperads :=
    simplicialNerveVertexEquiv GenOperads (HomotopyCategory.objEquiv v)
  let OpInf : OpGn.Subcomplex :=
    fullSubcategory OpGn fun v ↦
      letI : (toGen v).1.1.Quasicategory := (toGen v).2.1
      isInfinityOperad (toGen v).1.1 (toGen v).1.2
  let OpGnRd : OpGn.Subcomplex :=
    fullSubcategory OpGn fun v ↦
      letI : (toGen v).1.1.Quasicategory := (toGen v).2.1
      isReducedGeneralized (toGen v).1.1 (toGen v).1.2
  let OpUnitalKan : (OpInf : SSet.{u + 1}).Subcomplex :=
    fullSubcategory (OpInf : SSet.{u + 1}) fun v ↦
      let P : GenOperads :=
        simplicialNerveVertexEquiv GenOperads
          (OpInf.ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv v))
      letI : P.1.1.Quasicategory := P.2.1
      isUnital P.1.1 P.1.2 ∧ (fiber P.1.2 one).KanComplex
  (∃ Assem : OpGn ⟶ OpInf, IsQuasicategoryLeftAdjoint Assem OpInf.ι) ∧
  ∀ Assem : OpGn ⟶ OpInf, IsQuasicategoryLeftAdjoint Assem OpInf.ι →
    ∃ F : (OpGnRd : SSet.{u + 1}) ⟶ (OpUnitalKan : SSet.{u + 1}),
      F ≫ OpUnitalKan.ι = OpGnRd.ι ≫ Assem ∧ categoricalEquivalences F

end HASpec
