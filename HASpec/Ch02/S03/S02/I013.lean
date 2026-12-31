module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open HigherToposTheory (AreHomotopic ClassifiesCocartesianFibration CoherentNerveEdge
  IsCocartesianEdge IsEquivalenceEdge IsPullbackSquare MarkedSSet MarkedSSetOver
  SmallQuasicategory SmallSimplicialCategory catInfinity catInfinitySimplicial
  coherentNerveEdgeEquiv coherentNerveVertexEquiv fullSubcategory horn22LeftConeIsoSquare
  nerveEdge simplicialEnrichmentULift simplicialLeftCone simplicialLeftConeFunctor
  simplicialLeftConePoint simplicialNerveFunctor simplicialOvercategory
  simplicialOvercategoryProjection simplicialOvercategoryVertexEquiv
  simplicialULiftExpComparison)
open HigherToposTheory.MarkedSSet (flatMapOver ihomSubcomplex sharpMapOver sharpMapOverComp
  sharpMapOverId sharpMapOverUnitEquiv sharpMapOverUnitEquiv_comp sharpMapOverUnitEquiv_id)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge
  squareRightEdge squareTopEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 2.3.2.13 (p. 254). Let `C` be a small ∞-category. Then the
∞-categorical fiber product `OpGen ×_{catInfinity} {C}` of the forgetful functor
`F : OpGen ⟶ catInfinity` (`P ↦ P_{⟨0⟩}`) over `C` is categorically equivalent (compatibly with
the forgetful projections to `OpGen`) to the full subcategory of `(OpGen)_{/ C × N(Fin∗)}`
spanned by those maps `O ⟶ C × N(Fin∗)` which exhibit `O` as a `C`-family of ∞-operads
(Definition 2.3.2.10).

Following the proof in HA p. 254, the ∞-categorical fiber product `OpGen ×_{catInfinity} {C}` is
modeled by the full subcategory `HomotopyFiber` of `OpGen ×_{catInfinity} (catInfinity)_{/ C}`
spanned by pairs `(P, α : F(P) ⟶ C)` where `α` is an equivalence in `catInfinity`. -/
def generalizedOperadFiberFamilies : Prop :=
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
  let isInertPushoutSquare {M N M' N' : FinitePointed.{u}}
      (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N') : Prop :=
    f ≫ h = g ≫ k ∧ inert f ∧ inert g ∧ inert h ∧ inert k ∧
      ∀ x : ULift.{u} (Fin M.arity),
        (f.toFun (some x) ≠ none ∨ g.toFun (some x) ≠ none) ∧
        (f.toFun (some x) ≠ none → g.toFun (some x) ≠ none → (f ≫ h).toFun (some x) ≠ none)
  let uliftSquareIso : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun p ↦ ULift.up (ULift.up p.1.down, ULift.up p.2.down)
        invFun := fun p ↦ (ULift.up p.down.1.down, ULift.up p.down.2.down)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (by intros; rfl)
  let uliftSquare := uliftSquareIso.hom
  let isGeneralizedInfinityOperad (X : SSet.{u}) [X.Quasicategory]
      (q : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      q.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      q.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)
    let isSquareOf {M N M' N' : FinitePointed.{u}}
        (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N')
        (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}) : Prop :=
      squareTopEdge σ = nerveEdge f ∧ squareLeftEdge σ = nerveEdge g ∧
        squareRightEdge σ = nerveEdge h ∧ squareBottomEdge σ = nerveEdge k
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N M' N' : FinitePointed.{u})
        (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N'),
        isInertPushoutSquare f g h k →
        ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u},
          isSquareOf f g h k σ →
          ∃ χ : (SSet.uliftFunctor.{u + 1, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ catInfinity.{u},
            ClassifiesCocartesianFibration (pullback.snd q σ) χ ∧
            IsPullbackSquare (uliftSquare ≫ χ)
    let three : Prop := ∀ (M N M' N' : FinitePointed.{u})
        (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N'),
        isInertPushoutSquare f g h k →
        ∀ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})
          (σ' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X),
          isSquareOf f g h k σ → σ' ≫ q = σ →
          IsCocartesianEdge q (squareTopEdge σ') → IsCocartesianEdge q (squareLeftEdge σ') →
          IsCocartesianEdge q (squareRightEdge σ') → IsCocartesianEdge q (squareBottomEdge σ') →
          IsRelativeLimitDiagram q (horn22LeftConeIsoSquare.hom ≫ σ')
    one ∧ two ∧ three
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isFamilyInertEdge {C O : SSet.{u}} (p : O ⟶ C ⊗ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ O) : Prop :=
    IsCocartesianEdge p e ∧
      (∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        e ≫ p ≫ snd C FinitePointed.nerve.{u} = nerveEdge f ∧ inert f) ∧
      IsEquivalenceEdge (e ≫ p ≫ fst C FinitePointed.nerve.{u})
  let isFamilyOfOperads (C : SSet.{u}) [C.Quasicategory] {O : SSet.{u}}
      (p : O ⟶ C ⊗ FinitePointed.nerve.{u}) : Prop :=
    let condA : Prop := ∀ (c₀ : C _⦋0⦌) (M N : FinitePointed.{u}) (α : M ⟶ N), inert α →
      ∀ x : O _⦋0⦌,
        (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = c₀ →
        (p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
        ∃ e : (Δ[1] : SSet.{u}) ⟶ O,
          stdSimplex.δ 1 ≫ e = SSet.const x ∧
          e ≫ p ≫ fst C FinitePointed.nerve.{u} = SSet.const c₀ ∧
          e ≫ p ≫ snd C FinitePointed.nerve.{u} = nerveEdge α ∧
          IsCocartesianEdge p e
    let condB : Prop := ∀ (c₀ : C _⦋0⦌) (N : FinitePointed.{u}) (x : O _⦋0⦌)
        (f : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ O)),
      (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = c₀ →
      (p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
      (∀ i, stdSimplex.δ 1 ≫ f i = SSet.const x ∧
        f i ≫ p ≫ fst C FinitePointed.nerve.{u} = SSet.const c₀ ∧
        f i ≫ p ≫ snd C FinitePointed.nerve.{u} = nerveEdge (ρ N i) ∧
        isFamilyInertEdge p (f i)) →
      let I : SSet.{u} := nerve (Discrete (ULift.{u} (Fin N.arity)))
      let leg (i : ULift.{u} (Fin N.arity)) : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone I :=
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialLeftConeFunctor.map (SSet.const (ComposableArrows.mk₀ (Discrete.mk i)))
      let isCone (c : simplicialLeftCone I ⟶ O) : Prop :=
        simplicialLeftConePoint.app I ≫ c = SSet.const x ∧ ∀ i, leg i ≫ c = f i
      (∃! c, isCone c) ∧ ∀ c, isCone c → IsRelativeLimitDiagram p c
    let condC : Prop := ∀ c₀ : C _⦋0⦌,
      let fiberC : SSet.{u} :=
        pullback (p ≫ fst C FinitePointed.nerve.{u}) (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)
      let fiberMap : fiberC ⟶ FinitePointed.nerve.{u} :=
        pullback.fst _ _ ≫ p ≫ snd C FinitePointed.nerve.{u}
      ∃ _ : fiberC.Quasicategory, isInfinityOperad fiberC fiberMap
    IsCategoricalFibration p ∧ condA ∧ condB ∧ condC
  let isPreoperad : ObjectProperty (MarkedSSetOver FinitePointed.nerve.{u}) := fun X ↦
    ∀ e ∈ X.left.marked, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ X.hom.hom = nerveEdge f ∧ inert f
  let POp := isPreoperad.FullSubcategory
  let natural (X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u}) : POp :=
    ⟨MarkedSSetOver.mk (MarkedSSet.ofEdges X {e | inertEdge p e}) p, by
      rintro _ (h | ⟨x, rfl⟩)
      · exact h.1
      · exact ⟨(p.app _ x).obj 0, (p.app _ x).obj 0, 𝟙 _, (SSet.const_comp x p).trans
          ((Equiv.eq_symm_apply _).2 (ComposableArrows.ext₁ rfl rfl
            (((p.app _ x).map_id 0).trans (Category.comp_id _).symm))),
          fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩⟩⟩
  letI : EnrichedOrdinaryCategory SSet.{u} POp :=
    { Hom := fun X Y ↦ sharpMapOver X.obj Y.obj
      id := fun X ↦ sharpMapOverId X.obj
      comp := fun X Y Z ↦ sharpMapOverComp X.obj Y.obj Z.obj
      id_comp := fun X Y ↦ e_id_comp SSet.{u} X.obj Y.obj
      comp_id := fun X Y ↦ e_comp_id SSet.{u} X.obj Y.obj
      assoc := fun W X Y Z ↦ e_assoc SSet.{u} W.obj X.obj Y.obj Z.obj
      homEquiv := fun {X Y} ↦
        isPreoperad.fullyFaithfulι.homEquiv.trans (sharpMapOverUnitEquiv X.obj Y.obj)
      homEquiv_id := fun X ↦ sharpMapOverUnitEquiv_id X.obj
      homEquiv_comp := fun f g ↦ sharpMapOverUnitEquiv_comp f.hom g.hom }
  let GenOperads : Type (u + 1) :=
    {P : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u} //
      ∃ _ : P.1.Quasicategory, isGeneralizedInfinityOperad P.1 P.2}
  letI (P : GenOperads) : P.1.1.Quasicategory := P.2.choose
  let nat (P : GenOperads) : POp := natural P.1.1 P.1.2
  letI : EnrichedCategory SSet.{u} GenOperads :=
    { Hom := fun P Q ↦ nat P ⟶[SSet.{u}] nat Q
      id := fun P ↦ eId SSet.{u} (nat P)
      comp := fun P Q R ↦ eComp SSet.{u} (nat P) (nat Q) (nat R)
      id_comp := fun P Q ↦ e_id_comp SSet.{u} (nat P) (nat Q)
      comp_id := fun P Q ↦ e_comp_id SSet.{u} (nat P) (nat Q)
      assoc := fun P Q R S ↦ e_assoc SSet.{u} (nat P) (nat Q) (nat R) (nat S) }
  let OpGenΔ : SmallSimplicialCategory.{u + 1} := simplicialEnrichmentULift.{u, u + 1} GenOperads
  let OpGen : SSet.{u + 1} := simplicialNerveFunctor.obj OpGenΔ
  let L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}
  let inc (P Q : GenOperads) : (P ⟶[SSet.{u}] Q) ⟶ (ihom P.1.1).obj Q.1.1 :=
    (sharpMapOver (nat P).obj (nat Q).obj).ι ≫ (flatMapOver (nat P).obj (nat Q).obj).ι ≫
      (ihomSubcomplex (nat P).obj.left (nat Q).obj.left).ι
  let U₀ (P : GenOperads) : SSet.{u} :=
    pullback P.1.2 (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
  let j₀ (P : GenOperads) : U₀ P ⟶ P.1.1 := pullback.fst _ _
  letI (C : SmallQuasicategory.{u}) : C.1.Quasicategory := C.2
  ∃ hProd : ∀ C : SmallQuasicategory.{u},
      ∃ _ : (C.1 ⊗ FinitePointed.nerve.{u}).Quasicategory,
        isGeneralizedInfinityOperad (C.1 ⊗ FinitePointed.nerve.{u})
          (snd C.1 FinitePointed.nerve.{u}),
    let prodOp (C : SmallQuasicategory.{u}) : GenOperads :=
      ⟨⟨C.1 ⊗ FinitePointed.nerve.{u}, snd C.1 FinitePointed.nerve.{u}⟩, hProd C⟩
    ∃ (q : ∀ P : GenOperads, (U₀ P).Quasicategory)
      (kF : ∀ P Q : OpGenΔ, (P ⟶[SSet.{u + 1}] Q) ⟶
        ((⟨U₀ P, q P⟩ : SmallQuasicategory.{u}) ⟶[SSet.{u + 1}] ⟨U₀ Q, q Q⟩))
      (hF₁ : ∀ P, eId SSet.{u + 1} P ≫ kF P P = eId SSet.{u + 1} _)
      (hF₂ : ∀ P Q R, eComp SSet.{u + 1} P Q R ≫ kF P R = (kF P Q ⊗ₘ kF Q R) ≫
        eComp SSet.{u + 1} _ _ _),
      (∀ P Q : GenOperads, kF P Q ≫ catInfinity.homInclusion ⟨U₀ P, q P⟩ ⟨U₀ Q, q Q⟩ ≫
          (ihom (L.obj (U₀ P))).map (L.map (j₀ Q)) =
        L.map (inc P Q) ≫ simplicialULiftExpComparison.{u, u + 1} P.1.1 Q.1.1 ≫
          (pre (L.map (j₀ P))).app (L.obj Q.1.1)) ∧
      let F : OpGen ⟶ catInfinity.{u} := simplicialNerveFunctor.map
        (⟨fun P ↦ ⟨U₀ P, q P⟩, kF, hF₁, hF₂⟩ : OpGenΔ ⟶ catInfinitySimplicial.{u})
      ∀ C : SmallQuasicategory.{u},
        let cVert : catInfinity.{u} _⦋0⦌ := catInfinity.vertexEquiv.symm C
        let prodVert : OpGen _⦋0⦌ := (coherentNerveVertexEquiv OpGenΔ).symm (prodOp C)
        let OverC : SSet.{u + 1} :=
          simplicialOvercategory (SSet.const cVert : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u})
        let Base : SSet.{u + 1} :=
          pullback F (simplicialOvercategoryProjection
            (SSet.const cVert : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}))
        let HomotopyFiber : Base.Subcomplex :=
          HigherToposTheory.fullSubcategory Base fun x ↦
            let y : OverC _⦋0⦌ :=
              (pullback.snd F (simplicialOvercategoryProjection
                (SSet.const cVert : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}))).app (op ⦋0⦌)
                (HomotopyCategory.objEquiv x)
            IsEquivalenceEdge ((simplicialJoinStdIso 0 0).inv ≫
              (simplicialOvercategoryVertexEquiv
                (SSet.const cVert : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u}) y).val)
        let SliceOp : SSet.{u + 1} :=
          simplicialOvercategory (SSet.const prodVert : (Δ[0] : SSet.{u + 1}) ⟶ OpGen)
        let FamSub : SliceOp.Subcomplex :=
          HigherToposTheory.fullSubcategory SliceOp fun x ↦
            let v : SliceOp _⦋0⦌ := HomotopyCategory.objEquiv x
            ∃ (P : GenOperads) (e : CoherentNerveEdge (C := OpGenΔ) P (prodOp C)),
              e.val = (simplicialJoinStdIso 0 0).inv ≫
                (simplicialOvercategoryVertexEquiv
                  (SSet.const prodVert : (Δ[0] : SSet.{u + 1}) ⟶ OpGen) v).val ∧
              let φ : nat P ⟶ nat (prodOp C) :=
                (EnrichedOrdinaryCategory.homEquiv (V := SSet.{u})).symm
                  ((SSet.unitHomEquiv (nat P ⟶[SSet.{u}] nat (prodOp C))).symm
                    (coherentNerveEdgeEquiv (C := OpGenΔ) P (prodOp C) e).down)
              isFamilyOfOperads C.1 φ.hom.left.hom
        let π₁ : (HomotopyFiber : SSet.{u + 1}) ⟶ OpGen := HomotopyFiber.ι ≫ pullback.fst _ _
        let π₂ : (FamSub : SSet.{u + 1}) ⟶ OpGen :=
          FamSub.ι ≫ simplicialOvercategoryProjection
            (SSet.const prodVert : (Δ[0] : SSet.{u + 1}) ⟶ OpGen)
        ∃ Φ : (FamSub : SSet.{u + 1}) ⟶ (HomotopyFiber : SSet.{u + 1}),
          IsCategoricalEquivalence Φ ∧ AreHomotopic (Φ ≫ π₁) π₂

end HASpec
