module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open HigherToposTheory (ClassifiesCocartesianFibration IsCocartesianEdge IsPullbackSquare
  IsQuasicategoryLeftAdjoint MarkedSSet MarkedSSetOver SmallQuasicategory SmallSimplicialCategory
  catInfinity catInfinitySimplicial horn22LeftConeIsoSquare nerveEdge simplicialEnrichmentULift
  simplicialNerveFunctor simplicialULiftExpComparison)
open HigherToposTheory.MarkedSSet (flatMapOver ihomSubcomplex sharpMapOver sharpMapOverComp
  sharpMapOverId sharpMapOverUnitEquiv sharpMapOverUnitEquiv_comp sharpMapOverUnitEquiv_id)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsFullyFaithful)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge
  squareRightEdge squareTopEdge)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.3.2.9 (p. 252). Let `OpGen` be the ∞-category of small
generalized ∞-operads (Notation 2.3.2.7), and let `F : OpGen ⟶ catInfinity` be the forgetful
functor sending each generalized ∞-operad `P` to its fiber `P_{⟨0⟩}` over `⟨0⟩`.
(1) For every small ∞-category `C`, the projection `C ⊗ N(Fin∗) ⟶ N(Fin∗)` exhibits
    `C ⊗ N(Fin∗)` as a generalized ∞-operad.
(2) The assignment `C ↦ C ⊗ N(Fin∗)` determines a functor `G : catInfinity ⟶ OpGen`, the
    simplicial nerve of the simplicial functor induced on mapping spaces by `f ↦ f ⊗ₘ 𝟙 N(Fin∗)`.
(3) `G` is a fully faithful right adjoint to `F` (`IsFullyFaithful G ∧ IsQuasicategoryLeftAdjoint F G`).

Both `F` and `G` are uniquely determined on mapping spaces by their compatibility equations with
the inclusions into the ambient exponential simplicial sets. -/
def generalizedOperadRightAdjoint : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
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
  -- (1) Every C × N(Fin∗) is a generalized ∞-operad
  ∃ hProd : ∀ C : SmallQuasicategory.{u},
      ∃ _ : (C.1 ⊗ FinitePointed.nerve.{u}).Quasicategory,
        isGeneralizedInfinityOperad (C.1 ⊗ FinitePointed.nerve.{u})
          (snd C.1 FinitePointed.nerve.{u}),
    let prodOp (C : SmallQuasicategory.{u}) : OpGenΔ :=
      ⟨⟨C.1 ⊗ FinitePointed.nerve.{u}, snd C.1 FinitePointed.nerve.{u}⟩, hProd C⟩
    -- Forgetful functor F : OpGen ⟶ catInfinity sending P to P_{⟨0⟩}
    ∃ (q : ∀ P : GenOperads, (U₀ P).Quasicategory)
      (kF : ∀ P Q : OpGenΔ, (P ⟶[SSet.{u + 1}] Q) ⟶
        ((⟨U₀ P, q P⟩ : SmallQuasicategory.{u}) ⟶[SSet.{u + 1}] ⟨U₀ Q, q Q⟩))
      (hF₁ : ∀ P, eId SSet.{u + 1} P ≫ kF P P = eId SSet.{u + 1} _)
      (hF₂ : ∀ P Q R, eComp SSet.{u + 1} P Q R ≫ kF P R = (kF P Q ⊗ₘ kF Q R) ≫
        eComp SSet.{u + 1} _ _ _)
      -- (2) Functor G : catInfinity ⟶ OpGen sending C to C × N(Fin∗)
      (kG : ∀ C D : catInfinitySimplicial.{u},
        (C ⟶[SSet.{u + 1}] D) ⟶ (prodOp C ⟶[SSet.{u + 1}] prodOp D))
      (hG₁ : ∀ C, eId SSet.{u + 1} C ≫ kG C C = eId SSet.{u + 1} (prodOp C))
      (hG₂ : ∀ C D E, eComp SSet.{u + 1} C D E ≫ kG C E = (kG C D ⊗ₘ kG D E) ≫
        eComp SSet.{u + 1} (prodOp C) (prodOp D) (prodOp E)),
      (∀ P Q : GenOperads, kF P Q ≫ catInfinity.homInclusion ⟨U₀ P, q P⟩ ⟨U₀ Q, q Q⟩ ≫
          (ihom (L.obj (U₀ P))).map (L.map (j₀ Q)) =
        L.map (inc P Q) ≫ simplicialULiftExpComparison.{u, u + 1} P.1.1 Q.1.1 ≫
          (pre (L.map (j₀ P))).app (L.obj Q.1.1)) ∧
      (∀ C D : SmallQuasicategory.{u},
        kG C D ≫ L.map (inc (prodOp C) (prodOp D)) ≫
            simplicialULiftExpComparison.{u, u + 1}
              (C.1 ⊗ FinitePointed.nerve.{u}) (D.1 ⊗ FinitePointed.nerve.{u}) ≫
            (ihom (L.obj (C.1 ⊗ FinitePointed.nerve.{u}))).map
              (L.map (fst D.1 FinitePointed.nerve.{u})) =
          catInfinity.homInclusion C D ≫
            (pre (L.map (fst C.1 FinitePointed.nerve.{u}))).app (L.obj D.1)) ∧
      let F : OpGen ⟶ catInfinity.{u} := simplicialNerveFunctor.map
        (⟨fun P ↦ ⟨U₀ P, q P⟩, kF, hF₁, hF₂⟩ : OpGenΔ ⟶ catInfinitySimplicial.{u})
      let G : catInfinity.{u} ⟶ OpGen := simplicialNerveFunctor.map
        (⟨prodOp, kG, hG₁, hG₂⟩ : catInfinitySimplicial.{u} ⟶ OpGenΔ)
      -- (3) G is a fully faithful right adjoint to F
      IsFullyFaithful G ∧ IsQuasicategoryLeftAdjoint F G

end HASpec
