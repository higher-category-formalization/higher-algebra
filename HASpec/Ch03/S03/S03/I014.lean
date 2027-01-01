module

public import HASpec.Ch04.S05.S01.I001
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.OriginalHemisphereUniverseLiftCore
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.InitialObjects

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (ClassifiesCocartesianFibration IsCocartesianEdge IsPullbackSquare
  catInfinity evalAtVertex fullSubcategory horn22LeftConeIsoSquare nerveEdge)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.RelativeHomotopyBoundary (uliftSquareIso)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge squareRightEdge
  squareTopEdge)
open LeanFormalizations.Quasicategories (IsPointed)

open scoped Simplicial

universe u

namespace HASpec

open Ch04S05S01 (isInertDecompSquare isInertEdge isInertFinStar isInfinityOperad isNullFinStar
  isOperadMap isSemiInertFinStar)

/-- Higher Algebra, Lemma 3.3.3.14, pp. 391–392. For a coherent ∞-operad `O` and an
`O`-operad family `q : C ⟶ O`, restriction from semi-inert arrows to null arrows is a
categorical fibration from the inert-preserving relative module model to `pAlg`.

We use the coherence criterion of Theorem 3.3.2.2. By Proposition 2.3.1.4, unitality is
expressed by pointedness of the total ∞-category. The unary fiber is Kan and source evaluation
is a flat categorical fibration.

The family is a categorical fibration of generalized ∞-operads. The three conditions on the total
generalized ∞-operad are those of Definition 2.3.2.1. The evaluation maps specify the two dependent
products and their restriction in the relative module model used in Theorem 3.4.3.1.
Each dependent product is restricted to the full subcategory of vertices whose fiber functor
preserves inert edges. The indexing edges are marked when both endpoint evaluations are inert. -/
def operadicModuleRestrictionCategoricalFibration : Prop :=
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
    let s := q ≫ r
    let squareOver {M N M' N' : FinitePointed.{u}}
        (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N')
        (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}) : Prop :=
      squareTopEdge σ = nerveEdge f ∧ squareLeftEdge σ = nerveEdge g ∧
        squareRightEdge σ = nerveEdge h ∧ squareBottomEdge σ = nerveEdge k
    let hasInertLifts : Prop :=
      ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), isInertFinStar f →
        ∀ x : C _⦋0⦌, s.app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
          ∃ (y : C _⦋0⦌) (e : Edge x y),
            s.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f ∧
              IsCocartesianEdge s (SSet.yonedaEquiv.symm e.edge)
    let hasPullbackFibers : Prop :=
      ∀ (M N M' N' : FinitePointed.{u})
        (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N'),
        isInertDecompSquare f g h k →
        ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}, squareOver f g h k σ →
          ∃ χ : (SSet.uliftFunctor.{u + 1, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ catInfinity.{u},
            ClassifiesCocartesianFibration (pullback.snd s σ) χ ∧
              IsPullbackSquare (uliftSquareIso.{u, u + 1}.hom ≫ χ)
    let hasRelativeLimitSquares : Prop :=
      ∀ (M N M' N' : FinitePointed.{u})
        (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N'),
        isInertDecompSquare f g h k →
        ∀ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})
          (σ' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), squareOver f g h k σ → σ' ≫ s = σ →
          IsCocartesianEdge s (squareTopEdge σ') → IsCocartesianEdge s (squareLeftEdge σ') →
          IsCocartesianEdge s (squareRightEdge σ') → IsCocartesianEdge s (squareBottomEdge σ') →
          IsRelativeLimitDiagram s (horn22LeftConeIsoSquare.hom ≫ σ')
    let semiInert (e : (Δ[1] : SSet.{u}) ⟶ O) : Prop :=
      (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ r = nerveEdge f ∧ isSemiInertFinStar f) ∧
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ O, stdSimplex.δ 2 ≫ σ = e →
        isInertEdge r (stdSimplex.δ 0 ≫ σ) →
        (∃ (M N : FinitePointed.{u}) (g : M ⟶ N), (stdSimplex.δ 1 ≫ σ) ≫ r = nerveEdge g ∧
          isInertFinStar g) → isInertEdge r (stdSimplex.δ 1 ≫ σ)
    let Arr := (ihom (Δ[1] : SSet.{u})).obj O
    let K := fullSubcategory Arr fun v ↦
      semiInert ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v))
    let K₀ := fullSubcategory (K : SSet.{u}) fun v ↦
      let e := (functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v).1
      ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ r = nerveEdge f ∧ isNullFinStar f
    let e₀ := K.ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) O
    let e₁ := K.ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) O
    let e0Null := K₀.ι ≫ e₀
    let e1Null := K₀.ι ≫ e₁
    let O₁ := pullback r (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
    let flatSource : Prop :=
      IsCategoricalFibration e₀ ∧
        ∀ σ : (Δ[2] : SSet.{u}) ⟶ O, categoricalEquivalences
          (pullback.map ((horn 2 1).ι ≫ σ) e₀ σ e₀ (horn 2 1).ι (𝟙 _) (𝟙 O)
            (by simp) (by simp))
    let isPushforward (L : SSet.{u}) (a₀ a₁ : L ⟶ O)
        (P : SSet.{u}) (π : P ⟶ O) (ev : pullback π a₀ ⟶ C)
        (hev : ev ≫ q = pullback.snd π a₀ ≫ a₁) : Prop :=
      ∀ (Y : SSet.{u}) (f : Y ⟶ O),
        Function.Bijective
          (fun g : {g : Y ⟶ P // g ≫ π = f} ↦
            (⟨pullback.map f a₀ π a₀ g.1 (𝟙 L) (𝟙 O) (by simpa using g.2.symm) (by simp) ≫ ev, by
                rw [Category.assoc, hev, ← Category.assoc, pullback.lift_snd, Category.comp_id]⟩ :
              {F : pullback f a₀ ⟶ C // F ≫ q = pullback.snd f a₀ ≫ a₁}))
    let fiberPreservesInert (L : SSet.{u}) (a₀ a₁ : L ⟶ O)
        (P : SSet.{u}) (π : P ⟶ O) (ev : pullback π a₀ ⟶ C) (v : P _⦋0⦌) : Prop :=
      let vx : (Δ[0] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm v
      let fibMap : pullback (vx ≫ π) a₀ ⟶ pullback π a₀ :=
        pullback.map (vx ≫ π) a₀ π a₀ vx (𝟙 L) (𝟙 O) (by simp) (by simp)
      ∀ e : (Δ[1] : SSet.{u}) ⟶ pullback (vx ≫ π) a₀,
        isInertEdge r (e ≫ pullback.snd _ _ ≫ a₀) →
        isInertEdge r (e ≫ pullback.snd _ _ ≫ a₁) →
        isInertEdge s (e ≫ fibMap ≫ ev)
    isInfinityOperad O r → (IsPointed O ∧ KanComplex O₁ ∧ flatSource) →
      (hasInertLifts ∧ hasPullbackFibers ∧ hasRelativeLimitSquares) →
      (isOperadMap s r q ∧ IsCategoricalFibration q) →
      ∀ (MMod : SSet.{u}) (πM : MMod ⟶ O) (evM : pullback πM e₀ ⟶ C)
        (hevM : evM ≫ q = pullback.snd πM e₀ ≫ e₁),
        isPushforward (K : SSet.{u}) e₀ e₁ MMod πM evM hevM →
        ∀ (AAlg : SSet.{u}) (πA : AAlg ⟶ O) (evA : pullback πA e0Null ⟶ C)
          (hevA : evA ≫ q = pullback.snd πA e0Null ≫ e1Null),
          isPushforward (K₀ : SSet.{u}) e0Null e1Null AAlg πA evA hevA →
          let ModTilde := fullSubcategory MMod fun v ↦
            fiberPreservesInert (K : SSet.{u}) e₀ e₁ MMod πM evM (HomotopyCategory.objEquiv v)
          let pAlg := fullSubcategory AAlg fun v ↦
            fiberPreservesInert (K₀ : SSet.{u}) e0Null e1Null AAlg πA evA (HomotopyCategory.objEquiv v)
          ∀ (θ : (ModTilde : SSet.{u}) ⟶ (pAlg : SSet.{u}))
            (hθπ : θ ≫ pAlg.ι ≫ πA = ModTilde.ι ≫ πM),
            pullback.map (ModTilde.ι ≫ πM) e0Null πA e0Null (θ ≫ pAlg.ι) (𝟙 _) (𝟙 O)
                (by simpa [Category.assoc] using hθπ.symm) (by simp) ≫ evA =
              pullback.map (ModTilde.ι ≫ πM) e0Null πM e₀ ModTilde.ι K₀.ι (𝟙 O)
                (by simp) (by simp [e0Null]) ≫ evM →
            IsCategoricalFibration θ

end HASpec
