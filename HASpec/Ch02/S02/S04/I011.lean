module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsQuasicategoryLeftAdjoint fullSubcategory)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 2.2.4.11 (p. 213). Let `p : C ⟶ D` be a coCartesian fibration of
∞-categories, and let `C' = fullSubcategory C P` be a full subcategory of `C` satisfying:
* (i) For each object `d` of `D`, the inclusion `fiber' d ⊆ fiber d` of the fiber of `C'` into the
  fiber of `C` admits a left adjoint `L d`.
* (ii) For every edge `g : Edge d d'` in `D` and every fiber transport `F : fiber d ⟶ fiber d'`
  induced by `p` along `g`, `F` carries `L d`-equivalences to `L d'`-equivalences (edges mapped to
  equivalences by `L d` go to edges mapped to equivalences by `L d'`).

Then:
* (1) The restriction `p' = C'.ι ≫ p : C' ⟶ D` is a coCartesian fibration.
* (2) Let `f : Δ¹ ⟶ C'` be an edge lying over `g : Edge d d'`, let `c` be its source in `fiber d`,
  and let `H : fiber d × Δ¹ ⟶ C` witness a `p`-coCartesian transport `F : fiber d ⟶ fiber d'`
  along `g`. There exists an induced morphism `α : Δ¹ ⟶ fiber d'` factoring `f` through the
  `p`-coCartesian lift `c ⟶ F c` via a 2-simplex `σ : Δ² ⟶ C` over the degenerate 2-simplex
  `σ₁(g)`, and for every such `α`, `f` is `p'`-coCartesian if and only if `α` is an
  `L d'`-equivalence (`IsEquivalenceEdge (α ≫ L d')`).

Fibers are strict pullbacks. `stdSimplex.σ (1 : Fin 2) : Δ[2] ⟶ Δ[1]` sends `0 ↦ 0, 1 ↦ 1, 2 ↦ 1`,
so `δ 2` is the `p`-coCartesian lift over `g`, `δ 0` is `α` in `fiber d'`, and `δ 1` is `f`. -/
def reflectiveSubcategoryCocartesian : Prop :=
  let vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D), IsCocartesianFibration p →
    ∀ P : ObjectProperty C.HomotopyCategory,
      let C' : C.Subcomplex := fullSubcategory C P
      let fiber (d : D _⦋0⦌) : SSet.{u} := pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)
      let inc (d : D _⦋0⦌) : fiber d ⟶ C := pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)
      let part (d : D _⦋0⦌) : ObjectProperty (fiber d).HomotopyCategory :=
        fun c ↦ P (HomotopyCategory.mk ((inc d).app (op ⦋0⦌) (HomotopyCategory.objEquiv c)))
      let fiber' (d : D _⦋0⦌) : (fiber d).Subcomplex := fullSubcategory (fiber d) (part d)
      let isTransport {d d' : D _⦋0⦌} (g : Edge d d') (F : fiber d ⟶ fiber d')
          (H : fiber d ⊗ (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
        ι₀ ≫ H = inc d ∧ ι₁ ≫ H = F ≫ inc d' ∧
        H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
        ∀ c : (fiber d) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
      ∀ L : ∀ d : D _⦋0⦌, fiber d ⟶ (fiber' d : SSet.{u}),
        (∀ d : D _⦋0⦌, IsQuasicategoryLeftAdjoint (L d) (fiber' d).ι) →
        (∀ (d d' : D _⦋0⦌) (g : Edge d d') (F : fiber d ⟶ fiber d')
          (H : fiber d ⊗ (Δ[1] : SSet.{u}) ⟶ C), isTransport g F H →
          ∀ u : (Δ[1] : SSet.{u}) ⟶ fiber d,
            IsEquivalenceEdge (u ≫ L d) → IsEquivalenceEdge ((u ≫ F) ≫ L d')) →
        IsCocartesianFibration (C'.ι ≫ p) ∧
        ∀ (d d' : D _⦋0⦌) (g : Edge d d') (F : fiber d ⟶ fiber d')
          (H : fiber d ⊗ (Δ[1] : SSet.{u}) ⟶ C), isTransport g F H →
          ∀ (f : (Δ[1] : SSet.{u}) ⟶ (C' : SSet.{u})) (c : (fiber d) _⦋0⦌),
            f ≫ C'.ι ≫ p = SSet.yonedaEquiv.symm g.edge →
            (inc d).app (op ⦋0⦌) c = (f ≫ C'.ι).app (op ⦋0⦌) (vertex 0) →
            let isInduced (α : (Δ[1] : SSet.{u}) ⟶ fiber d') : Prop :=
              ∃ σ : (Δ[2] : SSet.{u}) ⟶ C,
                stdSimplex.δ 2 ≫ σ = lift (SSet.const c) (𝟙 _) ≫ H ∧
                stdSimplex.δ 0 ≫ σ = α ≫ inc d' ∧
                stdSimplex.δ 1 ≫ σ = f ≫ C'.ι ∧
                σ ≫ p = stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge
            (∃ α, isInduced α) ∧
            ∀ α, isInduced α →
              (IsCocartesianEdge (C'.ι ≫ p) f ↔ IsEquivalenceEdge (α ≫ L d'))

end HASpec
