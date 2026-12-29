module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
import all HigherAlgebra.Excision.LoopedComparison
import HigherAlgebra.Limits.ConeComparison
import HigherToposTheory.Chapter5.FactorizationHelpers
import Mathlib.CategoryTheory.EpiMono

/-!
# Testing excision on suspension squares

For HA 1.4.2.13 and 1.4.2.14, apply the looped comparison of 1.4.2.15
to a pushout. The comparison at the initial vertex and the map between
the two pullbacks are invertible. Their factorizations have a common
middle arrow, so the comparison for the original pushout is invertible.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open HigherAlgebra.Limits
open LeanFormalizations.Quasicategories (IsZero IsPointed)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

-- Read a specified composite as an isomorphism in the homotopy category.
private theorem compositeIso {f g h : I ⟶ D} (t : CompositeProp f g h)
    (he : IsEquivalenceEdge h) :
    ∃ (x y z : D _⦋0⦌) (a : Edge x y) (b : Edge y z),
      a.edge = yonedaEquiv f ∧ b.edge = yonedaEquiv g ∧ IsIso (homMk a ≫ homMk b) := by
  obtain ⟨δ, rfl, rfl, rfl⟩ := t
  let T := yonedaEquiv δ
  let a : Edge (D.δ 1 (D.δ 2 T)) (D.δ 1 (D.δ 0 T)) :=
    Edge.mk (D.δ 2 T) rfl (SSet.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by decide) T)
  let b := Edge.mk' (D.δ 0 T)
  let c : Edge (D.δ 1 (D.δ 2 T)) (D.δ 0 (D.δ 0 T)) :=
    Edge.mk (D.δ 1 T) (SSet.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by decide) T).symm
      (SSet.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by decide) T)
  refine ⟨_, _, _, a, b, (stdSimplex.yonedaEquiv_δ_comp δ 2).symm,
    (stdSimplex.yonedaEquiv_δ_comp δ 0).symm, ?_⟩
  rw [homMk_comp_homMk (show a.CompStruct b c from Edge.CompStruct.mk T rfl rfl rfl)]
  exact isIso_homMk_of_edge_eq (Edge.mk' _) c (stdSimplex.yonedaEquiv_δ_comp δ 1) he

-- Only the first arrow of the two-out-of-six conclusion is needed.
private theorem firstEquivalence {f g h u v : I ⟶ D} (t : CompositeProp f g u)
    (s : CompositeProp g h v) (hu : IsEquivalenceEdge u) (hv : IsEquivalenceEdge v) :
    IsEquivalenceEdge f := by
  obtain ⟨x, y, z, a, b, ha, hb, hab⟩ := compositeIso t hu
  obtain ⟨y', z', w, b', c, hb', _, hbc⟩ := compositeIso s hv
  have e := hb.trans hb'.symm
  have ey : y = y' := by rw [← b.src_eq, e, b'.src_eq]
  have ez : z = z' := by rw [← b.tgt_eq, e, b'.tgt_eq]
  subst y' z'
  have eb : b = b' := Edge.ext e
  subst b'
  have : Mono (homMk b) := mono_of_mono (homMk b) (homMk c)
  have : IsSplitEpi (homMk b) :=
    IsSplitEpi.mk' ⟨inv (homMk a ≫ homMk b) ≫ homMk a, by
      rw [Category.assoc, IsIso.inv_hom_id]⟩
  have := isIso_of_mono_of_isSplitEpi (homMk b)
  exact isIso_homMk_of_edge_eq a _ ha (IsIso.of_isIso_comp_right (homMk a) (homMk b))

private theorem comparisonTest {σ ρ : Q ⟶ D} {a : I ⟶ D} (h : ComparisonProp σ ρ a) :
    IsPullbackSquare ρ ∧ (IsEquivalenceEdge a ↔ IsPullbackSquare σ) := by
  obtain ⟨l, hl, eq, e, he⟩ := h
  refine ⟨?_, ?_⟩
  · rw [IsPullbackSquare, eq]
    exact (isInfinityLimit_iff_isLimitDiagram _ l).mp hl
  · refine Iff.trans ?_ (isIso_limitComparison_iff hl e)
    exact ⟨isIso_homMk_of_edge_eq (Edge.mk' _) _ he, isIso_homMk_of_edge_eq _ _ he.symm⟩

/-- A reduced functor from a pointed quasicategory with finite colimits to a
pointed quasicategory with finite limits is excisive exactly when it takes
pushouts with zero off-diagonal corners to pullbacks. In particular, no
coherent choice of suspension squares needs to be supplied to use the test. -/
theorem isExcisive_iff_suspensionSquares (hC : IsPointed C) (col : AdmitsFiniteColimits C)
    (hD : IsPointed D)
    (lim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ D), ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q)
    {F : C ⟶ D} (hr : IsReduced F) :
    IsExcisive F ↔ ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) →
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) →
      IsPushoutSquare σ → IsPullbackSquare (σ ≫ F) := by
  refine ⟨fun h σ _ _ => h σ, ?_⟩
  intro test τ hτ
  obtain ⟨s, r, A, η, θ, ηW, κ, _, hs, _, _, hη, hW, t, hκ, u, hX, hY, hZ, _⟩ :=
    loopedExcisionComparison C D hC col hD lim F hr τ hτ
  have corners (i j : Fin 2) :
      IsPullbackSquare
        ((functionSpaceVertexEquiv Q C).symm (s.app _ (squareShapeVertex i j)) ≫ F) :=
    test _ (hs i j).1.1 (hs i j).1.2 (hs i j).2
  have arrow := isEquivalenceEdge_of_isPullbackSquare_arrow A
    (comparisonTest hη).1 (comparisonTest hκ).1
    ((comparisonTest hX).2.mpr (corners 1 0))
    ((comparisonTest hY).2.mpr (corners 0 1))
    ((comparisonTest hZ).2.mpr (corners 1 1))
  exact (comparisonTest hη).2.mp
    (firstEquivalence t u ((comparisonTest hW).2.mpr (corners 0 0)) arrow)

end HigherAlgebra.Excision
