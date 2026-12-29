module

public import HigherAlgebra.Pointed.FiberSequences
public import LeanFormalizations.Quasicategories.StableQuasicategories
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.EquivalencePullbackSquares

/-!
# Complexes indexed by a linear order

The two coordinates of an interval vary monotonically. A diagram on intervals
is a complex when diagonal intervals have value zero and each triple gives a
pushout. The pushout test only needs strict triples, even when a change of
index collapses intervals.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero IsStableQuasicategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Gap

/-- The poset of pairs of indices in increasing order, ordered coordinatewise. -/
abbrev Pairs (I : Type u) [LinearOrder I] := {p : I × I // p.1 ≤ p.2}

variable {I J : Type u} [LinearOrder I] [LinearOrder J] {C : SSet.{u}}

/-- Horizontal edges change the right endpoint and vertical edges the left one. -/
def corners {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) : SquarePoset.{u} →o Pairs I where
  toFun p := ⟨(if p.down.2 = 0 then i else j, if p.down.1 = 0 then j else k), by
    dsimp only
    split_ifs <;> order⟩
  monotone' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
    dsimp only at ha hb
    refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs <;> first | order | (exfalso; omega)

/-- The square for a triple of indices, with the diagonal interval at vertex 01. -/
noncomputable def square (F : nerve (Pairs I) ⟶ C) {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  squareIsoNerve.hom ≫ nerveMap (corners hij hjk).monotone.functor ≫ F

/-- A diagram on intervals with zero diagonal and pushout squares for all triples. -/
def IsComplex (F : nerve (Pairs I) ⟶ C) : Prop :=
  (∀ i : I, IsZero C (F.app _ (nerveEquiv.symm ⟨(i, i), le_rfl⟩))) ∧
    ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k), IsPushoutSquare (square F hij hjk)

/-- Change of index on the nerve of pairs. -/
def along (f : J →o I) : nerve (Pairs J) ⟶ nerve (Pairs I) :=
  nerveMap (Monotone.functor
    (f := fun p : Pairs J => (⟨(f p.1.1, f p.1.2), f.monotone p.2⟩ : Pairs I))
    fun _ _ h => ⟨f.monotone h.1, f.monotone h.2⟩)

private theorem corner (F : nerve (Pairs I) ⟶ C) {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    (square F hij hjk).app (op ⦋0⦌) (squareShapeVertex 0 1) =
      F.app (op ⦋0⦌) (nerveEquiv.symm ⟨(j, j), le_rfl⟩) := by
  apply congrArg (F.app (op ⦋0⦌))
  apply ComposableArrows.ext₀
  rfl

/-- The cofiber condition on all squares detects the zero objects as well,
by taking a triple of equal indices. -/
theorem isComplex_iff_cofiber (F : nerve (Pairs I) ⟶ C) :
    IsComplex F ↔ ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k),
      Pointed.IsCofiberSequence (square F hij hjk) := by
  simp only [Pointed.IsCofiberSequence, corner]
  exact ⟨fun h i j k a b => ⟨h.1 j, h.2 i j k a b⟩, fun h =>
    ⟨fun i => (h i i i le_rfl le_rfl).1, fun i j k a b => (h i j k a b).2⟩⟩

variable [C.Quasicategory]

private theorem constantSide (F : nerve (Pairs I) ⟶ C) {i j k : I}
    {a : i ≤ j} {b : j ≤ k} {e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]} (p : Pairs I)
    (h : e ≫ squareIsoNerve.hom ≫ nerveMap (corners a b).monotone.functor =
      SSet.const (nerveEquiv.symm p)) : IsEquivalenceEdge (e ≫ square F a b) := by
  unfold square
  rw [← Category.assoc _ _ F, ← Category.assoc _ _ F, h]
  erw [SSet.const_comp]
  exact isEquivalenceEdge_const _

private theorem repeatedLeft (F : nerve (Pairs I) ⟶ C) {i k : I} (h : i ≤ k) :
    IsPushoutSquare (square F (le_refl i) h) := by
  refine isPushoutSquare_of_isEquivalenceEdge_leftCylinderEndpoint _
    (constantSide F ⟨(i, i), le_rfl⟩ ?_) (constantSide F ⟨(i, k), h⟩ ?_)
  all_goals
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl

private theorem repeatedRight (F : nerve (Pairs I) ⟶ C) {i k : I} (h : i ≤ k) :
    IsPushoutSquare (square F h (le_refl k)) := by
  refine isPushoutSquare_of_isEquivalenceEdge_ι _
    (constantSide F ⟨(i, k), h⟩ ?_) (constantSide F ⟨(k, k), le_rfl⟩ ?_)
  all_goals
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl

/-- Only strict triples have to be tested. If two adjacent indices agree,
the corresponding pair of opposite sides consists of identity edges. -/
theorem isComplex_iff_strict (F : nerve (Pairs I) ⟶ C) :
    IsComplex F ↔ (∀ i : I, IsZero C (F.app _ (nerveEquiv.symm ⟨(i, i), le_rfl⟩))) ∧
      ∀ (i j k : I) (a : i < j) (b : j < k), IsPushoutSquare (square F a.le b.le) := by
  refine ⟨fun h => ⟨h.1, fun i j k a b => h.2 i j k a.le b.le⟩, fun h => ⟨h.1, ?_⟩⟩
  intro i j k a b
  rcases a.eq_or_lt with rfl | a'
  · exact repeatedLeft F b
  rcases b.eq_or_lt with rfl | b'
  · exact repeatedRight F a
  exact h.2 i j k a' b'

/-- In a stable quasicategory one may instead test for pullbacks. -/
theorem isComplex_iff_pullback (hC : IsStableQuasicategory C) (F : nerve (Pairs I) ⟶ C) :
    IsComplex F ↔ (∀ i : I, IsZero C (F.app _ (nerveEquiv.symm ⟨(i, i), le_rfl⟩))) ∧
      ∀ (i j k : I) (a : i ≤ j) (b : j ≤ k), IsPullbackSquare (square F a b) := by
  have h := Stable.IsStable.of_isStableQuasicategory hC
  simp only [IsComplex, h.isPushoutSquare_iff_isPullbackSquare]

/-- A diagram equivalent to a complex is a complex. -/
theorem IsComplex.of_areHomotopic {F G : nerve (Pairs I) ⟶ C} (h : IsComplex F)
    (e : AreHomotopic F G) : IsComplex G := by
  rw [isComplex_iff_cofiber] at h ⊢
  intro i j k a b
  exact (Pointed.isCofiberSequence_iff_of_areHomotopic
    ((e.comp_left (nerveMap (corners a b).monotone.functor)).comp_left squareIsoNerve.hom)).mp
      (h i j k a b)

omit [C.Quasicategory] in
private theorem square_along (f : J →o I) (F : nerve (Pairs I) ⟶ C) {i j k : J}
    (a : i ≤ j) (b : j ≤ k) :
    square (along f ≫ F) a b = square F (f.monotone a) (f.monotone b) := by
  let g : Pairs J →o Pairs I :=
    ⟨fun p => ⟨(f p.1.1, f p.1.2), f.monotone p.2⟩, fun _ _ h => ⟨f.monotone h.1, f.monotone h.2⟩⟩
  have eq : g.comp (corners a b) = corners (f.monotone a) (f.monotone b) := by
    apply DFunLike.ext
    rintro ⟨x, y⟩
    fin_cases x <;> fin_cases y <;> rfl
  change squareIsoNerve.hom ≫ nerveMap (corners a b).monotone.functor ≫
    nerveMap g.monotone.functor ≫ F = _
  rw [← Category.assoc _ _ F]
  have E : nerveMap (corners a b).monotone.functor ≫ nerveMap g.monotone.functor =
      nerveMap (g.comp (corners a b)).monotone.functor := rfl
  rw [E, eq]
  rfl

omit [C.Quasicategory] in
/-- Restrict a complex along any monotone map, including maps that collapse intervals. -/
theorem IsComplex.reindex {F : nerve (Pairs I) ⟶ C} (h : IsComplex F) (f : J →o I) :
    IsComplex (along f ≫ F) := by
  refine ⟨fun i => ?_, fun i j k a b => ?_⟩
  · exact h.1 (f i)
  · rw [square_along]
    exact h.2 _ _ _ _ _

end HigherAlgebra.Gap
