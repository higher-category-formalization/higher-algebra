module

public import HigherAlgebra.Pointed.CofiberSequences
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Limits.SquareInvariance
import HigherAlgebra.Pointed.ZeroObjects
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.WellOrderedDiagrams
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.EssentialImageClosure

/-!
# Gapped objects

Let `I` be a partially ordered set. We consider functors `F` from the pairs `i ≤ j` in `I` to a
quasicategory `C`. Such a functor is a gapped object if every `F (i, i)` is a zero object and if
for all `i ≤ j ≤ k` the square of `F (i, j)`, `F (i, k)`, `F (j, j)` and `F (j, k)` is a pushout.
If `I` is the set of integers, then `F (i, j)` is the cofiber of `X i ⟶ X j` for a filtered
object `X`.

The gapped objects are the vertices of a full subcategory of the functor quasicategory. The
squares with `i = j` or `j = k` are pushouts for every functor. In a stable quasicategory pullback
squares give the same notion.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero)
open SSet (functionSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- The pairs `i ≤ j` in a partially ordered set, with the order of both entries. -/
abbrev OrderedPairs (I : Type u) [PartialOrder I] : Type u := {p : I × I // p.1 ≤ p.2}

namespace OrderedPairs

variable {I J : Type u} [PartialOrder I] [PartialOrder J] {i j k : I}

/-- The pair `i ≤ j` as a vertex of the nerve. -/
abbrev vertex (hij : i ≤ j) : (nerve (OrderedPairs I)) _⦋0⦌ :=
  nerveEquiv.symm ⟨(i, j), hij⟩

/-- The square of the pairs `(i, j)`, `(i, k)`, `(j, j)` and `(j, k)`, at the vertices 00, 10, 01
and 11. -/
def corners (hij : i ≤ j) (hjk : j ≤ k) : SquarePoset.{u} →o OrderedPairs I where
  toFun p := ⟨(if p.down.2 = 0 then i else j, if p.down.1 = 0 then j else k), by
    dsimp only; split_ifs <;> order⟩
  monotone' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
    dsimp only at ha hb
    refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs <;> first | order | (exfalso; omega)

/-- The square of `corners` in the nerve of the pairs. -/
def square (hij : i ≤ j) (hjk : j ≤ k) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve (OrderedPairs I) :=
  squareIsoNerve.hom ≫ nerveMap (corners hij hjk).monotone.functor

/-- The vertices of the square of pairs. -/
theorem square_app (hij : i ≤ j) (hjk : j ≤ k) (a b : Fin 2) :
    (square hij hjk).app (op ⦋0⦌) (squareShapeVertex a b) =
      nerveEquiv.symm (corners hij hjk ⟨(a, b)⟩) :=
  ComposableArrows.ext₀ (by fin_cases a <;> fin_cases b <;> rfl)

/-- A map from a square to the nerve of a partially ordered set is determined by its values at the
four vertices. -/
theorem squareHom_ext {P : Type u} [PartialOrder P] {f g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve P}
    (h : ∀ a b : Fin 2, (f.app (op ⦋0⦌) (squareShapeVertex a b)).obj 0 =
      (g.app (op ⦋0⦌) (squareShapeVertex a b)).obj 0) : f = g := by
  refine nerve_hom_ext_of_vertices fun x => ?_
  obtain ⟨a, ha⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x.1
  obtain ⟨b, hb⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x.2
  rw [show x = squareShapeVertex a b from Prod.ext ha.symm hb.symm]
  exact h a b

/-- The map on pairs given by an order-preserving map. -/
def map (f : J →o I) : nerve (OrderedPairs J) ⟶ nerve (OrderedPairs I) :=
  nerveMap (Monotone.functor
    (f := fun p : OrderedPairs J ↦ (⟨(f p.1.1, f p.1.2), f.monotone p.2⟩ : OrderedPairs I))
    fun _ _ h ↦ ⟨f.monotone h.1, f.monotone h.2⟩)

/-- An order-preserving map sends squares of pairs to squares of pairs. -/
theorem square_map (f : J →o I) {i j k : J} (hij : i ≤ j) (hjk : j ≤ k) :
    square hij hjk ≫ map f = square (f.monotone hij) (f.monotone hjk) :=
  squareHom_ext fun a b => by fin_cases a <;> fin_cases b <;> rfl

end OrderedPairs

namespace GappedObjects

variable {I J : Type u} [PartialOrder I] [PartialOrder J] {C : SSet.{u}} {i j k : I}

/-- The square of `F (i, j)`, `F (i, k)`, `F (j, j)` and `F (j, k)`, at the vertices 00, 10, 01 and
11. -/
noncomputable def cornerSquare (F : nerve (OrderedPairs I) ⟶ C) (hij : i ≤ j) (hjk : j ≤ k) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  squareIsoNerve.hom ≫ nerveMap (OrderedPairs.corners hij hjk).monotone.functor ≫ F

/-- The square of values is the image of the square of pairs. -/
theorem cornerSquare_eq (F : nerve (OrderedPairs I) ⟶ C) (hij : i ≤ j) (hjk : j ≤ k) :
    cornerSquare F hij hjk = OrderedPairs.square hij hjk ≫ F := rfl

/-- The vertices of the square of values. -/
theorem cornerSquare_app (F : nerve (OrderedPairs I) ⟶ C) (hij : i ≤ j) (hjk : j ≤ k)
    (a b : Fin 2) : (cornerSquare F hij hjk).app (op ⦋0⦌) (squareShapeVertex a b) =
      F.app (op ⦋0⦌) (nerveEquiv.symm (OrderedPairs.corners hij hjk ⟨(a, b)⟩)) :=
  congrArg (F.app (op ⦋0⦌)) (OrderedPairs.square_app hij hjk a b)

/-- A functor on the pairs `i ≤ j` is a gapped object if it is zero on the pairs `(i, i)` and if
all squares `cornerSquare F hij hjk` are pushouts. -/
def IsGapped (F : nerve (OrderedPairs I) ⟶ C) : Prop :=
  (∀ i : I, IsZero C (F.app _ (OrderedPairs.vertex (le_refl i)))) ∧
    ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k), IsPushoutSquare (cornerSquare F hij hjk)

/-- The full subcategory of the functor quasicategory whose vertices are the gapped objects. -/
noncomputable def gapped (I : Type u) [PartialOrder I] (C : SSet.{u}) :
    ((ihom (nerve (OrderedPairs I))).obj C).Subcomplex :=
  fullSubcategory _ fun X ↦
    IsGapped ((functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv X))

/-- A functor is a vertex of `gapped I C` exactly when it is a gapped object. -/
theorem mem_gapped_iff (F : nerve (OrderedPairs I) ⟶ C) :
    functionSpaceVertexEquiv _ C F ∈ (gapped I C).obj (op ⦋0⦌) ↔ IsGapped F := by
  refine (mem_fullSubcategory_obj_zero _ _).trans ?_
  change IsGapped ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C F)) ↔ _
  rw [Equiv.symm_apply_apply]

/-- A map to the functor quasicategory lands in the gapped objects exactly when its values at the
vertices are gapped objects. -/
theorem range_le_gapped_iff {K : SSet.{u}} (H : K ⟶ (ihom (nerve (OrderedPairs I))).obj C) :
    SSet.Subcomplex.range H ≤ gapped I C ↔
      ∀ x : K _⦋0⦌, IsGapped ((functionSpaceVertexEquiv _ C).symm (H.app _ x)) :=
  ⟨fun h x => (mem_fullSubcategory_obj_zero _ _).1 (h _ ⟨x, rfl⟩),
    fun h => range_le_fullSubcategory_of_vertices _ _ h⟩

/-- The gapped objects are the functors for which all squares `cornerSquare F hij hjk` are cofiber
sequences. -/
theorem isGapped_iff_isCofiberSequence (F : nerve (OrderedPairs I) ⟶ C) :
    IsGapped F ↔ ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k),
      Pointed.IsCofiberSequence (cornerSquare F hij hjk) := by
  have h (i j k : I) (hij : i ≤ j) (hjk : j ≤ k) :
      (cornerSquare F hij hjk).app (op ⦋0⦌) (squareShapeVertex 0 1) =
        F.app (op ⦋0⦌) (OrderedPairs.vertex (le_refl j)) := cornerSquare_app F hij hjk 0 1
  exact ⟨fun hF i j k hij hjk => ⟨h i j k hij hjk ▸ hF.1 j, hF.2 i j k hij hjk⟩,
    fun hF => ⟨fun i => h i i i le_rfl le_rfl ▸ (hF i i i le_rfl le_rfl).1,
      fun i j k hij hjk => (hF i j k hij hjk).2⟩⟩

/-- Restriction along an order-preserving map preserves gapped objects. -/
theorem IsGapped.map {F : nerve (OrderedPairs I) ⟶ C} (hF : IsGapped F) (f : J →o I) :
    IsGapped (OrderedPairs.map f ≫ F) := by
  refine ⟨fun i => ?_, fun i j k hij hjk => ?_⟩
  · rw [show (OrderedPairs.map f ≫ F).app _ (OrderedPairs.vertex (le_refl i)) =
        F.app _ (OrderedPairs.vertex (le_refl (f i))) from
      congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)]
    exact hF.1 (f i)
  · rw [cornerSquare_eq, ← Category.assoc, OrderedPairs.square_map]
    exact hF.2 _ _ _ _ _

section Quasicategory

variable [C.Quasicategory]

/-- The gapped objects form a quasicategory. -/
instance quasicategory_gapped : (gapped I C : SSet.{u}).Quasicategory :=
  inferInstanceAs (fullSubcategory _ _ : SSet.{u}).Quasicategory

/-- A functor homotopic to a gapped object is a gapped object. -/
theorem IsGapped.of_areHomotopic {F F' : nerve (OrderedPairs I) ⟶ C} (hF : IsGapped F)
    (h : AreHomotopic F F') : IsGapped F' :=
  ⟨fun i => Pointed.isZero_of_nonempty_iso (hF.1 i) (h.iso_app_zero _), fun i j k hij hjk =>
    (Limits.isPushoutSquare_iff_of_areHomotopic (h.comp_left (OrderedPairs.square hij hjk))).1
      (hF.2 i j k hij hjk)⟩

/-- An edge in the square of pairs that is constant gives an equivalence. -/
private theorem isEquivalenceEdge_of_const (F : nerve (OrderedPairs I) ⟶ C) {hij : i ≤ j}
    {hjk : j ≤ k} {e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]} {p : OrderedPairs I}
    (h : ∀ a : Fin 2, ((OrderedPairs.square hij hjk).app (op ⦋0⦌)
      (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm a))).obj 0 = p) :
    IsEquivalenceEdge (e ≫ cornerSquare F hij hjk) := by
  let x : (nerve (OrderedPairs I)) _⦋0⦌ := nerveEquiv.symm p
  have he : e ≫ OrderedPairs.square hij hjk = SSet.const x := by
    refine nerve_hom_ext_of_vertices fun y => ?_
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective y
    exact h a
  rw [cornerSquare_eq, ← Category.assoc, he, SSet.const_comp]
  exact isEquivalenceEdge_const _

/-- The square with `i = j` is a pushout for every functor. -/
theorem isPushoutSquare_cornerSquare_refl_left (F : nerve (OrderedPairs I) ⟶ C) (hjk : j ≤ k) :
    IsPushoutSquare (cornerSquare F le_rfl hjk) :=
  isPushoutSquare_of_isEquivalenceEdge_leftCylinderEndpoint _
    (isEquivalenceEdge_of_const F (p := ⟨(j, j), le_rfl⟩) fun a => by fin_cases a <;> rfl)
    (isEquivalenceEdge_of_const F (p := ⟨(j, k), hjk⟩) fun a => by fin_cases a <;> rfl)

/-- The square with `j = k` is a pushout for every functor. -/
theorem isPushoutSquare_cornerSquare_refl_right (F : nerve (OrderedPairs I) ⟶ C) (hij : i ≤ j) :
    IsPushoutSquare (cornerSquare F hij le_rfl) :=
  isPushoutSquare_of_isEquivalenceEdge_ι _
    (isEquivalenceEdge_of_const F (p := ⟨(i, j), hij⟩) fun a => by fin_cases a <;> rfl)
    (isEquivalenceEdge_of_const F (p := ⟨(j, j), le_rfl⟩) fun a => by fin_cases a <;> rfl)

/-- To see that a functor is a gapped object it is enough to consider the squares with
`i < j < k`. -/
theorem isGapped_iff_of_lt (F : nerve (OrderedPairs I) ⟶ C) :
    IsGapped F ↔ (∀ i : I, IsZero C (F.app _ (OrderedPairs.vertex (le_refl i)))) ∧
      ∀ (i j k : I) (hij : i < j) (hjk : j < k),
        IsPushoutSquare (cornerSquare F hij.le hjk.le) := by
  refine and_congr_right fun _ => ⟨fun h i j k hij hjk => h i j k hij.le hjk.le,
    fun h i j k hij hjk => ?_⟩
  rcases hij.eq_or_lt with rfl | hij'
  · exact isPushoutSquare_cornerSquare_refl_left F hjk
  rcases hjk.eq_or_lt with rfl | hjk'
  · exact isPushoutSquare_cornerSquare_refl_right F hij
  · exact h i j k hij' hjk'

end Quasicategory

/-- In a stable quasicategory gapped objects can be described by pullback squares. -/
theorem isGapped_iff_isPullbackSquare (hC : Stable.IsStable C)
    (F : nerve (OrderedPairs I) ⟶ C) :
    IsGapped F ↔ (∀ i : I, IsZero C (F.app _ (OrderedPairs.vertex (le_refl i)))) ∧
      ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k), IsPullbackSquare (cornerSquare F hij hjk) := by
  refine and_congr_right fun h => forall₅_congr fun i j k hij hjk => ?_
  have hz : IsZero C ((cornerSquare F hij hjk).app (op ⦋0⦌) (squareShapeVertex 0 1)) :=
    (cornerSquare_app F hij hjk 0 1).symm ▸ h j
  have h' := hC.isFiberSequence_iff_isCofiberSequence (cornerSquare F hij hjk)
  exact ⟨fun k => (h'.2 ⟨hz, k⟩).2, fun k => (h'.1 ⟨hz, k⟩).2⟩

end GappedObjects

end HigherAlgebra
