module

public import HigherAlgebra.GappedObjects.Families
public import HigherAlgebra.Homology.ShiftedDifferentials
public import HigherAlgebra.Pointed.DistinguishedTriangles
public import HigherAlgebra.Pointed.SuspensionFunctor
public import Mathlib.Algebra.Homology.HomologicalComplex
import HigherAlgebra.FilteredObjects.ChainComplex
import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent

/-!
# The complex of layers for a sequence of natural numbers

Let `Y` be a sequence of objects `Y(0) ⟶ Y(1) ⟶ …` of a stable quasicategory, where `Y(0)` is a zero
object. Then `Y` is the first row `n ↦ G(0, n)` of a gapped object `G` on the pairs of natural
numbers (`exists_isGappedSequence`). The layers `G(n, n + 1)` are the cofibers of the maps
`Y(n) ⟶ Y(n + 1)`. With the boundary maps they form a chain complex in the homotopy category
(`exists_layerComplex`).

The first statement comes from the extension of a sequence to a gapped object `F` with the first row
`n ↦ F(0, n + 1)`. We take `G(0, j) = F(0, j + 1)`, and `G(i, j) = F(i + 1, j + 1)` for `i ≠ 0`. So
the object `Y(0)` is the value at `(0, 0)`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.GappedObjects HigherAlgebra.Homology HigherAlgebra.Nerve
open HigherAlgebra.Pointed HigherAlgebra.Stable
open HigherToposTheory.StronglySaturatedClasses (isPushoutSquare_braiding_iff)
open LeanFormalizations.Quasicategories (IsZero)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.FilteredObjects

variable {C : SSet.{u}} [C.Quasicategory] {G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C}
  {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- The map `i ↦ i + 1` for `i ≠ 0`, and `0 ↦ 0`. -/
private def bump (i : ℕ) : ℕ := if i = 0 then 0 else i + 1

private theorem bump_le {i j : ℕ} (h : i ≤ j) : bump i ≤ j + 1 := by
  unfold bump; split_ifs <;> omega

private theorem bump_mono {i j : ℕ} (h : i ≤ j) : bump i ≤ bump j := by
  unfold bump; split_ifs <;> omega

/-- The functor `(i, j) ↦ (i + 1, j + 1)` for `i ≠ 0`, and `(0, j) ↦ (0, j + 1)`. -/
private def bumpPairs : OrderedPairs ℕ ⥤ OrderedPairs ℕ :=
  Monotone.functor (f := fun p : OrderedPairs ℕ ↦ ⟨(bump p.1.1, p.1.2 + 1), bump_le p.2⟩)
    fun _ _ h ↦ ⟨bump_mono h.1, Nat.succ_le_succ h.2⟩

omit [C.Quasicategory] in
/-- The squares of the restriction along `bumpPairs` for `j ≠ 0`. -/
private theorem gapSquare_bumpPairs (G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C) {i j k : ℕ}
    (hij : i ≤ j + 1) (hjk : j + 1 ≤ k) : gapSquare (smallNerveMap bumpPairs ≫ G) hij hjk =
      gapSquare G (bump_le hij) (Nat.succ_le_succ hjk) := by
  have h : gapCorners hij hjk ⋙ bumpPairs = gapCorners (bump_le hij) (Nat.succ_le_succ hjk) := by
    refine CategoryTheory.Functor.ext (fun p ↦ Subtype.ext (_root_.Prod.ext ?_ ?_))
      fun _ _ _ ↦ Subsingleton.elim _ _
    · change bump (if p.2 = 0 then i else j + 1) = if p.2 = 0 then _ else _
      split_ifs <;> rfl
    · change (if p.1 = 0 then j + 1 else k) + 1 = if p.1 = 0 then _ else _
      split_ifs <;> rfl
  exact congrArg (fun z ↦ squareIsoNerve.hom ≫ nerveMap (squareCorners ⋙ z ⋙ AsSmall.up) ≫ G) h

/-- The square of the triple `i ≤ i ≤ k` is constant in one direction, so it is a pushout. -/
private theorem isPushoutSquare_gapSquare_refl (G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C) {i k : ℕ}
    (hik : i ≤ k) : IsPushoutSquare (gapSquare G le_rfl hik) := by
  let Z : Fin 2 ⥤ Fin 2 × Fin 2 := Functor.prod' (𝟭 _) ((Functor.const _).obj 0)
  have h : gapCorners (le_refl i) hik =
      CategoryTheory.Prod.fst _ _ ⋙ Z ⋙ gapCorners (le_refl i) hik := by
    refine CategoryTheory.Functor.ext (fun p ↦ Subtype.ext (_root_.Prod.ext ?_ rfl))
      fun _ _ _ ↦ Subsingleton.elim _ _
    change (if p.2 = 0 then i else i) = i
    exact ite_self i
  have e : gapSquare G (le_refl i) hik = CartesianMonoidalCategory.fst _ _ ≫
      (simplexIso 1).hom ≫ smallNerveMap (Z ⋙ gapCorners (le_refl i) hik) ≫ G :=
    congrArg (fun z ↦ squareIsoNerve.hom ≫ nerveMap (squareCorners ⋙ z ⋙ AsSmall.up) ≫ G) h
  have key (f : (Δ[1] : SSet.{u}) ⟶ C) :
      IsPushoutSquare (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) Δ[1] ≫ f) :=
    (isPushoutSquare_braiding_iff _).1 (GiraudDisjointness.isPushoutSquare_snd_comp f)
  exact e ▸ key _

/-- A sequence in a stable quasicategory with a zero object at `0` is the first row of a gapped
object. -/
theorem exists_isGappedSequence (hC : IsStable C) (Y : smallNerve.{u} ℕ ⟶ C)
    (hY : IsZero C (Y.app _ (nerveEquiv.symm (AsSmall.up.obj 0)))) :
    ∃ G, IsGappedSequence G ∧ smallNerveMap firstRow ≫ G = Y := by
  obtain ⟨F, hF, rfl⟩ := exists_firstColumn_comp_eq hC Y
  have hG := (isGappedSequence_nerveMap_liftPairs_iff F).2 hF
  refine ⟨smallNerveMap bumpPairs ≫ nerveMap liftPairs ≫ F, ⟨fun i ↦ ?_, fun i j k hij hjk ↦ ?_⟩,
    rfl⟩
  · cases i with
    | zero => exact hY
    | succ i => exact hG.1 (i + 2)
  · cases j with
    | zero =>
      obtain rfl : i = 0 := Nat.le_zero.1 hij
      exact isPushoutSquare_gapSquare_refl (C := C) _ hjk
    | succ j => exact gapSquare_bumpPairs _ hij hjk ▸ hG.2 _ _ _ _ _

/-- The layers `G(n, n + 1)` of a gapped object, shifted by `L^n`, form a chain complex. The
differentials are given by the boundary maps from `G(n + 1, n + 2)` to the suspension of
`G(n, n + 1)`. -/
theorem exists_layerComplex [HasZeroMorphisms C.HomotopyCategory]
    [(mapHomotopyCategory (suspension s)).IsEquivalence] (hs : IsSuspensionSection s)
    (hG : IsGappedSequence G) {L : C.HomotopyCategory ⥤ C.HomotopyCategory} [L.IsEquivalence]
    (η : 𝟭 C.HomotopyCategory ≅ mapHomotopyCategory (suspension s) ⋙ L) :
    let y (n : ℕ) : C _⦋0⦌ :=
      G.app _ (nerveEquiv.symm (AsSmall.up.obj ⟨(n, n + 1), n.le_succ⟩))
    ∃ (K : ChainComplex C.HomotopyCategory ℕ)
      (e : ∀ n, K.X n ≅ (endofunctorPow L n).obj (mk (y n)))
      (δ : ∀ n, mk (y (n + 1)) ⟶ (mapHomotopyCategory (suspension s)).obj (mk (y n))),
      (∀ n, IsBoundaryMap (y n) (gapSquare G n.le_succ (n + 1).le_succ) (s.app _ (y n))
        (S := (suspension s).app _ (y n)) (δ n)) ∧
      ∀ n, K.d (n + 1) n ≫ (e n).hom = (e (n + 1)).hom ≫ (endofunctorPow L (n + 1)).map (δ n) ≫
        (endofunctorPow L n).map (η.inv.app (mk (y n))) := by
  obtain ⟨F, rfl⟩ : ∃ F, nerveMap liftPairs ≫ F = G := ⟨nerveMap (Monotone.functor
    (f := fun p : OrderedPairs (ULift.{u} ℕ) ↦
      (⟨(p.1.1.down, p.1.2.down), p.2⟩ : OrderedPairs ℕ))
    (fun _ _ h ↦ Subtype.mk_le_mk.2 ⟨h.1, h.2⟩) ⋙ AsSmall.up) ≫ G, Category.id_comp G⟩
  obtain ⟨K, δ, e, hδ, he⟩ :=
    exists_isLayerComplex ((isGappedSequence_nerveMap_liftPairs_iff F).1 hG) hs η
  exact ⟨K, e, δ, fun n ↦ gapSquare_nerveMap_liftPairs F n.le_succ (n + 1).le_succ ▸ hδ n, he⟩

end HigherAlgebra.FilteredObjects
