module

public import HigherAlgebra.GappedObjects.Basic
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherAlgebra.Quasicategories.TransformationComponents
import HigherAlgebra.Limits.ColimitConeAt
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.HomotopyComponents
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.PointwiseSquares
-- The lemma `isColimitConeAt_first` on families of cofiber sequences is not public.
import all HigherAlgebra.Stable.TruncationColimits
import HigherAlgebra.Stable.SuspensionObjects
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.WellOrderedDiagrams
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
-- The map of `simplicialHomotopyOfCylinder` has no public description, so its definition is
-- unfolded.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Fibers of transformations of gapped objects

Let `C` be a stable quasicategory. The fiber of a transformation between two gapped objects is a
gapped object (`IsGapped.exists_fiber`), because the last two terms of a family of cofiber sequences
determine the first one, and all squares of the first term are pushouts if this is true for the
other two.

We use this to cut out parts of a gapped object `F` over `I`. Let `f` be an order-preserving map
from `I` to `I` with `i ≤ f i`. Then there is a transformation from `F` to its restriction along
`f`, and it is given by the maps `F (i, j) ⟶ F (f i, f j)`. Its fiber `Z` is zero at `(i, j)` if `f`
fixes `i` and `j`, and `Z ⟶ F` is an isomorphism at `(i, j)` if `F (f i, f j)` is zero
(`IsGapped.exists_fiber_map`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HigherAlgebra.SimplicialSet (IsRightConePoint)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight sliceLeft_uncurry
  sliceRight_curry sliceRight_uncurry)
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsZero simplicialHomotopyOfCylinder)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.GappedObjects

variable {I : Type u} [PartialOrder I] {C : SSet.{u}} [C.Quasicategory]

/-- A map from the interval is an equivalence if and only if the class of the edge is an
isomorphism. -/
private theorem isEquivalenceEdge_iff_isIso {f : (Δ[1] : SSet.{u}) ⟶ C} {x y : C _⦋0⦌}
    (e : SSet.Edge x y) (he : SSet.yonedaEquiv.symm e.edge = f) :
    IsEquivalenceEdge f ↔ IsIso (homMk e) :=
  he ▸ EdgeClass.isEquivalenceEdge_edge_iff e

/-- The first map of a fiber sequence is an equivalence if the third object is zero. -/
private theorem isEquivalenceEdge_squareTopEdge {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsFiberSequence σ) (h : IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    IsEquivalenceEdge (squareTopEdge σ) := by
  refine (isPullbackSquare_iff_isEquivalenceEdge_ι₀ σ ?_).1 hσ.2
  obtain ⟨e, he⟩ := exists_edge_eq (ι₁ ≫ σ)
  obtain ⟨i⟩ := nonempty_iso_of_isZero hσ.1 h
  exact (isEquivalenceEdge_iff_isIso e he).2
    ((congrArg IsIso (hom_ext_of_isZero_left hσ.1 (homMk e) i.hom)).mpr i.isIso_hom)

/-- The first object of a fiber sequence is zero if the other two objects are. -/
private theorem isZero_of_isFiberSequence {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsFiberSequence σ) (h₀ : IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h₁ : IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) := by
  obtain ⟨e, he⟩ := exists_edge_eq (squareTopEdge σ)
  have := (isEquivalenceEdge_iff_isIso e he).1 (isEquivalenceEdge_squareTopEdge hσ h₁)
  exact isZero_of_nonempty_iso h₀ ⟨(asIso (homMk e)).symm⟩

/-- The first object of a fiber sequence is zero if the second map is an equivalence. -/
private theorem isZero_of_isEquivalenceEdge_squareRightEdge
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsFiberSequence σ) (h : IsEquivalenceEdge (squareRightEdge σ)) :
    IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) := by
  have h₁ := (isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero σ h).1 hσ.2
  obtain ⟨e, he⟩ := exists_edge_eq (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ σ)
  have := (isEquivalenceEdge_iff_isIso e he).1 h₁
  exact isZero_of_nonempty_iso hσ.1 ⟨(asIso (homMk e)).symm⟩

/-- Let `R` be a family of cofiber sequences indexed by `K`, and take a square in `K`. If the values
of the last two terms on this square are pushout squares, then so are those of the first term. -/
private theorem isPushoutSquare_first (hC : IsStable C) {K : SSet.{u}}
    (R : K ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) (hR : ∀ x, IsCofiberSequence (sliceRight R x))
    (m : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K)
    (h : IsPushoutSquare (m ≫ sliceLeft R (squareShapeVertex 1 0)))
    (h' : IsPushoutSquare (m ≫ sliceLeft R (squareShapeVertex 1 1))) :
    IsPushoutSquare (m ≫ sliceLeft R (squareShapeVertex 0 0)) := by
  rw [isPushoutSquare_iff_isColimitConeAt] at h h' ⊢
  have key (y) : sliceLeft ((m ⊗ₘ 𝟙 _) ≫ R) y = m ≫ sliceLeft R y :=
    sliceLeft_tensorHom_comp _ _ _ _
  rw [← key] at h h' ⊢
  refine isColimitConeAt_first hC isRightConePoint_square _ (fun x ↦ ?_) h h'
  rw [sliceRight_tensorHom_comp, Category.id_comp]
  exact hR _

/-- Let `S` be a cofiber sequence of functors on the pairs. If the last two terms are gapped
objects, then so is the first term. -/
private theorem isGapped_of_isCofiberSequence (hC : IsStable C)
    {S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (nerve (OrderedPairs I))).obj C}
    (hS : IsCofiberSequence S)
    (h : IsGapped ((functionSpaceVertexEquiv _ C).symm
      (S.app (op ⦋0⦌) (squareShapeVertex 1 0))))
    (h' : IsGapped ((functionSpaceVertexEquiv _ C).symm
      (S.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    IsGapped ((functionSpaceVertexEquiv _ C).symm
      (S.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
  have hS' := (isCofiberSequence_iff_sliceRight_uncurry hC S).1 hS
  rw [← sliceLeft_uncurry] at h h' ⊢
  refine ⟨fun i ↦ ?_, fun i j k hij hjk ↦ ?_⟩
  · have e (y) : (sliceLeft (uncurry S) y).app (op ⦋0⦌) (OrderedPairs.vertex (le_refl i)) =
        (sliceRight (uncurry S) (OrderedPairs.vertex (le_refl i))).app (op ⦋0⦌) y :=
      (sliceLeft_app_zero _ _ _).trans (sliceRight_app_zero _ _ _).symm
    have h₀ := h.1 i
    have h₁ := h'.1 i
    rw [e] at h₀ h₁ ⊢
    exact isZero_of_isFiberSequence ((hC.isFiberSequence_iff_isCofiberSequence _).2
      (hS' (OrderedPairs.vertex (le_refl i)))) h₀ h₁
  · exact isPushoutSquare_first hC (uncurry S) hS' (OrderedPairs.square hij hjk)
      (h.2 i j k hij hjk) (h'.2 i j k hij hjk)

/-- A transformation `H` between two gapped objects `F` and `G` has a fiber `Z ⟶ F`, and `Z` is a
gapped object. The map `Z ⟶ F` is an isomorphism where `G` is zero, and `Z` is zero where `H` is an
isomorphism. -/
theorem IsGapped.exists_fiber (hC : IsStable C) {F G : nerve (OrderedPairs I) ⟶ C}
    (hF : IsGapped F) (hG : IsGapped G) (H : SSet.Homotopy F G) :
    ∃ (Z : nerve (OrderedPairs I) ⟶ C) (H' : SSet.Homotopy Z F), IsGapped Z ∧
      (∀ a, IsZero C (G.app (op ⦋0⦌) a) → IsIso (natTransComponent (natTransHom H') a)) ∧
        ∀ a, IsIso (natTransComponent (natTransHom H) a) → IsZero C (Z.app (op ⦋0⦌) a) := by
  obtain ⟨S, hS, hr⟩ := (hC.functorCategory (nerve (OrderedPairs I))).hasFiber (curry H.h)
  have hS' (a) : IsFiberSequence (sliceRight (uncurry S) a) :=
    (hC.isFiberSequence_iff_isCofiberSequence _).2
      ((isCofiberSequence_iff_sliceRight_uncurry hC S).1
        (((hC.functorCategory _).isFiberSequence_iff_isCofiberSequence _).1 hS) a)
  have hr' (i : Fin 2) : S.app (op ⦋0⦌) (squareShapeVertex 1 i) =
      (curry H.h).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
    rw [← hr]
    rfl
  have h₁₀ : S.app (op ⦋0⦌) (squareShapeVertex 1 0) = functionSpaceVertexEquiv _ C F := by
    rw [hr', curry_app_vertex]
    exact congrArg _ H.h₀
  have h₁₁ : S.app (op ⦋0⦌) (squareShapeVertex 1 1) = functionSpaceVertexEquiv _ C G := by
    rw [hr', curry_app_vertex]
    exact congrArg _ H.h₁
  have hv (i : Fin 2) : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      uncurry (squareTopEdge S) =
        (functionSpaceVertexEquiv _ C).symm (S.app (op ⦋0⦌) (squareShapeVertex i 0)) :=
    sliceLeft_uncurry (squareTopEdge S) (stdSimplex.obj₀Equiv.symm i)
  let H' := simplicialHomotopyOfCylinder (g := F) (uncurry (squareTopEdge S)) (hv 0)
    ((hv 1).trans (by rw [h₁₀, Equiv.symm_apply_apply]))
  have hH' : H'.h = uncurry (squareTopEdge S) := rfl
  refine ⟨_, H', ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · exact isGapped_of_isCofiberSequence hC
      (((hC.functorCategory _).isFiberSequence_iff_isCofiberSequence _).1 hS)
      (by rwa [h₁₀, Equiv.symm_apply_apply]) (by rwa [h₁₁, Equiv.symm_apply_apply])
  · refine (isIso_natTransComponent_natTransHom_iff _ a).2 ?_
    have h : IsEquivalenceEdge (squareTopEdge (sliceRight (uncurry S) a)) := by
      refine isEquivalenceEdge_squareTopEdge (hS' a) ?_
      rw [sliceRight_app_zero, ← sliceLeft_app_zero, sliceLeft_uncurry, h₁₁,
        Equiv.symm_apply_apply]
      exact ha
    rw [sliceRight_uncurry] at h
    rw [hH', sliceRight_uncurry]
    exact h
  · have h := (isIso_natTransComponent_natTransHom_iff H a).1 ha
    rw [← sliceLeft_uncurry, sliceLeft_app_zero, ← sliceRight_app_zero]
    refine isZero_of_isEquivalenceEdge_squareRightEdge (hS' a) ?_
    rw [← sliceRight_curry, ← hr] at h
    rwa [sliceRight_uncurry]

/-- Let `f` be an order-preserving map with `i ≤ f i`. Every gapped object `F` receives a
transformation from a gapped object `Z` which is zero at the pairs fixed by `f`. The transformation
is an isomorphism at the pairs `(i, j)` for which `F (f i, f j)` is zero. -/
theorem IsGapped.exists_fiber_map (hC : IsStable C) {F : nerve (OrderedPairs I) ⟶ C}
    (hF : IsGapped F) (f : I →o I) (hf : ∀ i, i ≤ f i) :
    ∃ (Z : nerve (OrderedPairs I) ⟶ C) (H : SSet.Homotopy Z F), IsGapped Z ∧
      (∀ a, IsZero C (F.app (op ⦋0⦌) ((OrderedPairs.map f).app _ a)) →
        IsIso (natTransComponent (natTransHom H) a)) ∧
        ∀ a, (OrderedPairs.map f).app _ a = a → IsZero C (Z.app (op ⦋0⦌) a) := by
  let α : 𝟭 (OrderedPairs I) ⟶ Monotone.functor
      (f := fun p : OrderedPairs I ↦ (⟨(f p.1.1, f p.1.2), f.monotone p.2⟩ : OrderedPairs I))
      fun _ _ h ↦ ⟨f.monotone h.1, f.monotone h.2⟩ :=
    { app p := homOfLE ⟨hf _, hf _⟩ }
  have h₀ : SSet.ι₀ ≫ nerveNatTransCylinder α = 𝟙 _ := ι₀_nerveNatTransCylinder α
  have h₁ : SSet.ι₁ ≫ nerveNatTransCylinder α = OrderedPairs.map f := ι₁_nerveNatTransCylinder α
  let H : SSet.Homotopy F (OrderedPairs.map f ≫ F) :=
    simplicialHomotopyOfCylinder (nerveNatTransCylinder α ≫ F)
      (by rw [reassoc_of% h₀]) (by rw [reassoc_of% h₁])
  have hH : H.h = nerveNatTransCylinder α ≫ F := rfl
  obtain ⟨Z, H', hZ, h₂, h₃⟩ := hF.exists_fiber hC (hF.map f) H
  refine ⟨Z, H', hZ, h₂, fun a ha ↦ h₃ a ((isIso_natTransComponent_natTransHom_iff H a).2 ?_)⟩
  have e : sliceRight (nerveNatTransCylinder α) a = SSet.const a := by
    refine nerve_hom_ext_of_vertices fun x ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    refine congrArg (fun x : (nerve (OrderedPairs I)) _⦋0⦌ ↦ x.obj 0) (Eq.trans ?_
      (by simp : a = (SSet.const a : (Δ[1] : SSet.{u}) ⟶ _).app _ (stdSimplex.obj₀Equiv.symm i)))
    rw [sliceRight_app_zero, ← sliceLeft_app_zero]
    fin_cases i
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) a
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) a).trans ha
  have h : sliceRight H.h a = SSet.const (F.app _ a) := by
    rw [hH, sliceRight, ← Category.assoc, ← sliceRight, e, SSet.const_comp]
  rw [h]
  exact isEquivalenceEdge_const _

end HigherAlgebra.GappedObjects
