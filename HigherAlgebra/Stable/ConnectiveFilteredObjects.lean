module

public import HigherAlgebra.Homology.FirstQuadrantSpectralObject
public import HigherAlgebra.Stable.FilteredObjectConvergence
import HigherAlgebra.Pointed.FiberUniqueness
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Stable.TruncationExchange
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# Filtered objects with connective layers

Let `C` be a stable quasicategory with a t-structure, and let `X` be a functor from the integers to
`C`. We say that `X` has connective layers if `X m` is zero for `m < 0` and the cofiber of
`X m ⟶ X (m + 1)` is in degrees `≥ m + 1` for `m ≥ -1`. An example is the skeletal filtration of a
simplicial object with connective terms.

For such an `X` the cofiber of `X i ⟶ X m` is in degrees `≥ i + 1` for all `-1 ≤ i ≤ m`. The proof
is by induction on `m`: the cofiber of `X i ⟶ X (m + 1)` is an extension of the cofibers of
`X m ⟶ X (m + 1)` and of `X i ⟶ X m`. It follows that the spectral object of the homotopy objects of
`X` satisfies the vanishing conditions of a first quadrant spectral sequence.

The file starts with two statements on the homotopy objects `π n`: the object `π n x` is zero if `x`
is in degrees `> n`, and a map with cofiber in degrees `> n + 1` gives an isomorphism on `π n`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.GappedObjects HigherAlgebra.Limits HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open SSet (mapHomotopyCategory Edge)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Stable

section HeartFunctor

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A}
  [HasShift C.HomotopyCategory ℤ] [Abelian A] [Preadditive C.HomotopyCategory]
  [HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] [(heartFunctor π₀ e).IsHomological]

/-- The homotopy object `π n x` is zero if `x` is in degrees `≥ m` and `n < m`. -/
theorem IsDoubleTruncation.isZero_heartFunctor (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsDoubleTruncation P Q π₀) (hσ : IsSuspensionSection σ)
    (ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) {n m : ℤ} (hn : n < m) {x : C _⦋0⦌}
    (hx : shift P m (mk x)) : IsZero ((heartFunctor π₀ e).obj ((mk x)⟦-n⟧)) := by
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  obtain ⟨i⟩ := hC.nonempty_shiftFunctor_iso hσ hτ ι (-n)
  let y := (shiftFunctor σ τ (-n)).app (op ⦋0⦌) x
  have hy : shift P 1 (mk y) := h.shift_left_antitone hC (show 1 ≤ m + -n by lia) _
    (hC.shift_shiftFunctor_app h.1 hσ hτ hx (-n))
  have hz := hπ.isZero_of_left hC (h.isTruncationPair_right hC) h.2.2.2.1.1 hy
  -- The object `π₀ y` of the heart is isomorphic to `π₀ (π₀ y)`, and `π₀ y` is zero in `C`.
  obtain ⟨j⟩ := hπ.areHomotopic_ι_comp.nonempty_mapHomotopyCategory_iso
  refine ((heartFunctor π₀ e).map_isZero (isZero_homotopyCategory hz)).of_iso ?_
  exact (heartFunctor π₀ e).mapIso (i.app (mk x)) ≪≫
    ((mapHomotopyCategory e ⋙ nerveHomotopyCategoryFunctor A).mapIso
      (j.app (mk (π₀.app (op ⦋0⦌) y)))).symm

/-- Let `f` be the first arrow of a cofiber sequence, and let the cofiber be in degrees `≥ m`. Then
`π n f` is an isomorphism for `n + 1 < m`. -/
theorem IsDoubleTruncation.isIso_heartFunctor_map (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsDoubleTruncation P Q π₀) (hσ : IsSuspensionSection σ)
    {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)} (H : IsSuspensionTriangulation σ ι)
    {n m : ℤ} (hn : n + 1 < m) {x y : C _⦋0⦌} {f : mk x ⟶ mk y}
    {τ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C} (hτ : IsCofiberSequence τ)
    (hf : Represents (squareTopEdge τ) f)
    (hz : shift P m (mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    IsIso ((heartFunctor π₀ e).map (f⟦-n⟧')) := by
  obtain ⟨g, hg⟩ := exists_represents (squareRightEdge τ) hf.app_one rfl
  have hfg : RepresentsCofiberSequence τ f g := ⟨hτ, hf, hg⟩
  obtain ⟨δ, hδ, -⟩ := hfg.existsUnique_isBoundaryMap
    (hσ.isSuspensionSquare x).toIsZeroSquare
  have hT := (H _ _ _ f g δ).1 ⟨τ, hfg, hδ⟩
  have hz' {k : ℤ} (hk : k < m) : IsZero ((heartFunctor π₀ e).obj
      ((mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)))⟦-k⟧)) := hπ.isZero_heartFunctor hC h hσ ι hk hz
  let : (heartFunctor π₀ e).ShiftSequence ℤ := .tautological _ _
  have h₁ : Epi (((heartFunctor π₀ e).shift (-n)).map f) :=
    ((heartFunctor π₀ e).homologySequence_epi_shift_map_mor₁_iff _ hT (-n)).2
      ((hz' (show n < m by lia)).eq_of_tgt _ _)
  have h₂ : Mono (((heartFunctor π₀ e).shift (-n)).map f) :=
    ((heartFunctor π₀ e).homologySequence_mono_shift_map_mor₁_iff _ hT (-(n + 1)) (-n)
      (by lia)).2 ((hz' hn).eq_of_src _ _)
  exact isIso_of_mono_of_epi (((heartFunctor π₀ e).shift (-n)).map f)

end HeartFunctor

section Cofibers

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {X : nerve (ULift.{u} ℤ) ⟶ C} {Y : nerve (OrderedPairs (WithBot (ULift.{u} ℤ))) ⟶ C}

/-- A filtered object `X` has connective layers if `X m` is zero for `m < 0` and the cofiber of
`X m ⟶ X (m + 1)` is in degrees `≥ m + 1` for `m ≥ -1`. -/
structure HasConnectiveLayers (P : ObjectProperty C.HomotopyCategory)
    (X : nerve (ULift.{u} ℤ) ⟶ C) : Prop where
  /-- The filtered object is zero in negative degrees. -/
  isZero {m : ℤ} (hm : m < 0) :
    LeanFormalizations.Quasicategories.IsZero C (X.app (op ⦋0⦌) (nerveEquiv.symm ⟨m⟩))
  /-- The cofiber of `X m ⟶ X (m + 1)` is in degrees `≥ m + 1`. -/
  shift_cofiber {m : ℤ} (hm : -1 ≤ m) {τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hτ : IsCofiberSequence τ)
    (hτ' : squareTopEdge τ = SSet.yonedaEquiv.symm ((nerve.edgeMk
      (homOfLE (show (⟨m⟩ : ULift.{u} ℤ) ≤ ⟨m + 1⟩ from (Int.lt_succ m).le))).map X).edge) :
    shift P (m + 1) (mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1)))

variable (hC : IsStable C) (h : IsTStructure P Q) (hX : HasConnectiveLayers P X)
  (hY : IsExtension X Y)
include hC h hX hY

/-- The object `Y (i, m)` of an extension of `X` is in degrees `≥ i + 1`, for `-1 ≤ i ≤ m`. -/
theorem HasConnectiveLayers.shift_value {i m : ℤ} (hi : -1 ≤ i) (him : i ≤ m) :
    shift P (i + 1) (SSet.HomotopyCategory.mk (Y.app (op ⦋0⦌)
      (nerveEquiv.symm ⟨(intToWithBot i, intToWithBot m), intToWithBot.monotone him⟩))) := by
  have hP := h.isTruncationPair hC (i + 1)
  induction m, him using Int.leInduction with
  | base => exact (hP.left_iff hC).2 fun b _ ↦ ⟨hom_ext_of_isZero_left (hY.1.1 _)⟩
  | succ m him ih =>
    have hs := (isGapped_iff_isCofiberSequence Y).1 hY.1 _ _ _ (intToWithBot.monotone him)
      (intToWithBot.monotone (Int.lt_succ m).le)
    have hs' := (isGapped_iff_isCofiberSequence Y).1 hY.1 _ _ _ (bot_le : ⊥ ≤ intToWithBot m)
      (intToWithBot.monotone (Int.lt_succ m).le)
    have key := hX.shift_cofiber (hi.trans him) hs' (hY.squareTopEdge_cornerSquare _)
    obtain ⟨f, g, hfg⟩ :=
      ((hC.isFiberSequence_iff_isCofiberSequence _).2 hs).exists_hasFiberSequence
    rw [cornerSquare_app] at key
    have key' := hP.left_of_hasFiberSequence hC hfg (by rw [cornerSquare_app]; exact ih)
      (by rw [cornerSquare_app]; exact h.shift_left_antitone hC (by lia) _ key)
    rwa [cornerSquare_app] at key'

/-- The cofiber of `X i ⟶ X m` is in degrees `≥ i + 1`, for `-1 ≤ i ≤ m`. -/
theorem HasConnectiveLayers.shift_cofiber_of_le {i m : ℤ} (hi : -1 ≤ i) (him : i ≤ m)
    {τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hτ : IsCofiberSequence τ)
    (hτ' : squareTopEdge τ = SSet.yonedaEquiv.symm ((nerve.edgeMk
      (homOfLE (show (⟨i⟩ : ULift.{u} ℤ) ≤ ⟨m⟩ from him))).map X).edge) :
    shift P (i + 1) (SSet.HomotopyCategory.mk (τ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
  have hs := (isGapped_iff_isCofiberSequence Y).1 hY.1 _ _ _ (bot_le : ⊥ ≤ intToWithBot i)
    (intToWithBot.monotone him)
  obtain ⟨j⟩ := hτ.nonempty_iso hs (hτ'.trans (hY.squareTopEdge_cornerSquare _).symm)
  have := (h.isTruncationPair hC (i + 1)).isClosedUnderIsomorphisms_left
  refine (ObjectProperty.prop_iff_of_iso _ j).2 ?_
  rw [cornerSquare_app]
  exact hX.shift_value hC h hY hi him

end Cofibers

section Homology

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A}
  [HasShift C.HomotopyCategory ℤ] [Abelian A] [Preadditive C.HomotopyCategory]
  [HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] [(heartFunctor π₀ e).IsHomological]
  {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}
  {X : nerve (ULift.{max w v} ℤ) ⟶ C}
  {Y : nerve (OrderedPairs (WithBot (ULift.{max w v} ℤ))) ⟶ C}
  {d : ∀ a b : OrderedPairs (WithBot (ULift.{max w v} ℤ)), a.1.2 = b.1.1 →
    (SSet.HomotopyCategory.mk (Y.app _ (nerveEquiv.symm b)) ⟶
      (mapHomotopyCategory (suspension σ)).obj
        (SSet.HomotopyCategory.mk (Y.app _ (nerveEquiv.symm a))))}

/-- Let `X` be a filtered object with connective layers. In the spectral object of the homotopy
objects of `X`, the objects at `(⊥, m)` are zero for `m < 0`, and the object `π n` at `(i, m)` is
zero for `n ≤ i`. -/
theorem HasConnectiveLayers.isConnectiveFiltration (hC : IsStable C) (h : IsTStructure P Q)
    (hX : HasConnectiveLayers P X) (hY : IsExtension X Y) (hπ : IsDoubleTruncation P Q π₀)
    (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ ι)
    (hd : ∀ {i j k : WithBot (ULift.{max w v} ℤ)} (hij : i ≤ j) (hjk : j ≤ k),
      IsBoundary σ Y hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) :
    ((hY.1.spectralObject hσ H d hd).homology (heartFunctor π₀ e)).IsConnectiveFiltration
      intToWithBot (fun _ ↦ bot_le) := by
  refine .of_layers (fun n m hm ↦ ?_) fun n m hm hn ↦ ?_
  · exact hY.isZero_column hσ H hd (N := -1) (fun m hm ↦ hX.isZero (by lia)) n m (by lia)
  · exact hπ.isZero_heartFunctor hC h hσ ι (show n < m + 1 by lia)
      (hX.shift_value hC h hY hm (Int.lt_succ m).le)

end Homology

end HigherAlgebra.Stable
