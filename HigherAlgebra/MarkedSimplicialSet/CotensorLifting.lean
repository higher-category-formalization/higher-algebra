module

public import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyneOver
public import HigherAlgebra.MarkedSimplicialSet.TensorCotensor
public import HigherAlgebra.SimplicialCategory.LocalEquivalences
import HigherToposTheory.Appendix.TerminalExtension
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace

/-!
# Lifting properties of cotensors of marked simplicial sets over a base

Let `T` be a set of edges of `S` that contains the degenerate edges, and let `Z` be an object of
`MarkedOver T` that is local for the left marked anodyne maps. For a map `j : K ⟶ L` of simplicial
sets there is a restriction map `Z ^ L ⟶ Z ^ K`.

* The objects `Z ^ K` are local for the left marked anodyne maps (`isLocal_cotensor`).
* If `j` is a monomorphism, then the restriction map has the right lifting property for the left
  marked anodyne maps (`leftMarkedAnodyneOver_rlp_cotensorMap`).
* If `j` is left anodyne, then the restriction map has the right lifting property for all
  cofibrations (`cofibrations_rlp_cotensorMap`).
* A cofibration that lifts against `Z` also lifts against `Z ^ Δ[n]`
  (`hasLiftingProperty_cotensor_stdSimplex`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.SimplicialCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.TerminalExtension (hasLiftingProperty_iff_of_isTerminal)
open LeanFormalizations.Quasicategories (leftAnodyneExtensions leftAnodyneExtensions_initialVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

noncomputable section

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)} (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T)

/-- The cotensor `Z ^ K`. -/
abbrev cotensor (K : SSet.{u}) (Z : MarkedOver T) : MarkedOver T :=
  ((tensorCotensor hT).cotensor.obj (op K)).obj Z

/-- The restriction `Z ^ L ⟶ Z ^ K` along `j : K ⟶ L`. -/
abbrev cotensorMap {K L : SSet.{u}} (j : K ⟶ L) (Z : MarkedOver T) :
    cotensor hT L Z ⟶ cotensor hT K Z :=
  ((tensorCotensor hT).cotensor.map j.op).app Z

variable [HasTerminal (MarkedOver T)]

/-- An object is local for the left marked anodyne maps if and only if its map to `S` has the right
lifting property for them. -/
theorem isLocal_leftMarkedAnodyneOver_iff {Z : MarkedOver T} (f : Z ⟶ base hT) :
    IsLocal (leftMarkedAnodyneOver T) Z ↔ (leftMarkedAnodyneOver T).rlp f :=
  forall₃_congr fun _ _ i ↦ imp_congr_right fun _ ↦
    hasLiftingProperty_iff_of_isTerminal i _ f terminalIsTerminal (isTerminalBase hT)

/-- The tensor of `i` with `K` lifts against `Z` if and only if `i` lifts against `Z ^ K`. -/
theorem hasLiftingProperty_tensor_iff {A B : MarkedOver T} (i : A ⟶ B) (K : SSet.{u})
    (Z : MarkedOver T) :
    HasLiftingProperty (((tensor T).map i).app K) (terminal.from Z) ↔
      HasLiftingProperty i (terminal.from (cotensor hT K Z)) := by
  have : ((tensorCotensor hT).cotensor.obj (op K)).IsRightAdjoint :=
    ((tensorCotensor hT).tensorCotensor.adj K).isRightAdjoint
  refine (((tensorCotensor hT).tensorCotensor.adj K).hasLiftingProperty_iff i
    (terminal.from Z)).trans ?_
  exact (hasLiftingProperty_iff_of_isTerminal i _ _ terminalIsTerminal
    (IsTerminal.isTerminalObj ((tensorCotensor hT).cotensor.obj (op K)) _ terminalIsTerminal)).symm

/-- The cotensors of a local object for the left marked anodyne maps are local. -/
theorem isLocal_cotensor {Z : MarkedOver T} (hZ : IsLocal (leftMarkedAnodyneOver T) Z)
    (K : SSet.{u}) : IsLocal (leftMarkedAnodyneOver T) (cotensor hT K Z) := fun _ _ i hi ↦
  (hasLiftingProperty_tensor_iff hT i K Z).1 (hZ _ (leftMarkedAnodyneOver_tensor hi K))

variable [HasFiniteColimits (MarkedOver T)]

/-- The pushout tensor of `i` and `j : K ⟶ L` lifts against `Z` if and only if `i` lifts against the
restriction `Z ^ L ⟶ Z ^ K`. -/
theorem hasLiftingProperty_pushoutTensor_iff {A B : MarkedOver T} {K L : SSet.{u}} (i : A ⟶ B)
    (j : K ⟶ L) (Z : MarkedOver T) :
    HasLiftingProperty (pushoutTensor (tensorCotensor hT) i j) (terminal.from Z) ↔
      HasLiftingProperty i (cotensorMap hT j Z) := by
  have (K : SSet.{u}) : ((tensorCotensor hT).cotensor.obj (op K)).IsRightAdjoint :=
    ((tensorCotensor hT).tensorCotensor.adj K).isRightAdjoint
  exact (tensorCotensor hT).tensorCotensor.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (tensorCotensor hT).tensor i j).flip
    (Functor.PullbackObjObj.ofIsTerminal (tensorCotensor hT).cotensor j (terminal.from Z)
      terminalIsTerminal)

/-- Restriction along a monomorphism has the right lifting property for the left marked anodyne
maps. -/
theorem leftMarkedAnodyneOver_rlp_cotensorMap {Z : MarkedOver T}
    (hZ : IsLocal (leftMarkedAnodyneOver T) Z) {K L : SSet.{u}} (j : K ⟶ L) [Mono j] :
    (leftMarkedAnodyneOver T).rlp (cotensorMap hT j Z) := fun _ _ i hi ↦
  (hasLiftingProperty_pushoutTensor_iff hT i j Z).1
    (hZ _ (leftMarkedAnodyneOver_pushoutObjObj hT hi _))

/-- Restriction along a left anodyne map has the right lifting property for the cofibrations. -/
theorem cofibrations_rlp_cotensorMap {Z : MarkedOver T}
    (hZ : IsLocal (leftMarkedAnodyneOver T) Z) {K L : SSet.{u}} (j : K ⟶ L)
    (hj : leftAnodyneExtensions j) : (cofibrations T).rlp (cotensorMap hT j Z) := fun _ _ i hi ↦
  (hasLiftingProperty_pushoutTensor_iff hT i j Z).1
    (hZ _ (leftMarkedAnodyneOver_pushoutObjObj' hT hi hj _))

/-- If the pushout tensor of `i` with the inclusion of the empty simplicial set into `K` lifts
against `Z`, then the tensor of `i` with `K` lifts against `Z`. -/
theorem hasLiftingProperty_tensor_of_pushoutTensor {Z A B : MarkedOver T} (i : A ⟶ B)
    {K : SSet.{u}} (h : HasLiftingProperty
      (pushoutTensor (tensorCotensor hT) i (⊥ : K.Subcomplex).ι) (terminal.from Z)) :
    HasLiftingProperty (((tensor T).map i).app K) (terminal.from Z) := by
  rw [hasLiftingProperty_pushoutTensor_iff] at h
  rw [hasLiftingProperty_tensor_iff hT]
  let I := (⊥ : K.Subcomplex)
  have hI : IsInitial (I : SSet.{u}) := Subcomplex.isInitialBot
  have hL (X : MarkedOver T) : ((tensor T).obj X).IsLeftAdjoint :=
    ((tensorHomAdjunction T).adj X).isLeftAdjoint
  have ht : IsTerminal (cotensor hT (I : SSet.{u}) Z) :=
    IsTerminal.ofUniqueHom (fun X ↦ (tensorCotensor hT).tensorCotensor.homEquiv
        ((hI.isInitialObj ((tensor T).obj X)).to Z)) fun X m ↦ by
      apply (tensorCotensor hT).tensorCotensor.homEquiv.symm.injective
      exact (hI.isInitialObj ((tensor T).obj X)).hom_ext _ _
  exact (hasLiftingProperty_iff_of_isTerminal i _ _ terminalIsTerminal ht).2 h

/-- Let `Z` be local for the left marked anodyne maps. A cofibration that lifts against `Z` also
lifts against `Z ^ Δ[n]`. -/
theorem hasLiftingProperty_cotensor_stdSimplex {Z : MarkedOver T}
    (hZ : IsLocal (leftMarkedAnodyneOver T) Z) {A B : MarkedOver T} (i : A ⟶ B)
    (hi : cofibrations T i) (h : HasLiftingProperty i (terminal.from Z)) (n : ℕ) :
    HasLiftingProperty i (terminal.from (cotensor hT Δ[n] Z)) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  have h₁ := cofibrations_rlp_cotensorMap hT hZ v (leftAnodyneExtensions_initialVertex n) i hi
  have h₂ : HasLiftingProperty i (terminal.from (cotensor hT Δ[0] Z)) := by
    rw [← hasLiftingProperty_tensor_iff]
    let e (X : MarkedOver T) : ((tensor T).obj X).obj Δ[0] ≅ X :=
      have := isIso_tensorFst_point X
      asIso (tensorFst X Δ[0])
    exact (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoMk (e A) (e B) (tensor_map_app_comp_tensorFst i Δ[0]).symm) _).2 h
  rw [← terminal.comp_from (cotensorMap hT v Z)]
  infer_instance

end

end HigherAlgebra.MarkedOver
