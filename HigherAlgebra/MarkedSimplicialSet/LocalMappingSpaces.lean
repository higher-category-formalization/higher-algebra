module

public import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyneOver
public import HigherAlgebra.MarkedSimplicialSet.TensorCotensor
public import HigherAlgebra.SimplicialCategory.LocalEquivalences

/-!
# Mapping spaces into local marked simplicial sets over a base

Let `T` be a set of edges of `S` that contains the degenerate edges, and let `Z` be an object of
`MarkedOver T` that is local for the left marked anodyne maps. For a cofibration `i : A ⟶ B` the
restriction `Map(B, Z) ⟶ Map(A, Z)` is a left fibration, because the pushout tensor of a cofibration
with a left anodyne map is left marked anodyne. The case of an initial object `A` shows that the
mapping spaces into `Z` are Kan complexes. A left fibration over a Kan complex is a Kan fibration.

The same argument for a map `F : X ⟶ Y` between local objects that lifts against the left marked
anodyne maps shows that `F` lifts against the pushout tensors of cofibrations with anodyne maps.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialCategory HomotopicalAlgebra Limits
open MorphismProperty Opposite SSet
open HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.MarkedOver

attribute [local instance] KanModelStructure.originalKanModel

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)} (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T)
  [HasFiniteColimits (MarkedOver T)] [HasFiniteLimits (MarkedOver T)]

include hT

/-- A cofibration induces left fibrations on the mapping spaces into local objects. -/
theorem isLeftFibration_precomp {Z A B : MarkedOver T} (hZ : IsLocal (leftMarkedAnodyneOver T) Z)
    (i : A ⟶ B) (hi : cofibrations T i) : IsLeftFibration (precomp i Z) := by
  rw [isLeftFibration_iff_leftFibrations]
  intro K L j hj
  rw [← pushoutTensor_hasLift_iff_precomp (tensorCotensor hT)]
  exact hZ _ (leftMarkedAnodyneOver_pushoutObjObj' hT hi (le_llp_rlp _ _ hj) _)

/-- The mapping spaces into a local object are Kan complexes. -/
theorem kanComplex_mapping (A : MarkedOver T) {Z : MarkedOver T}
    (hZ : IsLocal (leftMarkedAnodyneOver T) Z) : (A ⟶[SSet.{u}] Z).KanComplex := by
  refine (isLeftFibration_terminal_iff_kanComplex _).1 ?_
  have ht : IsTerminal ((⊥_ MarkedOver T) ⟶[SSet.{u}] Z) := by
    refine IsTerminal.ofUniqueHom (fun K ↦ (tensorCotensor hT).tensorHom.homEquiv
      ((initialIsInitial.isInitialObj ((tensorCotensor hT).tensor.flip.obj K)).to Z)) fun K m ↦ ?_
    apply (tensorCotensor hT).tensorHom.homEquiv.symm.injective
    exact (initialIsInitial.isInitialObj ((tensorCotensor hT).tensor.flip.obj K)).hom_ext _ _
  intro n k hk
  exact (HasLiftingProperty.iff_of_arrow_iso_right _
    (Arrow.isoMk (f := Arrow.mk (precomp (initial.to A) Z))
      (g := Arrow.mk (terminal.from (A ⟶[SSet.{u}] Z))) (Iso.refl _)
      (ht.uniqueUpToIso terminalIsTerminal) (terminalIsTerminal.hom_ext _ _))).1
    (isLeftFibration_precomp hT hZ _ (cofibrations_initial hT A) n k hk)

/-- A cofibration induces Kan fibrations on the mapping spaces into local objects. -/
theorem fibration_precomp {Z A B : MarkedOver T} (hZ : IsLocal (leftMarkedAnodyneOver T) Z)
    (i : A ⟶ B) (hi : cofibrations T i) : Fibration (precomp i Z) := by
  have := kanComplex_mapping hT A hZ
  exact fibration_of_isLeftFibration_of_kanComplex _ (isLeftFibration_precomp hT hZ i hi)

/-- Let `F` be a map between local objects that has the right lifting property for the left marked
anodyne maps. Then `F` lifts against the pushout tensors of cofibrations with anodyne maps. -/
theorem hasLiftingProperty_pushoutTensor_of_anodyneExtensions {X Y A B : MarkedOver T}
    {K L : SSet.{u}} (hX : IsLocal (leftMarkedAnodyneOver T) X)
    (hY : IsLocal (leftMarkedAnodyneOver T) Y) (F : X ⟶ Y) (hF : (leftMarkedAnodyneOver T).rlp F)
    (i : A ⟶ B) (j : K ⟶ L) (hi : cofibrations T i) (hj : anodyneExtensions j) :
    HasLiftingProperty (pushoutTensor (tensorCotensor hT) i j) F := by
  rw [pushoutTensor_hasLift_iff_mapping]
  let P := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{u} (MarkedOver T)) i F
  have hl : IsLeftFibration P.π := by
    rw [isLeftFibration_iff_leftFibrations]
    intro K' L' j' hj'
    rw [← pushoutTensor_hasLift_iff_mapping (tensorCotensor hT)]
    exact hF _ (leftMarkedAnodyneOver_pushoutObjObj' hT hi (le_llp_rlp _ _ hj') _)
  have hP : P.pt.KanComplex := by
    have h₁ : Fibration (precomp i Y) := fibration_precomp hT hY i hi
    have h₂ : Fibration P.fst := (fibration_iff _).2
      ((fibrations SSet.{u}).of_isPullback P.isPullback.flip ((fibration_iff _).1 h₁))
    have : IsFibrant (((eHomFunctor SSet.{u} (MarkedOver T)).obj (op A)).obj X) :=
      kanComplex_mapping hT A hX
    exact HomotopicalAlgebra.isFibrant_of_fibration P.fst
  have hf := fibration_of_isLeftFibration_of_kanComplex P.π hl
  rw [anodyneExtensions_eq_llp_rlp] at hj
  exact hj P.π fun _ _ k hk ↦ ((SSet.modelCategoryQuillen.fibration_iff _).1 hf) k hk

end HigherAlgebra.MarkedOver
