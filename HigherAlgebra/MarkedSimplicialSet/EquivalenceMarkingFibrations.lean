module

public import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import HigherAlgebra.MarkedSimplicialSet.AbsoluteEquivalences
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.SimplicialCategory.Recognition

/-!
# Categorical fibrations of ∞-categories with marked equivalences

A categorical fibration `f : C ⟶ D` of ∞-categories, with the equivalences of `C` and `D` marked, is
a fibration of marked simplicial sets. This means that it has the right lifting property for the
cofibrations that are weak equivalences (`rlp_equivalenceMarkingMap`).

We consider marked simplicial sets as marked simplicial sets over the point. The left marked anodyne
maps satisfy the conditions of `LocalizationData`, and the local objects are the ∞-categories with
marked equivalences.
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory Limits MonoidalClosed SSet
open HigherToposTheory (MarkedSSet simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedSSet
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra

private abbrev vertex : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)

private abbrev allEdges : Set ((Δ[1] : SSet.{u}) ⟶ Δ[0]) := Set.univ

private theorem hv (s : (Δ[0] : SSet.{u}) _⦋0⦌) : SSet.const s ∈ allEdges := trivial

private theorem exists_localizationData : ∃ (_ : HasFiniteLimits (MarkedOver allEdges.{u}))
    (_ : HasFiniteColimits (MarkedOver allEdges.{u})),
    LocalizationData (tensorCotensor hv) (MarkedOver.cofibrations allEdges.{u})
      (leftMarkedAnodyneOver allEdges.{u}) := by
  have := isLocallyPresentable hv.{u}
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u}
    (C := MarkedOver allEdges.{u})
  have : HasFiniteLimits (MarkedOver allEdges.{u}) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (MarkedOver allEdges.{u}) :=
    hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  refine ⟨inferInstance, inferInstance, ?_⟩
  exact {
    le := le_inf leftMarkedAnodyneOver_le_cofibrations fun A B i hi Z hZ ↦ by
      refine HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations ?_
      rintro _ _ _ ⟨n⟩
      rw [← pushoutTensor_hasLift_iff_precomp (tensorCotensor hv)]
      exact hZ _ (leftMarkedAnodyneOver_pushoutObjObj hv hi _)
    fibration_precomp i hi Z hZ := fibration_precomp hv hZ i hi
    pushoutTensor_mem i j hi hj := cofibrations_pushoutObjObj hv hi _
    initial_mem := cofibrations_initial hv
    eq_rlp_llp := by
      obtain ⟨I, _, hI⟩ := exists_cofibrations_eq_weakSaturation hv.{u}
      rw [hI, HigherToposTheory.rlp_weakSaturation,
        HigherToposTheory.weakSaturation_eq_llp_rlp_of_isLocallyPresentable] }

/-- The local objects over the point are the ∞-categories with marked equivalences. -/
private theorem isLocal_iff [HasTerminal (MarkedOver allEdges.{u})] {Z : MarkedOver allEdges.{u}} :
    IsLocal (leftMarkedAnodyneOver allEdges) Z ↔
      ∃ _ : Z.obj.left.obj.Quasicategory, Z.obj.left = equivalenceMarking Z.obj.left.obj := by
  have key [Z.obj.left.obj.Quasicategory] [InnerFibration Z.obj.hom.hom]
      (e : (Δ[1] : SSet.{u}) ⟶ Z.obj.left.obj) :
      HigherToposTheory.IsCocartesianEdge Z.obj.hom.hom e ↔
        HigherToposTheory.IsEquivalenceEdge e := by
    rw [isEquivalenceEdge_iff_nonempty_invStruct]
    have he : SSet.yonedaEquiv.symm (Edge.mk' (SSet.yonedaEquiv e)).edge = e :=
      SSet.yonedaEquiv.symm_apply_apply e
    constructor
    · intro h
      refine nonempty_invStruct_of_isCocartesianEdge (p := Z.obj.hom.hom) _ (he.symm ▸ h) ?_
      obtain ⟨I⟩ := (isEquivalenceEdge_iff_nonempty_invStruct _).1
        (HigherToposTheory.isEquivalenceEdge_const vertex.{u})
      refine ⟨I.ofEq ?_⟩
      exact congrArg SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.hom_ext _ (e ≫ Z.obj.hom.hom))
    · intro h
      have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 h
      exact he ▸ isCocartesianEdge_of_isIso_homMk Z.obj.hom.hom (Edge.mk' (SSet.yonedaEquiv e))
  rw [isLocal_leftMarkedAnodyneOver_iff_isCocartesianEdge hv]
  constructor
  · rintro ⟨_, hm, -⟩
    have := quasicategory_of_innerFibration Z.obj.hom.hom
    refine ⟨this, eq_equivalenceMarking _ fun e ↦ ?_⟩
    rw [hm, ← isEquivalenceEdge_iff_nonempty_invStruct]
    exact (and_iff_right trivial).trans (key e)
  · rintro ⟨_, hm⟩
    have : InnerFibration Z.obj.hom.hom :=
      (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
    refine ⟨this, ?_, fun x e _ _ ↦ ⟨SSet.const (SSet.yonedaEquiv x), ?_, ?_, ?_⟩⟩
    · refine Set.ext fun e ↦ Iff.trans ?_ ((key e).symm.trans (and_iff_right trivial).symm)
      have h {X : MarkedSSet.{u}} [X.obj.Quasicategory] (hX : X = equivalenceMarking X.obj)
          (e : (Δ[1] : SSet.{u}) ⟶ X.obj) :
          e ∈ X.marked ↔ HigherToposTheory.IsEquivalenceEdge e := by
        obtain ⟨C, m, hc⟩ := X
        obtain ⟨-, h⟩ := MarkedSSet.mk.inj hX
        exact Set.ext_iff.1 (eq_of_heq h) e
      exact h hm e
    · exact Z.obj.left.const_mem _
    · refine (SSet.comp_const _ _).trans ?_
      exact (SSet.yonedaEquiv_symm_zero _).symm.trans (SSet.yonedaEquiv.symm_apply_apply x)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A categorical fibration of ∞-categories, with the equivalences marked, has the right lifting
property for the cofibrations of marked simplicial sets that are weak equivalences. -/
theorem rlp_equivalenceMarkingMap {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hf : IsCategoricalFibration f) :
    (MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp (equivalenceMarkingMap f) := by
  obtain ⟨_, _, H⟩ := exists_localizationData.{u}
  intro A B i ⟨hi, hi'⟩
  have hl (E : SSet.{u}) [E.Quasicategory] : IsLocal (leftMarkedAnodyneOver allEdges)
      ((const (hv vertex)).obj (equivalenceMarking E)) := isLocal_iff.2 ⟨‹_›, rfl⟩
  have h := H.rlp_of_isLocal (hl C) (hl D) ((const (hv vertex)).map (equivalenceMarkingMap f))
    (fun i j ↦ hasLiftingProperty_pushoutTensor_of_anodyneExtensions hv (hl C) (hl D) _
      ((leftMarkedAnodyneOver_rlp_iff_isCategoricalFibration hv (fun _ _ _ _ ↦ trivial)
        (hl C) (hl D) _).2 hf) i j) ((const (hv vertex)).map i) ⟨?_, ?_⟩
  · refine ⟨fun {a b} sq ↦ ?_⟩
    have sq' : CommSq ((const (hv vertex)).map a) ((const (hv vertex)).map i)
        ((const (hv vertex)).map (equivalenceMarkingMap f)) ((const (hv vertex)).map b) :=
      ⟨by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, sq.w]⟩
    exact ⟨⟨⟨sq'.lift.hom.left, congrArg (·.hom.left) sq'.fac_left,
      congrArg (·.hom.left) sq'.fac_right⟩⟩⟩
  · exact hi
  · intro Z hZ
    obtain ⟨_, hZ⟩ := isLocal_iff.1 hZ
    let e : fiberObj vertex Z ≅ equivalenceMarking Z.obj.left.obj :=
      (fiber vertex).mapIso (constIso (hv vertex) Z (stdSimplex.isTerminalObj₀.hom_ext _ _)).symm ≪≫
        fiberConstIso (hv vertex) Z.obj.left ≪≫ eqToIso hZ
    obtain ⟨j⟩ := nonempty_precomp_const_map_iso (hv vertex) i e
    exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff j).2
      ((absoluteCartesianEquivalences_iff i).1 hi' _)

end HigherAlgebra
