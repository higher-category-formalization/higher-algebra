module

public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
import all HigherAlgebra.FiniteSpaces.PointedInduction
import HigherAlgebra.PointedObjects.Free
import HigherAlgebra.Quasicategory.InitialObjectUndercategory
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# The pointed zero-sphere as a pushout

The evaluation functor in Higher Algebra 1.4.2.20 uses a marked coproduct.
The pushout model in 1.4.2.22 and 1.4.4.8 gives the same pointed object.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
  (squareRightEdge squareBottomEdge_braiding isPushoutSquare_braiding_iff)
open LeanFormalizations.Quasicategories (IsInitial IsFinal)
open HigherAlgebra.FiniteSpaces HigherAlgebra.PointedObjects
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

/-- In a pushout of two final finite spaces over an initial one, marking
the right edge gives a representative of the pointed zero-sphere. -/
public theorem isZeroSphere_of_isPushoutSquare
    {s : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌}
    (σ : (Δ[1] : SSet.{u+1}) ⊗ Δ[1] ⟶ (finiteSpaces.{u} : SSet.{u+1}))
    (hi : IsInitial _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
    (ha : IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (hb : IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)))
    (hp : IsPushoutSquare σ)
    (he : squareRightEdge σ = (functionSpaceVertexEquiv _ _).symm s.val) :
    IsZeroSphere s := by
  let S : SSet.{u+1} := finiteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let pt : S _⦋0⦌ := (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app
    (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hpt : IsFinal S pt := isFinal_finiteSpaces_pt
  obtain ⟨F, hF⟩ := exists_leftAdjoint_pointedObjectsTarget
    exists_isFinal_finiteSpaces admitsFiniteColimits_finiteSpaces
  -- Transpose so that the prescribed right edge is the free pointing's marked leg.
  let b := σ.app (op ⦋0⦌) (squareShapeVertex 0 1)
  obtain ⟨e, he', ⟨i⟩⟩ := nonempty_iso_free_of_isPushoutSquare_initial
    (a := b) ha admitsFiniteColimits_finiteSpaces hF
    ((isPushoutSquare_braiding_iff σ).2 hp) hi rfl rfl
  rw [squareBottomEdge_braiding, he] at he'
  have hs : (finalUndercategoryToPointed ha).app (op ⦋0⦌)
      (undercategoryVertexOfEdge e) = s := by
    apply Subtype.ext
    change ((finalUndercategoryToPointed ha ≫ (pointedObjects S).ι).app (op ⦋0⦌) _) = _
    rw [finalUndercategoryToPointed_ι]
    have h := LocalEquivalences.underToArrows_edge (undercategoryVertexOfEdge e)
    have h' := (undercategoryArrow_vertexOfEdge e).trans he'
    rw [LocalEquivalences.undercategoryEdge, simplicialUndercategoryVertexEquiv_apply_val] at h
    have hedge := h.trans h'
    exact (arrowVertex_edgeOfArrowVertex _).symm.trans
      ((congrArg arrowVertex hedge).trans
        (Equiv.apply_symm_apply (functionSpaceVertexEquiv _ S) s.val))
  rw [hs] at i
  -- The unmarked summand is any final vertex. Transport it to the generator.
  obtain ⟨tb⟩ := ((SimplicialMap.isHFinal_iff_isFinal b).2 hb).isTerminal_homotopyCategory
  obtain ⟨tp⟩ := ((SimplicialMap.isHFinal_iff_isFinal pt).2 hpt).isTerminal_homotopyCategory
  let j := (mapHomotopyCategory F).mapIso (tb.uniqueUpToIso tp)
  -- Keep the marked leg and the colimit witness together when replacing the
  -- two equal summands in the free pointing formula by the constant family.
  let marked (f : ULift.{u+1} Bool → S _⦋0⦌) (ht : IsFinal S (f ⟨true⟩)) : Prop :=
    let q := fun a => (SSet.const (f a) : (Δ[0] : SSet.{u+1}) ⟶ S)
    let leg := simplicialUndercategoryChange (r := q ⟨true⟩) (Sigma.desc q)
      (Sigma.ι (fun _ : ULift.{u+1} Bool => (Δ[0] : SSet.{u+1})) ⟨true⟩) (𝟙 S)
      (by rw [Category.comp_id, Sigma.ι_comp_desc])
    ∃ c, IsInfinityColimit (Sigma.desc q) c ∧
      Nonempty (mk s ≅ mk ((leg ≫ finalUndercategoryToPointed ht).app (op ⦋0⦌) c))
  refine ⟨hpt, ?_⟩
  let f : ULift.{u+1} Bool → S _⦋0⦌ := fun a => if a.down then pt else pt
  have hm : marked f hpt := by
    obtain ⟨c, hc⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit S).mp
      admitsFiniteColimits_finiteSpaces _
      (Sigma.desc fun a => (SSet.const (f a) : (Δ[0] : SSet.{u+1}) ⟶ S))
    obtain ⟨k⟩ := nonempty_iso_leftAdjoint_coproductPointing hpt hF pt c hc
    exact ⟨c, hc, ⟨i ≪≫ j ≪≫ k⟩⟩
  change marked (fun _ => pt) hpt
  simpa only [f, ite_self] using hm

end HigherAlgebra.Spectra
