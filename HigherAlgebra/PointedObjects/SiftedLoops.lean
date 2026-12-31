module

public import HigherAlgebra.Pointed.LoopFunctor
public import HigherToposTheory.Chapter5.SiftedSimplicialSets
public import HigherToposTheory.Chapter7.IteratedLoopObjects
public import HigherToposTheory.Chapter7.PointedConnectedObjectsInfinityTopos
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.PointedObjects.ConnectedColimits
import HigherAlgebra.PointedObjects.GroupColimits
import HigherAlgebra.Stable.PointwiseSquares
import HigherAlgebra.Stable.SuspensionObjects
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.FullSubcategoryCocompletion
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.PointedObjectsFibration
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.EilenbergMacLaneClassification

/-!
# Loops on connected pointed objects preserve sifted colimits

For the loop transitions of HA 1.4.3.9, first lift the entire cone to the
connected pointed objects. Apply the Čech equivalence of HTT 7.2.2.11,
compute the colimit of group objects pointwise, and evaluate in degree one.
The forgetful functor detects this colimit by HTT 4.4.2.9. Finally compare
an arbitrary loop section to the Čech model by uniqueness of the pullback
in the functor category.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.SliceClassification
open HigherAlgebra.Pointed HigherAlgebra.Stable HigherAlgebra.Limits
open LeanFormalizations.Quasicategories (IsZero IsPointed IsFinal arrowEndpoint)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.PointedObjects

variable {X K : SSet.{u + 1}} [X.Quasicategory] [FunctorToTypes.Small.{u} K]

/-- Sources are final, hence their entire cone consists of equivalences.
Targets detect colimits indexed by weakly contractible shapes. -/
private theorem colimit_arrow (hX : IsInfinityTopos.{u, u + 1} X)
    (hK : IsWeaklyContractible K)
    {c : simplicialRightCone K ⟶ (pointedObjects X : SSet.{u + 1})} (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ (pointedObjects X).ι) := by
  have hs {A : SSet.{u + 1}} (f : A ⟶ (pointedObjects X : SSet.{u + 1})) (e : A _⦋1⦌) :
      IsIso (homMk (Edge.mk' ((f ≫ (pointedObjects X).ι ≫ arrowEndpoint X 0).app (op ⦋1⦌) e))) := by
    let p := f ≫ (pointedObjects X).ι ≫ arrowEndpoint X 0
    have ht (i : Fin 2) : IsFinal X (X.δ i (p.app (op ⦋1⦌) e)) := by
      rw [← SSet.δ_naturality_apply]
      exact isFinal_of_mem_pointedObjects (f.app (op ⦋0⦌) (A.δ i e)).property
    obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (ht 1)).isTerminal_homotopyCategory
    obtain ⟨t'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (ht 0)).isTerminal_homotopyCategory
    exact CategoryTheory.Limits.isIso_of_isTerminal t t' _
  refine (isColimitDiagram_functorSimplicialSet_iff _ (fun _ ↦
    hX.isPresentableQuasicategory.2 _)).2 fun s ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  fin_cases i
  · exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hK _
      (hs (simplicialRightConeDiagram.app K ≫ c)) _ rfl).2 (hs c)
  · exact (isColimitDiagram_iff_comp_of_isLeftFibration _
      (isLeftFibration_pointedObjectsTarget hX.connectivityAmbient.exists_isFinal) hK c).1 hc

/-- After forgetting the pointing, looping is evaluation in degree one
of the group object corresponding to a connected pointed object. -/
private theorem cech_target (hX : IsInfinityTopos.{u, u + 1} X) :
    Subcomplex.homOfLE (connectedPointedObjects_le_pointedObjects X) ≫
        loopObject X hX.connectivityAmbient.hasZeroTruncationLimits ≫ pointedObjectsTarget X =
      cechUnderlyingGroupoidConnectedPointedToGroupObjects hX.connectivityAmbient ≫
        (groupObjects X).ι ≫ simplicialObjectEvaluation X 1 := by
  have e : (groupObjects (pointedObjects X)).ι ≫
        simplicialObjectEvaluation (pointedObjects X) 1 ≫ pointedObjectsTarget X =
      groupObjectsForget X hX.connectivityAmbient.admitsFiniteColimits_op ≫
        (groupObjects X).ι ≫ simplicialObjectEvaluation X 1 := by
    rw [simplicialObjectEvaluation_eq_evalAtDegree, simplicialObjectEvaluation_eq_evalAtDegree]
    rw [groupObjectsForget_ι_assoc, evalAtDegree, evalAtDegree, ihom_map_comp_evalAtVertex]
  rw [loopObject, Category.assoc, Category.assoc, e, ← Category.assoc (loopGroupObject _ _),
    loopGroupObject_forget, ← Category.assoc (pointedCechGroupObject _ _),
    pointedCechGroupObject_ι, ← Category.assoc
      (cechUnderlyingGroupoidConnectedPointedToGroupObjects _),
    cechUnderlyingGroupoidConnectedPointedToGroupObjects_ι, Category.assoc,
    Subcomplex.homOfLE_ι_assoc, Category.assoc]

private theorem colimit_connected (hX : IsInfinityTopos.{u, u + 1} X)
    (hK : HigherToposTheory.IsSifted K)
    {d : simplicialRightCone K ⟶ (connectedPointedObjects X : SSet.{u + 1})}
    (hd : IsColimitDiagram d) :
    IsColimitDiagram (d ≫ Subcomplex.homOfLE (connectedPointedObjects_le_pointedObjects X) ≫
      loopObject X hX.connectivityAmbient.hasZeroTruncationLimits ≫ pointedObjectsTarget X) := by
  let G := cechUnderlyingGroupoidConnectedPointedToGroupObjects hX.connectivityAmbient
  let : (groupObjects X : SSet.{u + 1}).Quasicategory := groupObjects_quasicategory _
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (connectedPointedObjects X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (simplicialObjectCategory X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hG : IsColimitDiagram (d ≫ G) :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      hX.isCategoricalEquivalence_connectedPointed_groupObjects d).2 hd
  have hι := (stableUnderColimitsOfShape_groupObjectProperty hX hK).isColimitDiagram_comp_ι
    (fun f ↦ exists_colimitDiagram_functorSimplicialSet f
      fun _ ↦ hX.isPresentableQuasicategory.2 _) hG
  rw [cech_target hX, simplicialObjectEvaluation_eq_evalAtDegree, evalAtDegree]
  exact (isColimitDiagram_functorSimplicialSet_iff _ (fun _ ↦
    hX.isPresentableQuasicategory.2 _)).1 hι _

/-- The Čech loop functor on pointed objects of an ∞-topos preserves a small
sifted colimit if the objects in the indexing diagram have connected targets.
Connectivity of the colimit is a consequence. -/
public theorem isColimitDiagram_comp_loopObject (hX : IsInfinityTopos.{u, u + 1} X)
    (hK : HigherToposTheory.IsSifted K)
    {c : simplicialRightCone K ⟶ (pointedObjects X : SSet.{u + 1})} (hc : IsColimitDiagram c)
    (h : ∀ k : K _⦋0⦌, IsConnectedObject ((simplicialRightConeDiagram.app K ≫
      c ≫ pointedObjectsTarget X).app (op ⦋0⦌) k)) :
    IsColimitDiagram (c ≫ loopObject X hX.connectivityAmbient.hasZeroTruncationLimits) := by
  have hf := isLeftFibration_pointedObjectsTarget hX.connectivityAmbient.exists_isFinal
  have ht := (isColimitDiagram_iff_comp_of_isLeftFibration _ hf hK.isWeaklyContractible c).1 hc
  have ha := isConnectedObject_colimitConeApex hX hK.isWeaklyContractible ht h
  have hb (v : (pointedObjects X : SSet.{u + 1}) _⦋0⦌) (hv :
      IsConnectedObject ((pointedObjectsTarget X).app (op ⦋0⦌) v)) :
      connectedPointedObjectProperty X (mk v.val) :=
    ⟨isFinal_of_mem_pointedObjects v.property, hv⟩
  obtain ⟨d, he, hd⟩ := (colimit_arrow hX hK.isWeaklyContractible hc).exists_lift_fullSubcategory
    (Q := connectedPointedObjectProperty X) (fun k ↦ hb _ (h k)) (hb _ ha)
  have e : d ≫ Subcomplex.homOfLE (connectedPointedObjects_le_pointedObjects X) = c := by
    apply (cancel_mono (pointedObjects X).ι).1
    exact he
  subst c
  exact (isColimitDiagram_iff_comp_of_isLeftFibration _ hf hK.isWeaklyContractible _).2
    (colimit_connected hX hK hd)

private theorem loopSectionPullback {D : SSet.{u}} [D.Quasicategory] (hp : IsPointed D)
    {t} (ht : IsLoopSection (C := D) t) :
    ∃ o : ((ihom D).obj D) _⦋0⦌, IsZero ((ihom D).obj D) o ∧
      ∃ φ ψ : mk o ⟶ mk (functionSpaceVertexEquiv D D (𝟙 D)),
        IsPullbackObject φ ψ (functionSpaceVertexEquiv D D (loopFunctor t)) := by
  let : ((ihom D).obj D).Quasicategory := functorSimplicialSet_quasicategory D D
  let q := swapFamily t
  have pb : IsPullbackSquare q := by
    refine isPullbackSquare_functor_of_pointwise fun x ↦ ?_
    unfold q
    rw [swapFamily_evaluation]
    exact (ht.isLoopSquare x).isPullbackSquare
  have zero (i j : Fin 2) (h : ∀ x : D _⦋0⦌,
      IsZero D ((evalAtVertex (squareShapeVertex i j) D).app (op ⦋0⦌) (t.app (op ⦋0⦌) x))) :
      IsZero ((ihom D).obj D) (q.app (op ⦋0⦌) (squareShapeVertex i j)) := by
    apply (isZero_functor_iff hp _).mpr
    intro x
    unfold q
    rw [swapFamily_app, evalAtVertex_app_functionSpaceVertexEquiv]
    exact h x
  have ha := zero 1 0 fun x ↦ (ht.isLoopSquare x).one_zero
  have hb := zero 0 1 fun x ↦ (ht.isLoopSquare x).zero_one
  obtain ⟨e⟩ := nonempty_iso_of_isZero ha hb
  obtain ⟨_, _, _, _, sides⟩ := exists_isSquareWithSides q
  let o := q.app (op ⦋0⦌) (squareShapeVertex 1 0)
  have hs : ∃ φ ψ : mk o ⟶ mk (q.app (op ⦋0⦌) (squareShapeVertex 1 1)),
      IsPullbackObject φ ψ (q.app (op ⦋0⦌) (squareShapeVertex 0 0)) :=
    ⟨_, _, ((pb.isPullbackObject sides).symm.isIso_comp e.hom).symm⟩
  refine ⟨o, ha, ?_⟩
  unfold q at hs
  rw [swapFamily_app, swapFamily_app, ht.comp_evalAtVertex_one_one] at hs
  exact hs

/-- Every choice of loop section on pointed objects induces a functor naturally
equivalent to the underlying pointed object of the Čech loop group. -/
private theorem loopComparison (hX : IsInfinityTopos.{u, u + 1} X) {t}
    (ht : IsLoopSection (C := (pointedObjects X : SSet.{u + 1})) t)
    (hL : GroupoidResolution.HasZeroTruncationLimits X) :
    AreHomotopic (loopFunctor t) (loopObject X hL) := by
  let D := (pointedObjects X : SSet.{u + 1})
  let : D.Quasicategory := pointedObjects_quasicategory _
  let : ((ihom D).obj D).Quasicategory := functorSimplicialSet_quasicategory D D
  have hp : IsPointed D := exists_isZeroObject_pointedObjects hX.connectivityAmbient.exists_isFinal
  obtain ⟨o, ho, φ, ψ, ha⟩ := loopSectionPullback hp ht
  obtain ⟨φ', ψ', hb⟩ := isPullbackObject_comp_loopObject (hL := hL) (𝟙 D) ho
  rw [Category.id_comp] at hb
  rw [hom_ext_of_isZero_left ho φ φ', hom_ext_of_isZero_left ho ψ ψ'] at ha
  exact (areHomotopic_iff_nonempty_iso _ _).mpr (ha.nonempty_iso hb)

/-- The same preservation theorem for any choice of a loop section, as
used for the tower of pointed objects in HA 1.4.3.9. -/
public theorem isColimitDiagram_comp_loopFunctor (hX : IsInfinityTopos.{u, u + 1} X)
    (hK : HigherToposTheory.IsSifted K)
    {t} (ht : IsLoopSection (C := (pointedObjects X : SSet.{u + 1})) t)
    {c : simplicialRightCone K ⟶ (pointedObjects X : SSet.{u + 1})} (hc : IsColimitDiagram c)
    (h : ∀ k : K _⦋0⦌, IsConnectedObject ((simplicialRightConeDiagram.app K ≫
      c ≫ pointedObjectsTarget X).app (op ⦋0⦌) k)) :
    IsColimitDiagram (c ≫ loopFunctor t) := by
  let : (pointedObjects X : SSet.{u + 1}).Quasicategory := pointedObjects_quasicategory _
  exact (isColimitDiagram_comp_iff_of_areHomotopic
    (loopComparison hX ht hX.connectivityAmbient.hasZeroTruncationLimits) c).2
      (isColimitDiagram_comp_loopObject hX hK hc h)

end HigherAlgebra.PointedObjects
