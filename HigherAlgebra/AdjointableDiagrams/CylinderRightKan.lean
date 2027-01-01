module

public import HigherAlgebra.AdjointableDiagrams.CylinderComma
public import HigherAlgebra.Quasicategory.InitialObjectUndercategory
public import HigherAlgebra.Quasicategory.FunctorSubcategories
public import HigherToposTheory.Chapter7.PointwiseRightKanRestriction
import HigherAlgebra.AdjointableDiagrams.CylinderMappingSpaces
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
-- Reuse the calculation of the base of the comma cone and extensionality on discrete cones.
import all HigherAlgebra.AdjointableDiagrams.CylinderComma
import all HigherAlgebra.Quasicategory.DiscreteCommaLimits
-- The leg of the cone classified by a map to the undercategory is its corresponding arrow.
import all HigherAlgebra.Quasicategory.RelativeProduct

/-!
# Right Kan extension from the target of a Cartesian cylinder

For a map `f : E ⟶ O`, the target fiber of its Cartesian cylinder is `E`. At a vertex
over zero, compute the right Kan extension by a limit over the ordinary pullback of
the undercategory in `O` along `f`. If these limits exist for all diagrams in a full
subcategory of functors out of `E`, restriction of the corresponding pointwise extensions
is a trivial Kan fibration.

In [HA 2.4.2.11(a), (b′)](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=295),
a discrete family of projections detects limits on the pullback. The last theorem transfers
such a test to a cone in the cylinder with the specified targets and projected legs.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.FiniteLimitColimit (restrictFunctors restrictFunctors_ι)
open HigherToposTheory.CartesianIntervalCorrespondence (correspondence)
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams.CartesianCylinder

/-- Transport the pointwise limit in HA 2.4.2.11(a), with its diagram,
from the ordinary index to the index in the Cartesian cylinder. -/
theorem exists_limitDiagram_rightCommaLink {C D X : SSet.{u}} [X.Quasicategory] (g : C ⟶ D)
    (F : C ⟶ X) (z : (cylinder g) _⦋0⦌) (hz : ¬ targetProperty g (vertexAt z 0)) :
    let σ : (Δ[0] : SSet.{u}) ⟶ D := SSet.const ((toBase g).app (op ⦋0⦌) z)
    let π := simplicialUndercategoryProjection σ
    ∀ q : simplicialLeftCone (pullback g π) ⟶ X,
      simplicialLeftConeDiagram.app _ ≫ q = pullback.fst g π ≫ F →
      IsLimitDiagram q →
      ∃ r : simplicialLeftCone (rightCommaLink (targetProperty g) z) ⟶ X,
        simplicialLeftConeDiagram.app _ ≫ r =
          rightCommaTarget (targetProperty g) z ≫ (targetIso g).hom ≫ F ∧
        IsLimitDiagram r := by
  intro σ π q hq hlim
  let sq := isPullback_rightCommaTarget g z hz
  let e := sq.isoPullback
  refine ⟨simplicialLeftConeFunctor.map e.hom ≫ q, ?_,
    (isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (opFunctor.map e.hom)) q).mp
      hlim⟩
  rw [← simplicialLeftConeDiagram.naturality_assoc, hq]
  change e.hom ≫ pullback.fst g π ≫ F = _
  rw [← Category.assoc, IsPullback.isoPullback_hom_fst, Category.assoc]

/-- When the ordinary comma limits exist for diagrams satisfying `R`, the restriction of
their pointwise right Kan extensions to the target fiber is a trivial Kan fibration. -/
theorem trivialKanFibrations_restrictRightKan {E O C : SSet.{u}}
    [E.Quasicategory] [O.Quasicategory] [C.Quasicategory]
    (f : E ⟶ O) (R : (E ⟶ C) → Prop)
    (h : ∀ (M : E ⟶ C), R M → ∀ x : (Δ[0] : SSet.{u}) ⟶ O,
      ∃ q : simplicialLeftCone (pullback f (simplicialUndercategoryProjection x)) ⟶ C,
        simplicialLeftConeDiagram.app _ ≫ q = pullback.fst _ _ ≫ M ∧ IsLimitDiagram q) :
    trivialKanFibrations (restrictFunctors (correspondence f).targetInclusion
      (P := fun G ↦ IsPointwiseRightKan (targetProperty f) G ∧
        R ((correspondence f).targetInclusion ≫ G))
      (Q := R) (fun _ hG ↦ hG.2)) := by
  let i := (correspondence f).targetInclusion
  let P := targetProperty f
  refine trivialKanFibrations_restriction_of_isPointwiseRightKan (targetIso f).symm
    ((Iso.inv_comp_eq _).2 (targetIso_hom_targetInclusion f).symm) (fun G ↦ ?_)
    (fun M hM z ↦ ?_) (restrictFunctors_ι _ _)
  · let L := fun G : cylinder f ⟶ C ↦ IsPointwiseRightKan P G ∧ R (i ≫ G)
    change L ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C G)) ↔
      _ ∧ R ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  · change R ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C _)) at hM
    rw [Equiv.symm_apply_apply] at hM
    let M₀ := (targetIso f).hom ≫ M
    let p := terminal.from C
    let D := terminal.from (cylinder f)
    let : (⊤_ SSet.{u}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
    let : InnerFibration p := (quasicategory_iff_innerFibration C).1 inferInstance
    have hp := (quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance
    have hq (x : OutsideVertex P) : ∃ q, IsRelativeCommaLimit P M₀ p D (x := x.val) q := by
      obtain ⟨q, hq, hl⟩ := h M hM (SSet.const ((toBase f).app (op ⦋0⦌) x.val))
      obtain ⟨r, hr, hlr⟩ := exists_limitDiagram_rightCommaLink f M x.val x.property q hq hl
      exact ⟨r, hr, terminal.hom_ext _ _, (isRelativeLimitDiagram_terminal_iff _).2 hlr⟩
    choose q hlim using hq
    obtain ⟨G, hG, -, hc⟩ := exists_strictExtension_of_outsideRelativeCommaLimits P M₀ p D
      hp (terminal.hom_ext _ _) q hlim
    refine ⟨inducedRightCommaCone P G z, (coLinkEvaluation_inr_assoc _ _ _).trans
      (congrArg (_ ≫ ·) hG), (isRelativeLimitDiagram_terminal_iff _).1 ?_⟩
    by_cases hz : P (vertexAt z 0)
    · exact isRelativeLimitDiagram_inducedRightCommaCone_of_included P p G z hz
    · rw [hc ⟨z, hz⟩]
      exact (hlim ⟨z, hz⟩).3

/-- Suppose a family `j` in the ordinary comma category detects whether a cone on the
target diagram is limiting. At a vertex `z` over zero, the pointwise limit condition for
`F` is then equivalent to the limit condition on any cone `d` in the cylinder with apex
`z`, targets prescribed by `j` and the same projected legs. No nonemptiness is needed. -/
theorem isLimitDiagram_rightCommaCone_iff_of_test {E O C : SSet.{u}} [C.Quasicategory]
    (f : E ⟶ O) (F : cylinder f ⟶ C)
    (z : (cylinder f) _⦋0⦌) (hz : ¬ targetProperty f (vertexAt z 0)) {J : Type u}
    (d : simplicialLeftCone (nerve (Discrete J)) ⟶ cylinder f)
    (hp : simplicialLeftConePoint.app _ ≫ d = SSet.const z) :
    let x : (Δ[0] : SSet.{u}) ⟶ O := SSet.const ((toBase f).app (op ⦋0⦌) z)
    let π := simplicialUndercategoryProjection x
    ∀ j : nerve (Discrete J) ⟶ pullback f π,
      (∀ i, discreteVertex i ≫ simplicialLeftConeDiagram.app _ ≫ d =
        discreteVertex i ≫ j ≫ pullback.fst f π ≫ (correspondence f).targetInclusion) →
      (∀ i, discreteConeLeg i ≫ d ≫ toBase f =
        undercategoryArrow (SSet.yonedaEquiv (discreteVertex i ≫ j ≫ pullback.snd f π))) →
      (∀ c : simplicialLeftCone (pullback f π) ⟶ C,
        simplicialLeftConeDiagram.app _ ≫ c =
          pullback.fst f π ≫ (correspondence f).targetInclusion ≫ F →
        (IsLimitDiagram c ↔ IsLimitDiagram (simplicialLeftConeFunctor.map j ≫ c))) →
      (IsLimitDiagram (rightCommaCone (targetProperty f) z ≫ F) ↔
        IsLimitDiagram (d ≫ F)) := by
  intro x π j ht hl htest
  let T := targetProperty f
  let e := (isPullback_rightCommaTarget f z hz).isoPullback
  let b := j ≫ pullback.fst f π ≫ (targetIso f).inv
  have hb : simplicialLeftConeDiagram.app _ ≫ d = b ≫ (fullSubcategory _ T).ι := by
    unfold b T
    erw [← targetIso_hom_targetInclusion f, Category.assoc j, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact discreteNerve_hom_ext ht
  obtain ⟨s, hs, hs'⟩ := exists_map_comp_rightCommaCone d b hp hb
  have hbase : s ≫ rightCommaToUnder f z = j ≫ pullback.snd f π := by
    apply (simplicialUndercategoryHomEquiv x _).injective
    apply Subtype.ext
    rw [rightCommaToUnder_val, ← Category.assoc, hs]
    refine discreteCone_hom_ext ?_ fun i ↦ ?_
    · rw [← Category.assoc, hp, SSet.const_comp]
      exact (point_coneOf _).symm
    · rw [hl, undercategoryArrow, Equiv.symm_apply_apply]
      exact (leg_coneOf _ i).symm
  have hs₁ : s ≫ e.hom = j := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← Category.assoc, hs']
      unfold b
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, hbase]
  let c := simplicialLeftConeFunctor.map e.inv ≫ rightCommaCone T z ≫ F
  have hc : simplicialLeftConeDiagram.app _ ≫ c =
      pullback.fst f π ≫ (correspondence f).targetInclusion ≫ F := by
    unfold c T
    rw [← simplicialLeftConeDiagram.naturality_assoc, diagram_rightCommaCone_assoc]
    change e.inv ≫ rightCommaTarget (targetProperty f) z ≫
      (fullSubcategory _ (targetProperty f)).ι ≫ F = _
    erw [← targetIso_hom_targetInclusion_assoc f, ← Category.assoc (rightCommaTarget _ _),
      ← Category.assoc e.inv, IsPullback.isoPullback_inv_fst, Category.assoc]
  have hs₂ : j ≫ e.inv = s := by
    rw [← hs₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h := htest c hc
  have hc' : simplicialLeftConeFunctor.map j ≫ c = d ≫ F := by
    refine (simplicialLeftConeFunctor.map_comp_assoc j e.inv
      (rightCommaCone T z ≫ F)).symm.trans ?_
    rw [hs₂, ← Category.assoc, hs]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (opFunctor.map e.inv)) _).trans
      (h.trans (iff_of_eq (congrArg IsLimitDiagram hc')))

end HigherAlgebra.AdjointableDiagrams.CartesianCylinder
