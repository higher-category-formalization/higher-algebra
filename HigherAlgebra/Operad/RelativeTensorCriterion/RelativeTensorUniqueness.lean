module

public import HigherAlgebra.Operad.RelativeTensorCriterion.RelativeTensorCones
public import HigherAlgebra.Operad.RelativeTensorCriterion.TensorConeColimits
import HigherAlgebra.Limits.KanExtensionSections
import HigherAlgebra.Operad.RelativeTensorCriterion.TensorConeProjections
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# The criterion for relative tensor products

Let `q` be a fibration of ∞-operads. Suppose that concatenations of operadic colimit cones with
weakly contractible index are relative colimit diagrams. Let `F` be a map from the tensor
correspondence to the source of `q`. If the cones of `F` at the three unary objects are operadic
colimit cones, then `F` is a pointwise relative left Kan extension of its restriction to the end in
degree two. Hence `F` is determined by this restriction up to equivalence over the base.
-/

public section

open CategoryTheory HigherAlgebra.Monoidal.RelativeTensorFunctor Limits Opposite SSet
open HigherToposTheory (IsRelativeColimitDiagram nerveVertex overMappingSpace
  overMappingSpaceVertexEquiv)
open HigherToposTheory.PointwiseKanExtension (IsPointwiseRelativeLeftKanExtension
  isRelativeColimitDiagram_iff_relativeColimits
  isRelativeColimitDiagram_inducedCommaCone_of_included)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.RelativeTensorCriterion

noncomputable section

variable {Tens : Type u} [SmallCategory Tens]
  {eObj : Tens ≃ TensObj.{u}}
  {eHom : ∀ x y : Tens, (x ⟶ y) ≃ TensHom (eObj x) (eObj y)}
  {hid : ∀ x : Tens, (eHom x x (𝟙 x)).1 = ((𝟙 (eObj x).1, fun a b ↦ a = b), 𝟙 ⦋(eObj x).2.1⦌)}
  {hcomp : ∀ {x y z : Tens} (f : x ⟶ y) (g : y ⟶ z),
    (eHom x z (f ≫ g)).1 =
      (((eHom x y f).1.1.1 ≫ (eHom y z g).1.1.1,
        fun a b ↦ ∃ p q, (eHom x y f).1.1.1.toFun (some a) = some p ∧
          (eHom x y f).1.1.1.toFun (some b) = some q ∧
          (eHom y z g).1.1.2 p q ∧ (p = q → (eHom x y f).1.1.2 a b)),
       (eHom y z g).1.2 ≫ (eHom x y f).1.2)}
  {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]

/-- A map from the model of the tensor correspondence is a pointwise relative left Kan extension of
its restriction to degree two if the cone of every tuple is a relative colimit diagram. -/
theorem isPointwiseRelativeLeftKanExtension_of_relCostructuredCone {q : C ⟶ O} [InnerFibration q]
    {F : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ C}
    (h : ∀ (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩),
      IsRelativeColimitDiagram q (relCostructuredCone (phiFunctor Y hY) ≫ F)) :
    IsPointwiseRelativeLeftKanExtension (tensZeroObjProp Tens eObj eHom hid hcomp)
      ((HigherToposTheory.fullSubcategory _ (tensZeroObjProp Tens eObj eHom hid hcomp)).ι ≫ F)
      q (F ≫ q) F := by
  refine ⟨rfl, rfl, fun y ↦ ?_⟩
  obtain ⟨Y, rfl⟩ := ComposableArrows.mk₀_surjective y
  obtain hY | hY : Y.fiber = ⟨0⟩ ∨ Y.fiber = ⟨1⟩ := by
    obtain ⟨v⟩ := Y.fiber
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact isRelativeColimitDiagram_inducedCommaCone_of_included
      F (nerveVertex Y) hY
  · refine (isRelativeColimitDiagram_iff_relativeColimits q _).2
      ((relativeColimit_restrict q (isCofinal_toLink_phiFunctor Y hY) _).2 ?_)
    exact (congrArg (IsRelativeColimitDiagram q)
      ((reassoc_of% (relToLink_evaluation (phiFunctor Y hY))) F)).mpr (h Y hY)

variable {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

/-- Suppose that concatenations of operadic colimit cones with weakly contractible index are
relative colimit diagrams. If the cones at the unary objects are operadic colimit cones, then the
cone of every tuple is a relative colimit diagram. -/
theorem isRelativeColimitDiagram_of_isOperadicColimit_coneAt [InnerFibration q]
    (hp : IsInfinityOperad (q ≫ r)) (hq : ConcatenatesContractibleColimits r q)
    {F : Correspondence Tens eObj eHom hid hcomp ⟶ C}
    (hF : IsGeneralizedOperadMap Tens eObj eHom hid hcomp (q ≫ r) F)
    (h : ∀ c₀ c₁ hc, isOperadicColimit r q (coneAt Tens eObj eHom hid hcomp
      (unaryVertex Tens eObj eHom hid hcomp c₀ c₁ hc) F hF.1))
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩) :
    IsRelativeColimitDiagram q (relCostructuredCone (phiFunctor Y hY) ≫
      (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫ F) := by
  refine isRelativeColimitDiagram_relCostructuredCone hp hq ?_ (fun c₀ c₁ hc ↦ ?_) Y hY
    (fun j x ↦ ?_) fun j ↦ ?_
  · rw [Category.assoc, hF.1, reassoc_of% (tensSuccIsoNerve_hom_fst Tens eObj eHom hid hcomp)]
    rfl
  · obtain ⟨a, ha, hK, hc'⟩ := exists_isCofinal_coneAt_unaryVertex F hF.1 c₀ c₁ hc
    exact ⟨_, a, _, ha, hK, h c₀ c₁ hc, hc'⟩
  · exact (hF.isInertEdge_nerveEdge (etaJ Y hY j x) rfl rfl (etaJ_isInert Y hY j x)).2
  · exact (hF.isInertEdge_nerveEdge (rhoTensSucc Y hY j) hY rfl
      ((decomposition_rhoTensSucc Y hY).1 j)).2

/-- Let `q` be a categorical fibration whose source is an ∞-operad. Suppose that concatenations of
operadic colimit cones with weakly contractible index are relative colimit diagrams. Let `F` be a
map of generalized ∞-operads from the tensor correspondence to the source of `q`. The restrictions
of `F` to the two ends are maps of ∞-operads. The condition that the cones of `F` are operadic
colimit cones is invariant under equivalence over the base. If the cones at the unary objects are
operadic colimit cones, then `F` is determined up to equivalence over the base by its restriction to
the end in degree two. -/
theorem restriction_invariance_uniqueness (hp : IsInfinityOperad (q ≫ r))
    (hq : SSet.categoricalFibrations q) (hq' : ConcatenatesContractibleColimits r q)
    {f : Correspondence Tens eObj eHom hid hcomp ⟶ O}
    {F : Correspondence Tens eObj eHom hid hcomp ⟶ C} (hFq : F ≫ q = f)
    (hF : IsGeneralizedOperadMap Tens eObj eHom hid hcomp (q ≫ r) F) :
    (∀ v, IsOperadMap (endInclusion Tens eObj eHom hid hcomp v ≫
        toFinitePointed Tens eObj eHom hid hcomp) (q ≫ r)
      (endInclusion Tens eObj eHom hid hcomp v ≫ F)) ∧
    ∀ (F' : Correspondence Tens eObj eHom hid hcomp ⟶ C) (hF'q : F' ≫ q = f)
      (hF' : IsGeneralizedOperadMap Tens eObj eHom hid hcomp (q ≫ r) F'),
      let E := Nonempty (HomotopyCategory.mk
          ((overMappingSpaceVertexEquiv (Over.mk f) (Over.mk q)).symm (Over.homMk F hFq)) ≅
        HomotopyCategory.mk
          ((overMappingSpaceVertexEquiv (Over.mk f) (Over.mk q)).symm (Over.homMk F' hF'q)))
      (E → ∀ B, isOperadicColimit r q (coneAt Tens eObj eHom hid hcomp B F hF.1) ↔
        isOperadicColimit r q (coneAt Tens eObj eHom hid hcomp B F' hF'.1)) ∧
      (endInclusion Tens eObj eHom hid hcomp 0 ≫ F = endInclusion Tens eObj eHom hid hcomp 0 ≫ F' →
        (∀ c₀ c₁ hc, isOperadicColimit r q (coneAt Tens eObj eHom hid hcomp
          (unaryVertex Tens eObj eHom hid hcomp c₀ c₁ hc) F hF.1)) →
        (∀ c₀ c₁ hc, isOperadicColimit r q (coneAt Tens eObj eHom hid hcomp
          (unaryVertex Tens eObj eHom hid hcomp c₀ c₁ hc) F' hF'.1)) → E) := by
  have : InnerFibration q :=
    ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges q).1 hq).1
  refine ⟨hF.endInclusion, fun F' hF'q hF' ↦ ⟨fun h B ↦
    isOperadicColimit_coneAt_iff_of_areHomotopic
      (Quasicategory.areHomotopic_of_iso_overMappingSpace hFq hF'q h) hF.1 hF'.1 B,
    fun hres h h' ↦ ?_⟩⟩
  let e := tensSuccIsoNerve Tens eObj eHom hid hcomp
  let P := tensZeroObjProp Tens eObj eHom hid hcomp
  have kan {G : Correspondence Tens eObj eHom hid hcomp ⟶ C} (hGq : G ≫ q = f)
      (hG : IsGeneralizedOperadMap Tens eObj eHom hid hcomp (q ≫ r) G)
      (h : ∀ c₀ c₁ hc, isOperadicColimit r q (coneAt Tens eObj eHom hid hcomp
        (unaryVertex Tens eObj eHom hid hcomp c₀ c₁ hc) G hG.1)) :
      IsPointwiseRelativeLeftKanExtension P
        ((HigherToposTheory.fullSubcategory _ P).ι ≫ e.hom ≫ G) q (e.hom ≫ f) (e.hom ≫ G) := by
    have hk := isPointwiseRelativeLeftKanExtension_of_relCostructuredCone
      (isRelativeColimitDiagram_of_isOperadicColimit_coneAt hp hq' hG h)
    rwa [Category.assoc, hGq] at hk
  refine Quasicategory.nonempty_iso_overMappingSpace_of_isPointwiseRelativeLeftKanExtension hq e
    hFq hF'q (kan hFq hF h) ?_
  have hz : (HigherToposTheory.fullSubcategory _ P).ι ≫ e.hom =
      (tensFiberZeroIso Tens eObj eHom hid hcomp).inv ≫ endInclusion Tens eObj eHom hid hcomp 0 :=
    (tensFiberZeroIso_inv_ι Tens eObj eHom hid hcomp).symm
  rw [reassoc_of% hz, hres, ← reassoc_of% hz]
  exact kan hF'q hF' h'

end

end HigherAlgebra.Operad.RelativeTensorCriterion
