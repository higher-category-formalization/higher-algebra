module

public import HASpec.Ch01.S04.S04.I002
import HigherAlgebra.Pointed.ZeroEdges
import HigherAlgebra.Stable.CompactClosure
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.IndGeneration
import HigherAlgebra.Stable.LocalSmallness
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.TruncatedObjects
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.TruncatedKanComplexes
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FullKappaSmallColimits
import HigherToposTheory.Chapter5.AccessibleCompactRanks
import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.EssentiallySmallRealizationFibers
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.TopologicalStronglySaturated
import HigherToposTheory.Chapter7.ClosedComplementSubtopos
import HigherToposTheory.Chapter7.ToposShape.PointInitiality
import LeanFormalizations.Quasicategories.KanFiberEquivalence

/-!
# The presentability criterion for stable quasicategories

[Higher Algebra, Corollary 1.4.4.2](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=155),
pp. 155–156. In the forward direction we take all shifts of a small family of colimit
generators supplied directly by accessibility. This replaces the images of representables
in the presheaf presentation. In the converse we use the κ-small colimit closure of
the shifts and Ind recognition. The latter tests the fiber of the counit, which detects
the same equivalences as the cofiber in a stable category.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherAlgebra.Stable HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero IsKappaSmall cylinderMappingFiber_kanComplex
  leftMappingSpace hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HABook.PresentableStableCriterion

variable {C : SSet.{u}} [C.Quasicategory]

/-- A unique map out of the coproduct forces uniqueness on each summand. -/
private theorem summand {I : Type u} {X : I → C _⦋0⦌}
    {q : simplicialRightCone (nerve (Discrete I)) ⟶ C}
    (eq : simplicialRightConeDiagram.app _ ≫ q = discreteDiagram X)
    (hq : IsColimitDiagram q) {y : C _⦋0⦌}
    (h : Unique (mk (colimitConeApex q) ⟶ mk y)) (i : I) :
    Subsingleton (mk (X i) ⟶ mk y) := by
  classical
  let x := fun a => (colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)
  have e : x i = X i := by
    change ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) (discreteVertex i)) = _
    rw [eq]
    exact discreteDiagram_app_zero X i
  rw [← e]
  let φ (a : I) : mk (x a) ⟶ mk y := homMk (colimitConeLeg q (discreteVertex a)) ≫ h.default
  have same (f : mk (x i) ⟶ mk y) : φ i = f := by
    obtain ⟨χ, hχ⟩ := IsCoproductDiagram.exists_leg_comp (q := q) hq (T := y) (Function.update φ i f)
    have k := hχ i
    rw [h.uniq χ, Function.update_self] at k
    exact k
  exact ⟨fun f g => (same f).symm.trans (same g)⟩

attribute [local instance] cylinderMappingFiber_kanComplex

/-- The shifts detect all homotopy groups. A null map gives a point. -/
private theorem contractibleOfShiftTest (st : IsStable C) {s : ℤ → C _⦋0⦌} (hs : IsSuspensionFamily s)
    {y : C _⦋0⦌} (h : ∀ n, Subsingleton (mk (s n) ⟶ mk y)) :
    IsWeaklyContractible (leftMappingSpace (s 0) y) := by
  have ht := (hs.isHomotopyTruncated_iff st (y := y) (k := -1) le_rfl).2 fun n _ => h n
  obtain ⟨o, -⟩ := exists_isNullMap st (s 0) y
  have hh := (isHomotopyTruncated_neg_one_iff.mp ht).resolve_left
    (fun hi => (nonempty_isInitial_iff_isEmpty.mp hi).false o)
  have hc := isHomotopyTruncated_neg_two_iff.mpr hh
  apply (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber (s 0) y))).mpr
  simpa only [IsHomotopyTruncated, le_refl, ite_true] using hc

/-- HA 1.4.4.2, forward direction of clause (3).
Take the coproduct of all shifts of a small generating family. -/
private theorem generator {D : SSet.{u + 1}} [D.Quasicategory] (st : IsStable D)
    (hd : IsPresentableQuasicategory.{u, u + 1} D) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ ∃ X : D _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ X ∧
      ∀ y : D _⦋0⦌, Nonempty (Unique (mk X ⟶ mk y)) → IsZero D y := by
  obtain ⟨_, κ, hκ⟩ := hd.1
  obtain ⟨G, hsmall, gen⟩ :=
    SmallSetLocality.HasSmallColimitGenerators.of_isKappaAccessibleQuasicategory hκ
  choose s hs he using fun a : G => st.exists_isSuspensionFamily a.val 0
  let X := fun i : G × ℤ => s i.1 i.2
  have : FunctorToTypes.Small.{u} (nerve (Discrete (G × ℤ))) :=
    LocalMorphismClasses.small_nerve_discrete _
  obtain ⟨q, eq, hq⟩ := hd.2 (discreteDiagram X)
  obtain ⟨τ, _, reg, hc⟩ :=
    exists_isKappaCompactObject_of_isKappaAccessibleQuasicategory hκ (colimitConeApex q)
  refine ⟨τ, reg, _, hc, ?_⟩
  rintro y ⟨hy⟩
  have vanish (a : G) : IsWeaklyContractible (leftMappingSpace a.val y) := by
    rw [← he a]
    exact contractibleOfShiftTest st (hs a) fun n => summand eq hq hy (a, n)
  obtain ⟨J, _, c, hcol, hbase, ⟨i⟩⟩ := gen y
  have hm : IsWeaklyContractible (leftMappingSpace (c.app (op ⦋0⦌) (simplicialRightConeVertex J)) y) := by
    rw [app_simplicialRightConeVertex, colimitConeApex_eq_app_coneApex]
    exact ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram c hcol y
      (fun k => vanish ⟨_, hbase k⟩)
  obtain ⟨hu⟩ := ToposShape.nonempty_unique_hom_of_isWeaklyContractible hm
  exact st.isZero_of_subsingleton (Iso.homCongr i.symm (Iso.refl (mk y))).subsingleton

private def Conditions (C : SSet.{u + 1}) : Prop :=
  (∀ (I : Type u) (p : nerve (Discrete (ULift.{u + 1} I)) ⟶ C),
    ∃ c : simplicialRightCone (nerve (Discrete (ULift.{u + 1} I))) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ c = p ∧ IsColimitDiagram c) ∧
  (∀ x y : C.HomotopyCategory, Small.{u} (x ⟶ y)) ∧
  ∃ κ : Cardinal.{u}, κ.IsRegular ∧ ∃ X : C _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ X ∧
    ∀ y : C _⦋0⦌, Nonempty (Unique (mk X ⟶ mk y)) → IsZero C y

private theorem forward (C : SSet.{u + 1}) [C.Quasicategory] (st : IsStable C)
    (hc : IsPresentableQuasicategory.{u, u + 1} C) : Conditions C := by
  refine ⟨?_, ?_, generator st hc⟩
  · intro I p
    let : FunctorToTypes.Small.{u} (nerve (Discrete (ULift.{u + 1} I))) :=
      LocalMorphismClasses.small_nerve_discrete _
    exact hc.2 p
  · intro x y
    exact small_hom_of_isEssentiallySmallSpace
      (hc.1.1 (HomotopyCategory.objEquiv x) (HomotopyCategory.objEquiv y))

/-- Shrink the coproduct index and use the stable coproduct test of HA 1.4.4.1. -/
private theorem colimits {C : SSet.{u + 1}} [C.Quasicategory] (st : IsStable C)
    (h : Conditions C) : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C := by
  have coprod : AdmitsKappaSmallCoproducts C Cardinal.univ.{u, u + 1} := by
    intro A hA X
    have small : Small.{u} A ↔ HasCardinalLT A Cardinal.univ.{u, u + 1} := by
      simpa only [HasCardinalLT, Cardinal.lift_id] using
        (Cardinal.small_iff_lift_mk_lt_univ.{u + 1, u} (α := A))
    let : Small.{u} A := small.2 hA
    let e : A ≃ ULift.{u + 1} (Shrink.{u} A) := (equivShrink.{u} A).trans Equiv.ulift.symm
    let j : nerve (Discrete A) ≅ nerve (Discrete (ULift.{u + 1} (Shrink.{u} A))) :=
      { hom := nerveMap (Discrete.equivalence e).functor
        inv := nerveMap (Discrete.equivalence e).inverse
        hom_inv_id := by
          have hf : (Discrete.equivalence e).functor ⋙ (Discrete.equivalence e).inverse = 𝟭 _ :=
            Discrete.functor_ext (fun i => Discrete.ext (e.symm_apply_apply i))
          exact congrArg nerveMap hf
        inv_hom_id := by
          have hf : (Discrete.equivalence e).inverse ⋙ (Discrete.equivalence e).functor = 𝟭 _ :=
            Discrete.functor_ext (fun i => Discrete.ext (e.apply_symm_apply i))
          exact congrArg nerveMap hf }
    obtain ⟨q, hq, col⟩ := h.1 _ (j.inv ≫ discreteDiagram X)
    have he : simplicialRightConeDiagram.app _ ≫ simplicialRightConeFunctor.map j.hom ≫ q =
        discreteDiagram X := by
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hq]
      exact j.hom_inv_id_assoc _
    refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨_, he⟩, ?_⟩
    change IsInfinityColimit _ _
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    let : IsIso j.hom := ⟨j.inv, j.hom_inv_id, j.inv_hom_id⟩
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso j.hom) q).1 col
  intro K hK p
  have hp := (isStable_iff_admitsPullbacks_and_admitsPushouts.mp st).2.2.1
  exact (isKappaClosed_of_admitsKappaSmallCoproducts isRegular_univ hp coprod).exists_colimitDiagram
    ((isKappaSmall_univ_iff K).mpr hK) p

end HABook.PresentableStableCriterion

open HABook.PresentableStableCriterion in
/-- Higher Algebra, Corollary 1.4.4.2. A stable quasicategory is presentable iff it has
small coproducts, a locally small homotopy category and a generator compact at some
small regular cardinal. -/
public theorem HABook.presentableStableCriterion : HASpec.presentableStableCriterion.{u} := by
  intro C _ stable
  have st := isStable_iff_isStableQuasicategory.2 stable
  refine ⟨forward C st, ?_⟩
  intro h
  have loc := st.isLocallySmall_of_small_hom h.2.1
  have col := colimits st h
  obtain ⟨κ, hk, X, hc, gen⟩ := h.2.2
  have hκ : AdmitsColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) C :=
    fun {_} hK ↦ col (small_of_isKappaSmall hk hK)
  obtain ⟨D, hD, _, closed, j, ff, pres, comp, t, ⟨e⟩⟩ :=
    st.exists_small_stable_subcategory loc hκ hc
  suffices hgen : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ from hgen.1
  refine (st.isKappaCompactlyGenerated_iff_exists_detecting_model loc col hk).2
    ⟨D, hD, closed, j, ff, pres, comp, ?_⟩
  intro y hy
  exact isZero_homotopyCategory_mk (gen y
    ⟨@Equiv.unique _ _ (hy t).some (Iso.homCongr e.symm (Iso.refl (mk y)))⟩)
