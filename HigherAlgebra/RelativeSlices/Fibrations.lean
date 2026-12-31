module

public import HigherAlgebra.RelativeSlices.Defs
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Lifting against a relative undercategory projection

For HA Lemma 2.2.2.6 we use the natural classification of maps over the base
from Definition 2.2.2.1. A lifting square against the projection asks for an
extension with two prescribed restrictions. The pushout-product packages the
two restrictions and their compatibility over the base into one square against
the original map.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeSlices

variable {S X K : SSet.{u}} {q : X ⟶ S} {p : Over.mk (fst S K) ⟶ Over.mk q}
variable {U : Over S}

private theorem lift_under (h : (underDiagrams q p).RepresentableBy U)
    {A B : SSet.{u}} (j : A ⟶ B)
    (hj : HasLiftingProperty
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j (simplicialJoinInl K Δ[0])).ι q) :
    HasLiftingProperty j U.hom := by
  constructor
  intro a b sq
  let C := simplicialJoin K (Δ[0] : SSet.{u})
  let i : K ⟶ C := simplicialJoinInl K Δ[0]
  let Y := Over.mk (j ≫ b)
  let Z := Over.mk b
  let g : Y ⟶ Z := Over.homMk j rfl
  let t : Y ⟶ U := Over.homMk a sq.w
  let d := h.homEquiv t
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j i
  have agree : j ▷ K ≫ b ▷ K ≫ p.left = A ◁ i ≫ d.val := by
    rw [← Category.assoc, ← comp_whiskerRight]
    exact d.property.2.symm
  -- The left leg prescribes p over B, and the right leg is the family over A.
  let c := po.isPushout.desc (b ▷ K ≫ p.left) d.val agree
  have square : CommSq c po.ι q (fst B C ≫ b) := by
    constructor
    apply po.isPushout.hom_ext
    · rw [← Category.assoc, po.isPushout.inl_desc, ← Category.assoc, po.inl_ι]
      change (b ▷ K ≫ p.left) ≫ q = B ◁ i ≫ fst B C ≫ b
      rw [Category.assoc, show p.left ≫ q = fst S K from Over.w p, whiskerRight_fst,
        whiskerLeft_fst_assoc]
    · rw [← Category.assoc, po.isPushout.inr_desc, ← Category.assoc, po.inr_ι]
      change d.val ≫ q = j ▷ C ≫ fst B C ≫ b
      rw [whiskerRight_fst_assoc]
      exact d.property.1
  obtain ⟨l⟩ := (hj.sq_hasLift square).exists_lift
  have restrict : B ◁ i ≫ l.l = b ▷ K ≫ p.left := by
    change ((curriedTensor SSet).obj B).map i ≫ l.l = _
    rw [← po.inl_ι, Category.assoc, l.fac_left]
    exact po.isPushout.inl_desc _ _ _
  have extend : j ▷ C ≫ l.l = d.val := by
    change ((curriedTensor SSet).map j).app C ≫ l.l = _
    rw [← po.inr_ι, Category.assoc, l.fac_left]
    exact po.isPushout.inr_desc _ _ _
  -- Naturality recovers the original map on A from the restriction of the filler.
  let v : (underDiagrams q p).obj (Opposite.op Z) := ⟨l.l, l.fac_right, restrict⟩
  let k : Z ⟶ U := h.homEquiv.symm v
  refine CommSq.HasLift.mk' ⟨k.left, ?_, Over.w k⟩
  suffices g ≫ k = t from congrArg Over.Hom.left this
  apply h.homEquiv.injective
  rw [h.homEquiv_comp, show h.homEquiv k = v from h.homEquiv.apply_symm_apply v]
  exact Subtype.ext extend

/-- HA Lemma 2.2.2.6, inner fibration assertion for the object of Definition 2.2.2.1. -/
public theorem innerFibration_of_underRepresentableBy
    (h : (underDiagrams q p).RepresentableBy U) (hq : InnerFibration q) : InnerFibration U.hom := by
  constructor
  intro A B j hj
  let _ := mono_rightConeInclusion K
  have hj' : innerAnodyneExtensions j := fun _ _ r hr ↦ hr j hj
  exact lift_under h j (innerAnodyneExtensions_pushoutObjObjι' _ hj' q hq.mem)

/-- HA Lemma 2.2.2.6, categorical fibration assertion for the same projection. -/
public theorem isCategoricalFibration_of_underRepresentableBy
    (h : (underDiagrams q p).RepresentableBy U) (hq : IsCategoricalFibration q) :
    IsCategoricalFibration U.hom := by
  apply IsCategoricalFibration.of_categoricalFibrations
  intro A B j hj
  let _ : Mono j := hj.1
  let _ := mono_rightConeInclusion K
  have hq' := (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq
  exact lift_under h j (hq' _ (categoricalAnodyneExtensions_pushoutObjObjι _ (.inl hj.2)))

end HigherAlgebra.RelativeSlices
