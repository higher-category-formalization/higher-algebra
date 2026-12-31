module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter4.FiniteColimits
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Excision.PointedTarget
import HigherAlgebra.Stable.FullSubcategory
import HigherAlgebra.Stable.FunctorCategory
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PointedObjects
import HigherToposTheory.Chapter7.ProductFiniteLimits

/-!
# Pointedness and finite limits of reduced excisive functors

Higher Algebra, Lemma 1.4.2.10 (p. 142). For a pointed quasicategory `C` and a quasicategory `D`
admitting finite limits, the full subcategory `Exc_*(C, D)` of reduced excisive functors is a
pointed quasicategory admitting finite limits. Any final object `t` of `D` yields the constant
functor at `t`, which is final in `Fun(C, D)`, initial in `Fun_*(C, D)`, and a zero object in
`Exc_*(C, D)`.

Limits in `Exc_*(C, D)` are formed pointwise in `Fun(C, D)` using `exists_pointwiseLimitDiagram`
and `isLimitDiagram_comp_of_pointwise`. Initiality of the constant functor among reduced functors
follows from the trivial Kan fibration `Fun_*(C, D_*) ⟶ Fun_*(C, D)` of `PointedTarget` applied
to the constant functor at the canonical zero object `id_t` of `D_*`.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsPointed IsZero)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {C D : SSet.{u}}

private def reducedExcisiveProperty (C D : SSet.{u}) :
    ObjectProperty ((ihom C).obj D).HomotopyCategory :=
  fun X =>
    let F := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv X)
    IsExcisive F ∧ IsReduced F

private theorem reducedExcisiveFunctors_eq_fullSubcategory (C D : SSet.{u}) :
    reducedExcisiveFunctors C D = fullSubcategory _ (reducedExcisiveProperty C D) := by
  ext n σ
  exact forall_and.symm

private theorem const_app_zero (t : D _⦋0⦌) (c : C _⦋0⦌) :
    (SSet.const t : C ⟶ D).app (op ⦋0⦌) c = t := by
  have h := congrArg SSet.yonedaEquiv (SSet.const_comp (X := Δ[0]) c (SSet.const t : C ⟶ D))
  rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  exact h.symm

private theorem isReduced_const {t : D _⦋0⦌} (ht : IsFinal D t) :
    IsReduced (SSet.const t : C ⟶ D) := by
  intro a _
  rw [const_app_zero]
  exact ht

private theorem isExcisive_const [D.Quasicategory] {t : D _⦋0⦌} (ht : IsFinal D t) :
    IsExcisive (SSet.const t : C ⟶ D) := by
  intro σ _
  refine isLimitDiagram_of_all_isFinal (horn22LeftConeIsoSquare.hom ≫ σ ≫ SSet.const t) fun v => ?_
  rw [SSet.comp_const, SSet.comp_const, const_app_zero]
  exact ht

private theorem mem_reducedFunctors_const {t : D _⦋0⦌} (ht : IsFinal D t) :
    functionSpaceVertexEquiv C D (SSet.const t) ∈ (reducedFunctors C D).obj (op ⦋0⦌) := by
  rw [reducedFunctors, mem_fullSubcategory_obj_zero]
  change IsReduced ((functionSpaceVertexEquiv C D).symm
    (functionSpaceVertexEquiv C D (SSet.const t)))
  rw [Equiv.symm_apply_apply]
  exact isReduced_const ht

private theorem mem_reducedExcisiveFunctors_const [D.Quasicategory] {t : D _⦋0⦌} (ht : IsFinal D t) :
    functionSpaceVertexEquiv C D (SSet.const t) ∈ (reducedExcisiveFunctors C D).obj (op ⦋0⦌) := by
  refine ⟨?_, mem_reducedFunctors_const ht⟩
  rw [excisiveFunctors, mem_fullSubcategory_obj_zero]
  change IsExcisive ((functionSpaceVertexEquiv C D).symm
    (functionSpaceVertexEquiv C D (SSet.const t)))
  rw [Equiv.symm_apply_apply]
  exact isExcisive_const ht

private theorem isFinal_functionSpaceVertexEquiv_const [D.Quasicategory]
    {t : D _⦋0⦌} (ht : IsFinal D t) :
    IsFinal ((ihom C).obj D) (functionSpaceVertexEquiv C D (SSet.const t)) := by
  refine SliceClassification.isFinal_functor_of_pointwise fun c => ?_
  rw [evalAtVertex_app_functionSpaceVertexEquiv, const_app_zero]
  exact ht

/-- For a pointed quasicategory `C` and any final object `t` of `D`, the constant functor at `t`
is an initial object in the full subcategory of reduced functors `Fun_*(C, D)`. -/
theorem isInitial_const_reducedFunctors [C.Quasicategory] [D.Quasicategory]
    (hC : IsPointed C) {t : D _⦋0⦌} (ht : IsFinal D t) :
    ∃ r : (reducedFunctors C D : SSet.{u}) _⦋0⦌,
      r.val = functionSpaceVertexEquiv C D (SSet.const t) ∧
      IsInitial (reducedFunctors C D : SSet.{u}) r := by
  let : ((ihom (Δ[1] : SSet.{u})).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (pointedObjects D : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory]
    exact fullSubcategory_quasicategory _
  let : ((ihom C).obj (pointedObjects D : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let zD : (pointedObjects D : SSet.{u}) _⦋0⦌ := pointedZeroVertex ht
  have hzD : IsZero (pointedObjects D : SSet.{u}) zD := isZeroObject_pointedZeroVertex ht
  let Xpt := functionSpaceVertexEquiv C (pointedObjects D : SSet.{u}) (SSet.const zD)
  have hXptZero : IsZero ((ihom C).obj (pointedObjects D : SSet.{u})) Xpt :=
    HigherAlgebra.Stable.isZero_functionSpaceVertexEquiv_const C hzD
  let rpt : (reducedFunctors C (pointedObjects D : SSet.{u}) : SSet.{u}) _⦋0⦌ :=
    ⟨Xpt, mem_reducedFunctors_const hzD.2⟩
  have hrptInit : IsInitial (reducedFunctors C (pointedObjects D : SSet.{u}) : SSet.{u}) rpt :=
    (HigherAlgebra.Stable.isZero_of_isZero_fullSubcategory_ι (x := rpt) hXptZero).1
  obtain ⟨f, hfι, hfTriv⟩ := exists_trivialKanFibration_reducedFunctors hC ⟨t, ht⟩
  refine ⟨⟨functionSpaceVertexEquiv C D (SSet.const t), mem_reducedFunctors_const ht⟩, rfl, ?_⟩
  have hfr : f.app (op ⦋0⦌) rpt =
      ⟨functionSpaceVertexEquiv C D (SSet.const t), mem_reducedFunctors_const ht⟩ := by
    apply Subtype.ext
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hfι (op ⦋0⦌)) rpt
    change (f.app (op ⦋0⦌) rpt).val =
      ((ihom C).map (pointedObjectsTarget D)).app (op ⦋0⦌) Xpt at h1
    rw [h1, functionSpaceVertexEquiv_post, SSet.const_comp, pointedObjectsTarget_pointedZeroVertex ht]
  rw [← hfr]
  exact (isInitial_iff_of_trivialKanFibrations hfTriv rpt).1 hrptInit

/-- For a pointed quasicategory `C` and any final object `t` of `D`, the constant functor at `t`
is a zero object in the full subcategory of reduced excisive functors `Exc_*(C, D)`. -/
theorem isZero_const_reducedExcisiveFunctors [C.Quasicategory] [D.Quasicategory]
    (hC : IsPointed C) {t : D _⦋0⦌} (ht : IsFinal D t) :
    ∃ z : (reducedExcisiveFunctors C D : SSet.{u}) _⦋0⦌,
      z.val = functionSpaceVertexEquiv C D (SSet.const t) ∧
      IsZero (reducedExcisiveFunctors C D : SSet.{u}) z := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  let : (reducedFunctors C D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (reducedExcisiveFunctors C D : SSet.{u}).Quasicategory := by
    rw [reducedExcisiveFunctors_eq_fullSubcategory]
    exact fullSubcategory_quasicategory _
  obtain ⟨r, hrVal, hrInit⟩ := isInitial_const_reducedFunctors hC ht
  let z : (reducedExcisiveFunctors C D : SSet.{u}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv C D (SSet.const t), mem_reducedExcisiveFunctors_const ht⟩
  refine ⟨z, rfl, ?_, ?_⟩
  · -- Reflect initiality from `reducedFunctors C D` to its full subcategory `reducedExcisiveFunctors C D`.
    let e : (reducedExcisiveFunctors C D : SSet.{u}) ≅
        (fullSubcategory ((ihom C).obj D) (reducedExcisiveProperty C D) : SSet.{u}) :=
      Subcomplex.eqToIso (reducedExcisiveFunctors_eq_fullSubcategory C D)
    have hle : fullSubcategory ((ihom C).obj D) (reducedExcisiveProperty C D) ≤
        reducedFunctors C D := by
      rw [← reducedExcisiveFunctors_eq_fullSubcategory]
      exact inf_le_right
    have hzInit : IsInitial (fullSubcategory ((ihom C).obj D) (reducedExcisiveProperty C D) : SSet.{u})
        (e.hom.app (op ⦋0⦌) z) := by
      rw [isInitial_iff_isColimitDiagram_empty]
      refine isColimitDiagram_of_fullSubcategory_le (reducedExcisiveProperty C D) hle _ ?_
      rw [Category.assoc, SSet.const_comp]
      have heq : (Subcomplex.homOfLE hle).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) z) = r :=
        Subtype.ext hrVal.symm
      rw [heq]
      exact (isInitial_iff_isColimitDiagram_empty r).1 hrInit
    have hback : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) z) = z := by
      change (e.hom ≫ e.inv).app (op ⦋0⦌) z = z
      rw [e.hom_inv_id]
      rfl
    rw [← hback]
    exact (isInitial_iff_of_trivialKanFibrations
      (MorphismProperty.rlp_of_isIso _ e.inv) _).1 hzInit
  · -- Reflect finality from `Fun(C, D)` along the fully faithful inclusion.
    have hf : SimplicialMap.IsFullyFaithful (reducedExcisiveFunctors C D).ι := by
      rw [reducedExcisiveFunctors_eq_fullSubcategory]
      exact isFullyFaithful_fullSubcategory_ι _
    exact isFinal_of_isFullyFaithful hf (isFinal_functionSpaceVertexEquiv_const ht)

/-- If `D` admits limits of shape `K`, then `Exc_*(C, D)` admits limits of shape `K`, formed
pointwise in `Fun(C, D)`. -/
theorem exists_limitDiagram_reducedExcisiveFunctors [D.Quasicategory] (K : SSet.{u})
    (hD : ∀ p : K ⟶ D, ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q)
    (p : K ⟶ (reducedExcisiveFunctors C D : SSet.{u})) :
    ∃ q : simplicialLeftCone K ⟶ (reducedExcisiveFunctors C D : SSet.{u}),
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  let : (reducedExcisiveFunctors C D : SSet.{u}).Quasicategory := by
    rw [reducedExcisiveFunctors_eq_fullSubcategory]
    exact fullSubcategory_quasicategory _
  obtain ⟨q, hbase, hlim, hpt⟩ :=
    exists_pointwiseLimitDiagram (p ≫ (reducedExcisiveFunctors C D).ι)
      fun c => hD ((p ≫ (reducedExcisiveFunctors C D).ι) ≫ evalAtVertex c D)
  have hbaseVertex (k : K _⦋0⦌) :
      q.app (op ⦋0⦌) (leftConeBaseVertex k) = (p.app (op ⦋0⦌) k).val :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hbase (op ⦋0⦌)) k
  have hrange : Subcomplex.range q ≤ reducedExcisiveFunctors C D := by
    rw [reducedExcisiveFunctors_eq_fullSubcategory]
    refine range_le_fullSubcategory_of_vertices (reducedExcisiveProperty C D) q fun v => ?_
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u}) K v with ⟨u0, rfl⟩ | ⟨k, rfl⟩
    · have hu0 : u0 = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      rw [hu0, ← simplicialLeftConeVertex_eq K]
      change IsExcisive _ ∧ IsReduced _
      refine ⟨?_, ?_⟩
      · intro σ hσ
        refine isLimitDiagram_comp_of_pointwise (horn22LeftConeIsoSquare.hom ≫ σ) q
          (fun x => hpt _) (fun k => ?_)
        rw [hbaseVertex k]
        exact ((mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) k).property.1) σ hσ
      · intro a ha
        let Empty : SSet.{u} := ⊥_ SSet.{u}
        let c : simplicialJoin (Δ[0] : SSet.{u}) Empty ⟶ C := SSet.const a
        have hcomp : IsLimitDiagram (c ≫
            (functionSpaceVertexEquiv C D).symm (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
          refine isLimitDiagram_comp_of_pointwise (L := Empty) c q
            (fun x => hpt _) (fun k => ?_)
          rw [hbaseVertex k]
          dsimp only [c]
          rw [SSet.const_comp,
            isLimitDiagram_iff_isFinal_of_isInitial (K := Empty) initialIsInitial,
            SSet.comp_const, SSet.yonedaEquiv_const]
          exact ((mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) k).property.2) a ha
        dsimp only [c] at hcomp
        rw [SSet.const_comp,
          isLimitDiagram_iff_isFinal_of_isInitial (K := Empty) initialIsInitial,
          SSet.comp_const, SSet.yonedaEquiv_const] at hcomp
        exact hcomp
    · change reducedExcisiveProperty C D (HomotopyCategory.mk (q.app (op ⦋0⦌) (leftConeBaseVertex k)))
      rw [hbaseVertex k]
      exact ⟨(mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) k).property.1,
        (mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) k).property.2⟩
  let q' : simplicialLeftCone K ⟶ (reducedExcisiveFunctors C D : SSet.{u}) :=
    Subcomplex.lift q hrange
  have hq'ι : q' ≫ (reducedExcisiveFunctors C D).ι = q := Subcomplex.lift_ι q hrange
  refine ⟨q', ?_, ?_⟩
  · apply (cancel_mono (reducedExcisiveFunctors C D).ι).1
    rw [Category.assoc, hq'ι, hbase]
  · have hf : SimplicialMap.IsFullyFaithful (reducedExcisiveFunctors C D).ι := by
      rw [reducedExcisiveFunctors_eq_fullSubcategory]
      exact isFullyFaithful_fullSubcategory_ι _
    exact isLimitDiagram_of_fullyFaithful hf q' (hq'ι.symm ▸ hlim)

private theorem exists_isFinal_of_finiteLimits
    (hD : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ D), ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q) :
    ∃ t : D _⦋0⦌, IsFinal D t := by
  let K0 : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hInit : Limits.IsInitial K0 := SSet.Subcomplex.isInitialBot
  obtain ⟨q, _, hq⟩ := hD K0 (hInit.to D)
  exact ⟨SSet.yonedaEquiv (simplicialLeftConePoint.app K0 ≫ q),
    (isLimitDiagram_iff_isFinal_of_isInitial hInit q).1 hq⟩

/-- Higher Algebra, Lemma 1.4.2.10: if `C` is a pointed quasicategory and `D` is a quasicategory
admitting finite limits, then `Exc_*(C, D)` is a pointed quasicategory admitting finite limits,
and for every final object `t` of `D` the constant functor at `t` is final in `Fun(C, D)`,
initial in `Fun_*(C, D)`, and a zero object in `Exc_*(C, D)`. -/
theorem reducedExcisivePointedFiniteLimits [C.Quasicategory] [D.Quasicategory]
    (hC : IsPointed C)
    (hD : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ D), ∃ q : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q) :
    let R : SSet.{u} := reducedFunctors C D
    let E : SSet.{u} := reducedExcisiveFunctors C D
    E.Quasicategory ∧ IsPointed E ∧
    (∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ E), ∃ q : simplicialLeftCone K ⟶ E,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q) ∧
    ∀ t : D _⦋0⦌, IsFinal D t →
      let X := functionSpaceVertexEquiv C D (SSet.const t)
      IsFinal ((ihom C).obj D) X ∧
      (∃ r : R _⦋0⦌, r.val = X ∧ IsInitial R r) ∧
      ∃ z : E _⦋0⦌, z.val = X ∧ IsZero E z := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  have hQ : (reducedExcisiveFunctors C D : SSet.{u}).Quasicategory := by
    rw [reducedExcisiveFunctors_eq_fullSubcategory]
    exact fullSubcategory_quasicategory _
  obtain ⟨t₀, ht₀⟩ := exists_isFinal_of_finiteLimits hD
  obtain ⟨z₀, _, hz₀⟩ := isZero_const_reducedExcisiveFunctors hC ht₀
  refine ⟨hQ, ⟨z₀, hz₀⟩, fun K _ p => exists_limitDiagram_reducedExcisiveFunctors K (hD K) p,
    fun t ht => ⟨isFinal_functionSpaceVertexEquiv_const ht,
      isInitial_const_reducedFunctors hC ht,
      isZero_const_reducedExcisiveFunctors hC ht⟩⟩

end HigherAlgebra.Excision
