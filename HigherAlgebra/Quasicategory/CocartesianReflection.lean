module

public import HigherAlgebra.Quasicategory.DiscreteCommaLimits
import HigherAlgebra.Quasicategory.CocartesianCommaObject
import HigherToposTheory.Chapter2.HFinalContractibility
import HigherToposTheory.Chapter2.OvercategoryOuterHornExtension
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne

/-!
# CoCartesian lifts of reflections

Let `B` be a quasicategory with a class `T` of objects. An edge `e : x ⟶ y` to an object of `T` is a
reflection of `x` if it is an initial object among the arrows from `x` to objects of `T`; in other
words, the family with the single member `e` is left anodyne.

Let `r : B ⟶ S` be a map, and let `T` consist of the objects over a class `T'` of objects of `S`. We
show that an `r`-coCartesian edge is a reflection if its image in `S` is one. The proof fills an
outer horn in `B` whose first edge is `e`: the image of the horn in `S` can be filled since the
image of `e` is a reflection, and the filler lifts since `e` is coCartesian.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory.PointwiseKanExtension (rightCommaLink)
open HigherToposTheory (IsCocartesianEdge boundaryConeInitialEdge
  boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso fullSubcategory
  isCocartesianEdge_iff_hasLift_firstOuterHorn quasicategory_op simplicialLeftCone
  simplicialLeftConeDiagram simplicialLeftConeFunctor simplicialLeftConePoint)
open LeanFormalizations.Quasicategories (IsInitial boundaryFirstVertex isInitial_iff_boundary
  leftAnodyneExtensions leftAnodyneExtensions_iff_op_rightAnodyneExtensions
  prefixPointJoinBoundaryIso prefixPointJoinBoundaryIso_hom_ι prefixPointJoinStdIso
  rightAnodyneExtensions simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- A vertex of a quasicategory is initial if its inclusion is left anodyne. This is the dual of
`HigherToposTheory.isFinal_of_rightAnodyneExtensions_point`. -/
theorem isInitial_of_leftAnodyneExtensions_point {W : SSet.{u}} [W.Quasicategory] {v : W _⦋0⦌}
    (h : leftAnodyneExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ W)) : IsInitial W v := by
  have : W.op.Quasicategory := quasicategory_op
  refine HigherToposTheory.isFinal_of_rightAnodyneExtensions_point (S := W.op) ?_
  have h' := (leftAnodyneExtensions_iff_op_rightAnodyneExtensions _).1 h
  let e := SSet.stdSimplex.opIso.{u} ⦋0⦌
  have hc : e.inv ≫ SSet.opFunctor.map (SSet.const v : (Δ[0] : SSet.{u}) ⟶ W) =
      SSet.const (SSet.opObjEquiv.symm v) := by
    apply SSet.yonedaEquiv.injective
    rw [LeanFormalizations.Quasicategories.yonedaEquiv_map_op, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const]
  rw [← hc]
  exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _
    (MorphismProperty.llp_of_isIso _ _) h'

variable {B S Y : SSet.{u}} {T : ObjectProperty B.HomotopyCategory}
  {T' : ObjectProperty S.HomotopyCategory} {r : B ⟶ S} {x : B _⦋0⦌} {x' : S _⦋0⦌}

private theorem exists_lift_fullSubcategory (f : Y ⟶ B)
    (hf : ∀ y : Y _⦋0⦌, T (HomotopyCategory.mk (f.app (op ⦋0⦌) y))) :
    ∃ g : Y ⟶ (fullSubcategory B T : SSet.{u}), g ≫ (fullSubcategory B T).ι = f :=
  ⟨Subcomplex.lift f (HigherToposTheory.range_le_fullSubcategory_of_vertices _ f hf),
    Subcomplex.lift_ι _ _⟩

private theorem prop_fullSubcategory (g : Y ⟶ (fullSubcategory B T : SSet.{u})) (y : Y _⦋0⦌) :
    T (HomotopyCategory.mk ((g ≫ (fullSubcategory B T).ι).app (op ⦋0⦌) y)) :=
  (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 (g.app _ y).2

/-- The map of comma objects given by `r`. -/
private theorem exists_commaMap (hx' : r.app (op ⦋0⦌) x = x')
    (hT : ∀ b : B _⦋0⦌, T (HomotopyCategory.mk b) → T' (HomotopyCategory.mk (r.app (op ⦋0⦌) b))) :
    ∃ R : rightCommaLink T x ⟶ rightCommaLink T' x',
      ∀ {Y : SSet.{u}} (f : Y ⟶ rightCommaLink T x),
        simplicialLeftConeFunctor.map (f ≫ R) ≫ rightCommaCone T' x' =
          simplicialLeftConeFunctor.map f ≫ rightCommaCone T x ≫ r := by
  obtain ⟨g, hg⟩ := exists_lift_fullSubcategory (T := T')
    (rightCommaTarget T x ≫ (fullSubcategory B T).ι ≫ r) fun y ↦
      hT _ (prop_fullSubcategory (rightCommaTarget T x) y)
  obtain ⟨R, hR, -⟩ := exists_map_comp_rightCommaCone (rightCommaCone T x ≫ r) g
    (by rw [← Category.assoc, point_rightCommaCone, SSet.const_comp, hx'])
    (by rw [diagram_rightCommaCone_assoc, hg])
  exact ⟨R, fun f ↦ by rw [Functor.map_comp, Category.assoc, hR]⟩

/-- A coCartesian edge over an initial object of the comma object of `S` is an initial object of the
comma object of `B`. -/
private theorem isInitial_of_isCocartesianEdge
    (hT : ∀ b : B _⦋0⦌, T (HomotopyCategory.mk b) ↔
      T' (HomotopyCategory.mk (r.app (op ⦋0⦌) b)))
    {R : rightCommaLink T x ⟶ rightCommaLink T' x'}
    (hR : ∀ {Y : SSet.{u}} (f : Y ⟶ rightCommaLink T x),
        simplicialLeftConeFunctor.map (f ≫ R) ≫ rightCommaCone T' x' =
          simplicialLeftConeFunctor.map f ≫ rightCommaCone T x ≫ r) (s : (rightCommaLink T x) _⦋0⦌)
    (hs : IsInitial _ (R.app (op ⦋0⦌) s))
    (hc : IsCocartesianEdge r ((simplicialJoinStdIso 0 0).inv ≫
      simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm s) ≫ rightCommaCone T x)) :
    IsInitial (rightCommaLink T x) s := by
  rw [isInitial_iff_boundary] at hs ⊢
  intro n f hf
  obtain ⟨m, rfl⟩ : ∃ m, n = 0 + m := ⟨n, (Nat.zero_add n).symm⟩
  obtain ⟨b, hb⟩ := hs _ (f ≫ R) (congrArg (R.app _) hf)
  let φ := simplicialLeftConeFunctor.map f ≫ rightCommaCone T x
  let ψ := simplicialLeftConeFunctor.map b ≫ rightCommaCone T' x'
  have hφ : φ ≫ r = simplicialLeftConeFunctor.map (∂Δ[0 + m + 1].ι) ≫ ψ := by
    rw [Category.assoc, ← hR, ← hb, Functor.map_comp_assoc]
  have hv : SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + m)) ≫ f = SSet.yonedaEquiv.symm s := by
    rw [← hf, SSet.yonedaEquiv_symm_comp]
  let e : simplicialLeftCone (∂Δ[0 + m + 1] : SSet.{u}) ≅ (Λ[0 + m + 2, 0] : SSet.{u}) :=
    prefixPointJoinBoundaryIso.{u} (0 + m + 1)
  let e' : simplicialLeftCone (Δ[0 + m + 1] : SSet.{u}) ≅ Δ[0 + m + 2] :=
    prefixPointJoinStdIso (0 + m + 1)
  have he : e.hom ≫ (horn (0 + m + 2) 0).ι =
      simplicialLeftConeFunctor.map (∂Δ[0 + m + 1].ι) ≫ e'.hom :=
    prefixPointJoinBoundaryIso_hom_ι _
  have sq : CommSq (e.inv ≫ φ) (horn (0 + m + 2) 0).ι r (e'.inv ≫ ψ) := ⟨by
    rw [← cancel_epi e.hom, reassoc_of% he, Iso.hom_inv_id_assoc, Category.assoc,
      Iso.hom_inv_id_assoc, hφ]⟩
  have hs' : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge m ≫ e.inv ≫ φ =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm s) ≫ rightCommaCone T x := by
    have h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} m =
        HigherToposTheory.firstOuterHornInitialEdge m := by
      rw [← cancel_mono (horn (0 + m + 2) 0).ι, HigherToposTheory.firstOuterHornInitialEdge_ι]
      exact LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι m
    rw [h]
    refine (congrArg (· ≫ e.inv ≫ φ)
      (boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso m).symm).trans ?_
    refine (Category.assoc _ _ _).trans
      ((congrArg (boundaryConeInitialEdge m ≫ ·) (e.hom_inv_id_assoc φ)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) ?_)
    exact (Functor.map_comp_assoc simplicialLeftConeFunctor _ _ _).symm.trans
      (congrArg (simplicialLeftConeFunctor.map · ≫ rightCommaCone T x) hv)
  have := (isCocartesianEdge_iff_hasLift_firstOuterHorn r _).1 hc m sq hs'
  let c := e'.hom ≫ sq.lift
  have h₁ : simplicialLeftConeFunctor.map (∂Δ[0 + m + 1].ι) ≫ c = φ := by
    rw [← Category.assoc, ← he, Category.assoc, sq.fac_left, Iso.hom_inv_id_assoc]
  have h₂ : c ≫ r = ψ := by
    rw [Category.assoc, sq.fac_right, Iso.hom_inv_id_assoc]
  have h₃ : (simplicialLeftConeDiagram.app _ ≫ c) ≫ r =
      (b ≫ rightCommaTarget T' _) ≫ (fullSubcategory S T').ι := by
    rw [Category.assoc, h₂, ← simplicialLeftConeDiagram.naturality_assoc, diagram_rightCommaCone,
      Category.assoc]
    rfl
  obtain ⟨g, hg⟩ := exists_lift_fullSubcategory (T := T) (simplicialLeftConeDiagram.app _ ≫ c)
    fun y ↦ (hT _).2 (by
      have h := prop_fullSubcategory (b ≫ rightCommaTarget T' _) y
      rwa [← h₃] at h)
  obtain ⟨t, ht, -⟩ := exists_map_comp_rightCommaCone c g (by
    rw [← point_comp_map_rightCommaCone f]
    change _ = _ ≫ φ
    rw [← h₁, ← simplicialLeftConePoint.naturality_assoc]
    exact (Category.id_comp _).symm) hg.symm
  refine ⟨t, rightCommaLink_hom_ext ?_⟩
  rw [Functor.map_comp, Category.assoc, ht, h₁]

private theorem isIso_discreteVertex_unit :
    IsIso (discreteVertex (PUnit.unit : PUnit.{u + 1})) := by
  obtain ⟨H⟩ := nonempty_isColimit_discreteVertex PUnit.{u + 1}
  let d : nerve (Discrete PUnit.{u + 1}) ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  refine ⟨d, stdSimplex.isTerminalObj₀.hom_ext _ _, H.hom_ext fun ⟨i⟩ ↦ ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ discreteVertex i)
    (stdSimplex.isTerminalObj₀.hom_ext (discreteVertex i ≫ d) (𝟙 _))).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))

private theorem edgeCone_joinStdIso_inv_comp (c : simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ Y) :
    edgeCone ((simplicialJoinStdIso 0 0).inv ≫ c) (Δ[0] : SSet.{u}) = c := by
  rw [edgeCone, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).trans (Iso.hom_inv_id_assoc _ _)

/-- **CoCartesian lifts of reflections.** Let `T` consist of the objects of `B` over the class `T'`
of objects of `S`. An `r`-coCartesian edge with source `x` is a left anodyne family if its image in
`S` is one. In contrast, `isLeftAnodyneFamily_of_isCocartesianEdge` treats families with several
members and has a condition on cones over simplices in place of the assumption on the image. -/
theorem IsLeftAnodyneFamily.of_comp_of_isCocartesianEdge [S.Quasicategory]
    (hx' : r.app (op ⦋0⦌) x = x')
    (hT : ∀ b : B _⦋0⦌, T (HomotopyCategory.mk b) ↔
      T' (HomotopyCategory.mk (r.app (op ⦋0⦌) b)))
    {e : (Δ[1] : SSet.{u}) ⟶ B} (hx : stdSimplex.δ 1 ≫ e = SSet.const x)
    (hc : IsCocartesianEdge r e)
    (h : IsLeftAnodyneFamily T' x' fun _ : PUnit.{u + 1} ↦ e ≫ r) :
    IsLeftAnodyneFamily T x fun _ : PUnit.{u + 1} ↦ e := by
  obtain ⟨j, hj, he⟩ := h
  have : (rightCommaLink T' x').Quasicategory := by
    have : (fullSubcategory S T' : SSet.{u}).Quasicategory :=
      HigherToposTheory.PointwiseKanExtension.quasicategory_fullSubcategory T'
    exact (SSet.quasicategory_and_isofibration_of_isPullback
      (IsPullback.of_hasPullback (HigherToposTheory.simplicialUndercategoryProjection _) _)
      (HigherToposTheory.quasicategoryIsofibrations_of_isLeftFibration
        (HigherToposTheory.isLeftFibration_simplicialUndercategoryProjection _))).1
  obtain ⟨R, hR⟩ := exists_commaMap (T := T) (T' := T') hx' fun b ↦ (hT b).1
  let i : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete PUnit.{u + 1}) := discreteVertex PUnit.unit
  have hi : IsIso i := isIso_discreteVertex_unit
  have hij : simplicialLeftConeFunctor.map (i ≫ j) ≫ rightCommaCone T' x' =
      edgeCone (e ≫ r) (Δ[0] : SSet.{u}) := by
    have h : (simplicialJoinStdIso 0 0).inv ≫ simplicialLeftConeFunctor.map (i ≫ j) ≫
        rightCommaCone T' x' = e ≫ r := by
      refine (congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·)
        (Functor.map_comp_assoc simplicialLeftConeFunctor i j _)).trans ?_
      exact (Category.assoc _ _ _).symm.trans (he PUnit.unit)
    exact (edgeCone_joinStdIso_inv_comp _).symm.trans (congrArg (edgeCone · _) h)
  -- the vertex of the comma object of `B` given by `e`
  obtain ⟨g, hg⟩ := exists_lift_fullSubcategory (T := T) (stdSimplex.δ 0 ≫ e) fun y ↦ (hT _).2 <| by
    have h := prop_fullSubcategory (i ≫ j ≫ rightCommaTarget T' x') y
    have h' : (i ≫ j ≫ rightCommaTarget T' x') ≫ (fullSubcategory S T').ι =
        (stdSimplex.δ 0 ≫ e) ≫ r := by
      have h₁ := congrArg (simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) ≫ ·) hij
      rw [diagram_comp_edgeCone, ← simplicialLeftConeDiagram.naturality_assoc,
        diagram_rightCommaCone, stdSimplex.isTerminalObj₀.hom_ext
          (stdSimplex.isTerminalObj₀.from _) (𝟙 _)] at h₁
      simp only [Category.assoc]
      exact (Category.assoc _ _ _).symm.trans (h₁.trans (Category.id_comp _))
    rwa [h'] at h
  obtain ⟨t, ht, -⟩ := exists_map_comp_rightCommaCone (edgeCone e Δ[0]) g
    ((point_comp_edgeCone _ _).trans hx) (by
      rw [diagram_comp_edgeCone, hg, stdSimplex.isTerminalObj₀.hom_ext
        (stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
      exact Category.id_comp _)
  have htR : t ≫ R = i ≫ j := by
    apply rightCommaLink_hom_ext
    rw [hR, reassoc_of% ht, edgeCone_comp, hij]
  have hs : IsInitial (rightCommaLink T x) (SSet.yonedaEquiv t) := by
    refine isInitial_of_isCocartesianEdge hT hR _ ?_ ?_
    · refine isInitial_of_leftAnodyneExtensions_point ?_
      have : SSet.const (R.app (op ⦋0⦌) (SSet.yonedaEquiv t)) = i ≫ j := by
        rw [← htR, ← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_comp,
          Equiv.symm_apply_apply]
      rw [this]
      exact LeanFormalizations.Quasicategories.leftFibrations.llp.comp_mem _ _
        (MorphismProperty.llp_of_isIso _ _) hj
    · rw [Equiv.symm_apply_apply]
      exact ((congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) ht).trans
        (joinStdIso_inv_comp_edgeCone e)).symm ▸ hc
  refine ⟨inv i ≫ t, LeanFormalizations.Quasicategories.leftFibrations.llp.comp_mem _ _
    (MorphismProperty.llp_of_isIso _ _) ?_, fun _ ↦ ?_⟩
  · have h := hs.leftAnodyneExtensions_point
    rwa [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply] at h
  · refine (Category.assoc _ _ _).trans ((congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) ?_).trans
      (joinStdIso_inv_comp_edgeCone e))
    refine (Functor.map_comp_assoc _ _ _ _).symm.trans ?_
    rw [← ht]
    exact congrArg (simplicialLeftConeFunctor.map · ≫ rightCommaCone T x)
      (IsIso.hom_inv_id_assoc i t)

end HigherAlgebra.Quasicategory
