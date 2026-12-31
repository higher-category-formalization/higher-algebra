module

public import HASpec.Ch02.S02.S06.I004
import HigherAlgebra.Operad.TrivialOperadAlgebras
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts

import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.Product
import HigherAlgebra.Operad.TrivialOperadFiber
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

namespace HABook

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
  HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

private abbrev Triv := nerve (WideSubcategory FinitePointed.inert.{u})

private noncomputable abbrev one : Triv.{u} _⦋0⦌ := nerveVertex ⟨FinitePointed.obj 1⟩

/-- Choose a trivial-operad algebra with the prescribed unary value. -/
private theorem exists_trivialOperadMap {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve}
    (h : IsInfinityOperad r) (X : O _⦋0⦌) (hX : r.app (op ⦋0⦌) X = nerveVertex (FinitePointed.obj 1)) :
    ∃ f : Triv ⟶ O, IsOperadMap trivialOperad r f ∧ f.app (op ⦋0⦌) one = X := by
  obtain ⟨R, hR, hRt⟩ := h.exists_trivialKanFibrations_trivialAlgebras
  obtain ⟨x, hx⟩ := trivialKanFibrations_surjective_app hRt (op ⦋0⦌)
    (strictFiberVertex r X hX)
  refine ⟨(overMappingSpaceVertexEquiv _ _ x.val).left, ?_, ?_⟩
  · exact (mem_fullSubcategory_obj_zero _ _).1 x.property
  · have h₁ := ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) x
    change (pullback.fst r _).app (op ⦋0⦌) (R.app (op ⦋0⦌) x) =
      (evalAtVertex one O).app (op ⦋0⦌) ((mapsOverInclusion _ _ _).app (op ⦋0⦌) x) at h₁
    rw [hx] at h₁
    have hf := functionSpaceVertexEquiv_symm_mapsOverInclusion
      (Q := IsOperadMap trivialOperad r) x
    rw [← hf]
    have h₂ := strictFiberVertex_fst r X hX
    change _ = X at h₂
    refine Eq.trans ?_ (h₁.symm.trans h₂)
    let v := (mapsOverInclusion trivialOperad r (IsOperadMap trivialOperad r)).app (op ⦋0⦌) x
    have h := comp_evalAtVertex one (SSet.yonedaEquiv.symm v)
    have hu := HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app
        (SSet.yonedaEquiv.symm v) (stdSimplex.obj₀Equiv.symm 0)
    have hv : (SSet.yonedaEquiv.symm v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.const_app]
      change ((ihom Triv).obj O).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
      rw [SimplexCategory.Hom.ext_zero_left (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _) rfl]
      simp
    rw [hv] at hu
    rw [hu]
    have he := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at he
    rw [he]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private noncomputable abbrev point : (Δ[0] : SSet.{u}) ⟶ Triv := SSet.const one

private noncomputable abbrev forget {A X S : SSet.{u}} (a : A ⟶ S) (q : X ⟶ S) :
    overMappingSpace (Over.mk a) (Over.mk q) ⟶ (ihom A).obj X :=
  pullback.fst ((ihom A).map q) (functionSpaceDiagramPoint a)

private instance {A X S : SSet.{u}} (a : A ⟶ S) (q : X ⟶ S) : Mono (forget a q) :=
  mono_overMappingSpace_fst a q

private theorem trivEquiv {X Y : SSet.{u}} {f : X ⟶ Y} (hf : trivialKanFibrations f) :
    categoricalEquivalences f :=
  categoricalEquivalence_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ hf)

private theorem range_trivial {A : SSet.{u}} (a : A ⟶ Triv) :
    Subcomplex.range (a ≫ trivialOperad) ≤ Subcomplex.range trivialOperad := by
  rintro n _ ⟨x, rfl⟩
  exact ⟨a.app n x, rfl⟩

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restrict operad maps on a source over the trivial operad to its unary fiber. -/
private theorem absoluteRestriction {P A Z : SSet.{u}} [P.Quasicategory] [Z.Quasicategory]
    {d : P ⟶ Triv} {b : A ⟶ P} {t : A ⟶ (Δ[0] : SSet.{u})}
    (hsq : IsPullback b t d point)
    (hP : IsInfinityOperad (d ≫ trivialOperad)) {z : Z ⟶ FinitePointed.nerve.{u}}
    (hZ : IsInfinityOperad z) :
    ∃ R : (algebraSubcomplex (d ≫ trivialOperad) z : SSet.{u}) ⟶
        overMappingSpace (Over.mk (b ≫ d ≫ trivialOperad)) (Over.mk z),
      R ≫ forget (b ≫ d ≫ trivialOperad) z =
        mapsOverInclusion _ _ _ ≫ (pre b).app Z ∧ trivialKanFibrations R := by
  let a := d ≫ trivialOperad
  let W := pullback z a
  let k : W ⟶ Z := pullback.fst z a
  let p : W ⟶ P := pullback.snd z a
  have sq : IsPullback k p z a := IsPullback.of_hasPullback _ _
  obtain ⟨hW, hWop, -, hInert⟩ := hZ.of_isPullback_nerve sq hP
  let := hW
  obtain ⟨e, he⟩ := exists_algebraSubcomplex_iso_of_isPullback_nerve sq hInert
  let J := (fullSubcategory P (overOne a)).ι
  obtain ⟨R, hR, hRt⟩ := exists_trivialKanFibrations_restriction_overOne hP
    (range_trivial d) (hZ.1.isCocartesianFibration_of_isPullback_comp sq) hWop
  have pb := hsq.paste_vert isPullback_trivialOperad_one
  rw [Category.comp_id] at pb
  have pb' := isPullback_fullSubcategory_overOne (range_trivial d)
  change R ≫ forget J p = mapsOverInclusion (𝟙 P) p _ ≫ (pre J).app W at hR
  let i := pb.isoIsPullback _ _ pb'
  have hi : i.hom ≫ J = b := pb.isoIsPullback_hom_fst _ _ pb'
  obtain ⟨c, hc⟩ := exists_overMappingSpace_iso_of_isPullback sq (a := J) rfl
  obtain ⟨g, hg⟩ := exists_overMappingSpace_iso (p := z) i
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) hi))
  refine ⟨((e.hom ≫ R) ≫ c.hom) ≫ g.hom, ?_, ?_⟩
  · change e.hom ≫ R ≫ c.hom ≫ g.hom ≫ forget (b ≫ a) z = _
    rw [hg]
    change e.hom ≫ R ≫ c.hom ≫ forget (J ≫ a) z ≫ (pre i.hom).app Z = _
    rw [reassoc_of% hc]
    rw [(pre i.hom).naturality k]
    change e.hom ≫ R ≫ forget J p ≫ (pre i.hom).app W ≫ (ihom A).map k = _
    rw [← Category.assoc R, hR, Category.assoc (mapsOverInclusion _ _ _),
      ← Category.assoc ((pre J).app W), ← NatTrans.comp_app, ← pre_map, hi, ← (pre b).naturality k]
    exact (Category.assoc e.hom
      (mapsOverInclusion (𝟙 P) p (IsOperadMap (𝟙 P ≫ a) (p ≫ a)) ≫ (ihom P).map k)
      ((pre b).app Z)).symm.trans (congrArg (fun m ↦ m ≫ (pre b).app Z) he)
  · rw [trivialKanFibrations_eq_rlp_monomorphisms] at hRt ⊢
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.comp_mem _ _ _
      (MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _) hRt)
      (MorphismProperty.rlp_of_isIso _ _)) (MorphismProperty.rlp_of_isIso _ _)

private noncomputable abbrev allMaps {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) :=
  (mapsOverSubcomplex a p (fun _ ↦ True) : SSet.{u})

private noncomputable def allMapsIso {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) :
    allMaps a p ≅ overMappingSpace (Over.mk a) (Over.mk p) := by
  refine (Subcomplex.eqToIso ?_).trans (Subcomplex.topIso _)
  refine top_unique fun n x _ ↦ ?_
  exact fun _ ↦ trivial

private theorem allMapsIso_hom_forget {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) :
    (allMapsIso a p).hom ≫ forget a p = mapsOverInclusion a p (fun _ ↦ True) := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem relativeRestriction {P A Z S : SSet.{u}}
    [P.Quasicategory] [Z.Quasicategory] [S.Quasicategory]
    {d : P ⟶ Triv} {b : A ⟶ P} {t : A ⟶ (Δ[0] : SSet.{u})}
    (hsq : IsPullback b t d point) {r : S ⟶ FinitePointed.nerve.{u}}
    {a : P ⟶ S} {q : Z ⟶ S} (ha : IsOperadMap (a ≫ r) r a)
    (hw : a ≫ r = d ≫ trivialOperad)
    (hP : IsInfinityOperad (d ≫ trivialOperad))
    (hS : IsInfinityOperad r) (hZ : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) :
    ∃ R : (relativeAlgebraSubcomplex r a q : SSet.{u}) ⟶
        overMappingSpace (Over.mk (b ≫ a)) (Over.mk q),
      R ≫ forget (b ≫ a) q =
        mapsOverInclusion a q _ ≫ (pre b).app Z ∧ categoricalEquivalences R := by
  let c := b ≫ a
  let c' := c ≫ r
  have w : b ≫ d ≫ trivialOperad = c' :=
    (congrArg (b ≫ ·) hw.symm).trans (Category.assoc _ _ _).symm
  have absZ := absoluteRestriction hsq hP hZ
  have absS := absoluteRestriction hsq hP hS
  rw [w, ← hw] at absZ absS
  obtain ⟨RZ, hRZ, tRZ⟩ := absZ
  obtain ⟨RS, hRS, tRS⟩ := absS
  obtain ⟨π, hπ, fπ, x, hx, j, hj, pb⟩ := hq.exists_isCategoricalFibration_isPullback ha
  obtain ⟨π', hπ'⟩ := exists_comp_mapsOverInclusion_eq_comp_map
    (p := q) (r := r) (Q := fun _ ↦ True) (Q' := fun _ ↦ True) c' (fun _ _ ↦ trivial)
  obtain ⟨x', hx', j', hj', pb'⟩ := exists_isPullback_mapsOverSubcomplex (a := c) hπ' trivial
  let RZ' := RZ ≫ (allMapsIso c' (q ≫ r)).inv
  let RS' := RS ≫ (allMapsIso c' r).inv
  have eqZ : RZ' ≫ mapsOverInclusion c' (q ≫ r) (fun _ ↦ True) =
      mapsOverInclusion (a ≫ r) (q ≫ r) _ ≫ (pre b).app Z := by
    change (RZ ≫ (allMapsIso c' (q ≫ r)).inv) ≫ _ = _
    rw [← allMapsIso_hom_forget, Category.assoc, Iso.inv_hom_id_assoc]
    exact hRZ
  have eqS : RS' ≫ mapsOverInclusion c' r (fun _ ↦ True) =
      mapsOverInclusion (a ≫ r) r _ ≫ (pre b).app S := by
    change (RS ≫ (allMapsIso c' r).inv) ≫ _ = _
    rw [← allMapsIso_hom_forget, Category.assoc, Iso.inv_hom_id_assoc]
    exact hRS
  have wp : π ≫ RS' = RZ' ≫ π' := by
    apply (cancel_mono (mapsOverInclusion c' r (fun _ ↦ True))).1
    change (π ≫ RS') ≫ _ = (RZ' ≫ π') ≫ _
    rw [Category.assoc π, eqS, Category.assoc RZ', hπ']
    have left := congrArg (fun m ↦ m ≫ (pre b).app S) hπ
    have right := congrArg (fun m ↦ m ≫ (ihom A).map q) eqZ
    exact (Category.assoc _ _ _).symm.trans (left.trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((pre b).naturality q).symm).trans
        ((Category.assoc _ _ _).symm.trans (right.symm.trans (Category.assoc _ _ _))))))
  have pointEq {K Y B : SSet.{u}} {a₀ : K ⟶ B} {p₀ : Y ⟶ B} {Q : (K ⟶ Y) → Prop}
      (y : (mapsOverSubcomplex a₀ p₀ Q : SSet.{u}) _⦋0⦌) :
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ _) ≫ mapsOverInclusion a₀ p₀ Q =
        functionSpaceDiagramPoint ((overMappingSpaceVertexEquiv _ _ y.val).left) := by
    rw [SSet.const_comp, ← functionSpaceVertexEquiv_symm_mapsOverInclusion y]
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_const, functionSpaceDiagramPoint]
    exact (Equiv.apply_symm_apply (functionSpaceVertexEquiv K Y) _).symm
  have wx : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) ≫ RS' = SSet.const x' := by
    apply (cancel_mono (mapsOverInclusion c' r (fun _ ↦ True))).1
    change (SSet.const x ≫ RS') ≫ _ = _
    rw [Category.assoc, eqS]
    refine (Category.assoc _ _ _).symm.trans ?_
    have elim : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) ≫
        mapsOverInclusion (a ≫ r) r _ = functionSpaceDiagramPoint a :=
      (pointEq x).trans (congrArg functionSpaceDiagramPoint hx)
    have eval : functionSpaceDiagramPoint a ≫ (pre b).app S = functionSpaceDiagramPoint c := by
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply]
      exact functionSpaceVertexEquiv_pre b a
    exact (congrArg (· ≫ (pre b).app S) elim).trans
      (eval.trans ((pointEq x').trans (congrArg functionSpaceDiagramPoint hx')).symm)
  have wLift : (j ≫ RZ') ≫ π' = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const x' := by
    rw [Category.assoc, ← wp, reassoc_of% pb.w, wx]
  let L := pb'.lift (j ≫ RZ') (stdSimplex.isTerminalObj₀.from _) wLift
  have hL : L ≫ j' = j ≫ RZ' := pb'.lift_fst _ _ _
  have hL' : L ≫ stdSimplex.isTerminalObj₀.from _ = stdSimplex.isTerminalObj₀.from _ :=
    pb'.lift_snd _ _ _
  have hF : HigherToposTheory.SimplicialMap.IsCategoricalFibration π' := by
    have : ObjectProperty.IsClosedUnderIsomorphisms
        (fun _ : (overMappingSpace (Over.mk c') (Over.mk (q ≫ r))).HomotopyCategory ↦ True) :=
      ⟨fun _ _ ↦ trivial⟩
    intro K L i hi h
    exact isCategoricalFibration_mapsOverSubcomplex (p := q) (r := r) (b := c')
      (Q := fun _ ↦ True) (Q' := fun _ ↦ True) hq.2 hπ' i h
  have toIsofib {K Y : SSet.{u}} [Y.Quasicategory] {f : K ⟶ Y}
      (hf : HigherToposTheory.SimplicialMap.IsCategoricalFibration f) : quasicategoryIsofibrations f :=
    (categoricalFibrations_iff_quasicategoryIsofibrations f).1
      ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations f).1 hf)
  have : (allMaps c' r).Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  have : (allMaps c' (q ≫ r)).Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  have : (algebraSubcomplex (a ≫ r) r : SSet.{u}).Quasicategory := inferInstance
  have : (algebraSubcomplex (a ≫ r) (q ≫ r) : SSet.{u}).Quasicategory := inferInstance
  have hEq : categoricalEquivalences L :=
    categoricalEquivalences_of_pullbackMap pb.flip pb'.flip (toIsofib fπ) (toIsofib hF)
      (by rw [wx, Category.id_comp]) wp
      (categoricalEquivalences.id_mem _) (categoricalEquivalences.comp_mem _ _ (trivEquiv tRS)
        (MorphismProperty.of_isIso _ _))
      (categoricalEquivalences.comp_mem _ _ (trivEquiv tRZ) (MorphismProperty.of_isIso _ _))
      (hL'.trans (Category.comp_id _).symm) hL
  refine ⟨L ≫ (allMapsIso c q).hom, ?_, categoricalEquivalences.comp_mem _ _ hEq
    (MorphismProperty.of_isIso _ _)⟩
  rw [Category.assoc, allMapsIso_hom_forget, ← hj', ← Category.assoc, hL, Category.assoc,
    eqZ]
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun m ↦ m ≫ (pre b).app Z) hj)

end HABook
