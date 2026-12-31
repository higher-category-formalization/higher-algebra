module

public import HASpec.Ch02.S02.S06.I004
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.Product
import HigherAlgebra.Operad.TrivialOperadAlgebras
import HigherAlgebra.Operad.TrivialOperadFiber
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.PresentableFibrations
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

namespace HABook

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open HigherToposTheory.PresentableFibrations (strictFiber)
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

private theorem isPullback_unaryFiber {P O : SSet.{u}} (p : P ⟶ O) (f : Triv ⟶ O)
    {X : O _⦋0⦌} (hf : point ≫ f = (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)) :
    ∃ j : strictFiber p X ⟶ pullback f p,
      j ≫ pullback.snd f p = pullback.fst p (SSet.const X) ∧
      IsPullback j (pullback.snd p (SSet.const X)) (pullback.fst f p) point := by
  let v : (Δ[0] : SSet.{u}) ⟶ O := SSet.const X
  let t := pullback.snd p v
  let π := pullback.fst p v
  let j := pullback.lift (t ≫ point) π (by rw [Category.assoc, hf, pullback.condition])
  have h : IsPullback π t p (point ≫ f) := hf.symm ▸ IsPullback.of_hasPullback p v
  have hj : j ≫ pullback.snd f p = π := pullback.lift_snd _ _ _
  refine ⟨j, hj, IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback f p).flip⟩
  rwa [hj]

private theorem isPullback_fiberProjection {C Ct O : SSet.{u}} (p : C ⟶ O) (q : Ct ⟶ C)
    (X : O _⦋0⦌) :
    let v : (Δ[0] : SSet.{u}) ⟶ O := SSet.const X
    let qX : strictFiber (q ≫ p) X ⟶ strictFiber p X :=
      pullback.lift (pullback.fst (q ≫ p) v ≫ q) (pullback.snd (q ≫ p) v) (by
        rw [Category.assoc, pullback.condition])
    IsPullback (pullback.fst (q ≫ p) v) qX q (pullback.fst p v) := by
  dsimp only
  apply IsPullback.of_bot _ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_snd]
  exact IsPullback.of_hasPullback _ _

private theorem unaryBaseChange {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O} {f : Triv ⟶ O}
    (hO : IsInfinityOperad r) (hC : IsInfinityOperad (p ≫ r))
    (hp : IsCocartesianFibration p) (hf : IsOperadMap trivialOperad r f) :
    let a := pullback.snd f p
    let d := pullback.fst f p
    ∃ _ : (pullback f p).Quasicategory,
      a ≫ p ≫ r = d ≫ trivialOperad ∧
      IsInfinityOperad (d ≫ trivialOperad) ∧
      IsOperadMap (a ≫ p ≫ r) (p ≫ r) a := by
  dsimp only
  let a := pullback.snd f p
  let d := pullback.fst f p
  have sq : IsPullback a d p f := (IsPullback.of_hasPullback _ _).flip
  have := quasicategory_of_isPullback_isCocartesianFibration sq hp
  have hp' := isCocartesianFibration_of_isPullback sq hp
  have hw : a ≫ p ≫ r = d ≫ trivialOperad := by
    rw [← Category.assoc, sq.w, Category.assoc, hf.1]
  refine ⟨‹_›, hw, IsInfinityOperad.of_isPullback sq isInfinityOperad_inert hO hf hp hC,
    rfl, fun e he ↦ ?_⟩
  rw [hw] at he
  obtain ⟨hd, hc⟩ := (isInfinityOperad_inert.1.isInertEdge_comp_iff hp').1 he
  refine (hO.1.isInertEdge_comp_iff hp).2 ⟨?_, ?_⟩
  · rw [Category.assoc, sq.w, ← Category.assoc]
    exact hf.2 _ hd
  · exact (HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hp sq e).1 hc

private theorem uncurry_forget {P X S K : SSet.{u}} (a : P ⟶ S) (q : X ⟶ S)
    (F : { f : P ⊗ K ⟶ X // f ≫ q = fst P K ≫ a }) :
    uncurry ((overMappingSpaceHomEquiv (Over.mk a) (Over.mk q) K).symm F ≫ forget a q) =
      F.val :=
  congrArg Subtype.val ((overMappingSpaceHomEquiv (Over.mk a) (Over.mk q) K).apply_symm_apply F)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Higher Algebra, Proposition 2.2.6.4. The comparison for the given norm restricts to an
equivalence on the strict fiber over a unary object. -/
public theorem operadNormFiber : HASpec.operadNormFiber.{u} := by
  unfold HASpec.operadNormFiber
  dsimp only
  intro O C Ct Ot qo qc qct qot r p qC qO α hO hp hCt hqC hOt hqO hNorm hα X hX
  change IsInfinityOperad r at hO
  change IsCocartesianFibration p ∧ IsInfinityOperad (p ≫ r) at hp
  change IsInfinityOperad (qC ≫ p ≫ r) at hCt
  change IsInfinityOperad (qO ≫ r) at hOt
  change IsOperadFibration (qC ≫ p ≫ r) (p ≫ r) qC at hqC
  change IsOperadFibration (qO ≫ r) r qO at hqO
  obtain ⟨f, hf, hfX⟩ := exists_trivialOperadMap hO X hX
  have hfX' : point ≫ f = (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) :=
    (SSet.const_comp one f).trans (congrArg SSet.const hfX)
  let P := pullback f p
  let a : P ⟶ C := pullback.snd f p
  let d : P ⟶ Triv := pullback.fst f p
  obtain ⟨hPq, hpw, hP, ha⟩ := unaryBaseChange hO hp.2 hp.1 hf
  let := hPq
  obtain ⟨j, hj, sqj⟩ := isPullback_unaryFiber p f hfX'
  obtain ⟨_, -, algNorm⟩ := hNorm
  have hTriv : IsInfinityOperad (f ≫ r) := hf.1.symm ▸ isInfinityOperad_inert
  have hfop : IsOperadMap (f ≫ r) r f := hf.1.symm ▸ hf
  obtain ⟨Φ, hΦ, hΦe⟩ := algNorm Triv f hTriv hfop
  let CX := strictFiber p X
  let OtX := strictFiber qO X
  let CtX := strictFiber (qC ≫ p) X
  let v : (Δ[0] : SSet.{u}) ⟶ O := SSet.const X
  let πC := pullback.fst p v
  let πO := pullback.fst qO v
  let πt := pullback.fst (qC ≫ p) v
  let qX : CtX ⟶ CX := pullback.lift (πt ≫ qC) (pullback.snd (qC ≫ p) v) (by
    rw [Category.assoc, pullback.condition])
  have sqp : IsPullback point (𝟙 _) (𝟙 _) point := IsPullback.id_vert point
  have idOp : IsInfinityOperad ((𝟙 Triv) ≫ trivialOperad) :=
    (Category.id_comp trivialOperad).symm ▸ isInfinityOperad_inert
  obtain ⟨L₀, hL₀, eL₀⟩ := relativeRestriction sqp hfop
    (hf.1.trans (Category.id_comp _).symm) idOp hO hOt hqO
  obtain ⟨eL, heL⟩ := exists_overMappingSpace_iso_fiber
    (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext) (stdSimplex.obj₀Equiv.symm 0)
    (point ≫ f) qO (s := X) (by
      rw [hfX', SSet.const_app]
      change O.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op X = X
      rw [SimplexCategory.Hom.ext_zero_left (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _) rfl]
      simp)
  let K := (relativeAlgebraSubcomplex r f qO : SSet.{u})
  let K' := (relativeAlgebraSubcomplex (p ≫ r) a qC : SSet.{u})
  let L : K ⟶ OtX := L₀ ≫ eL.hom
  have hL : L ≫ πO = mapsOverInclusion f qO _ ≫ evalAtVertex one Ot := by
    change (L₀ ≫ eL.hom) ≫ πO = _
    rw [Category.assoc, heL]
    change L₀ ≫ forget (point ≫ f) qO ≫ _ = _
    rw [← Category.assoc, hL₀, Category.assoc, pre_app_comp_evalAtVertex]
    have hpt : point.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = one := by
      change (SSet.const one : (Δ[0] : SSet.{u}) ⟶ Triv).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = one
      rw [SSet.const_app]
      change Triv.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op one = one
      rw [SimplexCategory.Hom.ext_zero_left (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _) rfl]
      simp
    rw [hpt]
  obtain ⟨R₀, hR₀, eR₀⟩ := relativeRestriction sqj ha hpw hP hp.2 hCt hqC
  obtain ⟨eR, heR⟩ := exists_overMappingSpace_iso_of_isPullback (isPullback_fiberProjection p qC X)
    (a := 𝟙 CX) (a' := j ≫ a) ((Category.id_comp _).trans hj.symm)
  let R : K' ⟶ overMappingSpace (Over.mk (𝟙 CX)) (Over.mk qX) := R₀ ≫ eR.inv
  have hR : R ≫ forget (𝟙 CX) qX ≫ (ihom CX).map πt =
      mapsOverInclusion a qC _ ≫ (pre j).app Ct := by
    change R₀ ≫ eR.inv ≫ (forget (𝟙 CX) qX ≫ (ihom CX).map πt) = _
    have he := (Iso.inv_comp_eq eR).2 heR.symm
    rw [he]
    exact hR₀
  let T := overMappingSpace (Over.mk f) (Over.mk qO)
  let η : K ⟶ T := (relativeAlgebraSubcomplex r f qO).ι
  let ev := overMappingSpaceHomEquiv (Over.mk f) (Over.mk qO) T (𝟙 T)
  let G : P ⊗ T ⟶ pullback qO p := pullback.lift ((d ▷ T) ≫ ev.val)
      (fst P T ≫ a) (by
        have w : ev.val ≫ qO = fst Triv T ≫ f := ev.property
        rw [Category.assoc, w, ← Category.assoc, whiskerRight_fst, Category.assoc,
          Category.assoc, pullback.condition])
  let Gx : OtX ⊗ CX ⟶ pullback qO p :=
    pullback.lift (fst OtX CX ≫ πO) (snd OtX CX ≫ πC) (by
      rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition,
        ← Category.assoc, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (fst OtX CX ≫ pullback.snd qO v)
          (snd OtX CX ≫ pullback.snd p v)])
  let αX : OtX ⊗ CX ⟶ CtX :=
    pullback.lift (Gx ≫ α) (snd OtX CX ≫ pullback.snd p v) (by
      dsimp only [Gx]
      rw [Category.assoc, ← Category.assoc α qC p, hα, ← Category.assoc,
          pullback.lift_snd, Category.assoc, pullback.condition, ← Category.assoc])
  have hqXf : qX ≫ πC = πt ≫ qC := pullback.lift_fst _ _ _
  have hqXs : qX ≫ pullback.snd p v = pullback.snd (qC ≫ p) v := pullback.lift_snd _ _ _
  have hαXf : αX ≫ πt = Gx ≫ α := pullback.lift_fst _ _ _
  have hαXs : αX ≫ pullback.snd (qC ≫ p) v = snd OtX CX ≫ pullback.snd p v :=
    pullback.lift_snd _ _ _
  have hGxs : Gx ≫ pullback.snd qO p = snd OtX CX ≫ πC := pullback.lift_snd _ _ _
  have hαXq : αX ≫ qX = snd OtX CX := by
    apply pullback.hom_ext
    · change (αX ≫ qX) ≫ πC = _
      rw [Category.assoc, hqXf, ← Category.assoc, hαXf, Category.assoc, hα, hGxs]
    · change (αX ≫ qX) ≫ pullback.snd p v = _
      rw [Category.assoc, hqXs, hαXs]
  have hαX : ((β_ CX OtX).hom ≫ αX) ≫ qX = fst CX OtX ≫ 𝟙 CX := by
    rw [Category.assoc, hαXq, braiding_hom_snd, Category.comp_id]
  let θ : OtX ⟶ overMappingSpace (Over.mk (𝟙 CX)) (Over.mk qX) :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 CX)) (Over.mk qX) OtX).symm
      ⟨(β_ CX OtX).hom ≫ αX, hαX⟩
  change categoricalEquivalences θ
  let comp : T ⟶ overMappingSpace (Over.mk a) (Over.mk qC) :=
    (overMappingSpaceHomEquiv (Over.mk a) (Over.mk qC) T).symm
      ⟨G ≫ α, by
        change (G ≫ α) ≫ qC = fst P T ≫ a
        rw [Category.assoc, hα, pullback.lift_snd]⟩
  change K ⟶ K' at Φ
  change Φ ≫ (relativeAlgebraSubcomplex (p ≫ r) a qC).ι = η ≫ comp at hΦ
  have topFamily : uncurry (Φ ≫ mapsOverInclusion a qC (IsOperadMap (a ≫ p ≫ r) (qC ≫ p ≫ r))) = (P ◁ η) ≫ G ≫ α := by
    change uncurry (Φ ≫ (relativeAlgebraSubcomplex (p ≫ r) a qC).ι ≫ forget a qC) = _
    rw [← Category.assoc, hΦ, Category.assoc, uncurry_natural_left]
    exact congrArg ((P ◁ η) ≫ ·) (uncurry_forget a qC _)
  have leftFamily : L ≫ πO = lift (SSet.const one) (𝟙 K) ≫ (Triv ◁ η) ≫ ev.val := by
    rw [hL, comp_evalAtVertex]
    change _ ≫ uncurry (η ≫ forget f qO) = _
    rw [uncurry_natural_left]
    rfl
  have rightFamily :
      uncurry ((Φ ≫ R) ≫ forget (𝟙 CX) qX) ≫ πt =
        (j ▷ K) ≫ (P ◁ η) ≫ G ≫ α := by
    rw [← uncurry_natural_right, Category.assoc, Category.assoc, hR, ← Category.assoc,
      uncurry_pre_app, topFamily]
  have bottomFamily :
      uncurry ((L ≫ θ) ≫ forget (𝟙 CX) qX) ≫ πt =
        (CX ◁ L) ≫ (β_ CX OtX).hom ≫ Gx ≫ α := by
    rw [Category.assoc, uncurry_natural_left]
    change ((CX ◁ L) ≫ uncurry (θ ≫ forget (𝟙 CX) qX)) ≫ πt = _
    rw [uncurry_forget, Category.assoc, Category.assoc, hαXf]
  have naturality : Φ ≫ R = L ≫ θ := by
    apply (cancel_mono (forget (𝟙 CX) qX)).1
    apply uncurry_injective
    apply pullback.hom_ext
    · rw [rightFamily, bottomFamily]
      have jd : j ≫ d = (SSet.const one : CX ⟶ Triv) := sqj.w.trans (SSet.comp_const _ _)
      have leg : (j ▷ K) ≫ (P ◁ η) ≫ (d ▷ T) =
          snd CX K ≫ lift (SSet.const one) (𝟙 K) ≫ (Triv ◁ η) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc, whiskerLeft_fst]
          rw [whiskerRight_fst_assoc, jd, lift_fst, SSet.comp_const, SSet.comp_const]
        · simp only [Category.assoc, whiskerRight_snd, whiskerLeft_snd,
            lift_snd_assoc, Category.id_comp]
          rw [whiskerRight_snd_assoc]
      suffices w : (j ▷ K) ≫ (P ◁ η) ≫ G =
          (CX ◁ L) ≫ (β_ CX OtX).hom ≫ Gx by
        simpa only [Category.assoc] using congrArg (· ≫ α) w
      apply pullback.hom_ext
      · simp only [Category.assoc, G, Gx, pullback.lift_fst, braiding_hom_fst_assoc,
          whiskerLeft_snd_assoc, leftFamily]
        simpa only [Category.assoc] using congrArg (· ≫ ev.val) leg
      · simp only [Category.assoc, G, Gx, pullback.lift_snd, braiding_hom_snd_assoc,
          whiskerLeft_fst_assoc]
        rw [whiskerRight_fst_assoc, hj]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact categoricalEquivalences.of_precomp L θ
    (categoricalEquivalences.comp_mem _ _ eL₀ (MorphismProperty.of_isIso _ _))
    (naturality ▸ categoricalEquivalences.comp_mem _ _ hΦe
      (categoricalEquivalences.comp_mem _ _ eR₀ (MorphismProperty.of_isIso _ _)))

end HABook
