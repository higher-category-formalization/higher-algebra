module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.ActiveComparison
public import HigherAlgebra.Operad.InertEdge
import all HigherAlgebra.Monoidal.RelativeTensorFunctor.ActiveComparison
import all HigherAlgebra.Monoidal.RelativeTensorFunctor.FiberOneRestriction
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter6.UniversalColimits
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter7.SheafKSheafEquivalence
-- The family equivalence is implemented by the strict section-space equivalence.
import all HigherToposTheory.Chapter1.MappingSpaces

/-!
# Existence and uniqueness of the relative tensor product functor (Higher Algebra 4.4.2.10)

The pointwise Kan extension condition reduces to the three unary active comma cones.
The trivial Kan fibration of extensions then restricts to the required algebra categories.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
  HigherToposTheory Limits Opposite SSet
open HigherAlgebra.FinitePointed (IsInert isInert_ρ ρ)
open HigherAlgebra.Nerve (nerveToFullSubcategory nerveToFullSubcategory_ι)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SliceClassification (homEdge)
open HigherToposTheory.PointwiseKanExtension
  (inducedCommaCone IsPointwiseRelativeLeftKanExtension isRelativeColimitDiagram_iff_relativeColimits)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

private theorem tensPreserves {C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} (hq : IsCocartesianFibration q)
    (hp : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H →
      Preserves deltaOpU.{u} F)
    {I : Type u} [Finite I] {i : nerve (I → AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ K}
    (hi : IsCofinal i) {X Y : O _⦋0⦌} {a : Edge X Y} {F H} (hF : IsEdgeTransport q a F H) :
    Preserves K F := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let := quasicategory_strictFiber (p := q)
  intro d hd
  by_cases hI : Nonempty I
  · have h := (isCofinal_piDiag_deltaOp (I := I)).comp hi
    rw [isColimitDiagram_restrict_iff h]
    apply (congrArg (fun t ↦ IsColimitDiagram t)
      (Category.assoc (simplicialJoinBifunctor.map (_ ×ₘ 𝟙 (Δ[0] : SSet.{u}))) d F)).mp
    exact hp hF _ ((isColimitDiagram_restrict_iff h d).1 hd)
  · have hE : IsEmpty I := not_nonempty_iff.1 hI
    let pt : I → AsSmall.{u} SimplexCategoryᵒᵖ := isEmptyElim
    let j : (Δ[0] : SSet.{u}) ⟶ nerve (I → AsSmall.{u} SimplexCategoryᵒᵖ) :=
      SSet.const (nerveVertex pt)
    have : IsIso j := by
      refine ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
      ext n x
      exact ComposableArrows.ext (fun _ ↦ funext fun k ↦ hE.elim k)
        (fun _ _ ↦ funext fun k ↦ hE.elim k)
    have h := (isCofinal_of_isIso j).comp hi
    rw [isColimitDiagram_restrict_iff h]
    apply (congrArg (fun t ↦ IsColimitDiagram t)
      (Category.assoc (simplicialJoinBifunctor.map (_ ×ₘ 𝟙 (Δ[0] : SSet.{u}))) d F)).mp
    exact preserves_point F _ ((isColimitDiagram_restrict_iff h d).1 hd)

private theorem tensCocartesian {C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    (hr : IsInfinityOperad r) (hq : IsCocartesianFibration q) (hqr : IsInfinityOperad (q ≫ r))
    (hp : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H → Preserves K F)
    {N : FinitePointed.{u}} (c : simplicialRightCone K ⟶ C)
    (d : ULift.{u} (Fin N.arity) → (simplicialRightCone K ⟶ C))
    (H : ∀ j, SSet.Homotopy c (d j))
    (hN : r.app (op ⦋0⦌) ((c ≫ q).app (op ⦋0⦌) (simplicialRightConeVertex K)) =
      ComposableArrows.mk₀ N)
    (hs : ∀ j, IsCocartesianLift r ((homEdge (H j) (simplicialRightConeVertex K)).map q) (ρ N j))
    (hc : ∀ j x, IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge (H j) x).edge))
    (hd : ∀ j, IsRelativeColimitDiagram q (d j)) : IsRelativeColimitDiagram q c := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let := quasicategory_strictFiber (p := q)
  let v := simplicialRightConeVertex K
  let X := (c ≫ q).app (op ⦋0⦌) v
  let Z (j) := (d j ≫ q).app (op ⦋0⦌) v
  let g (j) : Edge X (Z j) := (homEdge (H j) v).map q
  have hg : IsDirectSum (N := N) r Z X g := ⟨hN, hs⟩
  choose T HT hT using fun j ↦ exists_isEdgeTransport hq (g j)
  have : (∏ᶜ fun j ↦ strictFiber q (Z j)).Quasicategory :=
    quasicategory_pi_of_factors fun _ ↦ inferInstance
  obtain ⟨cFib, Hc, hHcq, hHccoc, hHcap⟩ := exists_cocartesian_push_to_apex_fiber hq c
  apply (isRelativeColimitDiagram_iff_apex_fiber_colimit hq hp c cFib Hc hHccoc hHcap).2
  have he := hr.categoricalEquivalences_lift hq hqr hg (fun j ↦ ⟨HT j, hT j⟩)
  apply (isColimitDiagram_comp_iff_of_categoricalEquivalences he cFib).1
  apply (isColimitDiagram_pi_iff _).2
  intro j
  have hcj : (cFib ≫ Pi.lift T) ≫ Pi.π _ j = cFib ≫ T j := by
    rw [Category.assoc, Pi.lift_comp_π]
  apply (congrArg (fun t ↦ IsColimitDiagram t) hcj).mpr
  obtain ⟨dFib, Hd, hHdq, hHdcoc, hHdap⟩ := exists_cocartesian_push_to_apex_fiber hq (d j)
  have hdFib : IsColimitDiagram dFib :=
    (isRelativeColimitDiagram_iff_apex_fiber_colimit hq hp (d j) dFib Hd hHdcoc hHdap).1 (hd j)
  have hare := cocartesian_square_areHomotopic hq (H j) (hc j)
    Hc hHcq hHccoc Hd hHdq hHdcoc (hT j)
  exact (isColimitDiagram_iff_of_areHomotopic hare).2 hdFib

section Projections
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

private theorem tensNerveEdge_eq {Y Z Z' : TensSuccCat Tens eObj eHom hid hcomp}
    (u : Y ⟶ Z) (v : Y ⟶ Z') (h : Z = Z')
    (hv : IsInert ((tensSuccCatToFin Tens eObj eHom hid hcomp).map v))
    (he : (tensSuccCatToFin Tens eObj eHom hid hcomp).map u ≫
      eqToHom (congrArg (tensSuccCatToFin Tens eObj eHom hid hcomp).obj h) =
        (tensSuccCatToFin Tens eObj eHom hid hcomp).map v) :
    nerveEdge u = nerveEdge v := by
  subst Z'
  rw [eqToHom_refl, Category.comp_id] at he
  change (eHom _ _ u.1.1).1.1.1 = (eHom _ _ v.1.1).1.1.1 at he
  change IsInert (eHom _ _ v.1.1).1.1.1 at hv
  suffices u = v by rw [this]
  apply tensSuccHom_ext
  refine Prod.ext he ?_
  funext a b
  apply propext
  constructor
  · intro h
    obtain ⟨j,ha,hb⟩ := (eHom _ _ u.1.1).2.1.1 a b h
    rw [he] at ha hb
    obtain rfl := inert_eq hv ha hb
    exact (eHom _ _ v.1.1).2.1.2.1 _ _ ha
  · intro h
    obtain ⟨j,ha,hb⟩ := (eHom _ _ v.1.1).2.1.1 a b h
    obtain rfl := inert_eq hv ha hb
    rw [← he] at ha
    exact (eHom _ _ u.1.1).2.1.2.1 _ _ ha

theorem rhoTensSucc_comp {Y Z : TensSuccCat Tens eObj eHom hid hcomp}
    (hY : Y.fiber = ⟨1⟩) (hZ : Z.fiber = ⟨1⟩)
    (u : Y ⟶ Z) (hu : IsInert ((tensSuccCatToFin Tens eObj eHom hid hcomp).map u))
    (j : ULift.{u} (Fin (eObj Z.obj).1.arity)) :
    ∃ i : ULift.{u} (Fin (eObj Y.obj).1.arity),
      nerveEdge (u ≫ rhoTensSucc Z hZ j) = nerveEdge (rhoTensSucc Y hY i) := by
  let f := eHom Y.obj Z.obj u.1.1
  change IsInert f.1.1.1 at hu
  obtain ⟨x,hx,_⟩ := hu j
  cases x with
  | none => exact False.elim (show False from by
      have h : none = some j := f.1.1.1.map_point.symm.trans hx
      cases h)
  | some i =>
    have hy : (eObj Y.obj).2.1 = 1 := by have := Y.deg_nat; simp [hY] at this; exact this
    have hz : (eObj Z.obj).2.1 = 1 := by have := Z.deg_nat; simp [hZ] at this; exact this
    have hlam := (fiberZero_lam_iff (hz.trans hy.symm) (hY.trans hZ.symm) u.1.2
      Y.deg Z.deg f.1.2).1 u.2
    have he1 := (f.2.2 j).2.1 i hx fun a ha ↦ by
      obtain rfl := inert_eq hu hx ha
      exact f.2.1.2.1 _ _ hx
    have he2 := (f.2.2 j).2.2.1 i hx fun a ha ↦ by
      obtain rfl := inert_eq hu hx ha
      exact f.2.1.2.1 _ _ hx
    rw [hlam] at he1 he2
    have hc1 : yC₁ Z hZ j = yC₁ Y hY i := by
      apply Fin.ext
      exact (fiberZero_lam_val (hz.trans hy.symm) ((eObj Z.obj).2.2.1.1 j)).symm.trans (congrArg Fin.val he1)
    have hc2 : yC₂ Z hZ j = yC₂ Y hY i := by
      apply Fin.ext
      exact (fiberZero_lam_val (hz.trans hy.symm) ((eObj Z.obj).2.2.1.2 j)).symm.trans (congrArg Fin.val he2)
    refine ⟨i, tensNerveEdge_eq _ _ ?_ ?_ ?_⟩
    · congr 1
    · rw [rhoTensSucc_fin]
      have aux {x y z : FinitePointed.{u}} (f : x ⟶ y) (hf : IsInert f) (e : y = z) :
          IsInert (f ≫ eqToHom e) := by subst e; simpa
      exact aux _ (FinitePointed.isInert_ρ _ _) _
    · rw [CategoryTheory.Functor.map_comp, rhoTensSucc_fin, rhoTensSucc_fin]
      erw [Category.assoc, Category.assoc, eqToHom_trans, ← Category.assoc, comp_ρ_eq hu hx]
      rfl

end Projections

private theorem unaryPhi {C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory] [K.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    (hr : IsInfinityOperad r) (hq : IsCocartesianFibration q) (hqr : IsInfinityOperad (q ≫ r))
    (hp : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H →
      Preserves deltaOpU.{u} F)
    {I : Type u} [Finite I] {a : nerve (I → AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ K}
    (ha : IsCofinal a) (hw : IsWeaklyContractible K)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}))
    (d : simplicialJoin (nerve (I → AsSmall.{u} SimplexCategoryᵒᵖ)) (Δ[0] : SSet.{u}) ⟶ C)
    (he : simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      c ≫ (activeSubcomplex (q ≫ r)).ι = d)
    (hd : simplicialJoinInr _ Δ[0] ≫ d ≫ q ≫ r =
      SSet.const (nerveVertex (FinitePointed.obj 1))) :
    isOperadicColimit r q c ↔ IsRelativeColimitDiagram q d := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have ht : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H → Preserves K F :=
    fun h ↦ tensPreserves hq hp ha h
  have hc : simplicialJoinInr K Δ[0] ≫ c ≫ (activeSubcomplex (q ≫ r)).ι ≫ q ≫ r =
      SSet.const (nerveVertex (FinitePointed.obj 1)) := by
    rw [← hd, ← he, Category.assoc _ (c ≫ _), reassoc_of% (simplicialJoinInr_naturality a (𝟙 Δ[0])),
      Category.assoc]
  have hv := congrArg SSet.yonedaEquiv hc
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hv
  have hh := (relativeColimit_restrict q ha (c ≫ (activeSubcomplex (q ≫ r)).ι)).trans
    (iff_of_eq (congrArg (IsRelativeColimitDiagram q) he))
  exact ⟨fun h ↦ hh.1 (isRelativeColimitDiagram_of_isOperadicColimit hr hq hqr ht c hv h),
    fun h ↦ isOperadicColimit_of_isRelativeColimitDiagram hw hr hq hqr ht c (hh.2 h)⟩

variable (Tens : Type u) [SmallCategory Tens]
  (eObj : Tens ≃ TensObj.{u})
  (eHom : ∀ x y : Tens, (x ⟶ y) ≃ TensHom (eObj x) (eObj y))
  (hid : ∀ x : Tens, (eHom x x (𝟙 x)).1 = ((𝟙 (eObj x).1, fun a b ↦ a = b), 𝟙 ⦋(eObj x).2.1⦌))
  (hcomp : ∀ {x y z : Tens} (f : x ⟶ y) (g : y ⟶ z),
    (eHom x z (f ≫ g)).1 =
      (((eHom x y f).1.1.1 ≫ (eHom y z g).1.1.1,
        fun a b ↦ ∃ p q, (eHom x y f).1.1.1.toFun (some a) = some p ∧
          (eHom x y f).1.1.1.toFun (some b) = some q ∧
          (eHom y z g).1.1.2 p q ∧ (p = q → (eHom x y f).1.1.2 a b)),
       (eHom y z g).1.2 ≫ (eHom x y f).1.2))

private theorem tensRho (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
    let e := nerveEdge (rhoTensSucc Y hY j) ≫ (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom
    e ≫ pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp) =
      nerveEdge (ρ (eObj Y.obj).1 j) ∧
    e ≫ pullback.snd _ _ = SSet.const (stdSimplex.objMk (OrderHom.const _ (1 : Fin 2))) := by
  dsimp only
  constructor
  · rw [Category.assoc, ← Category.assoc (tensSuccIsoNerve _ _ _ _ _).hom, tensSuccIsoNerve_hom_fst]
    change nerveEdge (rhoTensSucc Y hY j) ≫ nerveMap (tensSuccCatToFin Tens eObj eHom hid hcomp) = _
    rw [nerveEdge_comp_nerveMap, rhoTensSucc_fin]
    have cast {x y z : FinitePointed.{u}} (α : x ⟶ y) (h : y = z) :
        nerveEdge (α ≫ eqToHom h) = nerveEdge α := by subst h; simp
    exact cast _ _
  · rw [Category.assoc, tensSuccIsoNerve_hom_snd, ← Category.assoc,
      Iso.comp_inv_eq, SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have h : SSet.yonedaEquiv (nerveEdge (rhoTensSucc Y hY j)) =
        ComposableArrows.mk₁ (rhoTensSucc Y hY j) := Equiv.apply_symm_apply _ _
    rw [h]
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
    fin_cases i
    · exact hY
    · rfl

private theorem tensPointwise {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    (q : C ⟶ O) (hq : IsCocartesianFibration q)
    (F : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ C)
    (f : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ O) (hf : F ≫ q = f) :
    let P := tensZeroObjProp Tens eObj eHom hid hcomp
    IsPointwiseRelativeLeftKanExtension P ((fullSubcategory _ P).ι ≫ F) q f F ↔
    ∀ (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩),
      IsRelativeColimitDiagram q (relCostructuredCone (phiFunctor Y hY) ≫ F) := by
  intro P
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have key (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩) :
      PointwiseKanExtension.IsRelativeColimitDiagram q (inducedCommaCone P F (nerveVertex Y)) ↔
      IsRelativeColimitDiagram q (relCostructuredCone (phiFunctor Y hY) ≫ F) := by
    refine (isRelativeColimitDiagram_iff_relativeColimits q _).trans
      ((relativeColimit_restrict q (isCofinal_toLink_phiFunctor Y hY) _).trans ?_)
    exact iff_of_eq (congrArg (IsRelativeColimitDiagram q)
      ((reassoc_of% (relToLink_evaluation (phiFunctor Y hY))) F))
  refine ⟨fun h Y hY ↦ (key Y hY).1 (h.pointwise _), fun h ↦ ⟨rfl, hf, ?_⟩⟩
  intro y
  obtain ⟨Y, rfl⟩ := ComposableArrows.mk₀_surjective y
  by_cases hY : Y.fiber = ⟨1⟩
  · exact (key Y hY).2 (h Y hY)
  · have hzero : Y.fiber = ⟨0⟩ := by
      generalize Y.fiber = v at *
      rcases v with ⟨v⟩
      fin_cases v
      · rfl
      · exact (hY rfl).elim
    exact PointwiseKanExtension.isRelativeColimitDiagram_inducedCommaCone_of_included
      F (nerveVertex Y) hzero

private theorem tensPhi {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    (hr : IsInfinityOperad r) (hq : IsCocartesianFibration q) (hqr : IsInfinityOperad (q ≫ r))
    (hp : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H →
      Preserves deltaOpU.{u} F)
    (F : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ C)
    (hF : F ≫ q ≫ r = nerveMap (tensSuccCatToFin Tens eObj eHom hid hcomp))
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (hbase : ∀ (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) (x),
      IsCocartesianEdge q (nerveEdge (etaJ Y hY j x) ≫ F))
    (hlift : ∀ (j : ULift.{u} (Fin (eObj Y.obj).1.arity)),
      (nerveEdge (rhoTensSucc Y hY j) ≫ F) ≫ q ≫ r = nerveEdge (ρ (eObj Y.obj).1 j) ∧
      IsCocartesianEdge r ((nerveEdge (rhoTensSucc Y hY j) ≫ F) ≫ q))
    (hu : ∀ j, IsRelativeColimitDiagram q
      (relCostructuredCone (phiFunctor (tensCoordinate Y hY j) rfl) ≫ F)) :
    IsRelativeColimitDiagram q (relCostructuredCone (phiFunctor Y hY) ≫ F) ↔
      ∀ j, IsCocartesianEdge q (nerveEdge (rhoTensSucc Y hY j) ≫ F) := by
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let K := nerve (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ)
  let c := relCostructuredCone (phiFunctor Y hY) ≫ F
  let d (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :=
    simplicialJoinBifunctor.map (nerveMap (restrictQFunctor Y hY j) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      relCostructuredCone (phiFunctor (tensCoordinate Y hY j) rfl) ≫ F
  let H (j) : SSet.Homotopy c (d j) := rhoConeHomotopy Y hY j F
  have hpres : ∀ {X Z : O _⦋0⦌} {a : Edge X Z} {T W}, IsEdgeTransport q a T W → Preserves K T :=
    fun h ↦ tensPreserves hq hp (isCofinal_of_isIso (𝟙 K)) h
  have hd (j) : IsRelativeColimitDiagram q (d j) :=
    (relativeColimit_restrict q (isCofinal_restrictQFunctor Tens eObj eHom hid hcomp Y hY j) _).1
      (hu j)
  have hb (j) (x : K _⦋0⦌) : IsCocartesianEdge q (SSet.yonedaEquiv.symm
      (homEdge (H j) ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) x)).edge) := by
    obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact (congrArg (IsCocartesianEdge q) (rhoConeHomotopy_inl Y hY j F x)).mpr (hbase j x)
  have hap (j) : SSet.yonedaEquiv.symm (homEdge (H j) (simplicialRightConeVertex K)).edge =
      nerveEdge (rhoTensSucc Y hY j) ≫ F := rhoConeHomotopy_apex Y hY j F
  constructor
  · intro hc j
    have h := (isRelativeColimitDiagram_iff_apex_cocartesian hq hpres hc (H j) (hb j)).1 (hd j)
    exact (congrArg (IsCocartesianEdge q) (hap j)).mp h
  intro h
  refine tensCocartesian (N := (eObj Y.obj).1) hr hq hqr hpres c d H ?_ ?_ ?_ hd
  · have hev : simplicialJoinInr K Δ[0] ≫ c ≫ q ≫ r =
        SSet.const (nerveVertex (eObj Y.obj).1) := by
      dsimp only [c]
      rw [Category.assoc, hF, ← Category.assoc, inr_relCostructuredCone, SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    have hv := congrArg SSet.yonedaEquiv hev
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hv
    exact hv
  · intro j
    refine ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_, ?_⟩
    · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
      exact (congrArg (· ≫ q ≫ r) (hap j)).trans (hlift j).1
    · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact (congrArg (fun u ↦ IsCocartesianEdge r (u ≫ q)) (hap j)).mpr (hlift j).2
  · intro j x
    rcases HigherToposTheory.simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) x with
      ⟨k, rfl⟩ | ⟨a, rfl⟩
    · exact hb j k
    · have hv : (simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌) a =
          simplicialRightConeVertex K := by
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.yonedaEquiv_symm_comp,
          stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm a) (𝟙 _), Category.id_comp]
        exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
      rw [hv]
      exact (congrArg (IsCocartesianEdge q) (hap j)).mpr (h j)

private theorem tensUnary
    (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (hr : IsInfinityOperad r) (hq : IsCocartesianFibration q) (hqr : IsInfinityOperad (q ≫ r))
    (hPres : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H →
      Preserves deltaOpU.{u} F)
    (F : pullback (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)) ⟶ C)
    (hF : F ≫ q ≫ r = pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp))
    (c₀ c₁ : Fin 2) (hc : c₀ ≤ c₁) :
    let tensSuccToFin := pullback.fst
      (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)) ≫
      nerveMap (tensProjFin Tens eObj eHom hid hcomp)
    let tensFiberIncl0 : pullback (pullback.snd (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)))
      (SSet.const (stdSimplex.objMk (OrderHom.const _ (0 : Fin 2))) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶ _ := pullback.fst _ _
    let F' := (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫ F
        let B_cat := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) c₀ c₁ hc
        let BAct : (activeSubcomplex tensSuccToFin : SSet.{u}) _⦋0⦌ :=
          (activeTensIsoNerve Tens eObj eHom hid hcomp).inv.app (op ⦋0⦌) (nerveVertex ⟨B_cat⟩)
        let overB := simplicialOvercategory (SSet.const BAct : (Δ[0] : SSet.{u}) ⟶ _)
        let univCone : simplicialJoin overB (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex tensSuccToFin : SSet.{u}) :=
          (simplicialOvercategoryHomEquiv (SSet.const BAct) overB (𝟙 overB)).val
        let projB : overB ⟶ (activeSubcomplex tensSuccToFin : SSet.{u}) :=
          simplicialJoinInl overB (Δ[0] : SSet.{u}) ≫ univCone
        let incl2Act := activeMap (pY := tensSuccToFin) tensFiberIncl0 rfl
        let K := pullback projB incl2Act
        let cone : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}) :=
          simplicialJoinBifunctor.map (pullback.fst projB incl2Act ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            univCone ≫ activeMap (pY := q ≫ r) (pX := tensSuccToFin) F hF
        isOperadicColimit r q cone ↔
        IsRelativeColimitDiagram q (relCostructuredCone (phiFunctor B_cat rfl) ≫ F') := by
  intro p i F' B BAct overB univCone projB incl2Act K cone
  obtain ⟨a, hK, ha, hw, he, _⟩ := activeCommaComparison Tens eObj eHom hid hcomp c₀ c₁ hc
    O C r q hq F hF
  refine unaryPhi hr hq hqr hPres ha hw cone _ he ?_
  have hp : F' ≫ q ≫ r = nerveMap (tensSuccCatToFin Tens eObj eHom hid hcomp) := by
    dsimp only [F']
    rw [Category.assoc, hF, ← Category.assoc, tensSuccIsoNerve_hom_fst]
    rfl
  rw [Category.assoc, hp, ← Category.assoc, inr_relCostructuredCone, SSet.const_comp]
  have hb : (eObj B.obj).1 = FinitePointed.obj 1 :=
    congrArg (fun z : TensObj.{u} ↦ z.1) (eObj.apply_symm_apply (mkTensOneObj c₀ c₁ hc))
  exact congrArg SSet.const (ComposableArrows.ext₀ hb)

/-- In degree one, the projections to each input detect the coCartesian edges over
inert maps. Their composites are again projections. -/
private theorem tensInert {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) (hp : IsInfinityOperad p)
    (F : pullback (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)) ⟶ C)
    (hF : F ≫ p = pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp))
    (hrho : ∀ (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
      (j : ULift.{u} (Fin (eObj Y.obj).1.arity)),
        IsCocartesianEdge p (nerveEdge (rhoTensSucc Y hY j) ≫
          (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫ F))
    (e : (Δ[1] : SSet.{u}) ⟶ pullback
      (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)))
    (he : ∃ (M N : FinitePointed.{u}) (α : M ⟶ N),
      e ≫ pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp) =
        nerveEdge α ∧ IsInert α)
    (ht : e ≫ pullback.snd _ _ = SSet.const (stdSimplex.objMk (OrderHom.const _ (1 : Fin 2)))) :
    IsCocartesianEdge p (e ≫ F) := by
  let E := tensSuccIsoNerve Tens eObj eHom hid hcomp
  let G := E.hom ≫ F
  obtain ⟨Y, Z, u, hu⟩ := HigherToposTheory.NerveSimplices.edge_exists (e ≫ E.inv)
  have hu' : nerveEdge u ≫ E.hom = e := by
    rw [show nerveEdge u = e ≫ E.inv from hu, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hbase : nerveEdge u ≫ nerveMap (tensSuccCatSnd Tens eObj eHom hid hcomp) =
      SSet.const (nerveVertex (⟨1⟩ : ULift.{u} (Fin 2))) := by
    have h1 := congrArg (· ≫ (stdSimplex.isoNerve.{u} 1).hom)
      (tensSuccIsoNerve_hom_snd Tens eObj eHom hid hcomp)
    rw [Category.assoc (nerveMap _), Iso.inv_hom_id, Category.comp_id] at h1
    rw [← h1, ← Category.assoc, ← Category.assoc, hu', ht, SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have hEdge := congrArg SSet.yonedaEquiv hbase
  rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv (nerveEdge u) = ComposableArrows.mk₁ u from
    Equiv.apply_symm_apply _ _] at hEdge
  have hY : Y.fiber = ⟨1⟩ := Functor.congr_obj hEdge 0
  have hZ : Z.fiber = ⟨1⟩ := Functor.congr_obj hEdge 1
  let α := (tensSuccCatToFin Tens eObj eHom hid hcomp).map u
  have hfin : nerveEdge α = e ≫ pullback.fst _ _ ≫
      nerveMap (tensProjFin Tens eObj eHom hid hcomp) := by
    have h1 := congrArg (· ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp))
      (tensSuccIsoNerve_hom_fst Tens eObj eHom hid hcomp)
    rw [Category.assoc] at h1
    change E.hom ≫ pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp) =
      nerveMap (tensSuccCatToFin Tens eObj eHom hid hcomp) at h1
    dsimp only [α]
    rw [← nerveEdge_comp_nerveMap, ← h1, ← Category.assoc, hu']
  have hi : IsInert α := by
    obtain ⟨M, N, β, hβ, hβi⟩ := he
    have h : ComposableArrows.mk₁ α = ComposableArrows.mk₁ β :=
      SSet.yonedaEquiv.symm.injective (hfin.trans hβ)
    exact (congrArg (fun a : ComposableArrows FinitePointed.{u} 1 ↦ IsInert a.hom) h).mpr hβi
  let a := (nerve.edgeMk u).map G
  have ha : SSet.yonedaEquiv.symm a.edge = e ≫ F := by
    refine (SSet.yonedaEquiv_symm_comp _ G).symm.trans ?_
    change nerveEdge u ≫ E.hom ≫ F = _
    rw [← Category.assoc, hu']
  have ho : EdgeOver p a α := by
    apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
    rw [ha, Category.assoc, hF, hfin]
  let c (j : ULift.{u} (Fin (eObj Z.obj).1.arity)) := (nerve.edgeMk (rhoTensSucc Z hZ j)).map G
  let d (j : ULift.{u} (Fin (eObj Z.obj).1.arity)) := (nerve.edgeMk (u ≫ rhoTensSucc Z hZ j)).map G
  have hc (j) : IsCocartesianLift p (c j) (ρ (eObj Z.obj).1 j) := by
    have heq : SSet.yonedaEquiv.symm (c j).edge = nerveEdge (rhoTensSucc Z hZ j) ≫ G :=
      (SSet.yonedaEquiv_symm_comp (nerve.edgeMk (rhoTensSucc Z hZ j)).edge G).symm
    refine ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_, heq ▸ hrho Z hZ j⟩
    dsimp only [G] at heq
    rw [heq, Category.assoc, Category.assoc, hF, ← Category.assoc]
    exact (tensRho Tens eObj eHom hid hcomp Z hZ j).1
  have hτ (j) : Edge.CompStruct a (c j) (d j) :=
    ((nerve.nonempty_compStruct_iff u (rhoTensSucc Z hZ j) _).2 rfl).some.map G
  rw [← ha]
  refine (isCocartesianEdge_iff_forall_ρ hp.1 hp.2.1 hi ho hc hτ).2 fun j ↦ ?_
  obtain ⟨k, hk⟩ := rhoTensSucc_comp hY hZ u hi j
  have hd : SSet.yonedaEquiv.symm (d j).edge = nerveEdge (u ≫ rhoTensSucc Z hZ j) ≫ G :=
    (SSet.yonedaEquiv_symm_comp (nerve.edgeMk (u ≫ rhoTensSucc Z hZ j)).edge G).symm
  rw [hd, hk]
  exact hrho Y hY k

/-- Characterize pointwise left Kan extensions of algebra maps by their three unary cones. -/
theorem isOperadMap_and_pointwiseKan_iff_exhibitsRelativeTensor
    (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (hr : IsInfinityOperad r) (hq : IsCocartesianFibration q) (hqr : IsInfinityOperad (q ≫ r))
    (hPres : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H →
      Preserves deltaOpU.{u} F)
    (f : pullback (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)) ⟶ O)
    (hf : f ≫ r = pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ _,
        ((∃ (M N : FinitePointed.{u}) (α : M ⟶ N),
          e ≫ pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp) = nerveEdge α ∧
            IsInert α) ∧
          (∃ v : Fin 2, e ≫ pullback.snd _ _ = SSet.const (stdSimplex.objMk (OrderHom.const _ v)))) →
        IsInertEdge r (e ≫ f))
    (F : pullback (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)) ⟶ C)
    (hFq : F ≫ q = f) :
    let tensSuccToFin := pullback.fst
      (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)) ≫
      nerveMap (tensProjFin Tens eObj eHom hid hcomp)
    let tensFiberIncl0 : pullback (pullback.snd (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)))
      (SSet.const (stdSimplex.objMk (OrderHom.const _ (0 : Fin 2))) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶ _ := pullback.fst _ _
    let F' := (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫ F
    let f' := (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫ f
    let P := tensZeroObjProp Tens eObj eHom hid hcomp
    ((∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsInertEdge (tensFiberIncl0 ≫ tensSuccToFin) e →
        IsInertEdge (q ≫ r) (e ≫ tensFiberIncl0 ≫ F)) ∧
      IsPointwiseRelativeLeftKanExtension P ((fullSubcategory _ P).ι ≫ F') q f' F') ↔
    (∀ e : (Δ[1] : SSet.{u}) ⟶ _,
        ((∃ (M N : FinitePointed.{u}) (α : M ⟶ N),
          e ≫ tensSuccToFin = nerveEdge α ∧ IsInert α) ∧
          (∃ v : Fin 2, e ≫ pullback.snd _ _ = SSet.const (stdSimplex.objMk (OrderHom.const _ v)))) →
        IsInertEdge (q ≫ r) (e ≫ F)) ∧
      ∀ (c₀ c₁ : Fin 2) (hc : c₀ ≤ c₁),
        let B_cat := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid) (hcomp := hcomp) c₀ c₁ hc
        let BAct : (activeSubcomplex tensSuccToFin : SSet.{u}) _⦋0⦌ :=
          (activeTensIsoNerve Tens eObj eHom hid hcomp).inv.app (op ⦋0⦌) (nerveVertex ⟨B_cat⟩)
        let overB := simplicialOvercategory (SSet.const BAct : (Δ[0] : SSet.{u}) ⟶ _)
        let univCone : simplicialJoin overB (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex tensSuccToFin : SSet.{u}) :=
          (simplicialOvercategoryHomEquiv (SSet.const BAct) overB (𝟙 overB)).val
        let projB : overB ⟶ (activeSubcomplex tensSuccToFin : SSet.{u}) :=
          simplicialJoinInl overB (Δ[0] : SSet.{u}) ≫ univCone
        let incl2Act := activeMap (pY := tensSuccToFin) tensFiberIncl0 rfl
        let K := pullback projB incl2Act
        let cone : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}) :=
          simplicialJoinBifunctor.map (pullback.fst projB incl2Act ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            univCone ≫ activeMap (pY := q ≫ r) (pX := tensSuccToFin) F (by rw [← Category.assoc, hFq, hf.1])
        isOperadicColimit r q cone := by
  intro p i F' f' P
  have hp : F ≫ q ≫ r = p := by rw [← Category.assoc, hFq, hf.1]
  have hF' : F' ≫ q = f' := by dsimp only [F', f']; rw [Category.assoc, hFq]
  have hF : F' ≫ q ≫ r = nerveMap (tensSuccCatToFin Tens eObj eHom hid hcomp) := by
    dsimp only [F']
    rw [Category.assoc, hp]
    dsimp only [p]
    rw [← Category.assoc, tensSuccIsoNerve_hom_fst]
    rfl
  let E := tensSuccIsoNerve Tens eObj eHom hid hcomp
  have hrho (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
      (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
      IsInertEdge r ((nerveEdge (rhoTensSucc Y hY j) ≫ F') ≫ q) := by
    obtain ⟨h₁,h₂⟩ := tensRho Tens eObj eHom hid hcomp Y hY j
    rw [Category.assoc, hF']
    dsimp only [f']
    rw [← Category.assoc]
    exact hf.2 _ ⟨⟨_, _, _, h₁, isInert_ρ _ j⟩, 1, h₂⟩
  have htest (h₀ : ∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsInertEdge (i ≫ p) e →
      IsInertEdge (q ≫ r) (e ≫ i ≫ F))
      (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
      (hu : ∀ j, IsRelativeColimitDiagram q
        (relCostructuredCone (phiFunctor (tensCoordinate Y hY j) rfl) ≫ F')) :
      IsRelativeColimitDiagram q (relCostructuredCone (phiFunctor Y hY) ≫ F') ↔
      ∀ j, IsCocartesianEdge q (nerveEdge (rhoTensSucc Y hY j) ≫ F') := by
    refine tensPhi Tens eObj eHom hid hcomp hr hq hqr hPres F' hF Y hY ?_ ?_ hu
    · intro j x
      let u : phiObj Y hY x ⟶ phiObj (tensCoordinate Y hY j) rfl (restrictQ Y hY j x) :=
        ObjectProperty.homMk (etaJ Y hY j x)
      let e₀ := nerveEdge u ≫ nerveToFullSubcategory P ≫ (tensFiberZeroIso Tens eObj eHom hid hcomp).inv
      have he : e₀ ≫ i = nerveEdge (etaJ Y hY j x) ≫ E.hom := by
        dsimp only [e₀, i]
        rw [Category.assoc, Category.assoc, tensFiberZeroIso_inv_ι,
          ← Category.assoc (nerveToFullSubcategory P), nerveToFullSubcategory_ι,
          ← Category.assoc, nerveEdge_comp_nerveMap]
        rfl
      have heₚ : e₀ ≫ i ≫ p =
          nerveEdge ((tensSuccCatToFin Tens eObj eHom hid hcomp).map (etaJ Y hY j x)) := by
        have hE : E.hom ≫ p = nerveMap (tensSuccCatToFin Tens eObj eHom hid hcomp) := by
          dsimp only [E, p]
          rw [← Category.assoc, tensSuccIsoNerve_hom_fst]
          rfl
        rw [← Category.assoc, he, Category.assoc, hE, nerveEdge_comp_nerveMap]
      have hi : ∃ (M N : FinitePointed.{u}) (α : M ⟶ N), e₀ ≫ i ≫ p = nerveEdge α ∧ IsInert α :=
        ⟨_, _, _, heₚ, etaJ_isInert Y hY j x⟩
      have hc := (hr.1.isInertEdge_comp_iff hq).1 (h₀ e₀ ⟨hi,
        isCocartesianEdge_tensFiberZero_of_isInert Tens eObj eHom hid hcomp e₀ hi⟩)
      have he' : e₀ ≫ i ≫ F = nerveEdge (etaJ Y hY j x) ≫ F' := by
        rw [← Category.assoc, he, Category.assoc]
      exact (congrArg (IsCocartesianEdge q) he').mp hc.2
    · intro j
      refine ⟨?_, (hrho Y hY j).2⟩
      rw [Category.assoc, hF, nerveEdge_comp_nerveMap]
      have h := (tensRho Tens eObj eHom hid hcomp Y hY j).1
      rw [Category.assoc, ← Category.assoc (tensSuccIsoNerve _ _ _ _ _).hom,
        tensSuccIsoNerve_hom_fst] at h
      exact (nerveEdge_comp_nerveMap (tensSuccCatToFin Tens eObj eHom hid hcomp) _).symm.trans h
  have hkan := tensPointwise Tens eObj eHom hid hcomp q hq F' f' hF'
  have huni := tensUnary Tens eObj eHom hid hcomp O C r q hr hq hqr hPres F hp
  constructor
  · rintro ⟨h₀, hKan⟩
    have hc := hkan.1 hKan
    have hρ (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
        (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) :
        IsCocartesianEdge (q ≫ r) (nerveEdge (rhoTensSucc Y hY j) ≫ F') :=
      ((hr.1.isInertEdge_comp_iff hq).2 ⟨hrho Y hY j,
        (htest h₀ Y hY (fun k ↦ hc (tensCoordinate Y hY k) rfl)).1 (hc Y hY) j⟩).2
    refine ⟨?_, fun a b h ↦ (huni a b h).2 (hc _ rfl)⟩
    rintro e ⟨⟨M, N, α, hα, hi⟩, v, hv⟩
    refine ⟨⟨M, N, α, by rw [Category.assoc, hp, hα], hi⟩, ?_⟩
    fin_cases v
    · let e₀ := pullback.lift e (stdSimplex.isTerminalObj₀.from _)
        (f := pullback.snd (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
          (nerveEdge (AsSmall.up.map d1Map.op)))
        (g := SSet.const (stdSimplex.objMk (OrderHom.const _ (0 : Fin 2)))) (by rw [SSet.comp_const]; exact hv)
      have he : e₀ ≫ i = e := pullback.lift_fst _ _ _
      have hin : ∃ (M N : FinitePointed.{u}) (β : M ⟶ N), e₀ ≫ i ≫ p = nerveEdge β ∧ IsInert β :=
        ⟨M, N, α, by rw [← Category.assoc, he, hα], hi⟩
      have hc₀ := (h₀ e₀ ⟨hin, isCocartesianEdge_tensFiberZero_of_isInert
        Tens eObj eHom hid hcomp e₀ hin⟩).2
      rwa [← Category.assoc, he] at hc₀
    · exact tensInert Tens eObj eHom hid hcomp (q ≫ r) hqr F hp hρ e ⟨M, N, α, hα, hi⟩ hv
  · rintro ⟨hFop, hEx⟩
    have h₀ : ∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsInertEdge (i ≫ p) e →
        IsInertEdge (q ≫ r) (e ≫ i ≫ F) := by
      rintro e ⟨⟨M, N, α, hα, hi⟩, _⟩
      rw [← Category.assoc]
      refine hFop _ ⟨⟨M, N, α, (Category.assoc _ _ _).trans hα, hi⟩, 0, ?_⟩
      dsimp only [i]
      rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
    refine ⟨h₀, hkan.2 (fun Y hY ↦ (htest h₀ Y hY (fun j ↦
      (huni _ _ (yC_le Y hY j)).1 (hEx _ _ (yC_le Y hY j)))).2 ?_)⟩
    intro j
    obtain ⟨h₁, h₂⟩ := tensRho Tens eObj eHom hid hcomp Y hY j
    dsimp only [F']
    rw [← Category.assoc]
    exact ((hr.1.isInertEdge_comp_iff hq).1
      (hFop _ ⟨⟨_, _, _, h₁, isInert_ρ _ j⟩, 1, h₂⟩)).2

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open HigherAlgebra.FinitePointed (IsInert)
open HigherAlgebra.Operad (IsInfinityOperad IsInertEdge)
open HigherAlgebra.Quasicategory (IsEdgeTransport overMappingSpaceVertexEquiv_left)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction
  sectionSpaceHomEquiv uncurry_functionSpaceDiagramPoint)
open MonoidalClosed (curry uncurry uncurry_injective uncurry_curry)

private def changeSectionShape {X X' C O : SSet.{u}} (q : C ⟶ O) (e : X' ≅ X)
    {f : X ⟶ O} {f' : X' ⟶ O} (w : e.hom ≫ f = f') : sectionSpace q f ≅ sectionSpace q f' where
  hom := sectionSpaceRestrictTo q e.hom w
  inv := sectionSpaceRestrictTo q e.inv (by rw [← w, e.inv_hom_id_assoc])
  hom_inv_id := by
    rw [sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr q e.inv_hom_id _ (Category.id_comp f)).trans
      (sectionSpaceRestrictTo_id _ _ _)
  inv_hom_id := by
    rw [sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr q e.hom_inv_id _ (Category.id_comp f')).trans
      (sectionSpaceRestrictTo_id _ _ _)

private theorem strictSection_eq_over {X C O : SSet.{u}} (q : C ⟶ O) (f : X ⟶ O)
    (w : (overMappingSpace (Over.mk f) (Over.mk q)) _⦋0⦌) :
    (strictSectionVertexEquiv q f w).val = (overMappingSpaceVertexEquiv (Over.mk f) (Over.mk q) w).left := by
  rw [overMappingSpaceVertexEquiv_left, ← strictSectionVertex_projection, Equiv.symm_apply_apply]

private theorem restrict_full_trivialKan {X Y X' Y' : SSet.{u}} (e : X ≅ X') (d : Y ≅ Y')
    (g : X ⟶ Y) (g' : X' ⟶ Y') (w : g ≫ d.hom = e.hom ≫ g')
    (P : ObjectProperty X.HomotopyCategory) (Q : ObjectProperty Y.HomotopyCategory)
    (T : ObjectProperty X'.HomotopyCategory)
    (r : (fullSubcategory X P : SSet.{u}) ⟶ (fullSubcategory Y Q : SSet.{u}))
    (hr : r ≫ (fullSubcategory Y Q).ι = (fullSubcategory X P).ι ≫ g)
    (ht : trivialKanFibrations ((fullSubcategory X' T).ι ≫ g'))
    (h : ∀ x : X _⦋0⦌, x ∈ (fullSubcategory X P).obj (op ⦋0⦌) ↔
      e.hom.app (op ⦋0⦌) x ∈ (fullSubcategory X' T).obj (op ⦋0⦌) ∧
      g.app (op ⦋0⦌) x ∈ (fullSubcategory Y Q).obj (op ⦋0⦌)) :
    trivialKanFibrations r := by
  let i := (fullSubcategory X P).ι
  let j := (fullSubcategory Y Q).ι
  let k := (fullSubcategory X' T).ι
  let a : (fullSubcategory X P : SSet.{u}) ⟶ (fullSubcategory X' T : SSet.{u}) :=
    Subcomplex.lift (i ≫ e.hom) (range_le_fullSubcategory_of_vertices T _ fun x ↦
      (mem_fullSubcategory_obj_zero T _).1 ((h x.1).1 x.2).1)
  have ha : a ≫ k = i ≫ e.hom := Subcomplex.lift_ι _ _
  have hp : IsPullback a r (k ≫ g') (j ≫ d.hom) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · rw [← Category.assoc, ha, Category.assoc, ← w, ← Category.assoc, ← hr, Category.assoc]
    · intro A l m he _
      apply (cancel_mono i).1
      apply (cancel_mono e.hom).1
      rw [Category.assoc, Category.assoc, ← ha, ← Category.assoc, he, Category.assoc]
    · intro A l m he
      have hl : l ≫ k ≫ e.inv ≫ g = m ≫ j := by
        apply (cancel_mono d.hom).1
        simp only [Category.assoc, w, Iso.inv_hom_id_assoc]
        exact he
      have hle : Subcomplex.range (l ≫ k ≫ e.inv) ≤ fullSubcategory X P := by
        apply range_le_fullSubcategory_of_vertices
        intro x
        apply (mem_fullSubcategory_obj_zero P _).1
        apply (h _).2
        constructor
        · have h1 : (l ≫ k ≫ e.inv) ≫ e.hom = l ≫ k := by simp
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) x
          exact h2.symm ▸ (l.app (op ⦋0⦌) x).property
        · have h1 : (l ≫ k ≫ e.inv) ≫ g = m ≫ j := by simpa only [Category.assoc] using hl
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) x
          exact h2.symm ▸ (m.app (op ⦋0⦌) x).property
      let z := Subcomplex.lift _ hle
      have hz : z ≫ i = l ≫ k ≫ e.inv := Subcomplex.lift_ι _ _
      refine ⟨z, ?_, ?_⟩
      · apply (cancel_mono k).1
        rw [Category.assoc, ha, ← Category.assoc, hz, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      · apply (cancel_mono j).1
        rw [Category.assoc, hr, ← Category.assoc, hz]
        simpa only [Category.assoc] using hl
  exact trivialKanFibrations.of_isPullback hp ht

private theorem equivalent_section_composites {A B C : SSet.{u}} (r : A ⟶ B) (t : A ⟶ C)
    (hr : trivialKanFibrations r) (s s' : B ⟶ A) (hs : s ≫ r = 𝟙 _) (hs' : s' ≫ r = 𝟙 _) :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (curry (fst B Δ[0] ≫ s ≫ t))) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (curry (fst B Δ[0] ≫ s' ≫ t)))) := by
  have h := (areHomotopic_of_comp_trivialKanFibration hr (hs.trans hs'.symm)).comp_right t
  have hv (f : B ⟶ C) : SSet.functionSpaceVertexEquiv B C f =
      SSet.yonedaEquiv (curry (fst B Δ[0] ≫ f)) := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    rw [Equiv.symm_apply_apply, uncurry_curry]
    simpa using uncurry_functionSpaceDiagramPoint f Δ[0]
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, hv, hv] at h
  exact h

/-- Existence and uniqueness of the relative tensor product functor (Higher Algebra 4.4.2.10),
assuming every edge transport of `q` preserves `N(Δ)^op`-indexed colimits (supplied by HA 3.2.3.7). -/
theorem exists_relativeTensorFunctor
    (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (hr : IsInfinityOperad r) (hq : IsCocartesianFibration q) (hqr : IsInfinityOperad (q ≫ r))
    (hAdm : ∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      Admits deltaOpU.{u} (strictFiber q X))
    (hPres : ∀ {X Y : O _⦋0⦌} {a : Edge X Y} {F H}, IsEdgeTransport q a F H →
      Preserves deltaOpU.{u} F)
    (f : pullback (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op)) ⟶ O)
    (hf : f ≫ r = pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ _,
        ((∃ (M N : FinitePointed.{u}) (α : M ⟶ N),
          e ≫ pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp) = nerveEdge α ∧
            IsInert α) ∧
          (∃ v : Fin 2, e ≫ pullback.snd _ _ = SSet.const (stdSimplex.objMk (OrderHom.const _ v)))) →
        IsInertEdge r (e ≫ f)) :
    let tensSucc := pullback (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
      (nerveEdge (AsSmall.up.map d1Map.op))
    let tensSuccToDelta1 : tensSucc ⟶ (Δ[1] : SSet.{u}) := pullback.snd _ _
    let tensSuccToFin : tensSucc ⟶ FinitePointed.nerve.{u} :=
      pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp)
    let delta1Vertex (v : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
      stdSimplex.objMk (OrderHom.const _ v)
    let tensFiber (v : Fin 2) : SSet.{u} :=
      pullback tensSuccToDelta1 (SSet.const (delta1Vertex v) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    let tensFiberIncl (v : Fin 2) : tensFiber v ⟶ tensSucc := pullback.fst _ _
    let isTensSuccInert (e : (Δ[1] : SSet.{u}) ⟶ tensSucc) : Prop :=
      (∃ (M N : FinitePointed.{u}) (α : M ⟶ N), e ≫ tensSuccToFin = nerveEdge α ∧ IsInert α) ∧
      (∃ v : Fin 2, e ≫ tensSuccToDelta1 = SSet.const (delta1Vertex v))
    let isGenOperadMap (F : tensSucc ⟶ C) : Prop :=
      F ≫ q ≫ r = tensSuccToFin ∧ ∀ e, isTensSuccInert e → IsInertEdge (q ≫ r) (e ≫ F)
    let tensOneVertex (c₀ c₁ : Fin 2) (hc : c₀ ≤ c₁) : tensSucc _⦋0⦌ :=
      let v : (nerve Tens) _⦋0⦌ := ComposableArrows.mk₀ (eObj.symm (mkTensOneObj c₀ c₁ hc))
      (pullback.lift (SSet.const v) (SSet.const (delta1Vertex 1)) (by
        apply SSet.yonedaEquiv.injective
        have hL : SSet.yonedaEquiv (SSet.const v ≫ nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up)) =
            ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋1⦌)) := by
          have hk : (eObj (eObj.symm (mkTensOneObj c₀ c₁ hc))).2.1 = 1 :=
            congrArg (fun t ↦ t.2.1) (eObj.apply_symm_apply (mkTensOneObj c₀ c₁ hc))
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          exact ComposableArrows.ext
            (by intro i; fin_cases i; exact congrArg (fun m ↦ AsSmall.up.obj (op ⦋m⦌)) hk)
            (by intro i hi; exact (Nat.not_lt_zero i hi).elim)
        have hR : SSet.yonedaEquiv (SSet.const (delta1Vertex 1) ≫ nerveEdge (AsSmall.up.map d1Map.op)) =
            ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋1⦌)) := by
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          exact ComposableArrows.ext (by intro i; fin_cases i; rfl)
            (by intro i hi; exact (Nat.not_lt_zero i hi).elim)
        exact hL.trans hR.symm)).app (op ⦋0⦌) (stdSimplex.objMk (OrderHom.const _ (0 : Fin 1)))
    let toActive (B : tensSucc _⦋0⦌)
        (hB : tensSuccToFin.app (op ⦋0⦌) B = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
        (activeSubcomplex tensSuccToFin : SSet.{u}) _⦋0⦌ :=
          ⟨B, fun θ ↦ ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, by
            let z : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ :=
              SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
            have hθ : θ = z := by ext i; exact congrArg Fin.val (Fin.eq_zero _)
            subst hθ
            have hnat := ConcreteCategory.congr_hom (tensSuccToFin.naturality z.op) B
            change tensSuccToFin.app (op ⦋1⦌) (tensSucc.map z.op B) =
              FinitePointed.nerve.map z.op (tensSuccToFin.app (op ⦋0⦌) B) at hnat
            rw [hnat, hB]
            exact ComposableArrows.ext (by intro i; fin_cases i <;> rfl)
              (by intro i hi; cases i with | zero => rfl | succ k => dsimp at hi; omega),
            fun i ↦ ⟨i, rfl⟩⟩⟩
    let test (F : tensSucc ⟶ C) (hF : F ≫ q ≫ r = tensSuccToFin)
        (BAct : (activeSubcomplex tensSuccToFin : SSet.{u}) _⦋0⦌) : Prop :=
      let FAct := activeMap (pY := q ≫ r) (pX := tensSuccToFin) F hF
      let incl2Act := activeMap (pY := tensSuccToFin) (tensFiberIncl 0) rfl
      let overB := simplicialOvercategory (SSet.const BAct : (Δ[0] : SSet.{u}) ⟶ _)
      let univCone : simplicialJoin overB (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex tensSuccToFin : SSet.{u}) :=
        (simplicialOvercategoryHomEquiv (SSet.const BAct) overB (𝟙 overB)).val
      let projB : overB ⟶ (activeSubcomplex tensSuccToFin : SSet.{u}) :=
        simplicialJoinInl overB (Δ[0] : SSet.{u}) ≫ univCone
      let K := pullback projB incl2Act
      let cone : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}) :=
        simplicialJoinBifunctor.map (pullback.fst projB incl2Act ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          univCone ≫ FAct
      isOperadicColimit r q cone
    let exhibitsRel (F : tensSucc ⟶ C) (hF : F ≫ q ≫ r = tensSuccToFin) : Prop :=
      ∀ (B : tensSucc _⦋0⦌),
        (B = tensOneVertex 0 0 (by decide) ∨ B = tensOneVertex 0 1 (by decide) ∨
          B = tensOneVertex 1 1 (by decide)) →
        ∀ (hB : tensSuccToFin.app (op ⦋0⦌) B = ComposableArrows.mk₀ (FinitePointed.obj 1)), test F hF (toActive B hB)
    let AlgFiber (v : Fin 2) :=
      (fullSubcategory (overMappingSpace (Over.mk (tensFiberIncl v ≫ f)) (Over.mk q)) fun w ↦
        (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv w)).left ≫ q ≫ r =
            tensFiberIncl v ≫ tensSuccToFin ∧
          ∀ e, IsInertEdge (tensFiberIncl v ≫ tensSuccToFin) e →
            IsInertEdge (q ≫ r) (e ≫ (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv w)).left))
    let AlgL :=
      (fullSubcategory (overMappingSpace (Over.mk f) (Over.mk q)) fun w ↦
        let F := (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv w)).left
        ∃ hFop : isGenOperadMap F, exhibitsRel F hFop.1)
    let resOver (v : Fin 2) :
        overMappingSpace (Over.mk f) (Over.mk q) ⟶
          overMappingSpace (Over.mk (tensFiberIncl v ≫ f)) (Over.mk q) :=
      (HigherToposTheory.overMappingSpaceHomEquiv
        (Over.mk (tensFiberIncl v ≫ f)) (Over.mk q) _).symm
        ⟨(tensFiberIncl v ▷ _) ≫
            (HigherToposTheory.overMappingSpaceHomEquiv
              (Over.mk f) (Over.mk q) _ (𝟙 _)).val,
          by
            have h := (HigherToposTheory.overMappingSpaceHomEquiv
              (Over.mk f) (Over.mk q) _ (𝟙 _)).property
            rw [Category.assoc, h, ← Category.assoc,
              CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]; rfl⟩
    let funSpaceVert {A B : SSet.{u}} (g : A ⟶ B) : ((ihom A).obj B) _⦋0⦌ :=
      SSet.yonedaEquiv (MonoidalClosed.curry (fst A (Δ[0] : SSet.{u}) ≫ g))
    ∃ (res₀ : AlgL.toSSet ⟶ (AlgFiber 0).toSSet) (res₁ : AlgL.toSSet ⟶ (AlgFiber 1).toSSet),
      res₀ ≫ (AlgFiber 0).ι = AlgL.ι ≫ resOver 0 ∧
      res₁ ≫ (AlgFiber 1).ι = AlgL.ι ≫ resOver 1 ∧
      trivialKanFibrations res₀ ∧
      ∀ (s s' : (AlgFiber 0).toSSet ⟶ AlgL.toSSet), s ≫ res₀ = 𝟙 _ → s' ≫ res₀ = 𝟙 _ →
        let T : (AlgFiber 0).toSSet ⟶ (AlgFiber 1).toSSet := s ≫ res₁
        let T' : (AlgFiber 0).toSSet ⟶ (AlgFiber 1).toSSet := s' ≫ res₁
        Nonempty (HomotopyCategory.mk (funSpaceVert T) ≅
          HomotopyCategory.mk (funSpaceVert T')) := by
  intro tensSucc tensSuccToDelta1 tensSuccToFin delta1Vertex tensFiber tensFiberIncl
    isTensSuccInert isGenOperadMap tensOneVertex toActive test exhibitsRel AlgFiber AlgL resOver funSpaceVert
  let e := tensSuccIsoNerve Tens eObj eHom hid hcomp
  let P := tensZeroObjProp Tens eObj eHom hid hcomp
  let f' := e.hom ≫ f
  let i := (fullSubcategory _ P).ι
  let vertex (a b : Fin 2) (h : a ≤ b) : (activeSubcomplex tensSuccToFin : SSet.{u}) _⦋0⦌ :=
    (activeTensIsoNerve Tens eObj eHom hid hcomp).inv.app (op ⦋0⦌)
      (nerveVertex ⟨tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom)
        (hid := hid) (hcomp := hcomp) a b h⟩)
  have hv (a b : Fin 2) (h : a ≤ b) :
      tensOneVertex a b h = (vertex a b h).1 := by
    let t := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid)
      (hcomp := hcomp) a b h
    let x := nerveVertex t
    have hk : (vertex a b h).1 = e.hom.app (op ⦋0⦌) x := rfl
    rw [hk]
    have key (v : (nerve Tens) _⦋0⦌) (hv : v = nerveVertex t.obj)
        (hw : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve Tens) ≫
          nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up) =
          SSet.const (delta1Vertex 1) ≫ nerveEdge (AsSmall.up.map d1Map.op)) :
        pullback.lift (SSet.const v) (SSet.const (delta1Vertex 1)) hw =
          SSet.const (e.hom.app (op ⦋0⦌) x) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, SSet.const_comp]
        apply congrArg SSet.const
        refine hv.trans ?_
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
          (tensSuccIsoNerve_hom_fst Tens eObj eHom hid hcomp) (op ⦋0⦌)) x
        exact (ComposableArrows.ext₀ rfl).trans h1.symm
      · rw [pullback.lift_snd, SSet.const_comp]
        apply (cancel_mono (stdSimplex.isoNerve.{u} 1).hom).1
        rw [SSet.const_comp, SSet.const_comp]
        apply congrArg SSet.const
        have h1 := congrArg (· ≫ (stdSimplex.isoNerve.{u} 1).hom)
          (tensSuccIsoNerve_hom_snd Tens eObj eHom hid hcomp)
        rw [Category.assoc (nerveMap _), Iso.inv_hom_id, Category.comp_id] at h1
        exact (ComposableArrows.ext₀ rfl).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) x).symm
    dsimp only [tensOneVertex]
    erw [key _ rfl]
    change tensSucc.map _ _ = _
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,
      op_id, tensSucc.map_id]; rfl
  have hu (a b : Fin 2) (h : a ≤ b) :
      tensSuccToFin.app (op ⦋0⦌) (tensOneVertex a b h) =
        ComposableArrows.mk₀ (FinitePointed.obj 1) := by
    rw [hv]
    let t := tensOneCatObj (Tens := Tens) (eObj := eObj) (eHom := eHom) (hid := hid)
      (hcomp := hcomp) a b h
    have h1 := congrArg (· ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp))
      (tensSuccIsoNerve_hom_fst Tens eObj eHom hid hcomp)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) (nerveVertex t)).trans ?_
    exact ComposableArrows.ext₀
      (congrArg (fun z : TensObj.{u} ↦ z.1) (eObj.apply_symm_apply (mkTensOneObj a b h)))
  have hEx (F : tensSucc ⟶ C) (hF : F ≫ q ≫ r = tensSuccToFin) :
      exhibitsRel F hF ↔ ∀ (a b : Fin 2) (h : a ≤ b), test F hF (vertex a b h) := by
    have heq (a b : Fin 2) (h : a ≤ b) (hB) :
        toActive (tensOneVertex a b h) hB = vertex a b h := Subtype.ext (hv a b h)
    constructor
    · intro hEx a b h
      have hd : tensOneVertex a b h = tensOneVertex 0 0 (by decide) ∨
          tensOneVertex a b h = tensOneVertex 0 1 (by decide) ∨
          tensOneVertex a b h = tensOneVertex 1 1 (by decide) := by
        fin_cases a <;> fin_cases b
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact (not_le_of_gt (by decide) h).elim
        · exact Or.inr (Or.inr rfl)
      rw [← heq a b h (hu a b h)]
      exact hEx _ hd (hu a b h)
    · rintro ht B (rfl | rfl | rfl) hB
      all_goals rw [heq _ _ _ hB]; exact ht _ _ _
  have hres (v : Fin 2) : resOver v = sectionSpaceRestriction (tensFiberIncl v) q f := by
    apply (overMappingSpaceHomEquiv (Over.mk (tensFiberIncl v ≫ f)) (Over.mk q) _).injective
    apply Subtype.ext
    dsimp only [resOver]
    rw [Equiv.apply_symm_apply]
    have h := sectionSpaceHomEquiv_restrictTo q (g := f) (tensFiberIncl v) rfl
      (𝟙 (sectionSpace q f))
    rw [Category.id_comp] at h
    exact h.symm
  have hresV (v : Fin 2) (x : (overMappingSpace (Over.mk f) (Over.mk q)) _⦋0⦌) :
      (overMappingSpaceVertexEquiv (Over.mk (tensFiberIncl v ≫ f)) (Over.mk q)
        ((resOver v).app (op ⦋0⦌) x)).left =
      tensFiberIncl v ≫ (overMappingSpaceVertexEquiv (Over.mk f) (Over.mk q) x).left := by
    rw [hres, ← strictSection_eq_over, ← strictSection_eq_over]
    exact strictSectionVertexEquiv_restriction _ _ _ _
  have hrange (v : Fin 2) : Subcomplex.range (AlgL.ι ≫ resOver v) ≤ AlgFiber v := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨hFop, -⟩ := (mem_fullSubcategory_obj_zero _ x.val).1 x.property
    change (overMappingSpaceVertexEquiv (Over.mk (tensFiberIncl v ≫ f)) (Over.mk q)
          ((resOver v).app (op ⦋0⦌) x.val)).left ≫ q ≫ r = tensFiberIncl v ≫ tensSuccToFin ∧
        ∀ a, IsInertEdge (tensFiberIncl v ≫ tensSuccToFin) a →
          IsInertEdge (q ≫ r) (a ≫ (overMappingSpaceVertexEquiv (Over.mk (tensFiberIncl v ≫ f))
            (Over.mk q) ((resOver v).app (op ⦋0⦌) x.val)).left)
    rw [hresV]
    refine ⟨by rw [Category.assoc]; exact congrArg (tensFiberIncl v ≫ ·) hFop.1, ?_⟩
    rintro a ⟨⟨M, N, α, hα, hαi⟩, -⟩
    rw [← Category.assoc]
    exact hFop.2 (a ≫ tensFiberIncl v)
      ⟨⟨M, N, α, by rw [Category.assoc, hα], hαi⟩,
        ⟨v, by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]⟩⟩
  let res (v) := Subcomplex.lift _ (hrange v)
  have hresι (v) : res v ≫ (AlgFiber v).ι = AlgL.ι ≫ resOver v := Subcomplex.lift_ι _ _
  have hcat := hq.categoricalFibrations_of_arbitrary_base
  have hall : HasPointwiseExtensions P q f' := fun F₀ h₀ ↦
    (exists_pointwiseRelativeLeftKanExtension_iff P F₀ q f' hcat h₀).2
      (hasRelativeCommaColimits_tensZero Tens eObj eHom hid hcomp O C r q hr hq hqr hAdm hPres f F₀ h₀)
  let r' := sectionSpaceRestriction i q f'
  have ht : trivialKanFibrations ((pointwiseExtensions P q f').ι ≫ r') := by
    rw [← pointwiseRestriction_ι]
    refine trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction P q f' hcat) ?_
    rw [commaColimitDiagrams_eq_top P q f' hall]
    exact trivialKanFibrations.of_isIso _
  let eSec := changeSectionShape q (f := f) e rfl
  have u0 : (tensFiberZeroIso Tens eObj eHom hid hcomp).inv ≫ tensFiberIncl 0 = i ≫ e.hom :=
    tensFiberZeroIso_inv_ι Tens eObj eHom hid hcomp
  have u0' : (tensFiberZeroIso Tens eObj eHom hid hcomp).inv ≫ tensFiberIncl 0 ≫ f = i ≫ f' := by
    rw [← Category.assoc, u0, Category.assoc]
  let eSec0 := changeSectionShape q (tensFiberZeroIso Tens eObj eHom hid hcomp).symm u0'
  have hs : resOver 0 ≫ eSec0.hom = eSec.hom ≫ r' := by
    rw [hres]
    exact sectionSpaceRestrictTo_comm q u0 rfl u0' rfl rfl
  have hiff (x : (overMappingSpace (Over.mk f) (Over.mk q)) _⦋0⦌) :
      x ∈ AlgL.obj (op ⦋0⦌) ↔ eSec.hom.app (op ⦋0⦌) x ∈ (pointwiseExtensions P q f').obj (op ⦋0⦌) ∧
        (resOver 0).app (op ⦋0⦌) x ∈ (AlgFiber 0).obj (op ⦋0⦌) := by
    let F := (overMappingSpaceVertexEquiv (Over.mk f) (Over.mk q) x).left
    have hFq : F ≫ q = f := (overMappingSpaceVertexEquiv (Over.mk f) (Over.mk q) x).w
    have hFqr : F ≫ q ≫ r = tensSuccToFin := by rw [← Category.assoc, hFq, hf.1]
    have hSec : (strictSectionVertexEquiv q f' (eSec.hom.app (op ⦋0⦌) x)).val = e.hom ≫ F :=
      (strictSectionVertexEquiv_restriction q f e.hom x).trans
        (congrArg (e.hom ≫ ·) (strictSection_eq_over q f x))
    dsimp only [AlgL, AlgFiber]
    rw [mem_fullSubcategory_obj_zero, mem_pointwiseExtensions_vertex, mem_fullSubcategory_obj_zero, hSec]
    change (∃ h : isGenOperadMap F, exhibitsRel F h.1) ↔
      IsPointwiseRelativeLeftKanExtension P (i ≫ e.hom ≫ F) q f' (e.hom ≫ F) ∧
      (overMappingSpaceVertexEquiv (Over.mk (tensFiberIncl 0 ≫ f)) (Over.mk q)
        ((resOver 0).app (op ⦋0⦌) x)).left ≫ q ≫ r = tensFiberIncl 0 ≫ tensSuccToFin ∧
      ∀ a, IsInertEdge (tensFiberIncl 0 ≫ tensSuccToFin) a → IsInertEdge (q ≫ r)
        (a ≫ (overMappingSpaceVertexEquiv (Over.mk (tensFiberIncl 0 ≫ f)) (Over.mk q)
          ((resOver 0).app (op ⦋0⦌) x)).left)
    rw [hresV]
    have hCriterion := isOperadMap_and_pointwiseKan_iff_exhibitsRelativeTensor
      Tens eObj eHom hid hcomp O C r q hr hq hqr hPres f hf
    constructor
    · rintro ⟨hOp, hExhibits⟩
      obtain ⟨h0, hK⟩ := (hCriterion F hFq).2 ⟨hOp.2, (hEx F hFqr).1 hExhibits⟩
      exact ⟨hK, by rw [Category.assoc]; exact congrArg (tensFiberIncl 0 ≫ ·) hFqr, h0⟩
    · rintro ⟨hK, -, h0⟩
      obtain ⟨hOp, hExhibits⟩ := (hCriterion F hFq).1 ⟨h0, hK⟩
      exact ⟨⟨hFqr, hOp⟩, (hEx F hFqr).2 hExhibits⟩
  have htk : trivialKanFibrations (res 0) :=
    restrict_full_trivialKan eSec eSec0 (resOver 0) r' hs _ _ _ (res 0) (hresι 0) ht hiff
  exact ⟨res 0, res 1, hresι 0, hresι 1, htk, equivalent_section_composites (res 0) (res 1) htk⟩

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
