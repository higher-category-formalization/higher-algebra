module

public import HigherAlgebra.Module.NullArrowRestriction
public import HigherAlgebra.Quasicategory.RelativeLimitReflection
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.CommaFibers
import HigherAlgebra.Nerve.ReflectionHomotopy
import all HigherToposTheory.Chapter7.NervePointedObjects
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter2.NerveSourceLifts
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.LocalizationHorns
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Operads.CocartesianLifts
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import all HigherToposTheory.Chapter5.SaturatedOrdinaryNerve
import HigherAlgebra.Fibrations.EdgeHomotopies
import HigherAlgebra.Quasicategory.ProductProjection
import all HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherAlgebra.Quasicategories.LocalizationMorphisms

/-!
# The reflection onto null arrows of an operad

An inert target projection deletes the image of a semi-inert arrow. Its square, taken over the
identity of the source, is universal among squares to null arrows. Applying coCartesian homotopy
extension in the localization correspondence makes these squares into a strict reflection.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra HigherAlgebra.Module.OperadicModuleTildeAlgebras HigherAlgebra.Quasicategory
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

noncomputable section

private def finiteNull : ObjectProperty (Arrow FinitePointed.{u}) :=
  fun a ↦ ∀ x, a.hom.toFun x = none

private abbrev removeImage (a : Arrow FinitePointed.{u}) : finiteNull.FullSubcategory :=
  ⟨Arrow.mk (a.hom ≫ semiInertPushoutMap a.hom), fun x ↦
    congrArg (fun f ↦ f.toFun x) (comp_semiInertPushoutMap_eq_zero a.hom)⟩

private def removeImageUnit (a : Arrow FinitePointed.{u}) :
    a ⟶ (removeImage a).obj :=
  Arrow.homMk (𝟙 _) (semiInertPushoutMap a.hom) (Category.id_comp _)

private theorem bijective_removeImageUnit (a : Arrow FinitePointed.{u})
    (z : finiteNull.{u}.FullSubcategory) :
    Function.Bijective fun f : removeImage a ⟶ z ↦ removeImageUnit a ≫ finiteNull.ι.map f := by
  have factor (g : a ⟶ z.obj) :
      ∃! h : semiInertPushoutObj a.hom ⟶ z.obj.right,
        semiInertPushoutMap a.hom ≫ h = g.right := by
    apply (comp_eq_zero_iff_existsUnique_factor a.hom g.right).1
    rw [← g.w]
    apply Pointed.Hom.ext
    funext x
    exact z.property (g.left.toFun x)
  constructor
  · intro f g h
    apply ObjectProperty.hom_ext
    apply Arrow.hom_ext
    · have e := congrArg (fun t : a ⟶ z.obj ↦ t.left) h
      change (𝟙 a.left) ≫ f.hom.left = (𝟙 a.left) ≫ g.hom.left at e
      rw [Category.id_comp, Category.id_comp] at e
      exact e
    · have e := congrArg (fun t : a ⟶ z.obj ↦ t.right) h
      change semiInertPushoutMap a.hom ≫ f.hom.right =
        semiInertPushoutMap a.hom ≫ g.hom.right at e
      exact (factor (removeImageUnit a ≫ finiteNull.ι.map f)).unique rfl e.symm
  · intro g
    obtain ⟨h, hh, _⟩ := factor g
    let l : (removeImage a).obj ⟶ z.obj := Arrow.homMk g.left h (by
      change g.left ≫ z.obj.hom = (a.hom ≫ semiInertPushoutMap a.hom) ≫ h
      rw [Category.assoc, hh]
      exact g.w)
    refine ⟨ObjectProperty.homMk l, Arrow.hom_ext _ _ ?_ hh⟩
    exact Category.id_comp g.left

/-- The canonical deletion and the unit of any reflection kill the same inputs. -/
private theorem finiteReflection_kills_iff (R : HigherAlgebra.Nerve.StrictReflection finiteNull.{u}.ι)
    (a : Arrow FinitePointed.{u}) (j : ULift.{u} (Fin a.right.arity)) :
    (R.unit a).right.toFun (some j) = none ↔
      ∃ i : ULift.{u} (Fin a.left.arity), a.hom.toFun (some i) = some j := by
  obtain ⟨f, hf⟩ := (R.bijective a (removeImage a)).2 (removeImageUnit a)
  obtain ⟨g, hg⟩ := (bijective_removeImageUnit a (R.obj a)).2 (R.unit a)
  have hf' := congrArg (fun k : a ⟶ (removeImage a).obj ↦ k.right.toFun (some j)) hf
  have hg' := congrArg (fun k : a ⟶ (R.obj a).obj ↦ k.right.toFun (some j)) hg
  change f.hom.right.toFun ((R.unit a).right.toFun (some j)) =
    (semiInertPushoutMap a.hom).toFun (some j) at hf'
  change g.hom.right.toFun ((semiInertPushoutMap a.hom).toFun (some j)) =
    (R.unit a).right.toFun (some j) at hg'
  rw [← semiInertPushoutMap_toFun_eq_none_iff]
  constructor
  · intro h
    rw [h, f.hom.right.map_point] at hf'
    exact hf'.symm
  · intro h
    rw [h, g.hom.right.map_point] at hg'
    exact hg'.symm

private theorem exists_finiteNullReflection :
    ∃ R : HigherAlgebra.Nerve.StrictReflection finiteNull.{u}.ι, ∀ a,
      (∃ e : a.left = (R.obj a).obj.left, (R.unit a).left = eqToHom e) ∧
        FinitePointed.IsInert (R.unit a).right := by
  let Q {a : Arrow FinitePointed.{u}} {z : finiteNull.{u}.FullSubcategory} (f : a ⟶ z.obj) :=
    (∃ e : a.left = z.obj.left, f.left = eqToHom e) ∧
      FinitePointed.IsInert f.right ∧
        ∀ y : finiteNull.{u}.FullSubcategory,
          Function.Bijective fun g : z ⟶ y ↦ f ≫ finiteNull.ι.map g
  obtain ⟨R, hR⟩ := HigherAlgebra.Nerve.exists_strictReflection finiteNull.ι
    (fun x y h ↦ by cases x; cases y; cases h; rfl) Q
    (fun a ↦ ⟨removeImage a, removeImageUnit a, ⟨rfl, rfl⟩,
      isInert_semiInertPushoutMap a.hom, bijective_removeImageUnit a⟩) (by
    intro z
    refine ⟨⟨rfl, rfl⟩, ?_, fun y ↦ ?_⟩
    · change FinitePointed.IsInert (𝟙 z.obj.right)
      intro j
      refine ⟨some j, rfl, ?_⟩
      intro k hk
      exact hk
    · simpa only [Category.id_comp] using (show Function.Bijective (finiteNull.ι.map : (z ⟶ y) → _) from
        ⟨finiteNull.ι.map_injective, finiteNull.ι.map_surjective⟩))
    (fun _ hf ↦ hf.2.2)
  exact ⟨R, fun a ↦ ⟨(hR a).1, (hR a).2.1⟩⟩




private theorem nerveNatTransCylinder_vertex {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (α : F ⟶ G) (a : C) :
    lift (SSet.const (nerveVertex a)) (𝟙 (Δ[1] : SSet.{u})) ≫ nerveNatTransCylinder α =
      nerveEdge (α.app a) := by
  apply SSet.yonedaEquiv.injective
  change cylinderEdge (nerveNatTransCylinder α) (nerveVertex a) = SSet.yonedaEquiv (nerveEdge (α.app a))
  rw [HigherToposTheory.WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder]
  change ComposableArrows.mk₁ (α.app a) =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm (show (nerve D) _⦋1⦌ from ComposableArrows.mk₁ (α.app a)))
  exact (Equiv.apply_symm_apply _ _).symm

private def finiteLocalizationUnit (R : HigherAlgebra.Nerve.StrictReflection finiteNull.{u}.ι) :
    LocalizationUnit (nerveMap (R.functor ⋙ finiteNull.ι)) :=
  LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (nerveNatTransCylinder R.unitNatTrans)
    (ι₀_nerveNatTransCylinder _) (ι₁_nerveNatTransCylinder _)

private theorem finiteLocalizationUnit_edge (R : HigherAlgebra.Nerve.StrictReflection finiteNull.{u}.ι)
    (a : Arrow FinitePointed.{u}) :
    SSet.yonedaEquiv.symm ((finiteLocalizationUnit R).app (nerveVertex a)).edge =
      nerveEdge (R.unit a) := by
  rw [LocalizationUnit.app, simplicialHomotopy_component_yoneda]
  exact nerveNatTransCylinder_vertex R.unitNatTrans a

private theorem finiteLocalizationUnit_isIso_of_image
    (R : HigherAlgebra.Nerve.StrictReflection finiteNull.{u}.ι) (a : Arrow FinitePointed.{u}) :
    IsIso (R.unit (finiteNull.ι.obj (R.obj a))) := by
  rw [R.unit_obj]
  infer_instance

private theorem finiteLocalizationUnit_invertible
    (R : HigherAlgebra.Nerve.StrictReflection finiteNull.{u}.ι) :
    (finiteLocalizationUnit R).HasInvertibleWhiskerings := by
  intro x
  obtain ⟨a, rfl⟩ := (nerveEquiv (C := Arrow FinitePointed.{u})).symm.surjective x
  change IsIso (HomotopyCategory.homMk (((finiteLocalizationUnit R).app (nerveVertex a)).map
    (nerveMap (R.functor ⋙ finiteNull.ι)))) ∧ _
  let b := finiteNull.ι.obj (R.obj a)
  have hR : IsIso (R.unit b) := finiteLocalizationUnit_isIso_of_image R a
  have he : (R.functor ⋙ finiteNull.ι).map (R.unit a) = R.unit b := by
    change finiteNull.ι.map (R.lift (R.unit a ≫ R.unit b)) = R.unit b
    obtain ⟨f, hf⟩ := finiteNull.ι.map_surjective (R.unit b)
    have hf' : R.lift (R.unit a ≫ R.unit b) = f :=
      R.hom_ext ((R.unit_lift _).trans (congrArg (R.unit a ≫ ·) hf.symm))
    exact (congrArg finiteNull.ι.map hf').trans hf
  have hIso : IsIso (HomotopyCategory.homMk (nerve.edgeMk (R.unit b))) := by
    apply (HigherToposTheory.isIso_homMk_nerve_iff _).2
    rw [nerve.homEquiv_edgeMk]
    exact hR
  constructor
  · apply isIso_homMk_of_edge_eq (nerve.edgeMk (R.unit b)) _ ?_ hIso
    apply SSet.yonedaEquiv.symm.injective
    symm
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, finiteLocalizationUnit_edge,
      nerveEdge_comp_nerveMap, he]
    rfl
  · change IsIso (HomotopyCategory.homMk ((finiteLocalizationUnit R).app
      ((nerveMap (R.functor ⋙ finiteNull.ι)).app (op ⦋0⦌) (nerveVertex a))))
    have hb : (nerveMap (R.functor ⋙ finiteNull.ι)).app (op ⦋0⦌) (nerveVertex a) =
        nerveVertex b := ComposableArrows.ext₀ rfl
    rw [hb]
    apply isIso_homMk_of_edge_eq (nerve.edgeMk (R.unit b)) _ ?_ hIso
    apply SSet.yonedaEquiv.symm.injective
    rw [finiteLocalizationUnit_edge]
    rfl

open HigherAlgebra.Operad
open LeanFormalizations.Quasicategories (arrowEndpoint)


variable {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}

private abbrev finiteArrowIso := nerveArrowCategoryIso FinitePointed.{u}

private abbrev finiteImage (r : O ⟶ FinitePointed.nerve.{u}) :
    Arr O ⟶ nerve (Arrow FinitePointed.{u}) :=
  (ihom (Δ[1] : SSet.{u})).map r ≫ finiteArrowIso.inv

omit [O.Quasicategory] in
private theorem finiteImage_evalAtVertex_zero (r : O ⟶ FinitePointed.nerve.{u}) :
    finiteImage r ≫ nerveMap Arrow.leftFunc = evalAtVertex v0 O ≫ r := by
  change ((ihom (Δ[1] : SSet.{u})).map r ≫ finiteArrowIso.inv) ≫ nerveMap Arrow.leftFunc = _
  rw [Category.assoc, ← nerveArrowCategoryIso_hom_source,
    arrowEndpoint_eq_evalAtVertex, Iso.inv_hom_id_assoc, ihom_map_comp_evalAtVertex]
  rfl

omit [O.Quasicategory] in
private theorem finiteImage_evalAtVertex_one (r : O ⟶ FinitePointed.nerve.{u}) :
    finiteImage r ≫ nerveMap Arrow.rightFunc = evalAtVertex v1 O ≫ r := by
  change ((ihom (Δ[1] : SSet.{u})).map r ≫ finiteArrowIso.inv) ≫ nerveMap Arrow.rightFunc = _
  rw [Category.assoc, ← nerveArrowCategoryIso_hom_target,
    arrowEndpoint_eq_evalAtVertex, Iso.inv_hom_id_assoc, ihom_map_comp_evalAtVertex]
  rfl

private theorem strict_arrow_lift (a : (Arr O) _⦋0⦌) (t : (Δ[1] : SSet.{u}) ⟶ O)
    (ht : stdSimplex.δ (1 : Fin 2) ≫ t = SSet.const ((evalAtVertex v1 O).app _ a)) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ Arr O,
      stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const a ∧
      e ≫ evalAtVertex v0 O = SSet.const ((evalAtVertex v0 O).app _ a) ∧
      e ≫ evalAtVertex v1 O = t := by
  let x := (evalAtVertex v0 O).app (op ⦋0⦌) a
  let p := lift (arrowEndpoint O 1) (arrowEndpoint O 0)
  let A := bifibrationFiber p x
  let j : A ⟶ Arr O := pullback.fst _ _
  let q := bifibrationFiberProj p x
  have hq := (HigherToposTheory.isBifibration_arrowEndpoint O).isLeftFibration_fiberProj x
  have hleft : j ≫ evalAtVertex v0 O = SSet.const x := by
    change j ≫ arrowEndpoint O 0 = _
    have hw := pullback.condition (f := p ≫ snd O O)
      (g := (SSet.const x : Δ[0] ⟶ O))
    calc
      j ≫ arrowEndpoint O 0 = j ≫ p ≫ snd O O :=
        congrArg (j ≫ ·) (lift_snd _ _).symm
      _ = _ := hw.trans (SSet.comp_const _ _)
  let a₀ : (Δ[0] : SSet.{u}) ⟶ A :=
    pullback.lift (SSet.const a) (𝟙 _) (by
      rw [show p ≫ snd O O = arrowEndpoint O 0 from lift_snd _ _, SSet.const_comp, Category.id_comp]
      rfl)
  have ha₀ : a₀ ≫ q = stdSimplex.δ (1 : Fin 2) ≫ t := by
    rw [ht]
    change (a₀ ≫ j) ≫ p ≫ fst O O = _
    rw [show a₀ ≫ j = _ from pullback.lift_fst _ _ _, show p ≫ fst O O = arrowEndpoint O 1
      from lift_fst _ _, SSet.const_comp]
    rfl
  have liftq : HasLiftingProperty (stdSimplex.δ (1 : Fin 2)) q :=
    (HasLiftingProperty.iff_of_arrow_iso_left
      HigherToposTheory.sourceHornInclusionIso q).2
      (hq 0 0 (by decide))
  let sq : CommSq a₀ (stdSimplex.δ (1 : Fin 2)) q t := ⟨ha₀⟩
  have := liftq.sq_hasLift sq
  refine ⟨sq.lift ≫ j, ?_, ?_, sq.fac_right⟩
  · rw [← Category.assoc, sq.fac_left]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, hleft, SSet.comp_const]


private def nullArrowProperty (r : O ⟶ FinitePointed.nerve.{u}) :
    ObjectProperty (KO r : SSet.{u}).HomotopyCategory :=
  fun a ↦ IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv a).1)

omit [O.Quasicategory] in
private theorem finiteImage_vertex (r : O ⟶ FinitePointed.nerve.{u})
    (x : (Arr O) _⦋0⦌) (a : Arrow FinitePointed.{u})
    (ha : (finiteImage r).app (op ⦋0⦌) x = nerveVertex a) :
    (functionSpaceVertexEquiv Δ[1] O).symm x ≫ r = nerveEdge a.hom := by
  have hx := ConcreteCategory.congr_hom
    (congr_app (show finiteImage r ≫ finiteArrowIso.hom = (ihom Δ[1]).map r by simp [finiteImage])
      (op ⦋0⦌)) x
  change finiteArrowIso.hom.app (op ⦋0⦌) ((finiteImage r).app (op ⦋0⦌) x) = _ at hx
  rw [ha] at hx
  have ha' : finiteArrowIso.hom.app (op ⦋0⦌) (nerveVertex a) =
      functionSpaceVertexEquiv Δ[1] FinitePointed.nerve (nerveEdge a.hom) := by
    change (ordinaryArrowNerveComparison _).app (op ⦋0⦌) (nerveVertex (Arrow.mk a.hom)) = _
    rw [ordinaryArrowNerveComparison_vertex, functionSpaceVertexEquiv_eq_arrowVertex]
  rw [ha'] at hx
  apply (functionSpaceVertexEquiv Δ[1] FinitePointed.nerve).injective
  rw [← SSet.functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
  exact hx.symm

private theorem arrow_eq_of_nerveEdge_eq {C : Type u} [SmallCategory C]
    {a b a' b' : C} {f : a ⟶ b} {g : a' ⟶ b'} (h : nerveEdge f = nerveEdge g) :
    Arrow.mk f = Arrow.mk g :=
  ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective h)

private theorem exists_nerveEdge {C : Type u} [SmallCategory C] (e : (Δ[1] : SSet.{u}) ⟶ nerve C) :
    ∃ (a b : C) (f : a ⟶ b), e = nerveEdge f := by
  let a := ComposableArrows.arrowEquiv (SSet.yonedaEquiv e)
  exact ⟨a.left, a.right, a.hom, (SSet.yonedaEquiv.symm_apply_apply e).symm.trans
    (congrArg SSet.yonedaEquiv.symm (ComposableArrows.arrowEquiv.symm_apply_apply _).symm)⟩

private theorem nerveEdge_eq_of_sides {C : Type u} [SmallCategory C] {a b c : Arrow C}
    (f : a ⟶ b) (g : a ⟶ c) [IsIso g.left]
    (hl : nerveEdge f.left = nerveEdge g.left)
    (hr : nerveEdge f.right = nerveEdge g.right) : nerveEdge f = nerveEdge g := by
  have hl := arrow_eq_of_nerveEdge_eq hl
  have hr := arrow_eq_of_nerveEdge_eq hr
  have hb₀ := congrArg Arrow.right hl
  have hb₁ := congrArg Arrow.right hr
  obtain ⟨bl, br, bh⟩ := b
  obtain ⟨cl, cr, ch⟩ := c
  change bl = cl at hb₀
  change br = cr at hb₁
  subst cl cr
  have e₀ : f.left = g.left := (Arrow.mk_inj _ _).1 hl
  have e₁ : f.right = g.right := (Arrow.mk_inj _ _).1 hr
  have h : bh = ch := (cancel_epi g.left).1 (by
    have hf : f.left ≫ bh = a.hom ≫ f.right := f.w
    have hg : g.left ≫ ch = a.hom ≫ g.right := g.w
    exact (congrArg (· ≫ bh) e₀.symm).trans (hf.trans ((congrArg (a.hom ≫ ·) e₁).trans hg.symm)))
  subst ch
  exact congrArg nerveEdge (Arrow.hom_ext f g e₀ e₁)

omit [O.Quasicategory] in
private theorem finiteImage_square (r : O ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ Arr O) {a b : Arrow FinitePointed.{u}} (f : a ⟶ b) [IsIso f.left]
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ e ≫ finiteImage r = SSet.const (nerveVertex a))
    (hl : (e ≫ evalAtVertex v0 O) ≫ r = nerveEdge f.left)
    (hr : (e ≫ evalAtVertex v1 O) ≫ r = nerveEdge f.right) :
    e ≫ finiteImage r = nerveEdge f := by
  obtain ⟨c, d, g, hg⟩ := exists_nerveEdge (e ≫ finiteImage r)
  have hc : c = a := (nerveEquiv (C := Arrow FinitePointed.{u})).symm.injective
    (const_vertex_injective ((δ_one_nerveEdge g).symm.trans (hg ▸ h₀)))
  subst c
  rw [hg]
  apply nerveEdge_eq_of_sides _ f
  · rw [← show Arrow.leftFunc.map g = g.left from rfl, ← nerveEdge_comp_nerveMap,
      ← hg, Category.assoc, finiteImage_evalAtVertex_zero, ← Category.assoc]
    exact hl
  · rw [← show Arrow.rightFunc.map g = g.right from rfl, ← nerveEdge_comp_nerveMap,
      ← hg, Category.assoc, finiteImage_evalAtVertex_one, ← Category.assoc]
    exact hr

omit [O.Quasicategory] in
private theorem finite_null_of_isNullEdge (r : O ⟶ FinitePointed.nerve.{u})
    (x : (Arr O) _⦋0⦌) (a : Arrow FinitePointed.{u})
    (ha : (finiteImage r).app (op ⦋0⦌) x = nerveVertex a)
    (hx : IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm x)) : finiteNull a := by
  obtain ⟨_, _, f, hf, h⟩ := hx
  have e := arrow_eq_of_nerveEdge_eq ((finiteImage_vertex r x a ha).symm.trans hf)
  change finiteNull (Arrow.mk a.hom)
  exact e.symm ▸ (show finiteNull (Arrow.mk f) from h)

private theorem finiteNull_mem_essentialImage (R : HigherAlgebra.Nerve.StrictReflection finiteNull.{u}.ι)
    (a : Arrow FinitePointed.{u}) (ha : finiteNull a) :
    essentialImageProperty (nerveMap (R.functor ⋙ finiteNull.ι)) (HomotopyCategory.mk (nerveVertex a)) := by
  let b : finiteNull.FullSubcategory := ⟨a, ha⟩
  have h : (R.functor ⋙ finiteNull.ι).obj a = a := congrArg finiteNull.ι.obj (R.obj_obj b)
  refine ⟨HomotopyCategory.mk (nerveVertex a), ⟨eqToIso ?_⟩⟩
  change HomotopyCategory.mk ((nerveMap (R.functor ⋙ finiteNull.ι)).app _ (nerveVertex a)) = _
  have h' : (nerveMap (R.functor ⋙ finiteNull.ι)).app (op ⦋0⦌) (nerveVertex a) =
      nerveVertex ((R.functor ⋙ finiteNull.ι).obj a) := ComposableArrows.ext₀ rfl
  rw [h', h]

private theorem constant_isEquivalenceEdge {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    IsEquivalenceEdge (SSet.const x : Δ[1] ⟶ X) :=
  (isIso_homMk_iff_nonempty_invStruct _).2
    (nonempty_invStruct_of_isDegenerateEdge ⟨_, rfl⟩)

private theorem exists_nullArrowLocalizingEdge
    (hr : IsInfinityOperad r)
    (R : HigherAlgebra.Nerve.StrictReflection finiteNull.{u}.ι)
    (hR : ∀ a, (∃ h : a.left = (R.obj a).obj.left, (R.unit a).left = eqToHom h) ∧
      FinitePointed.IsInert (R.unit a).right)
    (x : (KO r : SSet.{u}) _⦋0⦌) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}),
      stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const x ∧
      e ≫ e₀ r = SSet.const ((e₀ r).app _ x) ∧
      IsLocalizationMorphism (nullArrowProperty r) e ∧ IsInertEdgeKO r e ∧
      ∃ a : Arrow FinitePointed.{u},
        (functionSpaceVertexEquiv Δ[1] O).symm x.val ≫ r = nerveEdge a.hom ∧
          (e ≫ e₁ r) ≫ r = nerveEdge (R.unit a).right := by
  obtain ⟨a, ha⟩ := (nerveEquiv (C := Arrow FinitePointed.{u})).symm.surjective
    ((finiteImage r).app (op ⦋0⦌) x.val)
  have ha : (finiteImage r).app _ x.val = nerveVertex a := ha.symm
  obtain ⟨⟨ha₀, h₀⟩, h₁⟩ := hR a
  have : IsIso (R.unit a).left := by rw [h₀]; infer_instance
  have hx₁ : r.app (op ⦋0⦌) ((evalAtVertex v1 O).app (op ⦋0⦌) x.val) = nerveVertex a.right := by
    have h := ConcreteCategory.congr_hom (congr_app (finiteImage_evalAtVertex_one r) (op ⦋0⦌)) x.val
    change (nerveMap Arrow.rightFunc).app (op ⦋0⦌) ((finiteImage r).app (op ⦋0⦌) x.val) = _ at h
    rw [ha] at h
    exact h.symm.trans (ComposableArrows.ext₀ rfl)
  obtain ⟨y, t, ht, htc⟩ := hr.1 _ _ (R.unit a).right h₁ _ hx₁
  let t' := SSet.yonedaEquiv.symm t.edge
  have ht' : t' ≫ r = nerveEdge (R.unit a).right :=
    (symm_edge_comp_eq_nerveEdge_iff _ _).2 ht
  obtain ⟨E, hs, hl, ht₁⟩ := strict_arrow_lift x.val t'
    (t.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
  have hE : E ≫ finiteImage r = nerveEdge (R.unit a) := by
    apply finiteImage_square r E _
    · rw [← Category.assoc, hs, SSet.const_comp, ha]
    · rw [hl, SSet.const_comp, h₀]
      have h : r.app (op ⦋0⦌) ((evalAtVertex v0 O).app (op ⦋0⦌) x.val) = nerveVertex a.left := by
        have h := ConcreteCategory.congr_hom (congr_app (finiteImage_evalAtVertex_zero r) (op ⦋0⦌)) x.val
        change (nerveMap Arrow.leftFunc).app (op ⦋0⦌) ((finiteImage r).app (op ⦋0⦌) x.val) = _ at h
        rw [ha] at h
        exact h.symm.trans (ComposableArrows.ext₀ rfl)
      rw [h]
      have hh {c d : FinitePointed.{u}} (h : c = d) :
          (SSet.const (nerveVertex c) : Δ[1] ⟶ _) = nerveEdge (eqToHom h) := by
        subst h
        exact (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq c).symm).symm
      exact hh ha₀
    · rw [ht₁, ht']
  have htgt : (finiteImage r).app (op ⦋0⦌) (edgeTarget E) = nerveVertex (R.obj a).obj := by
    apply const_vertex_injective
    change SSet.const (edgeTarget (E ≫ finiteImage r)) = SSet.const (nerveVertex (finiteNull.ι.obj (R.obj a)))
    simpa only [stdSimplex.δ_zero_eq_const, SSet.const_comp, edgeTarget] using
      (congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) hE).trans (δ_zero_nerveEdge _)
  have hnull : IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (edgeTarget E)) :=
    ⟨_, _, (R.obj a).obj.hom, finiteImage_vertex r _ _ htgt, (R.obj a).property⟩
  have hm : Subcomplex.range E ≤ KO r := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · have hv : edgeSource E = x.val := const_vertex_injective (by
        simpa only [stdSimplex.δ_one_eq_const, SSet.const_comp] using hs)
      change SemiInertEdgeMap r ((functionSpaceVertexEquiv Δ[1] O).symm (edgeSource E))
      rw [hv]
      exact (mem_fullSubcategory_obj_zero _ _).1 x.property
    · exact semiInertEdgeMap_of_isNullEdge hr hnull
  let e := Subcomplex.lift E hm
  have he : e ≫ (KO r).ι = E := Subcomplex.lift_ι _ _
  have he₀ : e ≫ e₀ r = SSet.const ((e₀ r).app (op ⦋0⦌) x) := by
    rw [e₀, reassoc_of% he, hl]
    rfl
  have he₁ : e ≫ e₁ r = t' := by rw [e₁, reassoc_of% he, ht₁]
  have hi₀ : IsInertEdge r (e ≫ e₀ r) := he₀.symm ▸
    isInertEdge_of_isEquivalenceEdge (constant_isEquivalenceEdge _)
  have hi₁ : IsInertEdge r (e ≫ e₁ r) := he₁.symm ▸ ⟨⟨_, _, _, ht', h₁⟩, htc⟩
  refine ⟨e, ?_, he₀, ?_, ⟨hi₀, hi₁⟩, a, finiteImage_vertex _ _ _ ha, he₁.symm ▸ ht'⟩
  · rw [← cancel_mono (KO r).ι, Category.assoc, he, SSet.const_comp]
    exact hs
  · refine (isLocalizationMorphism_iff_forall_horn (nullArrowProperty r) e).2 ⟨?_, ?_⟩
    · change IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (edgeTarget e).val)
      have h := ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 1)
      change (edgeTarget e).val = edgeTarget E at h
      rw [h]
      exact hnull
    intro n d hd hP
    let p := (ihom (Δ[1] : SSet.{u})).map r
    let d' := d ≫ (KO r).ι
    have hC := isCocartesianEdge_ihom_of_isInert hr E
      (by rwa [← he, Category.assoc]) (by rwa [← he, Category.assoc])
    have he' := (finiteLocalizationUnit R).isLocalizationMorphism_app
      (finiteLocalizationUnit_invertible R) (nerveVertex a)
    rw [finiteLocalizationUnit_edge] at he'
    obtain ⟨D, hD⟩ := ((isLocalizationMorphism_iff_forall_horn _ _).1 he').2 n
      (d' ≫ finiteImage r) (by
        change _ ≫ (d ≫ (KO r).ι) ≫ finiteImage r = _
        rw [← Category.assoc _ (d ≫ _), ← Category.assoc _ d, hd, he, hE])
      (fun v hv ↦ by
        obtain ⟨b, hb⟩ := (nerveEquiv (C := Arrow FinitePointed.{u})).symm.surjective
          ((finiteImage r).app (op ⦋0⦌) (d.app (op ⦋0⦌) v).val)
        change essentialImageProperty _ (HomotopyCategory.mk
          ((finiteImage r).app (op ⦋0⦌) (d.app (op ⦋0⦌) v).val))
        have hb : (finiteImage r).app _ (d.app (op ⦋0⦌) v).val = nerveVertex b := hb.symm
        rw [hb]
        exact finiteNull_mem_essentialImage R b (finite_null_of_isNullEdge r _ _ hb (hP v hv)))
    have liftSq : CommSq d' (horn (0 + n + 2) 0).ι p (D ≫ finiteArrowIso.hom) := ⟨by
      rw [← Category.assoc _ D, hD]
      simp [finiteImage, p, Category.assoc]⟩
    obtain ⟨⟨L, hL, _⟩⟩ := (isCocartesianEdge_iff_hasLift_firstOuterHorn p E).1 hC n liftSq (by
      change _ ≫ d ≫ (KO r).ι = E
      rw [← Category.assoc, hd, he])
    have hLrange : Subcomplex.range L ≤ KO r := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      let w : (Λ[0 + n + 2, 0] : SSet.{u}) _⦋0⦌ :=
        SSet.horn.const (0 + n) 0 (stdSimplex.obj₀Equiv v) (op ⦋0⦌)
      have hv : (horn (0 + n + 2) 0).ι.app (op ⦋0⦌) w = v :=
        stdSimplex.obj₀Equiv.injective rfl
      have hw := ConcreteCategory.congr_hom (congr_app hL (op ⦋0⦌)) w
      change L.app (op ⦋0⦌) ((horn (0 + n + 2) 0).ι.app (op ⦋0⦌) w) =
        (d.app (op ⦋0⦌) w).val at hw
      rw [hv] at hw
      rw [hw]
      exact (mem_fullSubcategory_obj_zero _ _).1 (d.app (op ⦋0⦌) w).property
    refine ⟨Subcomplex.lift L hLrange, ?_⟩
    rw [← cancel_mono (KO r).ι, Category.assoc, Subcomplex.lift_ι]
    exact hL

private theorem const_at_vertex {A B : SSet.{u}} (b : B _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const b : A ⟶ B).app (op ⦋0⦌) a = b := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from SimplexCategory.hom_zero_zero _]
  exact ConcreteCategory.congr_hom (B.map_id _) b

private theorem exists_strict_localization_over
    {Y Z : SSet.{u}} [Y.Quasicategory] [Z.Quasicategory] (p : Y ⟶ Z) [InnerFibration p]
    (P : ObjectProperty Y.HomotopyCategory)
    (h : ∀ y : Y _⦋0⦌, ∃ e : (Δ[1] : SSet.{u}) ⟶ Y,
      stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const y ∧
      e ≫ p = SSet.const (p.app (op ⦋0⦌) y) ∧ IsLocalizationMorphism P e) :
    ∃ H : ReflectionHomotopy (fullSubcategory Y P).ι,
      H.homotopy ≫ p = fst Y Δ[1] ≫ p ∧ ∀ y, IsLocalizationMorphism P (H.unit y) := by
  let N := fullSubcategory Y P
  let D := localizationCorrespondenceTotal Y P
  let j : D ⟶ Y ⊗ Δ[1] := (localizationCorrespondenceSubcomplex Y P).ι
  let d : D ⟶ Z ⊗ Δ[1] := j ≫ p ▷ Δ[1]
  let t : Y ⊗ Δ[1] ⟶ Z ⊗ Δ[1] := p ▷ Δ[1]
  let dI : D ⟶ Δ[1] := localizationCorrespondenceProj Y P
  have hdI : d ≫ snd Z Δ[1] = dI := by simp [d, j, dI, localizationCorrespondenceProj]
  have hb : IsPullback (fst Y (Δ[1] : SSet.{u})) t p (fst Z Δ[1]) := by
    refine IsPullback.mk' (whiskerRight_fst _ _).symm
      (fun _ a b h h' ↦ ?_) fun U a b h ↦
      ⟨lift a (b ≫ snd Z Δ[1]), by simp, ?_⟩
    · exact CartesianMonoidalCategory.hom_ext _ _ h (by simpa [t] using h' =≫ snd Z Δ[1])
    · apply CartesianMonoidalCategory.hom_ext <;> simp [t, h]
  have : (Y ⊗ (Δ[1] : SSet.{u})).Quasicategory :=
    quasicategory_of_innerFibration (snd _ _)
  have hinner : InnerFibration d := by
    apply (innerFibration_iff _).2
    refine innerFibrations.comp_mem _ _ ?_ ?_
    · exact (innerFibration_iff _).1 (innerFibration_fullSubcategory_ι _)
    · exact innerFibrations.of_isPullback hb (mem_innerFibrations p)
  have hD (e : (Δ[1] : SSet.{u}) ⟶ Y) (he : IsLocalizationMorphism P e)
      (heq : e ≫ p = SSet.const (edgeSource (e ≫ p))) :
      IsCocartesianEdge d (liftLocalizationEdge P e he.1) := by
    have hj : liftLocalizationEdge P e he.1 ≫ j = lift e (𝟙 _) :=
      liftLocalizationEdge_ι _ _ _
    have he' : IsEquivalenceEdge (liftLocalizationEdge P e he.1 ≫ d ≫ fst Z Δ[1]) := by
      change IsEquivalenceEdge (liftLocalizationEdge P e he.1 ≫ j ≫ t ≫ fst Z Δ[1])
      rw [reassoc_of% hj]
      dsimp only [t]
      rw [whiskerRight_fst, lift_fst_assoc, heq]
      exact (isIso_homMk_iff_nonempty_invStruct _).2
        (nonempty_invStruct_of_isDegenerateEdge ⟨_, rfl⟩)
    have hh := (isCocartesianEdge_snd_iff (liftLocalizationEdge P e he.1 ≫ d)).2
      (by simpa only [Category.assoc] using he')
    refine (isCocartesianEdge_comp_iff_of_image d (snd Z Δ[1]) _ hh).1 ?_
    rw [hdI]
    exact (isLocalizationMorphism_iff_isCocartesianEdge P e he.1).1 he
  let a : Y ⟶ D :=
    Subcomplex.lift ι₀ (range_le_fullSubcategory_of_vertices _ _ fun y ↦ by
      intro hh
      exact False.elim (by cases hh))
  have ha : a ≫ j = ι₀ := Subcomplex.lift_ι _ _
  let k : N.toSSet ⊗ Δ[1] ⟶ D :=
    Subcomplex.lift (N.ι ▷ Δ[1]) (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
      intro _
      exact (mem_fullSubcategory_obj_zero P _).1 v.1.property)
  have hk : k ≫ j = N.ι ▷ Δ[1] := Subcomplex.lift_ι _ _
  have ha₀ : N.ι ≫ a = ι₀ ≫ k := by
    apply (cancel_mono j).1
    rw [Category.assoc, ha, Category.assoc, hk, ι₀_comp]
  have haP : a ≫ d = ι₀ ≫ t := (reassoc_of% ha) t
  have hkP : k ≫ d = N.ι ▷ Δ[1] ≫ t := by
    exact (reassoc_of% hk) t
  have hkE (y : N.toSSet _⦋0⦌) : IsCocartesianEdge d (lift (SSet.const y) (𝟙 _) ≫ k) := by
    let E : (Δ[1] : SSet.{u}) ⟶ Y := SSet.const y.val
    have hE : IsLocalizationMorphism P E := by
      refine (isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).2 ⟨?_, ?_⟩
      · simpa only [E, edgeTarget, const_at_vertex] using
          (mem_fullSubcategory_obj_zero P y.val).1 y.property
      · exact mem_arrowsInvertedBy_of_isEquivalenceEdge P
          ((isIso_homMk_iff_nonempty_invStruct _).2
            (nonempty_invStruct_of_isDegenerateEdge ⟨_, rfl⟩))
    have hK : lift (SSet.const y) (𝟙 _) ≫ k = liftLocalizationEdge P E hE.1 := by
      apply (cancel_mono j).1
      rw [Category.assoc, hk, lift_whiskerRight, SSet.const_comp]
      exact (liftLocalizationEdge_ι _ _ _).symm
    exact hK ▸ hD E hE (by rw [SSet.const_comp]; congr 1; exact (const_at_vertex _ _).symm)
  obtain ⟨L, h₀, hN, hL, hd⟩ :=
    HigherAlgebra.Fibrations.exists_cocartesian_homotopy N a k t ha₀ haP hkP hkE (fun y _ ↦ by
      obtain ⟨e, he, hep, hloc⟩ := h y
      let f := liftLocalizationEdge P e hloc.1
      have hf : f ≫ j = lift e (𝟙 _) := liftLocalizationEdge_ι _ _ _
      have hw : e ≫ p = SSet.const (edgeSource (e ≫ p)) := by rw [hep]; congr 1; exact (const_at_vertex _ _).symm
      refine ⟨f, ?_, ?_, hD e hloc hw⟩
      · have hs : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const y ≫ a := by
          apply (cancel_mono j).1
          rw [Category.assoc, hf, comp_lift, he, Category.comp_id, Category.assoc, ha,
            stdSimplex.δ_one_eq_const]
          apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀, SSet.comp_const]
        have hv := congrArg SSet.yonedaEquiv hs
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp,
          SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hv
        exact hv
      · change f ≫ j ≫ t = _
        rw [reassoc_of% hf]
        dsimp only [t]
        rw [lift_whiskerRight, lift_whiskerRight, hep, SSet.const_comp])
  let H := L ≫ j ≫ fst Y Δ[1]
  have hH₀ : ι₀ ≫ H = 𝟙 Y := by
    change ι₀ ≫ L ≫ j ≫ fst Y Δ[1] = _
    rw [reassoc_of% h₀, reassoc_of% ha, ι₀_fst]
  have hH₁range : Subcomplex.range (ι₁ ≫ H) ≤ N := by
    apply range_le_fullSubcategory_of_vertices
    intro y
    let v := L.app (op ⦋0⦌) ((ι₁ : Y ⟶ _).app (op ⦋0⦌) y)
    have hI : ι₁ ≫ L ≫ dI = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      rw [← hdI, ← Category.assoc L, hL]
      change ι₁ ≫ p ▷ Δ[1] ≫ snd Z Δ[1] = _
      rw [whiskerRight_snd]
      exact lift_snd _ _
    have hv : v.val.2 = stdSimplex.obj₀Equiv.symm 1 := by
      have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hI (op ⦋0⦌)) y
      rw [const_at_vertex] at hv
      exact hv
    exact (mem_fullSubcategory_obj_zero (localizationSubcomplexProp Y P) _).1 v.property
      ((Equiv.eq_symm_apply _).1 hv)
  let R := Subcomplex.lift (ι₁ ≫ H) hH₁range
  have hHN : N.ι ▷ Δ[1] ≫ H = fst _ _ ≫ N.ι := by
    change N.ι ▷ Δ[1] ≫ L ≫ j ≫ fst Y Δ[1] = _
    rw [reassoc_of% hN, reassoc_of% hk, whiskerRight_fst]
  have hover : H ≫ p = fst _ _ ≫ p := by
    change L ≫ j ≫ fst Y Δ[1] ≫ p = _
    rw [← whiskerRight_fst p Δ[1]]
    change L ≫ d ≫ fst Z Δ[1] = _
    rw [reassoc_of% hL]
  refine ⟨⟨R, H, hH₀, (Subcomplex.lift_ι _ _).symm, hHN⟩, hover, fun y ↦ ?_⟩
  let e := lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) ≫ L
  have hpE : e ≫ dI = 𝟙 _ := by
    dsimp only [e]
    rw [Category.assoc, ← hdI, ← Category.assoc L, hL]
    change lift (SSet.const y) (𝟙 _) ≫ p ▷ Δ[1] ≫ snd Z Δ[1] = _
    rw [whiskerRight_snd, lift_snd]
  have hP : P (HomotopyCategory.mk (edgeTarget (e ≫ j ≫ fst Y Δ[1]))) :=
    by
      change P (HomotopyCategory.mk (edgeTarget (lift (SSet.const y) (𝟙 _) ≫ H)))
      have hv : edgeTarget (lift (SSet.const y) (𝟙 _) ≫ H) = (ι₁ ≫ H).app (op ⦋0⦌) y := by
        let v : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
        change H.app (op ⦋0⦌) (((SSet.const y : Δ[1] ⟶ Y).app (op ⦋0⦌) v), v) =
          H.app (op ⦋0⦌) (y, ((SSet.const v : Y ⟶ Δ[1]).app (op ⦋0⦌) y))
        rw [const_at_vertex, const_at_vertex]
      rw [hv]
      rw [← show R ≫ N.ι = ι₁ ≫ H from Subcomplex.lift_ι _ _]
      exact (mem_fullSubcategory_obj_zero P _).1 (R.app (op ⦋0⦌) y).property
  have he : e = liftLocalizationEdge P (e ≫ j ≫ fst Y Δ[1]) hP := by
    apply (cancel_mono j).1
    have hι : liftLocalizationEdge P (e ≫ j ≫ fst Y Δ[1]) hP ≫ j =
        lift (e ≫ j ≫ fst Y Δ[1]) (𝟙 _) := liftLocalizationEdge_ι _ _ _
    rw [hι]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa [j, dI, localizationCorrespondenceProj, Category.assoc] using hpE
  change IsLocalizationMorphism P (e ≫ j ≫ fst Y Δ[1])
  refine (isLocalizationMorphism_iff_isCocartesianEdge P _ hP).2 ?_
  rw [← he]
  change IsCocartesianEdge dI e
  rw [← hdI]
  apply HigherAlgebra.Operads.isCocartesianEdge_comp d (snd Z Δ[1])
  · exact hd y
  · have he' : IsEquivalenceEdge (e ≫ d ≫ fst Z Δ[1]) := by
      dsimp only [e]
      rw [Category.assoc, reassoc_of% hL]
      change IsEquivalenceEdge (lift (SSet.const y) (𝟙 _) ≫ p ▷ Δ[1] ≫ fst Z Δ[1])
      rw [whiskerRight_fst, lift_fst_assoc, SSet.const_comp]
      exact (isIso_homMk_iff_nonempty_invStruct _).2
        (nonempty_invStruct_of_isDegenerateEdge ⟨_, rfl⟩)
    exact (isCocartesianEdge_snd_iff (e ≫ d)).2 (by simpa only [Category.assoc] using he')

/-- The inclusion of null arrows in the semi-inert arrows has a strict reflection over source
evaluation. Its component squares are inert at both endpoints, and the target projection kills
exactly the inputs hit by the original arrow. -/
public theorem exists_nullArrowReflection (hr : IsInfinityOperad r) :
    ∃ H : ReflectionHomotopy (nullArrows r).ι,
      H.homotopy ≫ e₀ r = fst _ _ ≫ e₀ r ∧
      ∀ x, IsInertEdgeKO r (H.unit x) ∧
        ∃ (a : Arrow FinitePointed.{u}) (B : FinitePointed.{u}) (β : a.right ⟶ B),
          (functionSpaceVertexEquiv Δ[1] O).symm x.val ≫ r = nerveEdge a.hom ∧
            (H.unit x ≫ e₁ r) ≫ r = nerveEdge β ∧
            ∀ j : ULift.{u} (Fin a.right.arity),
              β.toFun (some j) = none ↔
                ∃ i : ULift.{u} (Fin a.left.arity), a.hom.toFun (some i) = some j := by
  let Y : SSet.{u} := KO r
  have : (Arr O).Quasicategory := HigherToposTheory.functorSimplicialSet_quasicategory _ _
  have h₀ : InnerFibration (evalAtVertex v0 O) := by
    have h := (isBifibration_arrowEndpoint O).isCartesianFibration_snd.innerFibration
    rw [lift_snd] at h
    exact h
  have : InnerFibration (e₀ r) := (innerFibration_iff _).2
    (innerFibrations.comp_mem _ _ ((innerFibration_iff _).1 (innerFibration_fullSubcategory_ι _))
      (mem_innerFibrations _))
  obtain ⟨R, hR⟩ := exists_finiteNullReflection
  have hu := exists_nullArrowLocalizingEdge hr R hR
  obtain ⟨H, hH, hloc⟩ := exists_strict_localization_over (e₀ r) (nullArrowProperty r)
    (fun x ↦ by obtain ⟨e, h₀, hp, he, _⟩ := hu x; exact ⟨e, h₀, hp, he⟩)
  refine ⟨H, hH, fun x ↦ ?_⟩
  have hsource : H.unit x ≫ e₀ r = SSet.const ((e₀ r).app (op ⦋0⦌) x) := by
    rw [ReflectionHomotopy.unit, Category.assoc, hH, lift_fst_assoc, SSet.const_comp]
  obtain ⟨e, es, _, eloc, ⟨_, ei⟩, a, ha, heβ⟩ := hu x
  have hs : stdSimplex.δ (1 : Fin 2) ≫ H.unit x = SSet.const x := by
    change stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const x) (𝟙 _) ≫ H.homotopy = _
    rw [← Category.assoc, stdSimplex.δ_one_eq_const, comp_lift, SSet.comp_const, Category.comp_id]
    have h : lift (SSet.const x : Δ[0] ⟶ Y)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) = SSet.const x ≫ ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, ι₀_fst, Category.comp_id]
      · rw [lift_snd, Category.assoc]
        change _ = SSet.const x ≫ lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ snd _ _
        rw [lift_snd, SSet.comp_const]
    rw [h, Category.assoc, H.ι₀_homotopy, Category.comp_id]
  have src (f : (Δ[1] : SSet.{u}) ⟶ Y) (hf : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const x) :
      Y.δ 1 (SSet.yonedaEquiv f) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hf, SSet.yonedaEquiv_const]
  let E : Edge x (Y.δ 0 (SSet.yonedaEquiv e)) := Edge.mk (SSet.yonedaEquiv e) (src e es) rfl
  let F : Edge x (Y.δ 0 (SSet.yonedaEquiv (H.unit x))) :=
    Edge.mk (SSet.yonedaEquiv (H.unit x)) (src _ hs) rfl
  have hE : SSet.yonedaEquiv.symm E.edge = e := SSet.yonedaEquiv.symm_apply_apply _
  have hF : SSet.yonedaEquiv.symm F.edge = H.unit x := SSet.yonedaEquiv.symm_apply_apply _
  obtain ⟨m, hm, hc⟩ := IsLocalizationMorphism.exists_isIso_comp
    (f := E) (g := F) (hE.symm ▸ eloc) (hF.symm ▸ hloc x)
  obtain ⟨σ⟩ := HigherAlgebra.Quasicategory.nonempty_compStruct_iff.2 hc
  let τ : (Δ[2] : SSet.{u}) ⟶ O := SSet.yonedaEquiv.symm (σ.map (e₁ r)).simplex
  have j₀ : stdSimplex.δ 2 ≫ τ = e ≫ e₁ r := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, (σ.map (e₁ r)).d₂,
      Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hE]
  have j₁ : stdSimplex.δ 0 ≫ τ = SSet.yonedaEquiv.symm (m.map (e₁ r)).edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, (σ.map (e₁ r)).d₀]
  have j₂ : stdSimplex.δ 1 ≫ τ = H.unit x ≫ e₁ r := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, (σ.map (e₁ r)).d₁,
      Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hF]
  let I := ((isIso_homMk_iff_nonempty_invStruct m).1 hm).some
  refine ⟨⟨hsource.symm ▸ isInertEdge_of_isEquivalenceEdge (constant_isEquivalenceEdge _), ?_⟩, ?_⟩
  · change IsInertEdge r (H.unit x ≫ e₁ r)
    rw [← j₂]
    refine isInertEdge_of_simplex τ (j₀.symm ▸ ei) ?_
    rw [j₁]
    exact isInertEdge_of_isEquivalenceEdge
      ((EdgeClass.isEquivalenceEdge_edge_iff _).2
        ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.map _⟩))
  · let p := e₁ r ≫ r
    have hb : EdgeOver p E (R.unit a).right := (symm_edge_comp_eq_nerveEdge_iff _ _).1 (by
      rw [hE, ← Category.assoc]
      exact heβ)
    obtain ⟨B, hB⟩ := (nerveEquiv (C := FinitePointed.{u})).symm.surjective
      (p.app (op ⦋0⦌) (Y.δ 0 (SSet.yonedaEquiv (H.unit x))))
    obtain ⟨k, hk⟩ := exists_edgeOver m hb.target hB.symm
    have kIso : IsIso k := by
      obtain ⟨k', hk'⟩ := exists_edgeOver I.inv hk.target hk.source
      exact ⟨k', (hk.comp I.homInvId hk').unique (EdgeOver.id hk.source),
        (hk'.comp I.invHomId hk).unique (EdgeOver.id hk.target)⟩
    have hFβ := (symm_edge_comp_eq_nerveEdge_iff _ _).2 (hb.comp σ hk)
    rw [hF, ← Category.assoc] at hFβ
    refine ⟨a, B, (R.unit a).right ≫ k, ha, hFβ, fun j ↦ ?_⟩
    rw [← finiteReflection_kills_iff R a]
    change k.toFun ((R.unit a).right.toFun (some j)) = none ↔ _
    constructor
    · intro hj
      have h := congrArg (fun f ↦ f.toFun ((R.unit a).right.toFun (some j))) (IsIso.hom_inv_id k)
      change (inv k).toFun (k.toFun ((R.unit a).right.toFun (some j))) = _ at h
      rw [hj, (inv k).map_point] at h
      exact h.symm
    · intro hj
      rw [hj, k.map_point]

end
end HigherAlgebra.Module
