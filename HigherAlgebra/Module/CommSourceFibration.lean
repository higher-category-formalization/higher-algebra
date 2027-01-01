module

public import HigherAlgebra.Module.PushforwardRestriction
import HigherAlgebra.Nerve.CostructuredArrowCones
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter5.SaturatedOrdinaryNerve
import HigherAlgebra.Quasicategory.NerveCocartesianFibration
public import HigherToposTheory.Chapter7.NervePointedObjects
import all HigherToposTheory.Chapter7.NervePointedObjects
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Source evaluation for the semi-inert arrows of the commutative operad
-/

public section

open CategoryTheory Limits HigherToposTheory Opposite SSet
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

open FinitePointed (atMostOnePreimage)

noncomputable section

private theorem exists_semiInert_pushout {X Y X' : FinitePointed.{u}} (a : X ⟶ X')
    (f : X ⟶ Y) (ha : atMostOnePreimage a) :
    ∃ (P : FinitePointed.{u}) (b : Y ⟶ P) (v : X' ⟶ P),
      IsPushout f a b v ∧ atMostOnePreimage b := by
  classical
  let Outside := {j : ULift.{u} (Fin X'.arity) // ¬ ∃ x, a.toFun x = some j}
  let Survives := {j : ULift.{u} (Fin Y.arity) //
    ∀ x, f.toFun x = some j → a.toFun x ≠ none}
  let T := Outside ⊕ Survives
  let : Fintype Outside := Fintype.ofFinite _
  let : Fintype Survives := Fintype.ofFinite _
  let P := FinitePointed.obj.{u} (Fintype.card T)
  let code : T ≃ ULift.{u} (Fin P.arity) := (Fintype.equivFin T).trans Equiv.ulift.symm
  let keep : Option (ULift.{u} (Fin Y.arity)) → Option T := fun x => match x with
    | none => none
    | some j => if h : ∀ x, f.toFun x = some j → a.toFun x ≠ none then some (Sum.inr (⟨j, h⟩ : Survives))
      else none
  let send : Option (ULift.{u} (Fin X'.arity)) → Option T := fun x => match x with
    | none => none
    | some j => if h : ∃ x, a.toFun x = some j then keep (f.toFun h.choose)
      else some (.inl ⟨j, h⟩)
  let b : Y ⟶ P := ⟨fun y => (keep y).map code, rfl⟩
  let v : X' ⟶ P := ⟨fun j => (send j).map code, rfl⟩
  have keep_some (j : Survives) : keep (some j.val) = some (.inr j) := dite_eq_left j.property
  have send_some (j : Outside) : send (some j.val) = some (.inl j) := dite_eq_right j.property
  have send_image {x j} (hx : a.toFun x = some j) : send (some j) = keep (f.toFun x) := by
    let h : ∃ x, a.toFun x = some j := ⟨x, hx⟩
    change (if h : ∃ x, a.toFun x = some j then keep (f.toFun h.choose)
      else some (.inl ⟨j, h⟩)) = _
    rw [dite_eq_left h, ha j _ _ h.choose_spec hx]
  have keep_killed {x} (hx : a.toFun x = none) : keep (f.toFun x) = none := by
    cases hf : f.toFun x with
    | none => rfl
    | some j =>
      change (if h : ∀ x, f.toFun x = some j → a.toFun x ≠ none then some (Sum.inr (⟨j, h⟩ : Survives))
        else none) = _
      exact dite_eq_right (fun h => h x hf hx)
  have w : f ≫ b = a ≫ v := by
    apply Pointed.Hom.ext
    funext x
    change (keep (f.toFun x)).map code = (send (a.toFun x)).map code
    cases hx : a.toFun x with
    | none => rw [keep_killed hx]
    | some j => rw [send_image hx]
  refine ⟨P, b, v, ?_, ?_⟩
  · let value (s : PushoutCocone f a) : T → Option (ULift.{u} (Fin s.pt.arity)) := fun x => match x with
      | .inl j => s.inr.toFun (some j.val)
      | .inr j => s.inl.toFun (some j.val)
    let desc (s : PushoutCocone f a) : P ⟶ s.pt :=
      ⟨fun z => z.bind (fun c => value s (code.symm c)), rfl⟩
    have desc_map (s : PushoutCocone f a) (z : Option T) :
        (desc s).toFun (z.map code) = z.bind (value s) := by
      cases z <;> simp [desc]
    have left (s : PushoutCocone f a) (y : Option (ULift.{u} (Fin Y.arity))) :
        (keep y).bind (value s) = s.inl.toFun y := by
      cases y with
      | none => exact s.inl.map_point.symm
      | some j =>
        change ((if h : ∀ x, f.toFun x = some j → a.toFun x ≠ none then some (Sum.inr (⟨j, h⟩ : Survives))
          else none) : Option T).bind (value s) = _
        split
        · rfl
        · rename_i h
          push Not at h
          obtain ⟨x, hx, hax⟩ := h
          have e := congrArg (fun k : X ⟶ s.pt => k.toFun x) s.condition
          change s.inl.toFun (f.toFun x) = s.inr.toFun (a.toFun x) at e
          rw [hx, hax, s.inr.map_point] at e
          exact e.symm
    apply IsPushout.of_isColimit (c := PushoutCocone.mk b v w)
    refine PushoutCocone.IsColimit.mk w desc ?_ ?_ ?_
    · intro s
      apply Pointed.Hom.ext
      funext y
      exact (desc_map s (keep y)).trans (left s y)
    · intro s
      apply Pointed.Hom.ext
      funext y
      change (desc s).toFun ((send y).map code) = s.inr.toFun y
      rw [desc_map]
      cases y with
      | none => exact s.inr.map_point.symm
      | some j =>
        by_cases hj : ∃ x, a.toFun x = some j
        · obtain ⟨x, hx⟩ := hj
          rw [send_image hx, left]
          exact (congrArg (fun k : X ⟶ s.pt => k.toFun x) s.condition).trans
            (congrArg s.inr.toFun hx)
        · rw [send_some ⟨j, hj⟩]
          rfl
    · intro s m hm₀ hm₁
      apply Pointed.Hom.ext
      funext z
      cases z with
      | none => exact m.map_point
      | some c =>
        obtain ⟨j, rfl⟩ := code.surjective c
        rw [show (desc s).toFun (some (code j)) = value s j by
          exact desc_map s (some j)]
        cases j with
        | inl j =>
          have e := congrArg (fun k : X' ⟶ s.pt => k.toFun (some j.val)) hm₁
          change m.toFun ((send (some j.val)).map code) = _ at e
          rw [send_some] at e
          exact e
        | inr j =>
          have e := congrArg (fun k : Y ⟶ s.pt => k.toFun (some j.val)) hm₀
          change m.toFun ((keep (some j.val)).map code) = _ at e
          rw [keep_some] at e
          exact e
  · intro c y z hy hz
    have recover (t : Option (ULift.{u} (Fin Y.arity))) (ht : b.toFun t = some c) :
        ∃ j : Survives, t = some j.val ∧ code (.inr j) = c := by
      cases t with
      | none => cases ht
      | some j =>
        change ((if h : ∀ x, f.toFun x = some j → a.toFun x ≠ none then some (Sum.inr (⟨j, h⟩ : Survives))
          else none) : Option T).map code = some c at ht
        split at ht
        · rename_i h
          exact ⟨⟨j, h⟩, rfl, Option.some.inj ht⟩
        · cases ht
    obtain ⟨i, rfl, hi⟩ := recover y hy
    obtain ⟨j, rfl, hj⟩ := recover z hz
    cases Sum.inr.inj (code.injective (hi.trans hj.symm))
    rfl

/-- The ordinary category of semi-inert arrows of finite pointed sets. -/
@[expose] def commSemiInertArrows : ObjectProperty (Arrow FinitePointed.{u}) :=
  fun a => atMostOnePreimage a.hom

private abbrev SI := commSemiInertArrows.{u}.FullSubcategory

private abbrev source : SI.{u} ⥤ FinitePointed.{u} := commSemiInertArrows.ι ⋙ Arrow.leftFunc

private theorem exists_source_lift (A : SI.{u}) (Y : FinitePointed.{u}) (f : source.obj A ⟶ Y) :
    ∃ (B : SI.{u}) (m : A ⟶ B), source.IsStronglyCocartesian f m := by
  obtain ⟨P, b, v, sq, hb⟩ := exists_semiInert_pushout A.obj.hom f A.property
  let B : SI.{u} := ⟨Arrow.mk b, hb⟩
  let m : A ⟶ B := ObjectProperty.homMk (Arrow.homMk f v sq.w)
  let hm : source.IsHomLift f m := IsHomLift.map (p := source) m
  refine ⟨B, m, ⟨?_⟩⟩
  intro D g n hn
  have hn₀ : n.hom.left = f ≫ g := (IsHomLift.eq_of_isHomLift (p := source) _ n).symm
  have w : f ≫ (g ≫ D.obj.hom) = A.obj.hom ≫ n.hom.right := by
    rw [← Category.assoc, ← hn₀, n.hom.w]
  let k : B ⟶ D := ObjectProperty.homMk
    (Arrow.homMk g (sq.desc (g ≫ D.obj.hom) n.hom.right w) (sq.inl_desc _ _ _).symm)
  refine ⟨k, ⟨IsHomLift.map (p := source) k, ?_⟩, ?_⟩
  · apply (ObjectProperty.ι commSemiInertArrows).map_injective
    exact Arrow.hom_ext _ _ hn₀.symm (sq.inr_desc _ _ _)
  · rintro k' ⟨hk', hk⟩
    have hk₀ : k'.hom.left = g := (IsHomLift.eq_of_isHomLift (p := source) _ k').symm
    apply (ObjectProperty.ι commSemiInertArrows).map_injective
    apply Arrow.hom_ext _ _ hk₀
    apply sq.hom_ext
    · change b ≫ k'.hom.right = b ≫ sq.desc _ _ w
      rw [sq.inl_desc]
      exact k'.hom.w.symm.trans (congrArg (· ≫ D.obj.hom) hk₀)
    · change v ≫ k'.hom.right = v ≫ sq.desc _ _ w
      rw [sq.inr_desc]
      exact congrArg (fun l : A ⟶ D => l.hom.right) hk

private abbrev N := FinitePointed.nerve.{u}

/-- In the ordinary arrow chart, the semi-inert condition for the identity
operad is precisely the condition on preimages of ordinary points. -/
private theorem semiInertEdgeMap_id_nerveEdge {X Y : FinitePointed.{u}} (a : X ⟶ Y) :
    SemiInertEdgeMap (𝟙 N) (nerveEdge a) ↔ atMostOnePreimage a := by
  constructor
  · rintro ⟨⟨X', Y', a', h, ha'⟩, -⟩
    have h' : Arrow.mk a = Arrow.mk a' :=
      congrArg ComposableArrows.arrowEquiv
        (SSet.yonedaEquiv.symm.injective ((Category.comp_id _).symm.trans h))
    cases h'
    exact ha'
  · intro h
    refine ⟨⟨X, Y, a, Category.comp_id _, h⟩, ?_⟩
    intro σ _ _ h
    refine ⟨h, ?_⟩
    exact (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
      fun _ _ c sq _ => CommSq.HasLift.mk' ⟨c, by simpa using sq.w.symm, Category.comp_id _⟩

private abbrev arrowChart := nerveArrowCategoryIso FinitePointed.{u}

private theorem arrowChart_vertex (a : Arrow FinitePointed.{u}) :
    (functionSpaceVertexEquiv Δ[1] N).symm
      (arrowChart.hom.app (op ⦋0⦌) (nerveVertex a)) = nerveEdge a.hom := by
  rcases a with ⟨X, Y, a⟩
  have h : arrowChart.hom = ordinaryArrowNerveComparison FinitePointed.{u} := by
    rfl
  change (functionSpaceVertexEquiv Δ[1] N).symm
    (arrowChart.hom.app (op ⦋0⦌) (nerveVertex (Arrow.mk a))) = nerveEdge a
  rw [h, ordinaryArrowNerveComparison_vertex, ← functionSpaceVertexEquiv_eq_arrowVertex,
    Equiv.symm_apply_apply]

private abbrev koProperty : ObjectProperty (Arr N).HomotopyCategory :=
  fun v => SemiInertEdgeMap (𝟙 N)
    ((functionSpaceVertexEquiv Δ[1] N).symm (HomotopyCategory.objEquiv v))

private abbrev pulledProperty : ObjectProperty (nerve (Arrow FinitePointed.{u})).HomotopyCategory :=
  fun v => koProperty (HomotopyCategory.mk (arrowChart.hom.app (op ⦋0⦌)
    (HomotopyCategory.objEquiv v)))

private theorem pulledProperty_objects : HigherAlgebra.Nerve.objectsOf pulledProperty =
    commSemiInertArrows.{u} := by
  funext a
  apply propext
  change SemiInertEdgeMap (𝟙 N) ((functionSpaceVertexEquiv Δ[1] N).symm
    (arrowChart.hom.app (op ⦋0⦌) (nerveVertex a))) ↔ atMostOnePreimage a.hom
  rw [arrowChart_vertex, semiInertEdgeMap_id_nerveEdge]

private abbrev sourceComplex := fullSubcategory (nerve (Arrow FinitePointed.{u})) pulledProperty
private abbrev targetComplex := fullSubcategory (Arr N) koProperty

private theorem restrictedArrowChart_range :
    Subcomplex.range (sourceComplex.ι ≫ arrowChart.hom) ≤ targetComplex :=
  range_le_fullSubcategory_of_vertices koProperty _ fun x =>
    (mem_fullSubcategory_obj_zero pulledProperty _).1 x.property

private def restrictedArrowChart : (sourceComplex : SSet.{u}) ≅ (targetComplex : SSet.{u}) where
  hom := Subcomplex.lift (sourceComplex.ι ≫ arrowChart.hom) restrictedArrowChart_range
  inv := Subcomplex.lift (targetComplex.ι ≫ arrowChart.inv)
    (range_le_fullSubcategory_of_vertices _ _ fun x => by
      change koProperty (HomotopyCategory.mk
        (arrowChart.hom.app (op ⦋0⦌) (arrowChart.inv.app (op ⦋0⦌) x.val)))
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app arrowChart.inv_hom_id (op ⦋0⦌)) x.val
      change arrowChart.hom.app _ (arrowChart.inv.app _ x.val) = x.val at h
      rw [h]
      exact (mem_fullSubcategory_obj_zero koProperty _).1 x.property)
  hom_inv_id := by
    apply (cancel_mono sourceComplex.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
      Category.assoc, arrowChart.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono targetComplex.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
      Category.assoc, arrowChart.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem restrictedArrowChart_hom_ι :
    restrictedArrowChart.hom ≫ targetComplex.ι = sourceComplex.ι ≫ arrowChart.hom :=
  Subcomplex.lift_ι _ restrictedArrowChart_range

private theorem nerveMap_inclusion_cast {P Q : ObjectProperty (Arrow FinitePointed.{u})}
    (h : P = Q) :
    eqToHom (congrArg (fun R : ObjectProperty (Arrow FinitePointed.{u}) => nerve R.FullSubcategory) h) ≫ nerveMap Q.ι = nerveMap P.ι := by
  cases h
  exact Category.id_comp _

private def semiInertChart : nerve SI.{u} ≅ (targetComplex : SSet.{u}) :=
  eqToIso (congrArg (fun P : ObjectProperty (Arrow FinitePointed.{u}) =>
    nerve P.FullSubcategory) pulledProperty_objects.symm) ≪≫
    asIso (HigherAlgebra.Nerve.nerveToFullSubcategory pulledProperty) ≪≫ restrictedArrowChart

/-- The ordinary nerve chart for the commutative semi-inert arrows. -/
def commSemiInertArrowIso :
    nerve commSemiInertArrows.{u}.FullSubcategory ≅ (KO (𝟙 FinitePointed.nerve.{u}) : SSet.{u}) :=
  semiInertChart

/-- The chart sends an ordinary semi-inert arrow to the corresponding edge of the nerve. -/
theorem commSemiInertArrowIso_hom_ι :
    commSemiInertArrowIso.hom ≫ (KO (𝟙 FinitePointed.nerve.{u})).ι =
      nerveMap commSemiInertArrows.ι ≫ (nerveArrowCategoryIso FinitePointed.{u}).hom := by
  change semiInertChart.hom ≫ targetComplex.ι = _
  simp only [semiInertChart, Iso.trans_hom, Category.assoc, asIso_hom, restrictedArrowChart_hom_ι]
  rw [← Category.assoc (HigherAlgebra.Nerve.nerveToFullSubcategory _) _ _,
    HigherAlgebra.Nerve.nerveToFullSubcategory_ι, ← Category.assoc]
  exact congrArg (· ≫ arrowChart.hom) (nerveMap_inclusion_cast pulledProperty_objects.symm)

/-- On vertices, the chart sends a semi-inert arrow to its edge in the nerve. -/
theorem commSemiInertArrowIso_vertex (a : commSemiInertArrows.{u}.FullSubcategory) :
    (functionSpaceVertexEquiv Δ[1] FinitePointed.nerve.{u}).symm
      (commSemiInertArrowIso.hom.app (op ⦋0⦌) (nerveVertex a)).val = nerveEdge a.obj.hom := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    commSemiInertArrowIso_hom_ι (op ⦋0⦌)) (nerveVertex a)
  change (commSemiInertArrowIso.hom.app (op ⦋0⦌) (nerveVertex a)).val =
    arrowChart.hom.app (op ⦋0⦌) (nerveVertex a.obj) at h
  rw [h, arrowChart_vertex]

/-- The source of an arrow is preserved by the ordinary nerve chart. -/
theorem commSemiInertArrowIso_hom_e₀ :
    commSemiInertArrowIso.hom ≫ e₀ (𝟙 FinitePointed.nerve.{u}) =
      nerveMap (commSemiInertArrows.ι ⋙ Arrow.leftFunc) := by
  rw [e₀, ← Category.assoc, commSemiInertArrowIso_hom_ι, Category.assoc]
  change nerveMap commSemiInertArrows.ι ≫ (arrowChart.hom ≫ arrowEndpoint N 0) = _
  rw [nerveArrowCategoryIso_hom_source]
  rfl

/-- The target of an arrow is preserved by the ordinary nerve chart. -/
theorem commSemiInertArrowIso_hom_e₁ :
    commSemiInertArrowIso.hom ≫ e₁ (𝟙 FinitePointed.nerve.{u}) =
      nerveMap (commSemiInertArrows.ι ⋙ Arrow.rightFunc) := by
  rw [e₁, ← Category.assoc, commSemiInertArrowIso_hom_ι, Category.assoc]
  change nerveMap commSemiInertArrows.ι ≫ (arrowChart.hom ≫ arrowEndpoint N 1) = _
  rw [nerveArrowCategoryIso_hom_target]
  rfl

/-- Source evaluation of the commutative semi-inert arrow category is a
coCartesian fibration. -/
theorem isCocartesianFibration_commSource :
    IsCocartesianFibration (e₀ (𝟙 FinitePointed.nerve.{u})) := by
  have sq : IsPullback commSemiInertArrowIso.inv (e₀ (𝟙 N)) (nerveMap source) (𝟙 N) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, ← commSemiInertArrowIso_hom_e₀, Iso.inv_hom_id_assoc]⟩
  exact isCocartesianFibration_of_isPullback sq
    (HigherAlgebra.Quasicategory.isCocartesianFibration_nerveMap source exists_source_lift)

/-- Source evaluation for the commutative operad is a categorical fibration. -/
theorem categoricalFibrations_commSource :
    categoricalFibrations (e₀ (𝟙 FinitePointed.nerve.{u})) :=
  isCocartesianFibration_commSource.categoricalFibrations_of_arbitrary_base

open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen (IsFlat) in
/-- Source evaluation for the commutative operad is flat. -/
theorem isFlat_commSource : IsFlat (e₀ (𝟙 FinitePointed.nerve.{u})) := by
  have hf := (isFlat_of_isCartesianFibration isCocartesianFibration_commSource).op
  let i := SSet.opFunctorCompOpFunctorIso.{u}
  have sq : IsPullback (i.app (KO (𝟙 N) : SSet.{u})).inv (e₀ (𝟙 N))
      (SSet.opFunctor.map (SSet.opFunctor.map (e₀ (𝟙 N)))) (i.app N).inv :=
    IsPullback.of_horiz_isIso ⟨(i.inv.naturality (e₀ (𝟙 N))).symm⟩
  exact hf.of_isPullback sq

end

end HigherAlgebra.Module
