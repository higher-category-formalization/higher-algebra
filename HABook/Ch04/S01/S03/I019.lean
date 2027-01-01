module

public import HASpec.Ch04.S01.S03.I019
import all HASpec.Ch04.S05.S01.I003
import all HABook.Ch04.S01.S01.I003
import all HABook.Ch04.S01.S02.I011
import all HABook.Ch04.S02.S02.I020
import HigherAlgebra.Operad.Associative
import HABook.Ch02.S03.S03.I007
import HABook.Ch02.S03.S03.I010
import HigherAlgebra.FinitePointed.UnaryFiber
import HigherAlgebra.Operad.Approximation
import HigherAlgebra.Quasicategory.NerveFiberIso
import HigherAlgebra.Quasicategory.NerveFiberMap
import HABook.Ch02.S03.S03.I023
import HigherAlgebra.Operad.AlgebraCategory
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverRestrictionFibers
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherAlgebra.Quasicategory.MapsOverPrecomposition
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

universe u

open CategoryTheory HigherAlgebra HigherToposTheory Opposite SSet
open HABook HABook.ModuleFamilyProof HASpec.Ch04S05S01
open Ch04S08S04I001Helpers (AssocOperators)
open Ch04S08S04I010Helpers (cutInGap cutMapFun cutMapFun_eq_some cutMapLe)
open scoped Simplicial


namespace HABook.AssociativeRestriction

private def orderedAssoc : AssocOperad.{u} ⥤ AssocOperators.{u} where
  obj X := AssocOperators.of X.obj
  map f := ⟨(f.toFinStar, weakOrder f), ModuleFamilyProof.fiberOrder f⟩
  map_id _ := AssocOperators.hom_ext rfl fun x _ ↦
    ⟨fun h ↦ h.elim False.elim And.left, fun h ↦ .inr ⟨h, x, rfl⟩⟩
  map_comp f g := AssocOperators.hom_ext rfl (weakOrder_comp f g)

private noncomputable def strictHom {X Y : AssocOperad.{u}}
    (f : orderedAssoc.obj X ⟶ orderedAssoc.obj Y) : X ⟶ Y where
  toFinStar := f.1.1
  lt x y := f.1.2 x y ∧ x ≠ y
  same_fiber h := f.2.1 _ _ h.1
  irrefl _ h := h.2 rfl
  trans h k := ⟨f.2.2.2.1 _ _ _ h.1 k.1, fun e ↦
    h.2 (f.2.2.2.2.1 _ _ h.1 (e ▸ k.1))⟩
  total hx hy h := (f.2.2.2.2.2 _ _ _ hx hy).imp
    (fun w ↦ ⟨w, h⟩) (fun w ↦ ⟨w, h.symm⟩)

private noncomputable def orderedAssocFullyFaithful : orderedAssoc.{u}.FullyFaithful where
  preimage := strictHom
  map_preimage f := AssocOperators.hom_ext rfl fun x y ↦ by
    change weakOrder (strictHom f) x y ↔ f.1.2 x y
    refine ⟨fun h ↦ h.elim And.left (fun ⟨e, j, h⟩ ↦ e ▸ f.2.2.1 x j h), ?_⟩
    intro h
    by_cases e : x = y
    · obtain ⟨j, hx, _⟩ := f.2.1 _ _ h
      exact .inr ⟨e, j, hx⟩
    · exact .inl ⟨h, e⟩
  preimage_map f := AssocHom.ext rfl fun x y ↦ by
    change weakOrder f x y ∧ x ≠ y ↔ f.lt x y
    exact ⟨fun ⟨h, ne⟩ ↦ h.elim id (fun e ↦ (ne e.1).elim),
      fun h ↦ ⟨.inl h, fun e ↦ f.irrefl x (e ▸ h)⟩⟩

private noncomputable def orderedAssocIso : assocNerve.{u} ≅ nerve AssocOperators.{u} := by
  let : orderedAssoc.{u}.Full := orderedAssocFullyFaithful.full
  let : orderedAssoc.{u}.Faithful := orderedAssocFullyFaithful.faithful
  exact @asIso _ _ _ _ (nerveMap orderedAssoc)
    (isIso_nerveMap_of_bijective orderedAssoc
      (Function.bijective_iff_has_inverse.mpr ⟨fun M ↦ ⟨M.base⟩, fun ⟨_⟩ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩))

private theorem orderedAssoc_over :
    orderedAssocIso.{u}.hom ≫ nerveMap AssocOperators.projection = assocProj.{u} :=
  nerveMap_over orderedAssoc _ _ rfl

private noncomputable def toAssociativeOperators :
    AssocOperators.{u} ⥤ HigherAlgebra.AssociativeOperators.{u} where
  obj X := HigherAlgebra.AssociativeOperators.of X.base
  map f := ⟨f.1, f.2⟩

private theorem assocOperad : isInfinityOperad assocNerve.{u} assocProj.{u} := by
  let ff : toAssociativeOperators.{u}.FullyFaithful :=
    ⟨fun f ↦ ⟨f.1, f.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let : toAssociativeOperators.{u}.Full := ff.full
  let : toAssociativeOperators.{u}.Faithful := ff.faithful
  have := isIso_nerveMap_of_bijective toAssociativeOperators
    (Function.bijective_iff_has_inverse.mpr
      ⟨fun X ↦ AssocOperators.of X.1, fun ⟨_⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩)
  let e := asIso (nerveMap toAssociativeOperators.{u})
  have he : e.hom ≫ nerveMap HigherAlgebra.AssociativeOperators.projection =
      nerveMap AssocOperators.projection := nerveMap_over toAssociativeOperators _ _ rfl
  have hp := operad_of_nerveIso e.symm ((Iso.inv_comp_eq e).2 he.symm)
    Operad.isInfinityOperad_associative
  exact operad_of_nerveIso orderedAssocIso.symm
    ((Iso.inv_comp_eq orderedAssocIso).2 orderedAssoc_over.symm) hp

private theorem cutFun_eq_some {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin n) (j : Fin m) :
    HASpec.Ch04S05S01.cutFun f i = some j ↔ cutInGap f i.val j := by
  unfold HASpec.Ch04S05S01.cutFun
  have gap : lcutFun f i.castSucc = some j.castSucc ↔ cutInGap f i.val j := by
    rw [lcutFun_eq_some_iff]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, ?_⟩⟩
    · exact lt_of_not_ge fun h ↦ (Nat.not_succ_le_self j.val) (h₂ j.succ h)
    · intro k hk
      exact le_of_not_gt fun h ↦ (not_le_of_gt h₂) (le_trans (f.toOrderHom.monotone
        (show j.succ ≤ k from h)) hk)
  refine ⟨?_, fun h ↦ ?_⟩
  · cases h : lcutFun f i.castSucc with
    | none => intro impossible; cases impossible
    | some k =>
      refine Fin.lastCases ?_ (fun a ↦ ?_) k h
      · intro _ ha
        change thetaFin (Fin.last m) = some j at ha
        rw [thetaFin_last] at ha
        cases ha
      · intro h ha
        change thetaFin a.castSucc = some j at ha
        rw [thetaFin_castSucc] at ha
        obtain rfl := Option.some.inj ha
        exact gap.1 h
  · rw [gap.2 h]
    exact thetaFin_castSucc j

private theorem cutHom_toFinStar {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (cutHom.{u} f).toFinStar = cutMapFun f := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => rfl
  | some i =>
    apply Option.eq_of_eq_some
    intro j
    rw [cutMapFun_eq_some]
    change (HASpec.Ch04S05S01.cutFun f i.down).map ULift.up = some j ↔ _
    exact ⟨fun h ↦ (cutFun_eq_some f _ _).1 (option_map_ulift_eq_some h),
      fun h ↦ by rw [(cutFun_eq_some f _ _).2 h]; rfl⟩

private theorem cutComparison :
    HASpec.Ch04S05S01.cutFunctor.{u} ⋙ orderedAssoc = Ch04S08S04I010Helpers.cutFunctor.{u} := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro a b f
  change (HASpec.Ch04S05S01.cutFunctor ⋙ orderedAssoc).map f =
    𝟙 _ ≫ Ch04S08S04I010Helpers.cutFunctor.map f ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp]
  let α := (AsSmall.down.map f).unop
  apply AssocOperators.hom_ext (cutHom_toFinStar α)
  intro x y
  change weakOrder (cutHom α) x y ↔ cutMapLe α x y
  unfold weakOrder cutMapLe
  rw [← cutHom_toFinStar]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨rfl, j, hj⟩)
    · exact ⟨(cutHom α).same_fiber h, h.1.le⟩
    · exact ⟨⟨j, hj, hj⟩, le_rfl⟩
  · rintro ⟨⟨j, hx, hy⟩, hxy⟩
    rcases lt_or_eq_of_le hxy with h | h
    · exact .inl ⟨h, j.down, option_map_ulift_eq_some hx, option_map_ulift_eq_some hy⟩
    · exact .inr ⟨ULift.ext (Fin.ext h), j, hx⟩

end HABook.AssociativeRestriction


open CategoryTheory Limits HigherAlgebra HigherToposTheory Opposite SSet NerveSimplices
open HASpec.Ch04S05S01 HASpec.Ch02S03S03 HABook
open Ch04S08S04I001Helpers (AssocOperators)
open Ch04S08S04I010Helpers (DeltaOp)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open scoped Simplicial

namespace HABook.AssociativeRestriction

private abbrev Replaced := Replacement Ch04S08S04I010Helpers.cutFunctor.{u}
private noncomputable abbrev incl : deltaOpNerve.{u} ⟶ nerve Replaced.{u} :=
  nerveMap (replacementInclusion Ch04S08S04I010Helpers.cutFunctor)

private noncomputable def cutReplacement : nerve Replaced.{u} ⟶ assocNerve.{u} :=
  nerveMap assocProjection ≫ orderedAssocIso.inv

private theorem incl_comp : incl.{u} ≫ cutReplacement = cutMap := by
  rw [cutReplacement, ← Category.assoc, nerveComposition]
  unfold assocProjection
  rw [replacementInclusion_comp_projection, ← cutComparison, ← nerveComposition]
  change (cutMap ≫ orderedAssocIso.hom) ≫ orderedAssocIso.inv = cutMap
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem replacement_over : cutReplacement.{u} ≫ assocProj = nerveMap labeledProjection := by
  rw [cutReplacement, Category.assoc, ← orderedAssoc_over, Iso.inv_hom_id_assoc, nerveComposition]

private theorem replacementFibration : IsCategoricalFibration cutReplacement.{u} := by
  apply IsCategoricalFibration.of_categoricalFibrations
  exact categoricalFibrations.comp_mem _ _
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
      (replacementProjection_nerveFibration _))
    (categoricalFibrations.of_isIso _)

private theorem replacementProjectionLifts : Operad.HasProjectionLifts assocProj.{u} cutReplacement := by
  intro c N hc j
  obtain ⟨a, rfl⟩ := (nerveEquiv (C := Replaced.{u})).symm.surjective c
  change (cutReplacement ≫ assocProj).app (op ⦋0⦌) (ComposableArrows.mk₀ a) = _ at hc
  rw [replacement_over, nerveMap_app_mk₀] at hc
  have hN : labeledProjection.obj a = N :=
    congrArg (fun k : ComposableArrows FinitePointed 0 ↦ k.obj 0) hc
  subst N
  obtain ⟨f, hf, hl, hi⟩ := labeledInertLift a j
  refine ⟨edge f, edge_source f, ?_, ?_, ⟨⟨_, _, FinitePointed.ρ _ j, ?_, FinitePointed.isInert_ρ _ j⟩, ?_⟩⟩
  · rw [replacement_over, edge_map, hf]; rfl
  · rwa [replacement_over]
  · rw [Category.assoc, replacement_over, edge_map, hf]; rfl
  · have sq : IsPullback orderedAssocIso.{u}.hom assocProj (nerveMap AssocOperators.projection)
        (𝟙 FinitePointed.nerve.{u}) :=
      IsPullback.of_horiz_isIso ⟨orderedAssoc_over.trans (Category.comp_id _).symm⟩
    apply isCocartesianEdge_of_isPullback sq
    rw [Category.assoc, cutReplacement, Category.assoc, Iso.inv_hom_id, Category.comp_id, edge_map]
    exact hi

private theorem replacementActiveLifts :
    Operad.HasActiveCartesianLifts assocProj.{u} cutReplacement := by
  intro c α hc hα
  obtain ⟨a, rfl⟩ := (nerveEquiv (C := Replaced.{u})).symm.surjective c
  obtain ⟨X, Y, f, hf⟩ := edge_exists (α ≫ orderedAssocIso.{u}.hom)
  have hY : Y = assocProjection.obj a := by
    apply NerveSimplices.point_injective (C := AssocOperators.{u})
    rw [← edge_target f, hf, ← Category.assoc, hc, SSet.const_comp]
    have eq : cutReplacement.{u} ≫ orderedAssocIso.hom = nerveMap assocProjection := by
      rw [cutReplacement, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change SSet.const ((cutReplacement ≫ orderedAssocIso.hom).app (op ⦋0⦌)
      (ComposableArrows.mk₀ a)) = _
    rw [eq, nerveMap_app_mk₀]
    rfl
  subst Y
  have hactive : f.1.1.toFun ⁻¹' {none} = {none} := by
    obtain ⟨M, N, k, hk, ha⟩ := hα
    have he : edge (AssocOperators.projection.map f) = edge k := by
      rw [← edge_map, hf, Category.assoc, orderedAssoc_over]
      exact hk
    exact active_of_same_nerve_edge _ _ he ha
  obtain ⟨b, hb, e, he, hs⟩ := labeledActiveLift a f hactive
  have hef : edge e ≫ nerveMap assocProjection = edge f := by
    rw [edge_map, he]
    exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.mk₁_eqToHom_comp _ _)
  refine ⟨edge e, ?_, ?_, ?_⟩
  · exact edge_target e
  · rw [cutReplacement, ← Category.assoc, hef, hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · exact isCartesianEdge_comp _ _ _
      ((isCartesianEdge_nerveMap_iff_isStronglyCartesian assocProjection e).2 hs)
      (isCartesianEdge_of_isIso _ _)

private theorem cutApproximation : isApproximation assocProj.{u} cutMap :=
  ⟨nerve Replaced, inferInstance, incl, cutReplacement, incl_comp,
    replacementInclusion_nerveEquivalence _, replacementFibration,
    replacementProjectionLifts, replacementActiveLifts⟩

private theorem cutWeakApproximation : isWeakApproximation assocProj.{u} cutMap :=
  HABook.approximationImpliesWeakApproximation assocNerve assocProj assocOperad
    deltaOpNerve cutMap cutApproximation

private theorem replacementWeak : weakApproximationConditions assocProj.{u} cutReplacement :=
  ((HABook.approximationFactorizationIndependence assocNerve assocProj assocOperad
    deltaOpNerve cutMap (nerve Replaced) incl cutReplacement incl_comp
    (replacementInclusion_nerveEquivalence _) replacementFibration).2).1 cutWeakApproximation

end HABook.AssociativeRestriction


open CategoryTheory Limits HigherAlgebra HigherToposTheory Opposite SSet
open HASpec.Ch04S05S01 HABook HigherAlgebra.Quasicategory
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

namespace HABook.AssociativeRestriction

private abbrev unary := FinitePointed.obj.{u} 1
private abbrev sourceBase := HASpec.Ch04S05S01.cutFunctor.{u} ⋙ assocForget
private abbrev sourcePoint := standardSimplex.{u} 1

private theorem source_unary (x : sourceBase.{u}.Fiber unary) : x.1 = sourcePoint := by
  have h := congrArg FinitePointed.arity x.2
  exact (standardSimplex_eq x.1).symm.trans (congrArg standardSimplex h)

private theorem target_unary (x : assocForget.{u}.Fiber unary) :
    x.1 = ⟨unary⟩ := by
  obtain ⟨⟨M⟩, h⟩ := x
  exact congrArg AssocOperad.mk h

private theorem fiber_arrow {C : Type u} [SmallCategory C] (F : C ⥤ FinitePointed.{u})
    {x y : F.Fiber unary} (f : x ⟶ y) : Arrow.mk (F.map f.1) = Arrow.mk (𝟙 unary) := by
  let := f.2
  exact (Arrow.mk_eq_mk_iff _ _).2 ⟨x.2, y.2, IsHomLift.fac' F (𝟙 unary) f.1⟩

private theorem source_unary_hom {x y : sourceBase.{u}.Fiber unary} (f : x ⟶ y) :
    Arrow.mk f.1 = Arrow.mk (𝟙 x.1) := by
  obtain rfl : x = ⟨sourcePoint, rfl⟩ := Subtype.ext (source_unary x)
  obtain rfl : y = ⟨sourcePoint, rfl⟩ := Subtype.ext (source_unary y)
  let α : ⦋1⦌ ⟶ ⦋1⦌ := (AsSmall.down.map f.1).unop
  have h : (cutHom α).toFinStar = 𝟙 unary := (Arrow.mk_inj _ _).1 (fiber_arrow sourceBase f)
  have h' : Ch04S08S04I010Helpers.cutMapFun α = 𝟙 unary := (cutHom_toFinStar α).symm.trans h
  have hρ : Ch04S08S04I010Helpers.cutMapFun.{u} (𝟙 ⦋1⦌) = 𝟙 unary :=
    (cutHom_toFinStar (𝟙 ⦋1⦌)).symm.trans
      (congrArg AssocHom.toFinStar (cutHom_id 1))
  have hr : α = 𝟙 ⦋1⦌ :=
    (eq_adjacent_of_cut_eq 0 α (h'.trans rhoOne.symm)).trans
      (eq_adjacent_of_cut_eq 0 _ (hρ.trans rhoOne.symm)).symm
  exact congrArg (fun δ : ⦋1⦌ ⟶ ⦋1⦌ ↦ Arrow.mk (AsSmall.up.map δ.op)) hr

private theorem target_unary_hom {x y : assocForget.{u}.Fiber unary} (f : x ⟶ y) :
    Arrow.mk f.1 = Arrow.mk (𝟙 x.1) := by
  obtain rfl : x = ⟨⟨unary⟩, rfl⟩ := Subtype.ext (target_unary x)
  obtain rfl : y = ⟨⟨unary⟩, rfl⟩ := Subtype.ext (target_unary y)
  apply congrArg Arrow.mk
  refine AssocHom.ext ((Arrow.mk_inj _ _).1 (fiber_arrow assocForget f)) ?_
  intro i j
  obtain rfl := Subsingleton.elim i j
  exact iff_of_false (f.1.irrefl _) False.elim

private abbrev unaryFunctor : sourceBase.{u}.Fiber unary ⥤ assocForget.{u}.Fiber unary :=
  Functor.Fiber.inducedFunctor (show (Functor.Fiber.fiberInclusion ⋙ cutFunctor.{u}) ⋙ assocForget =
    (Functor.const (sourceBase.{u}.Fiber unary)).obj unary by
    rw [Functor.assoc]
    exact Functor.Fiber.fiberInclusion_comp_eq_const)

private theorem unaryFunctor_bijective : Function.Bijective unaryFunctor.{u}.obj :=
  ⟨fun x y _ ↦ Subtype.ext ((source_unary x).trans (source_unary y).symm),
    fun y ↦ ⟨⟨sourcePoint, rfl⟩, Subtype.ext (target_unary y).symm⟩⟩

private instance : unaryFunctor.{u}.Faithful where
  map_injective {_ _ f g} _ :=
    Subtype.ext ((Arrow.mk_inj _ _).1 ((source_unary_hom f).trans (source_unary_hom g).symm))

private noncomputable instance : unaryFunctor.{u}.Full where
  map_surjective {x y} f := by
    have hy : y = x := Subtype.ext ((source_unary y).trans (source_unary x).symm)
    subst y
    refine ⟨𝟙 x, (unaryFunctor.map_id x).trans ?_⟩
    exact Subtype.ext ((Arrow.mk_inj _ _).1 (target_unary_hom f)).symm

private theorem cutUnary : IsCategoricalEquivalence
    (nerveFiberMap cutMap.{u} (p := assocProj.{u}) rfl unary.{u}) := by
  obtain ⟨e, he⟩ := Quasicategory.exists_iso_nerveFiber.{u,u} (F := sourceBase.{u}) (M := unary.{u})
    (𝟭 (sourceBase.{u}.Fiber unary)) Function.bijective_id
  obtain ⟨d, hd⟩ := Quasicategory.exists_iso_nerveFiber.{u,u} (F := assocForget.{u}) (M := unary.{u})
    unaryFunctor.{u} unaryFunctor_bijective
  let m : nerveFiber (nerveMap.{u,u} sourceBase.{u}) unary.{u} ⟶ nerveFiber assocProj.{u} unary.{u} :=
    nerveFiberMap cutMap.{u} (nerveComposition cutFunctor assocForget) unary.{u}
  have hm : m ≫ nerveFiberι assocProj.{u} unary.{u} =
      nerveFiberι (nerveMap.{u,u} sourceBase.{u}) unary.{u} ≫ cutMap.{u} :=
    pullback.lift_fst _ _ _
  have eq : e.hom ≫ m = d.hom := by
    apply pullback.hom_ext
    · change (e.hom ≫ m) ≫ nerveFiberι assocProj.{u} unary.{u} =
        d.hom ≫ nerveFiberι assocProj.{u} unary.{u}
      rw [Category.assoc, hm, ← Category.assoc]
      refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, he]
      exact (hd n x).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso (e.hom ≫ m) := eq.symm ▸ d.isIso_hom
  have : IsIso m := IsIso.of_isIso_comp_left e.hom m
  exact IsCategoricalEquivalence.of_categoricalEquivalences m (categoricalEquivalences.of_isIso m)

end HABook.AssociativeRestriction


open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet MonoidalClosed
open HigherAlgebra.Quasicategory
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched HASpec.Ch02S03S03
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

namespace HABook.AssociativeRestriction

private theorem replacementUnary : IsCategoricalEquivalence
    (nerveFiberMap cutReplacement.{u} (p := assocProj) rfl (FinitePointed.obj 1)) :=
  IsCategoricalEquivalence.of_categoricalEquivalences _
    ((FinitePointed.categoricalEquivalences_nerveFiberMap_one_comp_iff assocProj
      incl_comp (HABook.replacementInclusion_nerveEquivalence _).categoricalEquivalences).1
      cutUnary.categoricalEquivalences)

private def replacementAlgebra {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
    (A : nerve Replaced.{u} ⟶ O) : Prop :=
  A ≫ p = cutReplacement ≫ assocProj ∧
    ∀ (c : (nerve Replaced.{u}) _⦋0⦌) (N : FinitePointed.{u}),
      (cutReplacement ≫ assocProj).app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
      ∀ (j : ULift.{u} (Fin N.arity)) (e : (Δ[1] : SSet.{u}) ⟶ nerve Replaced.{u}),
        stdSimplex.δ 1 ≫ e = SSet.const c → e ≫ cutReplacement ≫ assocProj = nerveEdge (finStarRho N j) →
        IsLocallyCocartesianEdge (cutReplacement ≫ assocProj) e → isInertEdge p (e ≫ A)

private instance repleteReplacementAlgebra {O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) : ObjectProperty.IsClosedUnderIsomorphisms
    fun F : (overMappingSpace (Over.mk (cutReplacement ≫ assocProj)) (Over.mk p)).HomotopyCategory ↦
      replacementAlgebra p (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory.{u,u} p).2 inferInstance
  have : (Over.mk p).left.Quasicategory := ‹O.Quasicategory›
  refine ⟨fun {A B} i hA ↦ ?_⟩
  obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv A)
    (G := HomotopyCategory.objEquiv B) i
  let B' := overMappingSpaceVertexEquiv (Over.mk (cutReplacement ≫ assocProj)) (Over.mk p)
    (HomotopyCategory.objEquiv B)
  refine ⟨Over.w B', ?_⟩
  intro c N hc j e hs he hl
  refine ⟨⟨_, _, finStarRho N j, ?_, FinitePointed.isInert_ρ _ j⟩,
    (isCocartesianEdge_comp_iff_of_homotopy (q := p) H hH e).1 (hA.2 c N hc j e hs he hl).2⟩
  have hB : B'.left ≫ p = cutReplacement ≫ assocProj := Over.w B'
  change (e ≫ B'.left) ≫ p = _
  rw [Category.assoc, hB]
  exact he

set_option maxHeartbeats 1600000 in
private theorem relativeReplacement (provider : HASpec.weakApproximationAlgebraEquivalence.{u})
    {O : SSet.{u}} [O.Quasicategory] (q : O ⟶ assocNerve.{u}) (hq : IsOperadFibration assocProj q) :
    ∃ θ : (mapsOver (𝟙 assocNerve) q (isOperadMap assocProj (q ≫ assocProj)) : SSet.{u}) ⟶
        (mapsOver cutReplacement q (replacementAlgebra (q ≫ assocProj)) : SSet.{u}),
      θ ≫ HASpec.WeaklyEnriched.mapsOverInclusion _ _ _ =
        HASpec.WeaklyEnriched.mapsOverInclusion _ _ _ ≫ (pre cutReplacement).app O ∧
      IsCategoricalEquivalence θ := by
  obtain ⟨α, hα, eα, _⟩ := provider.1 assocNerve O assocProj (q ≫ assocProj)
    assocOperad hq.1 (nerve Replaced) cutReplacement replacementFibration
    replacementWeak.1 replacementWeak.2
  obtain ⟨β, hβ, eβ, _⟩ := provider.1 assocNerve assocNerve assocProj assocProj
    assocOperad assocOperad (nerve Replaced) cutReplacement replacementFibration
    replacementWeak.1 replacementWeak.2
  have h₁ (F : assocNerve.{u} ⟶ O) (hF : isOperadMap assocProj (q ≫ assocProj) F) :
      isOperadMap assocProj assocProj (F ≫ q) := Operad.IsOperadMap.comp hF hq.2.1
  have h₂ (F : nerve Replaced.{u} ⟶ O) (hF : replacementAlgebra (q ≫ assocProj) F) :
      replacementAlgebra assocProj (F ≫ q) := by
    refine ⟨(Category.assoc _ _ _).trans hF.1, ?_⟩
    intro c N hc j e hs he hl
    rw [← Category.assoc]
    exact hq.2.1.2 (e ≫ F) (hF.2 c N hc j e hs he hl)
  have : InnerFibration assocProj.{u} :=
    (innerFibration_nerve_iff_quasicategory.{u,u} assocProj.{u}).2 inferInstance
  have compare := @Quasicategory.exists_categoricalEquivalences_mapsOverRestriction
    (nerve Replaced) assocNerve O assocNerve FinitePointed.nerve q assocProj (𝟙 assocNerve)
    _ _ _ hq.2.2 cutReplacement (isOperadMap assocProj (q ≫ assocProj)) (isOperadMap assocProj assocProj)
    (replacementAlgebra (q ≫ assocProj)) (replacementAlgebra assocProj)
    (by rw [Category.id_comp]; exact Operad.isClosedUnderIsomorphisms_operadMapProperty)
    (by rw [Category.comp_id]; infer_instance)
  obtain ⟨θ, hθ, eθ⟩ := compare h₁ h₂ (Operad.IsOperadMap.id assocProj)
    hα hβ (eα replacementUnary).categoricalEquivalences (eβ replacementUnary).categoricalEquivalences
  exact ⟨θ, hθ, IsCategoricalEquivalence.of_categoricalEquivalences θ eθ⟩

end HABook.AssociativeRestriction


open CategoryTheory HigherAlgebra HigherToposTheory Opposite SSet NerveSimplices
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched HABook
open HigherAlgebra.Quasicategory
open Ch04S08S04I001Helpers (AssocOperators)
open Ch04S08S04I010Helpers (deltaHom cutMapFun)
open scoped Simplicial

namespace HABook.AssociativeRestriction

private noncomputable abbrev P := labeledProjection.{u}

/-- Test all arrows over elementary projections in the replete replacement. -/
private def ProjectionTest {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
    (A : nerve Replaced.{u} ⟶ O) : Prop :=
  ∀ {a b : Replaced.{u}} (f : a ⟶ b) (j : ULift.{u} (Fin (P.obj a).arity)),
    Arrow.mk (P.map f) = Arrow.mk (FinitePointed.ρ (P.obj a) j) →
    IsCocartesianEdge p (edge f ≫ A)

private theorem isProjection_to_one {a b : Replaced.{u}} {f : a ⟶ b} {j}
    (hf : Arrow.mk (P.map f) = Arrow.mk (FinitePointed.ρ (P.obj a) j)) : b = oneCut := by
  apply labeledProjection_one
  exact congrArg Arrow.right hf

private theorem projectionTest_iff {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
    (A : nerve Replaced.{u} ⟶ O) (hA : A ≫ p = cutReplacement ≫ assocProj) :
    replacementAlgebra p A ↔ ProjectionTest p A := by
  constructor
  · intro h a b f j hf
    have hb := isProjection_to_one hf
    subst b
    obtain ⟨g, hg, hgLoc, _⟩ := labeledInertLift a j
    obtain ⟨k, _, hk⟩ := unique_labeledAdjacent a j
    have hfg := (hk f ((Arrow.mk_inj _ _).1 hf)).trans (hk g hg).symm
    rw [hfg]
    apply (h.2 (ComposableArrows.mk₀ a) (P.obj a) ?_ j (edge g) (edge_source g) ?_ ?_).2
    · rw [replacement_over, nerveMap_app_mk₀]
    · rw [replacement_over, edge_map, hg]; rfl
    · rwa [replacement_over]
  · intro h
    refine ⟨hA, ?_⟩
    intro c N _ j e _ hp _
    obtain ⟨a, b, f, rfl⟩ := edge_exists e
    rw [replacement_over] at hp
    have ha := arrow_eq_of_edge_eq ((edge_map P f).symm.trans hp)
    obtain rfl : N = P.obj a := (congrArg Arrow.left ha).symm
    refine ⟨⟨_, _, FinitePointed.ρ _ j, ?_, FinitePointed.isInert_ρ _ j⟩, h f j ha⟩
    rw [Category.assoc, hA, replacement_over]
    exact hp

/-- The Segal mapping-space criterion reduces an arbitrary inert arrow to the projections
out of its target. The criterion also applies when the target has arity zero. -/
private theorem map_inert_of_projections {O : SSet.{u}} [O.Quasicategory]
    {p : O ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad O p)
    {A : nerve Replaced.{u} ⟶ O} (hA : A ≫ p = nerveMap P) (h : ProjectionTest p A)
    {a b : Replaced.{u}} (f : a ⟶ b) (hf : FinitePointed.IsInert (P.map f)) :
    isInertEdge p (edge f ≫ A) := by
  have ne {x y : Replaced.{u}} (k : x ⟶ y) :
      SSet.yonedaEquiv.symm ((nerve.edgeMk k).map A).edge = edge k ≫ A :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  let e := (nerve.edgeMk f).map A
  have he : EdgeOver p e (P.map f) :=
    (Operad.symm_edge_comp_eq_nerveEdge_iff _ _).1 (by
      change SSet.yonedaEquiv.symm ((nerve.edgeMk f).map A).edge ≫ p = _
      rw [ne, Category.assoc, hA, edge_map]
      rfl)
  choose g hg _ _ using fun (j : ULift.{u} (Fin (P.obj b).arity)) ↦ labeledInertLift b j
  let σ (j : ULift.{u} (Fin (P.obj b).arity)) :=
    ((nerve.nonempty_compStruct_iff f (g j) (f ≫ g j)).2 rfl).some.map A
  have lifts (j : ULift.{u} (Fin (P.obj b).arity)) :
      IsCocartesianLift p ((nerve.edgeMk (g j)).map A) (FinitePointed.ρ (P.obj b) j) := by
    refine ⟨(Operad.symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_,
      (ne (g j)).symm ▸ h (g j) j (congrArg Arrow.mk (hg j))⟩
    rw [ne, Category.assoc, hA, edge_map, hg]
    rfl
  have he' : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) :=
    (Operad.isCocartesianEdge_iff_forall_ρ hp.1 hp.2.1 hf he lifts σ).2 fun j ↦ by
      obtain ⟨k, hk⟩ := Operad.exists_comp_ρ_eq hf j
      rw [ne]
      exact h (f ≫ g j) k (congrArg Arrow.mk (by rw [P.map_comp, hg]; exact hk))
  exact ⟨⟨_, _, _, (Category.assoc _ _ _).trans ((congrArg (edge f ≫ ·) hA).trans (edge_map P f)), hf⟩,
    (ne f) ▸ he'⟩

private theorem aInf_of_projectionTest {O : SSet.{u}} [O.Quasicategory]
    {p : O ⟶ FinitePointed.nerve.{u}} (hp : isInfinityOperad O p)
    {A : nerve Replaced.{u} ⟶ O} (hA : A ≫ p = nerveMap P) (h : ProjectionTest p A) :
    IsAInfAlgebra p (incl ≫ A) := by
  rintro e ⟨m, n, α, rfl, ha⟩
  rw [← Category.assoc]
  change isInertEdge p ((edge (AsSmall.up.map α.op) ≫
    nerveMap (replacementInclusion Ch04S08S04I010Helpers.cutFunctor)) ≫ A)
  rw [edge_map]
  apply map_inert_of_projections hp hA h
  have eq : P.map ((replacementInclusion Ch04S08S04I010Helpers.cutFunctor).map
      (AsSmall.up.map α.op)) = cutMapFun α := by
    change (𝟙 _ ≫ cutMapFun α) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  rw [eq, ← cutHom_toFinStar]
  exact isInertFinStar_cutHom α ha

private theorem adjacent_inert {n : ℕ} (j : Fin n) : isInertSimplexHom (adjacent j) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

/-- Use the source label to identify a replacement projection with the adjacent interval
in the original simplex category. The change of label is an isomorphism. -/
private theorem projectionTest_of_aInf {O : SSet.{u}} [O.Quasicategory]
    {p : O ⟶ FinitePointed.nerve.{u}} {A : nerve Replaced.{u} ⟶ O}
    (h : IsAInfAlgebra p (incl ≫ A)) : ProjectionTest p A := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory.{u,u} p).2 inferInstance
  intro a b f j hf
  have hb := isProjection_to_one hf
  subst b
  rcases a with ⟨v, T, l⟩
  obtain ⟨n, rfl⟩ : ∃ n, standardSimplex n = v := ⟨_, standardSimplex_eq v⟩
  change ULift.{u} (Fin T.base.arity) at j
  let l' : FinitePointed.obj.{u} n ≅ T.base := AssocOperators.projection.mapIso l
  let δ : ⦋1⦌ ⟶ ⦋n⦌ := deltaHom (show standardSimplex.{u} n ⟶ standardSimplex.{u} 1 from f)
  have hρ : l'.hom ≫ FinitePointed.ρ T.base j = cutMapFun δ := by
    have w : l'.inv ≫ cutMapFun δ = FinitePointed.ρ T.base j :=
      (labeledProjection_map_to_one f).symm.trans ((Arrow.mk_inj _ _).1 hf)
    exact (congrArg (l'.hom ≫ ·) w.symm).trans (Iso.hom_inv_id_assoc l' _)
  obtain ⟨k, hk⟩ := Operad.exists_comp_ρ_eq (FinitePointed.isInert_of_isIso l'.hom) j
  have ha : δ = adjacent k.down := eq_adjacent_of_cut_eq k.down δ (hρ.symm.trans hk)
  let α : standardSimplex.{u} n ⟶ standardSimplex.{u} 1 :=
    AsSmall.up.map (adjacent k.down).op
  let I := replacementInclusion Ch04S08S04I010Helpers.cutFunctor.{u}
  let a₀ := I.obj (standardSimplex n)
  let labelChange : (⟨standardSimplex n, T, l⟩ : Replaced.{u}) ≅ a₀ :=
    { hom := 𝟙 (standardSimplex n)
      inv := 𝟙 (standardSimplex n)
      hom_inv_id := Category.id_comp (𝟙 (standardSimplex.{u} n))
      inv_hom_id := Category.id_comp (𝟙 (standardSimplex.{u} n)) }
  let s := labelChange.hom
  have : IsIso s := labelChange.isIso_hom
  let g : a₀ ⟶ oneCut := I.map α
  have hsg : s ≫ g = f := by
    change (𝟙 _ ≫ α) = _
    rw [Category.id_comp]
    exact (congrArg (fun η : ⦋1⦌ ⟶ ⦋n⦌ ↦ (AsSmall.up.map η.op : standardSimplex.{u} n ⟶ standardSimplex.{u} 1)) ha).symm
  have hsInv := (nerveEdge_invStruct_iff s).2 inferInstance
  have : IsIso (HomotopyCategory.homMk ((nerve.edgeMk s).map A)) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 (hsInv.map (·.map A))
  have hc : IsCocartesianEdge p (edge g ≫ A) := by
    have he : isInertDeltaOpEdge (edge.{u,u} α) := ⟨1, n, adjacent k.down, rfl, adjacent_inert k.down⟩
    have hc := (h _ he).2
    rwa [← Category.assoc, edge_map] at hc
  let σ := ((nerve.nonempty_compStruct_iff s g f).2 hsg).some.map A
  have ne {x y : Replaced.{u}} (k : x ⟶ y) :
      SSet.yonedaEquiv.symm ((nerve.edgeMk k).map A).edge = edge k ≫ A :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [← ne f]
  exact (isCocartesianEdge_iff_of_compStruct σ
    (isCocartesianEdge_of_isIso_homMk p ((nerve.edgeMk s).map A))).1 ((ne g).symm ▸ hc)

end HABook.AssociativeRestriction


open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet MonoidalClosed
open HigherAlgebra.Quasicategory
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration
  isCategoricalFibration_iff_categoricalFibrations)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

namespace HABook.AssociativeRestriction

private theorem aInf_of_equivalent {O : SSet.{u}} [O.Quasicategory] (q : O ⟶ assocNerve.{u})
    (hq : IsOperadFibration assocProj q)
    {F G : (overMappingSpace (Over.mk cutMap.{u}) (Over.mk q)).HomotopyCategory} (J : F ≅ G)
    (h : IsAInfAlgebra (q ≫ assocProj) (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left) :
    IsAInfAlgebra (q ≫ assocProj) (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv G)).left := by
  have : InnerFibration (Over.mk q).hom := IsCategoricalFibration.innerFibration hq.2.2
  have : (Over.mk q).left.Quasicategory := ‹O.Quasicategory›
  have : (overMappingSpace (Over.mk cutMap.{u}) (Over.mk q)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : InnerFibration (q ≫ assocProj) := (innerFibration_nerve_iff_quasicategory.{u,u} _).2 inferInstance
  obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv F)
    (G := HomotopyCategory.objEquiv G) J
  let f := overMappingSpaceVertexEquiv (Over.mk cutMap.{u}) (Over.mk q) (HomotopyCategory.objEquiv F)
  let g := overMappingSpaceVertexEquiv (Over.mk cutMap.{u}) (Over.mk q) (HomotopyCategory.objEquiv G)
  intro e he
  have hf : f.left ≫ q = cutMap := Over.w f
  have hg : g.left ≫ q = cutMap := Over.w g
  have hw : (e ≫ g.left) ≫ q ≫ assocProj = (e ≫ f.left) ≫ q ≫ assocProj := by
    rw [← Category.assoc (e ≫ g.left) q, Category.assoc e g.left q, hg,
      ← Category.assoc (e ≫ f.left) q, Category.assoc e f.left q, hf]
  exact ⟨hw.symm ▸ (h e he).1,
    (isCocartesianEdge_comp_iff_of_homotopy (q := q ≫ assocProj) H hH e).1 (h e he).2⟩

private theorem restrictReplacement {O : SSet.{u}} [O.Quasicategory] (q : O ⟶ assocNerve.{u})
    (hq : IsOperadFibration assocProj q)
    (ei : IsCategoricalEquivalence (sectionSpaceRestrictTo q incl incl_comp)) :
    ∃ θ : (mapsOver cutReplacement q (replacementAlgebra (q ≫ assocProj)) : SSet.{u}) ⟶
        (mapsOver cutMap q (IsAInfAlgebra (q ≫ assocProj)) : SSet.{u}),
      θ ≫ HASpec.WeaklyEnriched.mapsOverInclusion _ _ _ =
        HASpec.WeaklyEnriched.mapsOverInclusion _ _ _ ≫ (pre incl).app O ∧
      IsCategoricalEquivalence θ := by
  let V := overMappingSpace (Over.mk cutReplacement.{u}) (Over.mk q)
  let W := overMappingSpace (Over.mk cutMap.{u}) (Over.mk q)
  let P : ObjectProperty V.HomotopyCategory := fun F ↦ replacementAlgebra (q ≫ assocProj)
    (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left
  let R : ObjectProperty W.HomotopyCategory := fun F ↦ IsAInfAlgebra (q ≫ assocProj)
    (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left
  let r : V ⟶ W := sectionSpaceRestrictTo q incl incl_comp
  have hr := sectionSpaceRestrictTo_fst q incl.{u} incl_comp
  have h (x : V _⦋0⦌) : P (HomotopyCategory.mk x) ↔ R (HomotopyCategory.mk (r.app (op ⦋0⦌) x)) := by
    let F := overMappingSpaceVertexEquiv (Over.mk cutReplacement.{u}) (Over.mk q) x
    have hw : (overMappingSpaceVertexEquiv (Over.mk cutMap.{u}) (Over.mk q)
        (r.app (op ⦋0⦌) x)).left = incl ≫ F.left := by
      rw [overMappingSpaceVertexEquiv_left, overMappingSpaceVertexEquiv_left, Equiv.symm_apply_eq,
        ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply, ← ConcreteCategory.comp_apply,
        ← NatTrans.comp_app, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hr]
    change replacementAlgebra (q ≫ assocProj) F.left ↔ IsAInfAlgebra (q ≫ assocProj)
      (overMappingSpaceVertexEquiv (Over.mk cutMap.{u}) (Over.mk q) (r.app (op ⦋0⦌) x)).left
    rw [hw]
    have hF : F.left ≫ q = cutReplacement := Over.w F
    have hF' : F.left ≫ q ≫ assocProj = cutReplacement ≫ assocProj :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ assocProj) hF)
    exact (projectionTest_iff _ _ hF').trans
      ⟨aInf_of_projectionTest hq.1 (hF'.trans replacement_over), projectionTest_of_aInf⟩
  have : InnerFibration (Over.mk q).hom := IsCategoricalFibration.innerFibration hq.2.2
  have : V.Quasicategory := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : W.Quasicategory := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let hsub := AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff
    P R r ei.categoricalEquivalences h fun ⟨i⟩ ↦
      ⟨aInf_of_equivalent q hq i, aInf_of_equivalent q hq i.symm⟩
  let θ : (fullSubcategory V P : SSet.{u}) ⟶ (fullSubcategory W R : SSet.{u}) :=
    Subcomplex.lift ((fullSubcategory V P).ι ≫ r)
      (range_le_fullSubcategory_of_vertices R _ fun x ↦ (h x.val).1 (prop_fullSubcategory x))
  refine ⟨θ, ?_, IsCategoricalEquivalence.of_categoricalEquivalences θ hsub⟩
  change θ ≫ (fullSubcategory W R).ι ≫ pullback.fst _ _ = _
  rw [← Category.assoc, Subcomplex.lift_ι]
  exact (Category.assoc _ _ _).trans ((congrArg ((fullSubcategory V P).ι ≫ ·) hr).trans
    (Category.assoc _ _ _).symm)

end HABook.AssociativeRestriction

open HABook.AssociativeRestriction in
/-- Higher Algebra, Proposition 4.1.3.19. Restriction along Cut identifies operadic sections
with the sections preserving inert edges of the planar operad. -/
public theorem HABook.algebrasAInfinityComparison : HASpec.algebrasAInfinityComparison.{u} := by
  intro O hO q hq
  obtain ⟨r, hr, er⟩ := relativeReplacement HABook.weakApproximationAlgebraEquivalence q hq
  have ei := isCategoricalEquivalence_sectionSpaceRestrictTo
    ((isCategoricalFibration_iff_categoricalFibrations _).1 hq.2.2) incl_comp
    (HABook.replacementInclusion_nerveEquivalence _)
  obtain ⟨t, ht, et⟩ := restrictReplacement q hq ei
  refine ⟨r ≫ t, ?_, er.comp et⟩
  rw [Category.assoc, ht, ← Category.assoc, hr, Category.assoc, ← NatTrans.comp_app,
    ← pre_map, incl_comp]
