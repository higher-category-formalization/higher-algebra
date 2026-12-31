module

public import HASpec.Ch07.S01.S01.I004
import HigherAlgebra.Module.LimitClosedModules
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Quasicategory.NerveCommaObject

import HigherAlgebra.Stable.LimitClosed
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Operad.AlgebraLimits.Restriction
import HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.ToposSpaceTensoring
import HigherAlgebra.Module.LeftModuleReflection

/-!
# Stability of left modules

Use HA 4.2.3.4 for the limit closed subcategory of stable categories and exact functors.
The reviewed formulation uses a different presentation of the operators. Compare
the two presentations over finite pointed sets, then identify their algebras, actions
and the fibers of restriction before applying the general result.
-/

universe u

section

open CategoryTheory HigherAlgebra Opposite SSet
open HigherAlgebra.Quasicategory (exists_nerve_iso_fullSubcategory nerveImage
  nerveEdge_comp_nerveMap)
open HigherToposTheory (fullSubcategory nerveEdge)
open scoped Simplicial


namespace HABook.StableOperators

open LeftModuleOperators

noncomputable section

/-! ### The two descriptions of the left module operators

The statement uses a single relation on the inputs. Its restriction to any non-basepoint
fiber is the corresponding linear order in the library. The union of those orders recovers
the original relation. -/

private def LMObj : Type u := Σ N : FinitePointed.{u}, ULift.{u} (Fin N.arity) → Prop

private abbrev Pair (A B : LMObj.{u}) :=
  (A.1 ⟶ B.1) × (ULift.{u} (Fin A.1.arity) → ULift.{u} (Fin A.1.arity) → Prop)

private def Valid {A B : LMObj.{u}} (f : Pair A B) : Prop :=
  FinitePointed.IsFiberwiseOrder f.1 f.2 ∧
  (∀ a, A.2 a → ∀ j, f.1.toFun (some a) = some j → B.2 j) ∧
  ∀ j, B.2 j →
    (∃! a, f.1.toFun (some a) = some j ∧ A.2 a) ∧
    ∀ a b, f.1.toFun (some a) = some j → f.1.toFun (some b) = some j → A.2 b → f.2 a b

private abbrev LMHom (A B : LMObj.{u}) := { f : Pair A B // Valid (A := A) (B := B) f }

private def obj (A : LMObj.{u}) : LeftModuleOperators.{u} := withColors A.1 {i | A.2 i}

variable {A B C : LMObj.{u}}

private def pairOf (f : obj A ⟶ obj B) : Pair A B :=
  (f.1.1, FiberOrderedOperators.Hom.rel f.1)

private theorem valid_pairOf (f : obj A ⟶ obj B) : Valid (pairOf f) := by
  obtain ⟨h, h'⟩ := (isOperation_iff f.1).1 f.2
  refine ⟨FiberOrderedOperators.Hom.isFiberwiseOrder_rel f.1, h, fun j hj ↦ ?_⟩
  obtain ⟨i, hi, hij, hu, hm⟩ := h' j hj
  refine ⟨⟨i, ⟨hij, hi⟩, fun x hx ↦ hu _ hx.2 hx.1⟩, fun a b ha hb h ↦ ?_⟩
  obtain rfl := hu b h hb
  exact hm a ha

private def asOperator (f : LMHom A B) : obj A ⟶ obj B := by
  let t : (obj A).1 ⟶ (obj B).1 :=
    FiberOrderedOperators.Hom.ofRel f.1.1 f.1.2 f.2.1
  refine ⟨t, (isOperation_iff t).2 ⟨f.2.2.1, fun j hj ↦ ?_⟩⟩
  obtain ⟨⟨i, ⟨hij, hi⟩, hu⟩, hm⟩ := f.2.2.2 j hj
  exact ⟨i, hi, hij, fun x hx hxj ↦ hu x ⟨hxj, hx⟩, fun a ha ↦
    (FiberOrderedOperators.Hom.rel_ofRel (S := (obj A).1) (T := (obj B).1) f.2.1 a i).2
      (hm a i ha hij hi)⟩

private theorem pairOf_asOperator (f : LMHom A B) : pairOf (asOperator f) = f.1 :=
  Prod.ext rfl (funext fun a ↦ funext fun b ↦
    propext (FiberOrderedOperators.Hom.rel_ofRel (S := (obj A).1) (T := (obj B).1) f.2.1 a b))

private theorem asOperator_injective :
    Function.Injective (asOperator : LMHom A B → (obj A ⟶ obj B)) := by
  intro f g h
  exact Subtype.ext ((pairOf_asOperator f).symm.trans
    ((congrArg pairOf h).trans (pairOf_asOperator g)))

private theorem pairOf_injective :
    Function.Injective (pairOf : (obj A ⟶ obj B) → Pair A B) :=
  fun _ _ h ↦ Subtype.ext (FiberOrderedOperators.Hom.toAssociative_injective (Subtype.ext h))

private def idPair (A : LMObj.{u}) : Pair A A := (𝟙 A.1, fun a b ↦ a = b)

private def compPair (f : Pair A B) (g : Pair B C) : Pair A C :=
  (f.1 ≫ g.1, fun a b ↦ ∃ i j, f.1.toFun (some a) = some i ∧
    f.1.toFun (some b) = some j ∧ g.2 i j ∧ (i = j → f.2 a b))

private theorem pairOf_id (A : LMObj.{u}) : pairOf (𝟙 (obj A)) = idPair A :=
  congrArg Subtype.val (FiberOrderedOperators.toAssociative_id (obj A).1)

private theorem pairOf_comp (f : LMHom A B) (g : LMHom B C) :
    pairOf (asOperator f ≫ asOperator g) = compPair f.1 g.1 := by
  have h : pairOf (asOperator f ≫ asOperator g) =
      compPair (pairOf (asOperator f)) (pairOf (asOperator g)) :=
    congrArg Subtype.val
      (FiberOrderedOperators.toAssociative_comp (asOperator f).1 (asOperator g).1)
  rwa [pairOf_asOperator, pairOf_asOperator] at h

private def lmId (A : LMObj.{u}) : LMHom A A :=
  ⟨idPair A, (pairOf_id A) ▸ valid_pairOf (𝟙 (obj A))⟩

private def lmComp (f : LMHom A B) (g : LMHom B C) : LMHom A C :=
  ⟨compPair f.1 g.1, (pairOf_comp f g) ▸ valid_pairOf (asOperator f ≫ asOperator g)⟩

private theorem asOperator_id (A : LMObj.{u}) : asOperator (lmId A) = 𝟙 (obj A) :=
  pairOf_injective ((pairOf_asOperator _).trans (pairOf_id A).symm)

private theorem asOperator_comp (f : LMHom A B) (g : LMHom B C) :
    asOperator (lmComp f g) = asOperator f ≫ asOperator g :=
  pairOf_injective ((pairOf_asOperator _).trans (pairOf_comp f g).symm)

private instance : SmallCategory LMObj.{u} where
  Hom := LMHom
  id := lmId
  comp := lmComp
  id_comp f := asOperator_injective (by rw [asOperator_comp, asOperator_id, Category.id_comp])
  comp_id f := asOperator_injective (by rw [asOperator_comp, asOperator_id, Category.comp_id])
  assoc f g h := asOperator_injective (by simp only [asOperator_comp, Category.assoc])

private def lmProj : LMObj.{u} ⥤ FinitePointed.{u} where
  obj A := A.1
  map f := f.1.1

private abbrev LMNerve : SSet.{u} := nerve LMObj.{u}
private def lmMap : LMNerve.{u} ⟶ FinitePointed.nerve.{u} := nerveMap lmProj

private def comparison : LMObj.{u} ⥤ LeftModuleOperators.{u} where
  obj := obj
  map := asOperator
  map_id := asOperator_id
  map_comp := asOperator_comp

private instance : comparison.{u}.Faithful where
  map_injective h := asOperator_injective h

private instance : comparison.{u}.Full where
  map_surjective f := ⟨⟨pairOf f, valid_pairOf f⟩, pairOf_injective (pairOf_asOperator _)⟩

private theorem bijective_obj : Function.Bijective comparison.{u}.obj := by
  let inv : LeftModuleOperators.{u} → LMObj.{u} :=
    fun x ↦ ⟨FinitePointed.obj x.1.down, fun i ↦ i ∈ x.2⟩
  exact ⟨Function.LeftInverse.injective (g := inv) (fun _ ↦ rfl),
    fun x ↦ ⟨inv x, rfl⟩⟩

private def lmIso : LMNerve.{u} ≅ nerve LeftModuleOperators.{u} :=
  have := Nerve.isIso_nerveMap comparison.{u} bijective_obj
  asIso (nerveMap comparison)

private theorem lmIso_comp : lmIso.{u}.hom ≫ leftModuleOperad = lmMap := rfl

private def objA : LMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ False⟩
private def objM : LMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ True⟩
private def objAM : LMObj.{u} := ⟨FinitePointed.obj 2, fun i ↦ i.down = 1⟩

private theorem objAM_eq : comparison.{u}.obj objAM = actionObject := by
  apply congrArg (fun S : Set (ULift.{u} (Fin 2)) ↦ (⟨⟨2⟩, S⟩ : LeftModuleOperators.{u}))
  exact Set.ext fun i ↦ ⟨fun h ↦ ULift.ext h, fun h ↦ congrArg ULift.down h⟩

private theorem lmIso_a : lmIso.{u}.hom.app (op ⦋0⦌) (ComposableArrows.mk₀ objA) =
    ComposableArrows.mk₀ algebraColor := ComposableArrows.ext₀ rfl

private theorem lmIso_m : lmIso.{u}.hom.app (op ⦋0⦌) (ComposableArrows.mk₀ objM) =
    ComposableArrows.mk₀ moduleColor := ComposableArrows.ext₀ rfl

private theorem lmIso_am : lmIso.{u}.hom.app (op ⦋0⦌) (ComposableArrows.mk₀ objAM) =
    ComposableArrows.mk₀ actionObject := ComposableArrows.ext₀ objAM_eq

/-! ### The full associative suboperad -/

private def AssocNerve : LMNerve.{u}.Subcomplex :=
  fullSubcategory LMNerve fun x ↦ ∀ i, ¬ ((HomotopyCategory.objEquiv x).obj 0).2 i

private def vertexAInAssoc : (AssocNerve.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ objA, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2
    fun _ ↦ id⟩

private def incObj (n : FiberOrderedOperators.{u}) : LMObj.{u} :=
  ⟨FinitePointed.obj n.down, fun _ ↦ False⟩

private def incMap {n m : FiberOrderedOperators.{u}} (f : n ⟶ m) : incObj n ⟶ incObj m :=
  comparison.preimage (ofAssociative.map f)

private theorem map_incMap {n m : FiberOrderedOperators.{u}} (f : n ⟶ m) :
    comparison.map (incMap f) = ofAssociative.map f :=
  comparison.map_preimage (X := incObj n) (Y := incObj m) _

private def inclusion : FiberOrderedOperators.{u} ⥤ LMObj.{u} where
  obj := incObj
  map := incMap
  map_id n := comparison.map_injective ((map_incMap _).trans
    ((ofAssociative.map_id _).trans (comparison.map_id (incObj n)).symm))
  map_comp f g := comparison.map_injective (by
    rw [map_incMap, ofAssociative.map_comp, comparison.map_comp, map_incMap, map_incMap]
    rfl)

private theorem inclusion_comp : inclusion.{u} ⋙ comparison = ofAssociative :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
    (map_incMap f).trans ((Category.id_comp _).symm.trans
      (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

private instance : inclusion.{u}.Full := by
  have : (inclusion.{u} ⋙ comparison).Full := inclusion_comp ▸ inferInstance
  exact Functor.Full.of_comp_faithful inclusion comparison

private instance : inclusion.{u}.Faithful := by
  have : (inclusion.{u} ⋙ comparison).Faithful := inclusion_comp ▸ inferInstance
  exact Functor.Faithful.of_comp inclusion comparison

private theorem inclusion_image :
    fullSubcategory LMNerve.{u} (nerveImage inclusion) = AssocNerve := by
  unfold AssocNerve
  congr 1
  funext x
  apply propext
  constructor
  · rintro ⟨n, hn⟩
    rw [hn]
    exact fun _ ↦ id
  · intro h
    let A := (HomotopyCategory.objEquiv x).obj 0
    refine ⟨⟨A.1.arity⟩, ComposableArrows.ext₀ ?_⟩
    exact congrArg (fun p ↦ (⟨A.1, p⟩ : LMObj)) (funext fun i ↦ propext (iff_false_intro (h i)))

private theorem exists_assocIso : ∃ i : (AssocNerve.{u} : SSet.{u}) ≅ nerve FiberOrderedOperators,
    i.hom ≫ associativeInclusion = AssocNerve.ι ≫ lmIso.hom := by
  obtain ⟨j, hj⟩ := exists_nerve_iso_fullSubcategory inclusion.{u}
    (fun _ _ h ↦ congrArg (fun A : LMObj ↦ (⟨A.1.arity⟩ : FiberOrderedOperators)) h)
  let k := j ≪≫ Subcomplex.eqToIso inclusion_image
  have hk : k.hom ≫ AssocNerve.ι = nerveMap inclusion := by
    dsimp only [k, Iso.trans_hom]
    rw [Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, hj]
  refine ⟨k.symm, (Iso.inv_comp_eq k).2 ?_⟩
  rw [← Category.assoc, hk]
  change nerveMap ofAssociative = nerveMap (inclusion ⋙ comparison)
  rw [inclusion_comp]

private def assocIso : (AssocNerve.{u} : SSet.{u}) ≅ nerve FiberOrderedOperators :=
  exists_assocIso.choose

private theorem assocIso_comp :
    assocIso.{u}.hom ≫ associativeInclusion = AssocNerve.ι ≫ lmIso.hom :=
  exists_assocIso.choose_spec

private theorem assocIso_vertex : assocIso.{u}.hom.app (op ⦋0⦌) vertexAInAssoc =
    ComposableArrows.mk₀ ⟨1⟩ := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app assocIso_comp (op ⦋0⦌)) vertexAInAssoc
  exact ComposableArrows.ext₀ (congrArg
    (fun y : ComposableArrows LeftModuleOperators 0 ↦ (y.obj 0).1) h)

/-! ### The action and its two projections -/

private def actionLeg {Y : LMObj.{u}} (f : objAM ⟶ Y) : actionObject ⟶ comparison.obj Y :=
  eqToHom objAM_eq.symm ≫ comparison.map f

private theorem actionLeg_map {Y : LMObj.{u}} (f : objAM ⟶ Y) :
    projection.map (actionLeg f) = lmProj.map f := by
  rw [actionLeg, Functor.map_comp, eqToHom_map]
  exact Category.id_comp _

private theorem actionLeg_edge {Y : LMObj.{u}} (f : objAM ⟶ Y) :
    nerveEdge f ≫ lmIso.hom = SSet.yonedaEquiv.symm (operatorEdge (actionLeg f)).edge := by
  refine (nerveEdge_comp_nerveMap comparison f).trans ?_
  exact congrArg SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁_eqToHom_comp objAM_eq.symm (comparison.map f)).symm

private theorem lmIso_action (f : objAM.{u} ⟶ objA) (g a : objAM.{u} ⟶ objM)
    (hf : lmProj.map f = FinitePointed.ρ (FinitePointed.obj 2) first)
    (hg : lmProj.map g = FinitePointed.ρ (FinitePointed.obj 2) second)
    (ha : ∀ i, (lmProj.map a).toFun (some i) = some point) :
    ∃ (l : actionObject.{u} ⟶ algebraColor) (r act : actionObject.{u} ⟶ moduleColor),
      IsActionDiagram l r act ∧
      nerveEdge f ≫ lmIso.hom = SSet.yonedaEquiv.symm (operatorEdge l).edge ∧
      nerveEdge g ≫ lmIso.hom = SSet.yonedaEquiv.symm (operatorEdge r).edge ∧
      nerveEdge a ≫ lmIso.hom = SSet.yonedaEquiv.symm (operatorEdge act).edge := by
  refine ⟨actionLeg f, actionLeg g, actionLeg a, ?_, actionLeg_edge f, actionLeg_edge g,
    actionLeg_edge a⟩
  constructor
  · erw [actionLeg_map f, hf]
    rfl
  · erw [actionLeg_map f, hf]
    rfl
  · erw [actionLeg_map g, hg]
    rfl
  · erw [actionLeg_map g, hg]
    rfl
  · erw [actionLeg_map a]
    exact ha

end

end HABook.StableOperators

end

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory HigherAlgebra.Stable
open HigherAlgebra.LeftModuleOperators
open HigherToposTheory (AreHomotopic IsCocartesianFibration IsCocartesianEdge
  evalAtVertex IsPullbackSquare IsPushoutSquare nerveEdge)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial


namespace HABook.LeftModulesProof

open HigherToposTheory (overMappingSpaceVertexEquiv)

section

open CartesianMonoidalCategory
open HigherAlgebra.Limits (transpose_pre)
open HigherToposTheory.ColimitPreservingBifunctors (sliceRight)

private theorem operadMapOfIso
    {O O' P P' : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {r' : O' ⟶ FinitePointed.nerve.{u}} {i : P ⟶ O} {i' : P' ⟶ O'}
    (a : P ≅ P') (h : a.hom ≫ i' ≫ r' = i ≫ r) :
    IsOperadMap (i ≫ r) (i' ≫ r') a.hom := by
  have sq : IsPullback a.inv (i' ≫ r') (i ≫ r) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [← h, Iso.inv_hom_id_assoc, Category.comp_id]⟩
  refine ⟨h, fun e he ↦ ⟨?_, HigherToposTheory.isCocartesianEdge_of_isPullback sq _ ?_⟩⟩
  · rw [Category.assoc, h]
    exact he.1
  · rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact he.2

private theorem relativePrecomp
    {O O' P P' X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {r' : O' ⟶ FinitePointed.nerve.{u}} {i : P ⟶ O} {i' : P' ⟶ O'}
    {p : X ⟶ O} {p' : X ⟶ O'}
    (e : O ≅ O') (a : P ≅ P')
    (hr : e.hom ≫ r' = r) (hi : a.hom ≫ i' = i ≫ e.hom) (hp : p ≫ e.hom = p') :
    ∃ f : (relativeAlgebraSubcomplex r i p : SSet.{u}) ⟶
      (relativeAlgebraSubcomplex r' i' p' : SSet.{u}),
      f ≫ relativeAlgebraInclusion r' i' p' = relativeAlgebraInclusion r i p ≫ (pre a.inv).app X := by
  have ha : a.inv ≫ i ≫ e.hom = i' := by rw [← hi, Iso.inv_hom_id_assoc]
  have hmap : IsOperadMap (i' ≫ r') (i ≫ r) a.inv := by
    refine operadMapOfIso a.symm ?_
    rw [← hr, ← Category.assoc i, ← Category.assoc, Iso.symm_hom, ha]
  obtain ⟨G, hG, hG', hG''⟩ := exists_transpose_eq_relativeAlgebra
    (𝟙 (relativeAlgebraSubcomplex r i p : SSet.{u}))
  obtain ⟨f, hf⟩ := exists_relativeAlgebra_of_family (r := r') (i := i') (p := p') (_ ◁ a.inv ≫ G)
    (by rw [← hp, Category.assoc, ← Category.assoc G, hG', Category.assoc,
      whiskerLeft_snd_assoc, ha]) fun t ↦ by
      have ht := hmap.comp (hG'' t)
      rw [← hp, Category.assoc p, hr, sliceRight, lift_whiskerLeft_assoc, Category.id_comp]
      rw [sliceRight, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id] at ht
      exact ht
  refine ⟨f, ?_⟩
  rw [hf, ← transpose_pre, hG, Category.id_comp]

private theorem exists_relativeIso
    {O O' P P' X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {r' : O' ⟶ FinitePointed.nerve.{u}} {i : P ⟶ O} {i' : P' ⟶ O'}
    {p : X ⟶ O} {p' : X ⟶ O'}
    (e : O ≅ O') (a : P ≅ P')
    (hr : e.hom ≫ r' = r) (hi : a.hom ≫ i' = i ≫ e.hom) (hp : p ≫ e.hom = p') :
    ∃ E : (relativeAlgebraSubcomplex r i p : SSet.{u}) ≅
      (relativeAlgebraSubcomplex r' i' p' : SSet.{u}),
      E.hom ≫ relativeAlgebraInclusion r' i' p' =
        relativeAlgebraInclusion r i p ≫ (pre a.inv).app X := by
  obtain ⟨f, hf⟩ := relativePrecomp e a hr hi hp
  obtain ⟨g, hg⟩ := relativePrecomp (r := r') (r' := r) (i := i') (i' := i)
    (p := p') (p' := p) e.symm a.symm (by rw [← hr, Iso.symm_hom, Iso.inv_hom_id_assoc])
    (by rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, reassoc_of% hi, Iso.hom_inv_id,
        Category.comp_id]) (by rw [← hp, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · rw [← cancel_mono (relativeAlgebraInclusion r i p), Category.assoc, hg, reassoc_of% hf,
      ← NatTrans.comp_app, ← pre_map, Iso.symm_inv, Iso.hom_inv_id, pre_id, Category.id_comp]
    exact Category.comp_id _
  · rw [← cancel_mono (relativeAlgebraInclusion r' i' p'), Category.assoc, hf, reassoc_of% hg,
      ← NatTrans.comp_app, ← pre_map, Iso.symm_inv, Iso.inv_hom_id, pre_id, Category.id_comp]
    exact Category.comp_id _

private theorem relativeIso_restrict
    {O O' P P' X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {r' : O' ⟶ FinitePointed.nerve.{u}} {i : P ⟶ O} {i' : P' ⟶ O'}
    {p : X ⟶ O} {p' : X ⟶ O'}
    (e : O ≅ O') (a : P ≅ P')
    (hi : a.hom ≫ i' = i ≫ e.hom)
    {E : (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}) ≅
      (relativeAlgebraSubcomplex r' (𝟙 O') p' : SSet.{u})}
    {B : (relativeAlgebraSubcomplex r i p : SSet.{u}) ≅
      (relativeAlgebraSubcomplex r' i' p' : SSet.{u})}
    (hE : E.hom ≫ relativeAlgebraInclusion r' (𝟙 O') p' =
      relativeAlgebraInclusion r (𝟙 O) p ≫ (pre e.inv).app X)
    (hB : B.hom ≫ relativeAlgebraInclusion r' i' p' =
      relativeAlgebraInclusion r i p ≫ (pre a.inv).app X)
    {θ : (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}) ⟶ (relativeAlgebraSubcomplex r i p : SSet.{u})}
    {θ' : (relativeAlgebraSubcomplex r' (𝟙 O') p' : SSet.{u}) ⟶
      (relativeAlgebraSubcomplex r' i' p' : SSet.{u})}
    (hθ : θ ≫ relativeAlgebraInclusion r i p = relativeAlgebraInclusion r (𝟙 O) p ≫ (pre i).app X)
    (hθ' : θ' ≫ relativeAlgebraInclusion r' i' p' =
      relativeAlgebraInclusion r' (𝟙 O') p' ≫ (pre i').app X) :
    θ ≫ B.hom = E.hom ≫ θ' := by
  have h : a.inv ≫ i = i' ≫ e.inv := by
    rw [Iso.inv_comp_eq, reassoc_of% hi, Iso.hom_inv_id, Category.comp_id]
  rw [← cancel_mono (relativeAlgebraInclusion r' i' p'), Category.assoc, hB, reassoc_of% hθ,
    Category.assoc, hθ', reassoc_of% hE, ← NatTrans.comp_app, ← NatTrans.comp_app,
    ← pre_map, ← pre_map, h]

private theorem relativeIso_eval
    {O O' P P' X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {r' : O' ⟶ FinitePointed.nerve.{u}} {i : P ⟶ O} {i' : P' ⟶ O'}
    {p : X ⟶ O} {p' : X ⟶ O'}
    (a : P ≅ P')
    {E : (relativeAlgebraSubcomplex r i p : SSet.{u}) ≅
      (relativeAlgebraSubcomplex r' i' p' : SSet.{u})}
    (hE : E.hom ≫ relativeAlgebraInclusion r' i' p' =
      relativeAlgebraInclusion r i p ≫ (pre a.inv).app X)
    {x : P _⦋0⦌} {x' : P' _⦋0⦌} (hx : a.hom.app (op ⦋0⦌) x = x') :
    E.hom ≫ relativeAlgebraInclusion r' i' p' ≫ evalAtVertex x' X =
      relativeAlgebraInclusion r i p ≫ evalAtVertex x X := by
  subst x'
  rw [reassoc_of% hE, HigherToposTheory.ToposSpaceTensoring.pre_comp_evalAtVertex,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id]
  rfl

private theorem relativeAlgebra_eval_vertex
    {O P X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {i : P ⟶ O} {p : X ⟶ O}
    (R : (relativeAlgebraSubcomplex r i p : SSet.{u}) _⦋0⦌)
    (x : P _⦋0⦌) :
    (relativeAlgebraInclusion r i p ≫ evalAtVertex x X).app (op ⦋0⦌) R =
      (overMappingSpaceVertexEquiv (Over.mk i) (Over.mk p) R.val).left.app (op ⦋0⦌) x := by
  have h := Quasicategory.functionSpaceVertexEquiv_symm_mapsOverInclusion R
  rw [Equiv.symm_apply_eq] at h
  change (evalAtVertex x X).app _ ((relativeAlgebraInclusion r i p).app _ R) = _
  rw [show (relativeAlgebraInclusion r i p).app _ R = _ from h,
    HigherToposTheory.evalAtVertex_functionSpaceVertexEquiv]

end


-- Restriction and evaluation commute with the presentation change. The induced
-- isomorphism on the fiber over R therefore commutes with the forgetful maps.
private theorem compareModuleFiber
    {O P X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {i : P ⟶ O}
    {p : X ⟶ O} {q : X ⟶ nerve LeftModuleOperators.{u}}
    (e : O ≅ nerve LeftModuleOperators.{u}) (a : P ≅ nerve FiberOrderedOperators.{u})
    (hr : e.hom ≫ leftModuleOperad = r)
    (hi : a.hom ≫ associativeInclusion = i ≫ e.hom) (hp : p ≫ e.hom = q)
    {m z : O _⦋0⦌} {x : P _⦋0⦌}
    (hm : e.hom.app (op ⦋0⦌) m = moduleVertex)
    (hx : a.hom.app (op ⦋0⦌) x = (ComposableArrows.mk₀ ⟨1⟩ : (nerve FiberOrderedOperators.{u}) _⦋0⦌))
    (d : strictFiber p m ≅ ModuleFiber q)
    (dA : strictFiber p z ≅ strictFiber q (ComposableArrows.mk₀ algebraColor))
    (hd : d.hom ≫ pullback.fst q _ = pullback.fst p _)
    (hdA : dA.hom ≫ pullback.fst q _ = pullback.fst p _)
    (θ : (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}) ⟶
      (relativeAlgebraSubcomplex r i p : SSet.{u}))
    (evM : (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}) ⟶ strictFiber p m)
    (hθ : θ ≫ relativeAlgebraInclusion r i p =
      relativeAlgebraInclusion r (𝟙 O) p ≫ (pre i).app X)
    (hevM : evM ≫ pullback.fst p _ =
      relativeAlgebraInclusion r (𝟙 O) p ≫ evalAtVertex m X)
    (R : (relativeAlgebraSubcomplex r i p : SSet.{u}) _⦋0⦌) (cR : (strictFiber p z) _⦋0⦌)
    (hc : (pullback.fst p _).app (op ⦋0⦌) cR =
      (overMappingSpaceVertexEquiv (Over.mk i) (Over.mk p) R.val).left.app (op ⦋0⦌) x) :
    ∃ R' : (LeftModuleAlgebras q) _⦋0⦌,
      (pullback.fst q _).app (op ⦋0⦌) (dA.hom.app (op ⦋0⦌) cR) =
        (relativeAlgebraInclusion leftModuleOperad associativeInclusion q ≫ evalAtVertex
          (ComposableArrows.mk₀ ⟨1⟩ : (nerve FiberOrderedOperators.{u}) _⦋0⦌) X).app (op ⦋0⦌) R' ∧
      ∃ j : strictFiber θ R ≅ LeftModulesOver q R',
        (pullback.fst θ _ ≫ evM) ≫ d.hom = j.hom ≫ underlyingModuleOver q R' := by
  obtain ⟨E, hE⟩ := exists_relativeIso (i := 𝟙 O) (i' := 𝟙 _) e e hr (by simp) hp
  obtain ⟨B, hB⟩ := exists_relativeIso e a hr hi hp
  have sq : IsPullback E.hom θ (forgetModule q) B.hom :=
    IsPullback.of_horiz_isIso ⟨(relativeIso_restrict e a hi hE hB hθ
      (forgetModule_comp_inclusion q)).symm⟩
  let R' : (LeftModuleAlgebras q) _⦋0⦌ := B.hom.app (op ⦋0⦌) R
  obtain ⟨j, hj⟩ := exists_fiber_iso_of_isPullback sq (x := R) (s := R') rfl
  refine ⟨R', ?_, j, ?_⟩
  · unfold R'
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hdA, hc,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, relativeIso_eval a hB hx,
      relativeAlgebra_eval_vertex]
  · have hm' : evM ≫ d.hom = E.hom ≫ underlyingModule q := by
      apply pullback.hom_ext
      · rw [Category.assoc, hd, hevM, Category.assoc, underlyingModule_fst,
          relativeIso_eval e hE hm]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [Category.assoc, hm', underlyingModuleOver, ← Category.assoc j.hom, hj, Category.assoc]

private theorem operadMapViaIso {S S' P P' : SSet.{u}} {r : S ⟶ FinitePointed.nerve.{u}}
    {r' : S' ⟶ FinitePointed.nerve.{u}} {i : P ⟶ S} {i' : P' ⟶ S'}
    (e : S ≅ S') (a : P ≅ P') (hi : a.hom ≫ i' = i ≫ e.hom) (hr : e.hom ≫ r' = r)
    (hi' : IsOperadMap (i' ≫ r') r' i') : IsOperadMap (i ≫ r) r i := by
  have ha : IsOperadMap (i ≫ r) (i' ≫ r') a.hom :=
    operadMapOfIso a (by rw [← Category.assoc, hi, Category.assoc, hr])
  have he : IsOperadMap (𝟙 S' ≫ r') (𝟙 S ≫ r) e.inv :=
    operadMapOfIso e.symm (by rw [Iso.symm_hom, Category.id_comp, Category.id_comp,
      ← hr, Iso.inv_hom_id_assoc])
  rw [Category.id_comp, Category.id_comp] at he
  have h := (ha.comp hi').comp he
  rw [hi, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact h

private theorem existsFamilyMaps {X S P : SSet.{u}} (r : S ⟶ FinitePointed.nerve.{u})
    (i : P ⟶ S) (p : X ⟶ S) (m : S _⦋0⦌) (hi : IsOperadMap (i ≫ r) r i) :
    (∃ θ : (relativeAlgebraSubcomplex r (𝟙 S) p : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex r i p : SSet.{u}),
      θ ≫ relativeAlgebraInclusion r i p =
        relativeAlgebraInclusion r (𝟙 S) p ≫ (pre i).app X) ∧
    (∃ evM : (relativeAlgebraSubcomplex r (𝟙 S) p : SSet.{u}) ⟶ strictFiber p m,
      evM ≫ pullback.fst p (SSet.const m) =
        relativeAlgebraInclusion r (𝟙 S) p ≫ evalAtVertex m X) :=
  ⟨exists_restriction_relativeAlgebra p hi,
    pullback.lift (relativeAlgebraInclusion r (𝟙 S) p ≫ evalAtVertex m X)
      (stdSimplex.isTerminalObj₀.from _)
      ((relativeAlgebraInclusion_evalAtVertex_comp _ _ _ _).trans (SSet.comp_const _ _).symm),
    pullback.lift_fst _ _ _⟩

private theorem stableTransfer {A B A' B' : SSet.{u}} (e : A ≅ A') (d : B ≅ B')
    {f : A ⟶ B} {g : A' ⟶ B'} (h : f ≫ d.hom = e.hom ≫ g)
    (hb : stableCatSubcategory.Obj B) (ha : stableCatSubcategory.Obj A')
    (hm : ∀ {Z : SSet.{u}}, stableCatSubcategory.Obj Z → ∀ k : Z ⟶ A',
      stableCatSubcategory.Mor k ↔ stableCatSubcategory.Mor (k ≫ g)) :
    A.Quasicategory ∧ IsStable A ∧
      (∀ (N : SSet.{u}) [N.Quasicategory], IsStable N → ∀ F : N ⟶ A,
        IsExact F ↔ IsExact (F ≫ f)) ∧ IsExact f := by
  have hA := stableCatSubcategory.obj_of_iso e.symm ha
  have := hA.1
  have := hb.1
  have detect {N : SSet.{u}} (hN : stableCatSubcategory.Obj N) (F : N ⟶ A) :
      stableCatSubcategory.Mor F ↔ stableCatSubcategory.Mor (F ≫ f) := by
    rw [← stableCatSubcategory.mor_comp_iso_iff e hA F, hm hN,
      ← stableCatSubcategory.mor_comp_iso_iff d hb (F ≫ f), Category.assoc, Category.assoc, h]
  refine ⟨hA.1, hA.2, fun N _ hN F ↦ ?_, ?_⟩
  · rw [← stableCatSubcategory_mor_iff hN hA.2, ← stableCatSubcategory_mor_iff hN hb.2]
    exact detect ⟨inferInstance, hN⟩ F
  · apply (stableCatSubcategory_mor_iff hA.2 hb.2).1
    simpa only [Category.id_comp] using (detect hA (𝟙 A)).1 (stableCatSubcategory.mor_id hA)


variable {X S B : SSet.{u}} {p : X ⟶ S} {q : X ⟶ B}

private theorem changeTransport (e : S ≅ B) (he : p ≫ e.hom = q)
    {x y : S _⦋0⦌} {x' y' : B _⦋0⦌}
    (s : strictFiber p x ≅ strictFiber q x') (t : strictFiber p y ≅ strictFiber q y')
    (hs : s.hom ≫ pullback.fst q _ = pullback.fst p _)
    (ht : t.hom ≫ pullback.fst q _ = pullback.fst p _)
    {α : (Δ[1] : SSet.{u}) ⟶ S} {β : Edge x' y'}
    (hα : α ≫ e.hom = SSet.yonedaEquiv.symm β.edge)
    {F : strictFiber p x ⟶ strictFiber p y} {H : strictFiber p x ⊗ Δ[1] ⟶ X}
    (h₀ : ι₀ ≫ H = pullback.fst p _)
    (h₁ : ι₁ ≫ H = F ≫ pullback.fst p _)
    (hb : H ≫ p = snd _ _ ≫ α)
    (hc : ∀ c : (strictFiber p x) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)) :
    IsEdgeTransport q β (s.inv ≫ F ≫ t.hom) (s.inv ▷ Δ[1] ≫ H) := by
  have sq : IsPullback (𝟙 X) q p e.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [← he, Category.assoc, Iso.hom_inv_id, Category.id_comp,
      Category.comp_id]⟩
  constructor
  · have h : ι₀ ≫ s.inv ▷ Δ[1] = s.inv ≫ ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, h₀, ← hs, Iso.inv_hom_id_assoc]
  · have h : ι₁ ≫ s.inv ▷ Δ[1] = s.inv ≫ ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, h₁, Category.assoc, Category.assoc, ht]
  · rw [Category.assoc, show H ≫ q = (H ≫ p) ≫ e.hom by rw [Category.assoc, he], hb, Category.assoc, hα,
      CartesianMonoidalCategory.whiskerRight_snd_assoc]
  · intro c
    refine HigherToposTheory.isCocartesianEdge_of_isPullback sq _ ?_
    rw [Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
      SSet.const_comp]
    exact hc _

private theorem actionTransfer {A M U A' M' U' : SSet.{u}}
    (a : A ≅ A') (d : M ≅ M') (j : U ≅ U')
    {FA : U ⟶ A} {FM L : U ⟶ M} {T : A ⊗ M ⟶ M}
    (h : AreHomotopic (lift FA FM ≫ T) L)
    {c : A _⦋0⦌} (hm : stableCatSubcategory.Obj M)
    (hx : IsExact (lift (SSet.const c) (𝟙 M) ≫ T)) :
    ∃ T' : A' ⊗ M' ⟶ M',
      AreHomotopic (lift (j.inv ≫ FA ≫ a.hom) (j.inv ≫ FM ≫ d.hom) ≫ T')
        (j.inv ≫ L ≫ d.hom) ∧
      stableCatSubcategory.Mor (lift (SSet.const (a.hom.app (op ⦋0⦌) c)) (𝟙 M') ≫ T') := by
  have := hm.1
  refine ⟨lift (fst _ _ ≫ a.inv) (snd _ _ ≫ d.inv) ≫ T ≫ d.hom, ?_, ?_⟩
  · have ht := (h.comp_left j.inv).comp_right d.hom
    rw [Category.assoc, Category.assoc, Category.assoc] at ht
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
    simp only [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rwa [← CartesianMonoidalCategory.comp_lift]
  · have h₀ := (stableCatSubcategory_mor_iff hm.2 hm.2).2 hx
    have h₁ := stableCatSubcategory.mor_of_iso d hm
    have h₂ := stableCatSubcategory.mor_of_iso d.symm (stableCatSubcategory.obj_of_iso d hm)
    have ht := stableCatSubcategory.mor_comp h₂ (stableCatSubcategory.mor_comp h₀ h₁)
    rw [Iso.symm_hom, ← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      SSet.comp_const, Category.comp_id, Category.assoc] at ht
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
      Category.id_comp, ← SSet.const_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact ht

end HABook.LeftModulesProof

open HABook.StableOperators HABook.LeftModulesProof

/-- Higher Algebra, Proposition 7.1.1.4. When the algebra acts exactly, the category of
left modules is stable and the forgetful functor detects exactness. -/
public theorem HABook.leftModulesStable : HASpec.leftModulesStable.{u} := by
  unfold HASpec.leftModulesStable
  intro inert ρ isFiberwiseOrder LMObj LMHom lmId lmComp lmProj LMNerve lmMap
    objA objM objAM ρA ρM μ AssocNerve vertexAInAssoc isInfinityOperad inertEdge isOperadMap
    isOperadCocartesianFibration Fun map AlgOver iOver fiber inc induced corner FiberSequence
    CofiberSequence stable exactF X qX p hp C M AM LModM AlgC isAction hM
  let : SmallCategory LMObj := (inferInstance : SmallCategory HABook.StableOperators.LMObj.{u})
  obtain ⟨_, H, _⟩ := LeftModuleOperators.exists_isOperadicReflection.{u}
  have hi := operadMapViaIso lmIso assocIso assocIso_comp lmIso_comp H.isOperadMap
  obtain ⟨hθ, hev⟩ := existsFamilyMaps lmMap AssocNerve.ι p (ComposableArrows.mk₀ objM) hi
  refine ⟨hθ, hev, ?_⟩
  rintro θ evM hθ' hev' R cR hc ⟨T, ⟨Fa, Fm, L, ⟨Ha, ha⟩, ⟨Hm, hm⟩, ⟨Hl, hl⟩, hT⟩, hx⟩
  let e : LMNerve ≅ nerve LeftModuleOperators.{u} := lmIso
  have he : e.hom ≫ leftModuleOperad = lmMap := lmIso_comp
  let q := p ≫ e.hom
  have sq : IsPullback (𝟙 X) p q e.hom := IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩
  have sq' : IsPullback (𝟙 X) q p e.inv := IsPullback.of_horiz_isIso
    ⟨by rw [Category.id_comp]; unfold q; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  have hq := HigherToposTheory.isCocartesianFibration_of_isPullback sq' hp.1
  have ho : IsInfinityOperad (q ≫ leftModuleOperad) := by
    unfold q
    rw [Category.assoc, he]
    exact hp.2
  obtain ⟨d, hd⟩ := exists_fiber_iso_of_isPullback sq lmIso_m
  obtain ⟨a, ha'⟩ := exists_fiber_iso_of_isPullback sq lmIso_a
  obtain ⟨j, hj⟩ := exists_fiber_iso_of_isPullback sq lmIso_am
  rw [Category.comp_id] at hd ha' hj
  have hp' : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp.1).1
  have hmo : stableCatSubcategory.Obj M := ⟨quasicategory_strictFiber _, hM⟩
  obtain ⟨R', hc', i, hi'⟩ := compareModuleFiber lmIso assocIso lmIso_comp assocIso_comp
    (p := p) (q := q) rfl lmIso_m assocIso_vertex d a hd ha' θ evM hθ' hev' R cR hc
  obtain ⟨l, r, act, h, h₁, h₂, h₃⟩ := lmIso_action ρA ρM μ rfl rfl (fun _ ↦ rfl)
  have f₁ := changeTransport lmIso (p := p) (q := q) rfl j a hj ha' h₁
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  have f₂ := changeTransport lmIso (p := p) (q := q) rfl j d hj hd h₂
    hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  have f₃ := changeTransport lmIso (p := p) (q := q) rfl j d hj hd h₃
    hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
  obtain ⟨T', hT', hx'⟩ := actionTransfer a d j hT (c := cR) hmo hx
  obtain ⟨hs, hf⟩ := limitClosed_leftModulesOver hq ho stableCatSubcategory
    (stableCatSubcategory.obj_of_iso d hmo) h f₁ f₂ f₃ hT' R' hc' hx'
  exact stableTransfer i d hi' hmo hs hf
