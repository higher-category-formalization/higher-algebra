module
import HABook.Ch02.S03.S03.I023
import HigherAlgebra.Operad.Approximation
import HigherAlgebra.FinitePointed.UnaryFiber
import HigherAlgebra.Quasicategory.NerveFiberMap
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherAlgebra.BarrBeck.PlanarStrings
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import all HigherAlgebra.Quasicategory.HomotopyCategoryOver
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherAlgebra.Quasicategory.CocartesianRestriction
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all HigherAlgebra.Quasicategory.MapsOverSubcategory
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanSpan
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherAlgebra.Recollements.Equivalence
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

public import HASpec.Ch04.S07.S03.I002
import HigherAlgebra.BarrBeck.EndomorphismMonad
import all HigherAlgebra.BarrBeck.EndomorphismMonad
import HigherAlgebra.Quasicategories.Triangles
import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
import HigherAlgebra.Operad.BaseChange
import HigherToposTheory.Chapter3.RelativeNerveCocartesian
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import all HigherAlgebra.BarrBeck.EndomorphismOperadFibers
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.NormalizedUnitCylinder
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import HigherAlgebra.Quasicategory.SectionRestriction
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter2.FibrationClasses
import all HigherToposTheory.Chapter1.MappingSpaces
import all HigherToposTheory.Chapter3.RelativeNerve
import all LeanFormalizations.Quasicategories.SectionSpaceRestriction
import all HigherAlgebra.Operad.MonoidalEnvelope
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import all HigherAlgebra.BarrBeck.SimplicialMonoidAction
import all HASpec.Ch04.S07.S03.I002
import HigherToposTheory.Chapter3.RelativeNerveBaseChange

/-!
# HA 4.7.3.2

The endomorphism action and its two modules use the same ordered fibers
as the library operator categories. The interval diagram of a planar module
is a section of its endomorphism operad. Reading the whole interval retracts
this construction, and the two legs in degree one recover the action of the
module and the inert projection to its underlying object. Full faithfulness
of restriction to the cut functor transfers this calculation back to LM
modules, including the fiber over a fixed functor.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra (FinitePointed)
open HigherAlgebra.BarrBeck (SimplicialMonoidAction)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HABook.EndomorphismMonad

noncomputable section

def operators : LMObj.{u} ⥤ HigherAlgebra.BarrBeck.LMObj.{u} where
  obj X := ⟨X.base, X.isModule⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def associative : AssocObj.{u} ⥤ HigherAlgebra.BarrBeck.AssocObj.{u} where
  obj X := ⟨X.base⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def action (C D : SSet.{u}) : SimplicialMonoidAction.{u} where
  E := (ihom C).obj C
  M := (ihom D).obj C
  one := @eOne C
  mul := @eMul C
  act := @actOnFun C D
  one_mul := @eOne_mul C
  mul_one := @eMul_one C
  mul_assoc := @eMul_assoc C
  one_nat := @eOne_nat C
  mul_nat := @eMul_nat C
  act_one := @actOnFun_one C D
  act_mul := @actOnFun_mul C D
  act_nat := @actOnFun_nat C D

def objAction (C : SSet.{u}) : SimplicialMonoidAction.{u} where
  E := (ihom C).obj C
  M := C
  one := @eOne C
  mul := @eMul C
  act := @actOnObj C
  one_mul := @eOne_mul C
  mul_one := @eMul_one C
  mul_assoc := @eMul_assoc C
  one_nat := @eOne_nat C
  mul_nat := @eMul_nat C
  act_one := @actOnObj_one C
  act_mul := @actOnObj_mul C
  act_nat := @actOnObj_nat C

def emptyAction (C : SSet.{u}) : SimplicialMonoidAction.{u} where
  E := (ihom C).obj C
  M := emptySSet
  one := @eOne C
  mul := @eMul C
  act := fun _ x ↦ x.elim
  one_mul := @eOne_mul C
  mul_one := @eMul_one C
  mul_assoc := @eMul_assoc C
  one_nat := @eOne_nat C
  mul_nat := @eMul_nat C
  act_one := fun x ↦ x.elim
  act_mul := fun _ _ x ↦ x.elim
  act_nat := fun _ _ x ↦ x.elim

theorem actionFunctor (C D : SSet.{u}) :
    FFun C D = operators ⋙ (action C D).functor := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ ?_)
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  funext j
  have hc : @actionCombine C (action C D).M (@actOnFun C D) d = @SimplicialMonoidAction.combine (action C D) d := by
    funext a b
    cases a <;> cases b <;> rfl
  exact congrArg (fun c ↦ ((f.1.1.2 j).map x.1).foldr c (Sum.inl (eOne d))) hc

theorem objectFunctor (C : SSet.{u}) :
    FObj C = operators ⋙ (objAction C).functor := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ ?_)
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  funext j
  have hc : @actionCombine C (objAction C).M (@actOnObj C) d = @SimplicialMonoidAction.combine (objAction C) d := by
    funext a b
    cases a <;> cases b <;> rfl
  exact congrArg (fun c ↦ ((f.1.1.2 j).map x.1).foldr c (Sum.inl (eOne d))) hc

theorem endFunctor (C : SSet.{u}) :
    FEnd C = associative ⋙ (emptyAction C).assocFunctor := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ ?_)
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  funext j
  have hc : @actionCombine C (emptyAction C).M (fun {_} _ (x : emptySSet.obj _) ↦ x.elim) d = @SimplicialMonoidAction.combine (emptyAction C) d := by
    funext a b
    cases a <;> cases b <;> rfl
  exact congrArg (fun c ↦ ((f.1.2 j).map x.1).foldr c (Sum.inl (eOne d))) hc

open CategoryTheory.Limits HigherAlgebra.Operad

def operatorsInv : HigherAlgebra.BarrBeck.LMObj.{u} ⥤ LMObj.{u} where
  obj X := ⟨X.base, X.isModule⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def associativeInv : HigherAlgebra.BarrBeck.AssocObj.{u} ⥤ AssocObj.{u} where
  obj X := ⟨X.base⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

theorem operators_iso : IsIso (nerveMap operators.{u}) := by
  refine ⟨⟨nerveMap operatorsInv, ?_, ?_⟩⟩ <;>
    apply NatTrans.ext <;> funext d <;> apply ConcreteCategory.hom_ext <;> intro x <;>
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
      change x.map f = 𝟙 _ ≫ x.map f ≫ 𝟙 _
      simp)

theorem associative_iso : IsIso (nerveMap associative.{u}) := by
  refine ⟨⟨nerveMap associativeInv, ?_, ?_⟩⟩ <;>
    apply NatTrans.ext <;> funext d <;> apply ConcreteCategory.hom_ext <;> intro x <;>
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
      change x.map f = 𝟙 _ ≫ x.map f ≫ 𝟙 _
      simp)

theorem isOperadMap_iso {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (u : X ≅ Y) (hu : u.hom ≫ q = p) :
    IsOperadMap p q u.hom := by
  have h : IsPullback u.inv q p (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [← hu, Iso.inv_hom_id_assoc, Category.comp_id]⟩
  refine ⟨hu, fun a ha ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨M, N, f, hf, hi⟩ := ha.1
    exact ⟨M, N, f, by rw [Category.assoc, hu, hf], hi⟩
  · exact isCocartesianEdge_of_isPullback h _ (by
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using ha.2)

theorem reindex_operad {A B : Type u} [SmallCategory A] [SmallCategory B]
    (Q : A ⥤ B) (F : B ⥤ SSet.{u}) (r : nerve B ⟶ FinitePointed.nerve.{u})
    [IsIso (nerveMap Q)]
    (h : ∃ _ : (relativeNerve F).Quasicategory,
      IsCocartesianFibration (relativeNerveProjection F) ∧
      IsInfinityOperad (relativeNerveProjection F ≫ r) ∧
      IsOperadMap (relativeNerveProjection F ≫ r) r (relativeNerveProjection F)) :
    ∃ _ : (relativeNerve (Q ⋙ F)).Quasicategory,
      isOperadCocartesianFibration (nerveMap Q ≫ r) (relativeNerveProjection (Q ⋙ F)) := by
  obtain ⟨hq, hp, ho, hm⟩ := h
  have pb := isPullback_relativeNerveReindex Q F
  have := pb.isIso_fst_of_isIso
  let E := asIso (relativeNerveReindex Q F)
  let R := asIso (nerveMap Q)
  have hE : E.hom ≫ (relativeNerveProjection F ≫ r) =
      relativeNerveProjection (Q ⋙ F) ≫ nerveMap Q ≫ r := by
    exact (Category.assoc E.hom _ r).symm.trans
      ((congrArg (· ≫ r) pb.w).trans (Category.assoc _ _ _))
  have := HigherAlgebra.BarrBeck.quasicategory_of_iso E
  refine ⟨inferInstance, isCocartesianFibration_of_isPullback pb hp, ?_, ?_⟩
  · exact MonoidalEnvelope.isInfinityOperad_of_iso E.symm ((Iso.inv_comp_eq E).2 hE.symm) ho
  · have hR : R.inv ≫ nerveMap Q ≫ r = r := R.inv_hom_id_assoc r
    have hd := ((isOperadMap_iso _ _ E hE).comp hm).comp (isOperadMap_iso _ _ R.symm hR)
    have he : (E.hom ≫ relativeNerveProjection F) ≫ R.inv = relativeNerveProjection (Q ⋙ F) := by
      rw [show E.hom ≫ relativeNerveProjection F = _ from pb.w, Category.assoc]
      exact (congrArg (relativeNerveProjection (Q ⋙ F) ≫ ·) R.hom_inv_id).trans (Category.comp_id _)
    erw [he] at hd
    exact hd

theorem actionFibration (C D : SSet.{u}) [C.Quasicategory] :
    ∃ _ : (ActFun C D).Quasicategory,
      isOperadCocartesianFibration lmMap (ActFunProj C D) := by
  have := operators_iso.{u}
  have : (action C D).E.Quasicategory := inferInstanceAs ((ihom C).obj C).Quasicategory
  have : (action C D).M.Quasicategory := inferInstanceAs ((ihom D).obj C).Quasicategory
  unfold ActFun ActFunProj
  rw [actionFunctor]
  exact reindex_operad operators _ HigherAlgebra.BarrBeck.lmMap
    (action C D).isOperadCocartesianFibration_lm

theorem objectFibration (C : SSet.{u}) [C.Quasicategory] :
    ∃ _ : (ActObj C).Quasicategory,
      isOperadCocartesianFibration lmMap (ActObjProj C) := by
  have := operators_iso.{u}
  have : (objAction C).E.Quasicategory := inferInstanceAs ((ihom C).obj C).Quasicategory
  have : (objAction C).M.Quasicategory := inferInstanceAs C.Quasicategory
  unfold ActObj ActObjProj
  rw [objectFunctor]
  exact reindex_operad operators _ HigherAlgebra.BarrBeck.lmMap
    (objAction C).isOperadCocartesianFibration_lm

theorem endFibration (C : SSet.{u}) [C.Quasicategory] :
    ∃ _ : (EndOp C).Quasicategory,
      isOperadCocartesianFibration assocMap (EndProj C) := by
  have := associative_iso.{u}
  have : (emptyAction C).E.Quasicategory := inferInstanceAs ((ihom C).obj C).Quasicategory
  unfold EndOp EndProj
  rw [endFunctor]
  exact reindex_operad associative _ HigherAlgebra.BarrBeck.assocMap
    (emptyAction C).isOperadCocartesianFibration_assoc

theorem quasicategory_algOver {O X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {p : X ⟶ O} (hp : IsCocartesianFibration p) :
    (AlgOver r (𝟙 O) p : SSet.{u}).Quasicategory := by
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : (FunOver (𝟙 O) p).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p (𝟙 O)
  exact PointwiseKanExtension.quasicategory_fullSubcategory _

theorem quasicategory_actions (C D : SSet.{u}) [C.Quasicategory] :
    (AlgEnd C : SSet.{u}).Quasicategory ∧
    (LModObj C : SSet.{u}).Quasicategory ∧
    (LModFun C D : SSet.{u}).Quasicategory := by
  obtain ⟨_, he, _⟩ := endFibration C
  obtain ⟨_, ho, _⟩ := objectFibration C
  obtain ⟨_, hf, _⟩ := actionFibration C D
  exact ⟨quasicategory_algOver (r := assocMap) he,
    quasicategory_algOver (r := lmMap) ho, quasicategory_algOver (r := lmMap) hf⟩

/-! ### Strict fibers of the two forgetful maps -/

open HigherAlgebra.Quasicategory (innerFibration_restrictFullSections
  exists_overMappingSpace_iso_of_isPullback exists_overMappingSpace_iso_fiber
  quasicategory_strictFiber)
open CartesianMonoidalCategory (fst snd lift isTerminalTensorUnit)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv functionSpaceDiagramPoint)

private theorem restrictSections {B X O : SSet.{u}} {q : X ⟶ O} (hq : IsCocartesianFibration q)
    (r : O ⟶ FinitePointed.nerve.{u}) (i : B ⟶ O) [Mono i] :
    let S := AlgOver r (𝟙 O) q
    ∃ k : (S : SSet.{u}) ⟶ FunOver i q, InnerFibration k ∧
      (overMappingSpaceHomEquiv (Over.mk i) (Over.mk q) _ k).val =
        i ▷ (S : SSet.{u}) ≫
          (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) _ S.ι).val := by
  intro S
  let P : ObjectProperty (FunOver (𝟙 O) q).HomotopyCategory := fun F ↦
    isOperadMap (𝟙 O ≫ r) (q ≫ r) (overMap (HomotopyCategory.objEquiv F))
  let fam := overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) _ S.ι
  have h : (i ▷ (S : SSet.{u}) ≫ fam.val) ≫ q = fst _ _ ≫ i := by
    have hf : fam.val ≫ q = fst _ _ := by simpa using fam.property
    erw [Category.assoc, hf, CartesianMonoidalCategory.whiskerRight_fst]
  exact ⟨_, innerFibration_restrictFullSections hq.categoricalFibrations_of_arbitrary_base i P h,
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩

section Action

variable {C M : SSet.{u}}
    (act : ∀ {d : SimplexCategoryᵒᵖ}, ((ihom C).obj C).obj d → M.obj d → M.obj d)
    (h₁ : ∀ {d} (x : M.obj d), act (eOne d) x = x)
    (h₂ : ∀ {d} (g f : ((ihom C).obj C).obj d) (x : M.obj d),
      act (eMul g f) x = act g (act f x))
    (h₃ : ∀ {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
      (f : ((ihom C).obj C).obj d₁) (x : M.obj d₁),
      M.map θ (act f x) = act (((ihom C).obj C).map θ f) (M.map θ x))

local notation "F" => mkActionFunctor C M @act @h₁ @h₂ @h₃

private theorem isIso_projM : IsIso (projM @act @h₁ @h₂ @h₃) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  have recover (u : ((ihom C).obj C).obj d ⊕ M.obj d) (hu : u.isRight = true) :
      Sum.inr (getRight u hu) = u := by
    cases u with
    | inl => cases hu
    | inr => rfl
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    have hi : i = ⟨0⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
    subst i
    exact (recover _ (x.2 ⟨0⟩)).symm.trans
      ((congrArg Sum.inr h).trans (recover _ (y.2 ⟨0⟩)))
  · intro m
    exact ⟨⟨fun _ ↦ Sum.inr m, fun _ ↦ rfl⟩, rfl⟩

private theorem innerFibration_forget
    (hq : IsCocartesianFibration (relativeNerveProjection F)) :
    InnerFibration (forgetModule @act @h₁ @h₂ @h₃) := by
  let Q := relativeNerveProjection F
  let S := AlgOver lmMap (𝟙 LM.{u}) Q
  let z : LM.{u} _⦋0⦌ := nerveEquiv.symm objM
  let i : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const z
  let o := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have : Mono i := stdSimplex.isTerminalObj₀.mono_from i
  obtain ⟨k, hk, hk'⟩ := restrictSections hq lmMap i
  obtain ⟨e, he⟩ := exists_overMappingSpace_iso_fiber
    (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext) o i Q (by simp [i] : i.app (op ⦋0⦌) o = z)
  let t := (isPullback_relativeNerveFiber F objM).isoPullback
  have heq : forgetModule @act @h₁ @h₂ @h₃ =
      k ≫ e.hom ≫ t.inv ≫ projM @act @h₁ @h₂ @h₃ := by
    rw [← Category.assoc k, ← Category.assoc, forgetModule]
    refine congrArg (· ≫ projM @act @h₁ @h₂ @h₃) ?_
    apply (isPullback_relativeNerveFiber F objM).hom_ext
    · have ht : t.inv ≫ relativeNerveFiberInclusion F objM = pullback.fst Q i :=
        (isPullback_relativeNerveFiber F objM).isoPullback_inv_fst
      rw [IsPullback.lift_fst, Category.assoc, ht, Category.assoc, he, ← Category.assoc k,
        comp_evalAtVertex]
      change _ = lift (SSet.const o) (𝟙 _) ≫
        (overMappingSpaceHomEquiv (Over.mk i) (Over.mk Q) _ k).val
      rw [hk', ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have := isIso_projM @act @h₁ @h₂ @h₃
  rw [heq]
  exact (SSet.innerFibration_iff _).2
    (SSet.innerFibrations.comp_mem k _ (mem_innerFibrations k) (SSet.innerFibrations.of_isIso _))

private theorem isIso_algebraCoordinates (η : assocToLM ⋙ F ⟶ FEnd C)
    (hη : ∀ X d x i, ((η.app X).app d x).1 i = Sum.inl (getLeft (x.1 i) (x.2 i))) :
    IsIso (relativeNerveMap η) := by
  have : IsIso η := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun X ↦
      (NatTrans.isIso_iff_isIso_app _).2 fun d ↦ (isIso_iff_bijective _).2 ?_
    have recover {N : SSet.{u}} (u : ((ihom C).obj C).obj d ⊕ N.obj d)
        (hu : u.isRight = false) : Sum.inl (getLeft u hu) = u := by
      cases u with
      | inl => rfl
      | inr => cases hu
    constructor
    · intro x y h
      apply Subtype.ext
      funext i
      have h' := congrArg (fun v : ((FEnd C).obj X).obj d ↦ v.1 i) h
      change ((η.app X).app d x).1 i = ((η.app X).app d y).1 i at h'
      rw [hη, hη] at h'
      exact (recover (N := M) _ (x.2 i)).symm.trans
        ((congrArg Sum.inl (Sum.inl.inj h')).trans (recover (N := M) _ (y.2 i)))
    · intro y
      refine ⟨⟨fun i ↦ Sum.inl (getLeft (y.1 i) (y.2 i)), fun _ ↦ rfl⟩, ?_⟩
      apply Subtype.ext
      funext i
      rw [hη]
      exact recover (N := emptySSet) _ (y.2 i)
  refine ⟨relativeNerveMap (inv η), ?_, ?_⟩
  · rw [← relativeNerveMap_comp, IsIso.hom_inv_id, relativeNerveMap_id]
  · rw [← relativeNerveMap_comp, IsIso.inv_hom_id, relativeNerveMap_id]

private theorem mono_assocIncl : Mono assocIncl.{u} := by
  have : assocToLM.{u}.Faithful := ⟨fun h ↦ congrArg Subtype.val h⟩
  apply ReedyStage.mono_nerveMap_of_obj_injective assocToLM
  intro a b h
  exact congrArg lmToAssoc.obj h

private theorem innerFibration_restrict
    (hq : IsCocartesianFibration (relativeNerveProjection F)) :
    InnerFibration (restrictToEnd @act @h₁ @h₂ @h₃) := by
  let Q := relativeNerveProjection F
  let S := AlgOver lmMap (𝟙 LM.{u}) Q
  let B := (S : SSet.{u})
  let fam := (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk Q) B S.ι).val
  have hf : fam ≫ Q = fst LM B := by
    simpa using (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk Q) B S.ι).property
  have sq := isPullback_relativeNerveReindex assocToLM F
  let u := sq.lift (assocIncl ▷ B ≫ fam) (fst Assoc B)
    (by rw [Category.assoc, hf, CartesianMonoidalCategory.whiskerRight_fst]; rfl)
  let E := overMappingSpaceHomEquiv (Over.mk (𝟙 Assoc.{u})) (Over.mk (EndProj C)) B
  have key (η : assocToLM ⋙ F ⟶ FEnd C)
      (hη : ∀ X d x i, ((η.app X).app d x).1 i = Sum.inl (getLeft (x.1 i) (x.2 i)))
      (w : (u ≫ relativeNerveMap η) ≫ EndProj C = fst Assoc B ≫ 𝟙 Assoc) :
      InnerFibration (E.symm ⟨u ≫ relativeNerveMap η, w⟩) := by
    have := isIso_algebraCoordinates @act @h₁ @h₂ @h₃ η hη
    have := mono_assocIncl.{u}
    let m := relativeNerveMap η
    have hm : m ≫ EndProj C = relativeNerveProjection (assocToLM ⋙ F) :=
      relativeNerveMap_projection η
    have pb : IsPullback (inv m) (EndProj C) (relativeNerveProjection (assocToLM ⋙ F)) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [← hm, IsIso.inv_hom_id_assoc, Category.comp_id]⟩
    have pb' := pb.paste_horiz sq
    rw [Category.id_comp] at pb'
    obtain ⟨e, he⟩ := exists_overMappingSpace_iso_of_isPullback pb'
      (show 𝟙 Assoc ≫ nerveMap assocToLM = assocIncl from Category.id_comp _)
    obtain ⟨k, hk, hk'⟩ := restrictSections hq lmMap assocIncl
    let a := E.symm ⟨u ≫ relativeNerveMap η, w⟩
    have heq : a = k ≫ e.inv := by
      apply (cancel_mono e.hom).1
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]
      apply (overMappingSpaceHomEquiv (Over.mk assocIncl) (Over.mk Q) B).injective
      apply Subtype.ext
      rw [hk']
      change uncurry ((a ≫ e.hom) ≫ pullback.fst _ _) = _
      erw [Category.assoc, he, ← Category.assoc, uncurry_natural_right]
      have ha : (E a).val = u ≫ m := congrArg Subtype.val (E.apply_symm_apply _)
      change (E a).val ≫ inv m ≫ relativeNerveReindex assocToLM F = _
      rw [ha, Category.assoc, IsIso.hom_inv_id_assoc]
      exact sq.lift_fst _ _ _
    change InnerFibration a
    rw [heq]
    exact (SSet.innerFibration_iff _).2
      (SSet.innerFibrations.comp_mem k _ (mem_innerFibrations k) (SSet.innerFibrations.of_isIso _))
  unfold restrictToEnd
  exact key _ (fun _ _ _ _ ↦ rfl) _

end Action

theorem quasicategory_fibers (C D : SSet.{u}) [C.Quasicategory] (G : D ⟶ C) :
    (LModFunOverG C D G).Quasicategory ∧
      ∀ T : (AlgEnd C : SSet.{u}) _⦋0⦌,
        (LModFunOfMonad C D T).Quasicategory ∧ (LModObjOfMonad C T).Quasicategory := by
  obtain ⟨_, hf, _⟩ := actionFibration C D
  obtain ⟨_, ho, _⟩ := objectFibration C
  have : InnerFibration (forgetFun C D) :=
    innerFibration_forget (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D)
      (@actOnFun_nat C D) hf
  have : InnerFibration (restrictFun C D) :=
    innerFibration_restrict (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D)
      (@actOnFun_nat C D) hf
  have : InnerFibration (restrictObj C) :=
    innerFibration_restrict (@actOnObj C) (@actOnObj_one C) (@actOnObj_mul C)
      (@actOnObj_nat C) ho
  exact ⟨quasicategory_strictFiber (p := forgetFun C D) _,
    fun T ↦ ⟨quasicategory_strictFiber (p := restrictFun C D) _,
      quasicategory_strictFiber (p := restrictObj C) _⟩⟩

/-! ### The classifying map as a universal arrow -/

open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpaceMap rightMappingSpacePostcompose IsFinal)
open HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
  (uncurry_const_functionSpaceVertexEquiv)

variable {C D : SSet.{u}}

local instance actionM [C.Quasicategory] : (action C D).M.Quasicategory :=
  inferInstanceAs ((ihom D).obj C).Quasicategory

local instance actionE [C.Quasicategory] : (action C D).E.Quasicategory :=
  inferInstanceAs ((ihom C).obj C).Quasicategory

/-- Acting on a fixed functor by endomorphisms is precomposition with
that functor, on all simplices. -/
theorem actAt_eq_pre (G' : ((ihom D).obj C) _⦋0⦌) :
    (action C D).actAt G' = (pre ((SSet.functionSpaceVertexEquiv D C).symm G')).app C := by
  obtain ⟨g, rfl⟩ := (SSet.functionSpaceVertexEquiv D C).surjective G'
  rw [Equiv.symm_apply_apply]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  let v := SSet.functionSpaceVertexEquiv D C g
  let e := (SSet.const v : (ihom C).obj C ⟶ (ihom D).obj C)
  change actOnFun x (e.app d x) = ((pre g).app C).app d x
  apply SSet.yonedaEquiv.symm.injective
  dsimp only [actOnFun]
  erw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp]

/-- Keep track of the two endpoint transports in the specification's
mapping-space comparison. -/
private theorem comparison_transport {X Y : SSet.{u}} [Y.Quasicategory]
    {g g' : X ⟶ Y} (h : g = g') (z w : X _⦋0⦌)
    {a b y : Y _⦋0⦌} (ha : g'.app (op ⦋0⦌) z = a) (hb : g'.app (op ⦋0⦌) w = b)
    (s : Y.Edge (g.app (op ⦋0⦌) w) y) (t : Y.Edge b y) (hs : s.edge = t.edge) :
    HasSimplicialHomotopyInverse (universalArrowComparison g s z) ↔
      HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap g' z w ≫
        eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace ha hb) ≫
        rightMappingSpacePostcompose a t) := by
  subst g'
  subst a
  subst b
  obtain rfl : s = t := Edge.ext hs
  rw [eqToHom_refl, Category.id_comp]
  rfl

/-- The specification quantifies over endofunctors, equivalently all
vertices at which the universal action arrow is tested. -/
theorem classifying_iff_universal [C.Quasicategory]
    (T : ((ihom C).obj C) _⦋0⦌) (G' G : ((ihom D).obj C) _⦋0⦌)
    (a : ((ihom D).obj C).Edge (actOnFun T G') G)
    (s : ((ihom D).obj C).Edge (((action C D).actAt G').app (op ⦋0⦌) T) G)
    (hs : s.edge = a.edge) :
    isClassifyingEndomorphism T G' G a ↔ IsUniversalArrowTo ((action C D).actAt G') s := by
  let g := (SSet.functionSpaceVertexEquiv D C).symm G'
  have H (U : C ⟶ C) := comparison_transport (Y := (ihom D).obj C)
    (X := (ihom C).obj C) (actAt_eq_pre G') (SSet.functionSpaceVertexEquiv C C U) T
    (SSet.functionSpaceVertexEquiv_pre g U) (pre_actOnFun_vertex T G') s a hs
  constructor
  · intro h z
    obtain ⟨U, rfl⟩ := (SSet.functionSpaceVertexEquiv C C).surjective z
    exact (H U).2 (h U)
  · exact fun h U ↦ (H U).1 (h _)

open HigherAlgebra.BarrBeck (deltaObj fixedTargetArrowEdge)
open HigherToposTheory.PresentableFibrations (strictFiber)

private theorem rebase_actionEdge {X : SSet.{u}} {x y z : X _⦋0⦌}
    (h : x = y) (e : X.Edge y z) : ∃ s : X.Edge x z, s.edge = e.edge := by
  subst x
  exact ⟨e, rfl⟩

private theorem actionAt_zero
    (T : ((ihom C).obj C) _⦋0⦌) (G' : ((ihom D).obj C) _⦋0⦌) :
    ((action C D).actAt G').app (op ⦋0⦌) T = actOnFun T G' := by
  change actOnFun T ((SSet.const G' : (ihom C).obj C ⟶ _).app (op ⦋0⦌) T) = _
  simp

private theorem classifying_of_edge_criterion [C.Quasicategory]
    (T : ((ihom C).obj C) _⦋0⦌) (G' G : ((ihom D).obj C) _⦋0⦌)
    (a : ((ihom D).obj C).Edge (actOnFun T G') G) {P : Prop}
    (h : ∀ s : ((ihom D).obj C).Edge (((action C D).actAt G').app (op ⦋0⦌) T) G,
      s.edge = a.edge → (P ↔ IsUniversalArrowTo ((action C D).actAt G') s)) :
    P ↔ isClassifyingEndomorphism T G' G a := by
  obtain ⟨s, hs⟩ := rebase_actionEdge (X := (ihom D).obj C) (actionAt_zero T G') a
  exact (h s hs).trans (classifying_iff_universal T G' G a s hs).symm

set_option maxHeartbeats 500000 in
/-- The final-object test on the degree-one fiber agrees with the
classifying test of Definition 4.7.3.2 on its action arrow. -/
theorem degreeOne_final_iff_classifying [C.Quasicategory]
    (G₀ : (action C D).M0 _⦋0⦌)
    (hG₀ : (action C D).p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (w : (strictFiber ((action C D).q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌) :
    let A := action C D
    let G := A.m0ZeroVertex G₀ hG₀
    let z := ((action C D).degreeOneIso G₀ hG₀).hom.app (op ⦋0⦌) w
    let pair := (pullback.fst (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G))).app
        (op ⦋0⦌) z
    let G' := (fixedTargetSource (SSet.const G)).app (op ⦋0⦌) pair.2.1
    ∀ a : ((ihom D).obj C).Edge (actOnFun pair.1 G') G,
      fixedTargetArrowEdge G ((pullback.snd (A.actMapWithEquiv G)
        (fixedTargetSource (SSet.const G))).app (op ⦋0⦌) z) = SSet.yonedaEquiv.symm a.edge →
      (IsFinal _ w ↔ isClassifyingEndomorphism pair.1 G' G a) := by
  intro A G z pair G' a ha
  refine classifying_of_edge_criterion pair.1 G' G a fun s hs ↦ ?_
  exact (action C D).isFinal_strictFiber_q_G_one_iff G₀ hG₀ w s
    (ha.trans (congrArg SSet.yonedaEquiv.symm hs.symm))

/-! ### Restricting an operadic module to the planar operators -/

section Planar

open HigherAlgebra.BarrBeck (DeltaOp cutTrue cutFalse cutDropMod LMPlanar cutLM
  PoFiber jPoFiber poFiberHom PoOp jPo πPo sPo)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (nerveTriangle
  δ_comp_nerveTriangle nerveEdge_comp_nerveMap_eq)
open HigherAlgebra (isEquivalenceEdge_iff_nonempty_invStruct)
open HigherToposTheory.RelativeNerve

variable (A : SimplicialMonoidAction.{u}) [A.E.Quasicategory] [A.M.Quasicategory]

/-- In the relative nerve, composing with an inert projection to the
algebra slots tests whether the projected edge is coCartesian. -/
private theorem cocartesian_drop {a b : DeltaOp.{u}} (f : a ⟶ b)
    (e : (Δ[1] : SSet.{u}) ⟶ A.M0) (he : e ≫ A.p0 = nerveEdge f)
    (σ : (Δ[2] : SSet.{u}) ⟶ relativeNerve A.functor)
    (hσ : σ ≫ relativeNerveProjection A.functor =
      nerveTriangle (cutTrue.map f) (cutDropMod.app b))
    (h₂ : stdSimplex.δ 2 ≫ σ = e ≫ relativeNerveReindex cutTrue A.functor)
    (h₀ : IsCocartesianEdge (relativeNerveProjection A.functor) (stdSimplex.δ 0 ≫ σ))
    (h₁ : IsCocartesianEdge (relativeNerveProjection A.functor) (stdSimplex.δ 1 ≫ σ)) :
    IsCocartesianEdge A.pE (e ≫ A.L_E) := by
  have hV := (isCocartesianEdge_iff_isEquivalenceInTarget A.quasicategory_fiberObj _).1 h₀
  have hW := (isCocartesianEdge_iff_isEquivalenceInTarget A.quasicategory_fiberObj _).1 h₁
  apply isCocartesianEdge_of_isEquivalenceInTarget A.quasicategory_FE
  rw [IsEquivalenceInTarget, edgeTargetValue, stdSimplex.yonedaEquiv_δ_comp] at hV hW
  rw [IsEquivalenceInTarget, edgeTargetValue, SSet.yonedaEquiv_comp]
  have hb := congrArg SSet.yonedaEquiv hσ
  rw [SSet.yonedaEquiv_comp] at hb
  have hb' : (SSet.yonedaEquiv σ).base =
      ComposableArrows.mk₂ (cutTrue.map f) (cutDropMod.app b) :=
    hb.trans (SSet.yonedaEquiv.apply_symm_apply _)
  have hx := congrArg SSet.yonedaEquiv he
  rw [SSet.yonedaEquiv_comp] at hx
  have hx' : (SSet.yonedaEquiv e).base = ComposableArrows.mk₁ f :=
    hx.trans (SSet.yonedaEquiv.apply_symm_apply _)
  have he' := congrArg SSet.yonedaEquiv h₂
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at he'
  generalize SSet.yonedaEquiv σ = τ at hb' he' hV hW
  generalize SSet.yonedaEquiv e = x at hx' he' ⊢
  have : (A.functor.obj (τ.base.obj 2)).Quasicategory := A.quasicategory_fiberObj _
  have hc : IsEquivalenceEdge (stdSimplex.δ 2 ≫ τ.value 2) :=
    HigherAlgebra.Quasicategories.IsTriangle.isEquivalenceEdge_left
      ⟨τ.value 2, rfl, rfl, rfl⟩
      ((isEquivalenceEdge_iff_nonempty_invStruct _).2 hV)
      ((isEquivalenceEdge_iff_nonempty_invStruct _).2 hW)
  have hc' := (isEquivalenceEdge_iff_nonempty_invStruct _).1 hc
  have hv : HEq (τ.value 1) (x.value 1) := by
    have hs := RelativeNerve.Simplex.value_heq he' 1
    have h := τ.previousFace_value 1
    have eq : τ.restrict (previousFace 1) = τ.restrict (SimplexCategory.δ (Fin.last 2)) :=
      congrArg (fun a : ⦋1⦌ ⟶ ⦋2⦌ ↦ τ.restrict a) (previousFace_eq_δ 1)
    exact (heq_of_eq h.symm).trans ((RelativeNerve.Simplex.value_heq eq 1).trans hs)
  have hc₂ := τ.compatible (show (1 : Fin 3) ≤ 2 by decide)
  have he₂ : stdSimplex.δ 2 ≫ τ.value 2 = τ.value 1 ≫ A.functor.map (τ.base.map' 1 2) := by
    rw [show stdSimplex.δ (2 : Fin 3) = stdSimplex.map (previousFace 1) from
      congrArg _ (previousFace_eq_δ 1).symm]
    exact hc₂
  rw [he₂] at hc'
  obtain ⟨p, v, hp⟩ := (τ : RelativeNerve.Simplex A.functor 2)
  obtain ⟨q, u, hq⟩ := (x : RelativeNerve.Simplex A.F0 1)
  change p = _ at hb'
  change q = _ at hx'
  subst p q
  have hv' : v 1 = u 1 := eq_of_heq hv
  change Nonempty (Edge.mk' (SSet.yonedaEquiv (u 1 ≫ A.functor.map (cutDropMod.app b)))).InvStruct
  rw [← hv']
  exact hc'

open HigherAlgebra.BarrBeck (cutLMList cutLMFinHom cutLMList_mem_iff
  length_finRangeIco inclTrue dropModNat finRangeIco)

private theorem cut_inert {X Y : LMPlanar.{u}} (f : X ⟶ Y)
    (h : ∀ j, (cutLMList f j).length = 1) :
    FinitePointed.IsInert (HigherAlgebra.BarrBeck.lmForget.map (cutLM.map f)) := by
  intro j
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (h j)
  refine ⟨some x, (cutLMList_mem_iff f j x).1 (by simp [hx]), ?_⟩
  rintro (_ | y) hy
  · exact (Option.some_ne_none _ (hy.symm.trans (cutLMFinHom f).map_point)).elim
  · have := (cutLMList_mem_iff f j y).2 hy
    erw [hx, List.mem_singleton] at this
    exact congrArg some this

private theorem cut_true_inert {a b : DeltaOp.{u}} (f : a ⟶ b) (k : ℕ)
    (h : ∀ i, (f.down i).val = k + i.val) (hlast : k + b.len.down = a.len.down) :
    FinitePointed.IsInert (HigherAlgebra.BarrBeck.lmForget.map (cutTrue.map f)) := by
  apply cut_inert (inclTrue.map f)
  intro j
  change (if hl : j.down.val < b.len.down then
      let l' : Fin b.len.down := ⟨j.down.val, hl⟩
      finRangeIco.{u} (a.len.down + 1) (f.down l'.castSucc).val (f.down l'.succ).val
        (Nat.le_succ_of_le (Nat.lt_succ_iff.1 (f.down l'.succ).isLt))
    else
      finRangeIco (a.len.down + 1) (f.down (Fin.last b.len.down)).val (a.len.down + 1)
        le_rfl).length = 1
  split
  · rw [length_finRangeIco, h, h]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  · rw [length_finRangeIco, h, Fin.val_last, hlast]
    omega

private theorem cut_drop_inert {a b : DeltaOp.{u}} (f : a ⟶ b) (k : ℕ)
    (h : ∀ i, (f.down i).val = k + i.val) :
    FinitePointed.IsInert
      (HigherAlgebra.BarrBeck.lmForget.map (cutTrue.map f ≫ cutDropMod.app b)) := by
  change FinitePointed.IsInert (HigherAlgebra.BarrBeck.lmForget.map
    (cutLM.map (inclTrue.map f) ≫ cutLM.map (dropModNat.app b)))
  rw [← CategoryTheory.Functor.map_comp]
  apply cut_inert
  intro j
  change (finRangeIco.{u} (a.len.down + 1)
    (f.down j.down.castSucc).val (f.down j.down.succ).val
    (Nat.le_succ_of_le (Nat.lt_succ_iff.1 (f.down j.down.succ).isLt))).length = 1
  erw [length_finRangeIco, h, h]
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

/-- A section carrying inert operators to coCartesian edges gives a
planar module by restriction along the cut functor. -/
private def planarSection
    (s : HigherAlgebra.BarrBeck.LM.{u} ⟶ relativeNerve A.functor)
    (hs : s ≫ relativeNerveProjection A.functor = 𝟙 _) :
    nerve DeltaOp.{u} ⟶ A.M0 :=
  (isPullback_relativeNerveReindex cutTrue A.functor).lift (nerveMap cutTrue ≫ s) (𝟙 _)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

variable (s : HigherAlgebra.BarrBeck.LM.{u} ⟶ relativeNerve A.functor)
  (hs : s ≫ relativeNerveProjection A.functor = 𝟙 _)
  (hi : ∀ {X Y : HigherAlgebra.BarrBeck.LMObj.{u}} (f : X ⟶ Y),
    FinitePointed.IsInert (HigherAlgebra.BarrBeck.lmForget.map f) →
    IsCocartesianEdge (relativeNerveProjection A.functor) (nerveEdge f ≫ s))

omit [A.E.Quasicategory] [A.M.Quasicategory] in
private theorem planarSection_over : planarSection A s hs ≫ A.p0 = 𝟙 _ :=
  (isPullback_relativeNerveReindex cutTrue A.functor).lift_snd _ _ _

omit [A.E.Quasicategory] [A.M.Quasicategory] in
private theorem planarSection_edge {a b : DeltaOp.{u}} (f : a ⟶ b) :
    (nerveEdge f ≫ planarSection A s hs) ≫ relativeNerveReindex cutTrue A.functor =
      nerveEdge (cutTrue.map f) ≫ s := by
  rw [Category.assoc, planarSection, IsPullback.lift_fst, ← Category.assoc,
    nerveEdge_comp_nerveMap_eq]

include hi in
private theorem planarSection_enriched (n : DeltaOp.{u}) :
    A.IsEnrichedFiberDiagram n (nerveMap (jPoFiber n) ≫ planarSection A s hs) := by
  constructor
  · intro i i' j hii' hi'j
    let u : (⟨i,j,hii'.trans hi'j⟩ : PoFiber n) ⟶ (⟨i',j,hi'j⟩ : PoFiber n) :=
      homOfLE ⟨hii', le_rfl⟩
    let t := (jPoFiber n).map u
    have ht (l) : (t.down l).val = i'.val - i.val + l.val := by
      change i'.val + l.val - i.val = i'.val - i.val + l.val
      omega
    rw [← Category.assoc, nerveEdge_comp_nerveMap_eq]
    apply isCocartesianEdge_of_isEquivalenceInTarget A.quasicategory_F0
    apply (isEquivalenceInTarget_reindex_iff cutTrue _).1
    rw [planarSection_edge]
    exact (isCocartesianEdge_iff_isEquivalenceInTarget A.quasicategory_fiberObj _).1
      (hi _ (cut_true_inert t _ ht (by
        change i'.val - i.val + (j.val - i'.val) = j.val - i.val
        omega)))
  · intro i i' j' j hii' hi'j' hj'j
    let u : (⟨i,j,hii'.trans (hi'j'.trans hj'j)⟩ : PoFiber n) ⟶ (⟨i',j',hi'j'⟩ : PoFiber n) :=
      homOfLE ⟨hii', hj'j⟩
    let t := (jPoFiber n).map u
    have ht (l) : (t.down l).val = i'.val - i.val + l.val := by
      change i'.val + l.val - i.val = i'.val - i.val + l.val
      omega
    let b := (jPoFiber n).obj (⟨i',j',hi'j'⟩ : PoFiber n)
    let f := cutTrue.map t
    let g := cutDropMod.app b
    let τ := nerveTriangle f g
    rw [← Category.assoc, ← Category.assoc, nerveEdge_comp_nerveMap_eq]
    refine cocartesian_drop A t _ (by rw [Category.assoc, planarSection_over, Category.comp_id])
      (τ ≫ s) (by rw [Category.assoc, hs, Category.comp_id]) ?_ ?_ ?_
    · rw [← Category.assoc, show stdSimplex.δ 2 ≫ τ = _ from (δ_comp_nerveTriangle f g).1,
        planarSection_edge]
    · rw [← Category.assoc, show stdSimplex.δ 0 ≫ τ = _ from (δ_comp_nerveTriangle f g).2.1]
      apply hi
      have h := cut_drop_inert (𝟙 b) 0 (fun l ↦ (Nat.zero_add l.val).symm)
      rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h
    · rw [← Category.assoc, show stdSimplex.δ 1 ≫ τ = _ from (δ_comp_nerveTriangle f g).2.2]
      exact hi _ (cut_drop_inert t _ ht)

end Planar

section ModuleSection

open HigherAlgebra.BarrBeck (DeltaOp cutTrue PoFiber jPoFiber)
open HigherAlgebra.Quasicategory (isCocartesianLift_nerveMap)

private def operatorIso : LM.{u} ≅ HigherAlgebra.BarrBeck.LM.{u} := by
  have := operators_iso.{u}
  exact asIso (nerveMap operators)

private def actionIso (C D : SSet.{u}) :
    ActFun C D ≅ relativeNerve (action C D).functor := by
  have := operators_iso.{u}
  have := (isPullback_relativeNerveReindex operators (action C D).functor).isIso_fst_of_isIso
  exact eqToIso (congrArg relativeNerve (actionFunctor C D)) ≪≫
    asIso (relativeNerveReindex operators (action C D).functor)

private theorem actionIso_projection :
    (actionIso C D).hom ≫ relativeNerveProjection (action C D).functor =
      ActFunProj C D ≫ operatorIso.hom := by
  have transport {U V : LMObj.{u} ⥤ SSet.{u}} (h : U = V) :
      eqToHom (congrArg relativeNerve h) ≫ relativeNerveProjection V =
        relativeNerveProjection U := by
    subst V
    rw [eqToHom_refl, Category.id_comp]
  unfold actionIso
  rw [Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc,
    (isPullback_relativeNerveReindex operators (action C D).functor).w,
    ← Category.assoc, transport (actionFunctor C D)]
  rfl

/-- The module section, expressed over the library presentation of LM. -/
private def moduleSection (x : (LModFun C D : SSet.{u}) _⦋0⦌) :
    HigherAlgebra.BarrBeck.LM.{u} ⟶ relativeNerve (action C D).functor :=
  operatorIso.inv ≫ overMap x.1 ≫ (actionIso C D).hom

private theorem moduleSection_over (x : (LModFun C D : SSet.{u}) _⦋0⦌) :
    moduleSection x ≫ relativeNerveProjection (action C D).functor = 𝟙 _ := by
  rw [moduleSection, Category.assoc, Category.assoc, actionIso_projection,
    ← Category.assoc (overMap _), overMap_over, Category.id_comp, Iso.inv_hom_id]

private theorem moduleSection_inert [C.Quasicategory]
    (x : (LModFun C D : SSet.{u}) _⦋0⦌)
    {X Y : HigherAlgebra.BarrBeck.LMObj.{u}} (f : X ⟶ Y)
    (hf : FinitePointed.IsInert (HigherAlgebra.BarrBeck.lmForget.map f)) :
    IsCocartesianEdge (relativeNerveProjection (action C D).functor)
      (nerveEdge f ≫ moduleSection x) := by
  have hi : IsInertEdge HigherAlgebra.BarrBeck.lmMap (nerveEdge f) := by
    have := HigherAlgebra.BarrBeck.isStronglyCocartesian_lm_of_inert f hf
    exact isInertEdge_iff.2 ⟨_, _, _, hf,
      isCocartesianLift_nerveMap (F := HigherAlgebra.BarrBeck.lmForget) f _⟩
  have hbase : operatorIso.{u}.hom ≫ HigherAlgebra.BarrBeck.lmMap = lmMap := rfl
  have hb := isOperadMap_iso HigherAlgebra.BarrBeck.lmMap lmMap operatorIso.symm
    (by rw [Iso.symm_hom, ← hbase, Iso.inv_hom_id_assoc])
  have hq : IsOperadMap lmMap (ActFunProj C D ≫ lmMap) (overMap x.1) := by
    have h : IsOperadMap (𝟙 LM.{u} ≫ lmMap) (ActFunProj C D ≫ lmMap) (overMap x.1) :=
      (mem_fullSubcategory_obj_zero _ x.1).1 x.2
    rwa [Category.id_comp] at h
  have he := isOperadMap_iso (ActFunProj C D ≫ lmMap)
    (relativeNerveProjection (action C D).functor ≫ HigherAlgebra.BarrBeck.lmMap)
    (actionIso C D) (by rw [← Category.assoc, actionIso_projection, Category.assoc, hbase])
  have h : IsInertEdge
      (relativeNerveProjection (action C D).functor ≫ HigherAlgebra.BarrBeck.lmMap)
      (nerveEdge f ≫ moduleSection x) := (hb.comp (hq.comp he)).2 _ hi
  obtain ⟨_, hc, -⟩ := (action C D).isOperadCocartesianFibration_lm
  exact ((HigherAlgebra.BarrBeck.isInfinityOperad_lmMap.1.isInertEdge_comp_iff hc).1 h).2

/-- The planar restriction of a module over the endomorphism operad. -/
def modulePlanar (x : (LModFun C D : SSet.{u}) _⦋0⦌) :
    nerve DeltaOp.{u} ⟶ (action C D).M0 :=
  planarSection (action C D) (moduleSection x) (moduleSection_over x)

theorem modulePlanar_over (x : (LModFun C D : SSet.{u}) _⦋0⦌) :
    modulePlanar x ≫ (action C D).p0 = 𝟙 _ :=
  planarSection_over _ _ _

theorem modulePlanar_enriched [C.Quasicategory] (x : (LModFun C D : SSet.{u}) _⦋0⦌)
    (n : DeltaOp.{u}) :
    (action C D).IsEnrichedFiberDiagram n (nerveMap (jPoFiber n) ≫ modulePlanar x) :=
  planarSection_enriched _ _ _ (moduleSection_inert x) n

end ModuleSection

/-! ### Interval sections and their evaluation on the full interval -/

section IntervalSections

open HigherAlgebra.BarrBeck (DeltaOp PoFiber jPoFiber poFiberHom PoOp jPo πPo sPo inclPo0 πPo0
  jPo0 jPo0_obj)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (nerveEdge_comp_nerveMap_eq nerveMap_comp_eq
  po0ToPoPullback)
open HigherToposTheory.CocartesianSliceExponentials (transposeEquiv transposeEquiv_precompose)
open CartesianMonoidalCategory (comp_lift lift_fst lift_snd)

variable (A : SimplicialMonoidAction.{u}) {K : SSet.{u}}

/-- The length of a degenerate interval is constantly zero. -/
private theorem length_zero :
    nerveMap inclPo0.{u} ≫ nerveMap jPo = SSet.const (nerveVertex (deltaObj 0)) := by
  rw [SimplicialMonoidAction.nerveMap_comp_eq]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ jPo0_obj _) (fun i hi ↦ ?_)
  change HigherAlgebra.BarrBeck.DeltaOpHom.mk _ = HigherAlgebra.BarrBeck.DeltaOpHom.mk _
  congr 1
  ext t
  have h (a b : Fin (jPo0.obj (x.obj (Fin.castSucc ⟨i,hi⟩))).len.down.succ) : a = b := by
    revert a b
    rw [jPo0_obj]
    exact fun a b ↦ Subsingleton.elim (α := Fin 1) a b
  exact congrArg Fin.val (h _ _)

private theorem strZero_ext {r t : K ⟶ A.StrM_0} (h : r ≫ A.q_0 = t ≫ A.q_0)
    {G : A.M0 _⦋0⦌} (hr : A.str0Transpose r = SSet.const G)
    (ht : A.str0Transpose t = SSet.const G) : r = t := by
  apply pullback.hom_ext
  · have he : A.str0OverMap r =
        Over.homMk (𝟙 K) ((Category.id_comp _).trans h.symm) ≫ A.str0OverMap t := by
      apply (transposeEquiv (nerveMap πPo0.{u}) (r ≫ A.q_0) A.M0).injective
      rw [transposeEquiv_precompose]
      change A.str0Transpose r = _ ≫ A.str0Transpose t
      rw [hr, ht, SSet.comp_const]
    exact (congrArg CommaMorphism.left he).trans (Category.id_comp _)
  · exact h

private def intervalData (F : nerve DeltaOp.{u} ⊗ K ⟶ A.M0)
    (k : nerve DeltaOp.{u} ⊗ K ⟶ nerve DeltaOp.{u}) :
    pullback (nerveMap πPo.{u}) k ⟶ A.M0 :=
  lift (pullback.fst _ _ ≫ nerveMap jPo) (pullback.snd _ _ ≫ snd _ _) ≫ F

private theorem intervalData_over {F : nerve DeltaOp.{u} ⊗ K ⟶ A.M0}
    (hF : F ≫ A.p0 = fst _ _) :
    intervalData A F (fst _ _) ≫ A.p0 = pullback.fst _ _ ≫ nerveMap jPo := by
  rw [intervalData, Category.assoc, hF, lift_fst]

private def stringFamily (F : nerve DeltaOp.{u} ⊗ K ⟶ A.M0)
    (hF : F ≫ A.p0 = fst _ _) : nerve DeltaOp.{u} ⊗ K ⟶ A.StrM_all :=
  A.strAllLift (fst _ _) (intervalData A F _) (intervalData_over A hF)

private theorem stringFamily_over {F : nerve DeltaOp.{u} ⊗ K ⟶ A.M0}
    (hF : F ≫ A.p0 = fst _ _) : stringFamily A F hF ≫ A.q_all = fst _ _ :=
  A.strAllLift_q_all _ _ _

private theorem stringFamily_transpose {F : nerve DeltaOp.{u} ⊗ K ⟶ A.M0}
    (hF : F ≫ A.p0 = fst _ _) :
    A.strAllTranspose (stringFamily A F hF) =
      intervalData A F (stringFamily A F hF ≫ A.q_all) := by
  unfold stringFamily
  rw [A.strAllTranspose_strAllLift]
  simp only [intervalData, ← Category.assoc]
  congr 1
  rw [comp_lift]
  simp

private theorem stringFamily_edge {F : nerve DeltaOp.{u} ⊗ K ⟶ A.M0}
    (hF : F ≫ A.p0 = fst _ _) (v : (nerve DeltaOp.{u} ⊗ K) _⦋0⦌) {n : DeltaOp.{u}}
    (hn : A.q_all.app (op ⦋0⦌) ((stringFamily A F hF).app (op ⦋0⦌) v) =
      ComposableArrows.mk₀ n)
    {i i' j' j : Fin (n.len.down + 1)} (hi : i ≤ i') (hij' : i' ≤ j') (hj : j' ≤ j) :
    A.evalFiberEdge ((stringFamily A F hF).app (op ⦋0⦌) v) hn hi hij' hj =
      nerveEdge (poFiberHom n hi hij' hj) ≫ nerveMap jPo ≫
        lift (𝟙 _) (SSet.const v.2) ≫ F := by
  have h := A.strAllTranspose_precomp_eq (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)
    (stringFamily A F hF) _ (SSet.const_comp _ _)
  dsimp only [SimplicialMonoidAction.evalFiberEdge]
  rw [h, stringFamily_transpose, intervalData]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, pullback.map, pullback.lift_fst_assoc,
      Category.comp_id]
  · simp only [Category.assoc, lift_snd, pullback.map, pullback.lift_snd_assoc,
      SSet.comp_const, SSet.const_comp]
    rfl

private theorem stringFamily_enriched {F : nerve DeltaOp.{u} ⊗ K ⟶ A.M0}
    (hF : F ≫ A.p0 = fst _ _)
    (hen : ∀ (z : K _⦋0⦌) (n : DeltaOp.{u}), A.IsEnrichedFiberDiagram n
      (nerveMap (jPoFiber n) ≫ lift (𝟙 _) (SSet.const z) ≫ F)) :
    Subcomplex.range (stringFamily A F hF) ≤ A.StrM_en := by
  refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
  change A.IsEnrichedString ((stringFamily A F hF).app (op ⦋0⦌) v)
  intro n hn
  have hh {i i' j' j : Fin (n.len.down + 1)} (hi : i ≤ i') (hij' : i' ≤ j') (hj : j' ≤ j) :
      A.evalFiberEdge ((stringFamily A F hF).app (op ⦋0⦌) v) hn hi hij' hj =
        nerveEdge (homOfLE (⟨hi, hj⟩ : (⟨i,j,hi.trans (hij'.trans hj)⟩ : PoFiber n) ≤
          ⟨i',j',hij'⟩)) ≫ nerveMap (jPoFiber n) ≫ lift (𝟙 _) (SSet.const v.2) ≫ F := by
    rw [stringFamily_edge A hF, ← Category.assoc, ← Category.assoc
      (nerveEdge (homOfLE _)), nerveEdge_comp_nerveMap_eq, nerveEdge_comp_nerveMap_eq]
    rfl
  constructor
  · intro i i' j hi hj
    rw [hh]
    exact (hen v.2 n).1 i i' j hi hj
  · intro i i' j' j hi hij' hj
    rw [hh, Category.assoc]
    exact (hen v.2 n).2 i i' j' j hi hij' hj

private theorem stringFamily_rest {F : nerve DeltaOp.{u} ⊗ K ⟶ A.M0}
    (hF : F ≫ A.p0 = fst _ _) (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (h₀ : lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 K) ≫ F = SSet.const G₀) :
    stringFamily A F hF ≫ A.restAll = fst _ _ ≫ A.constStr0 G₀ hG₀ := by
  apply strZero_ext A (G := G₀)
  · rw [Category.assoc, A.restAll_comp_q_0, stringFamily_over, Category.assoc,
      A.constStr0_comp_q_0, Category.comp_id]
  · rw [A.str0Transpose_comp_restAll, stringFamily_transpose, intervalData]
    simp only [← Category.assoc]
    rw [comp_lift]
    simp only [Category.assoc, po0ToPoPullback, pullback.map, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, Category.id_comp, length_zero, SSet.comp_const]
    have h (X : SSet.{u}) (f : X ⟶ K) :
        lift (SSet.const (nerveVertex (deltaObj 0))) f ≫ F = SSet.const G₀ := by
      rw [← SSet.comp_const f G₀, ← h₀, ← Category.assoc, comp_lift, SSet.comp_const,
        Category.comp_id]
    exact h _ _
  · rw [A.str0Transpose_precomp]
    unfold SimplicialMonoidAction.constStr0
    rw [A.str0Transpose_str0Lift, SSet.comp_const, SSet.comp_const]

/-- Extend a family of planar modules with fixed underlying module to a
family of sections of the endomorphism operad by reading every interval. -/
private theorem exists_intervalSections {F : nerve DeltaOp.{u} ⊗ K ⟶ A.M0}
    (hF : F ≫ A.p0 = fst _ _) (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (h₀ : lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 K) ≫ F = SSet.const G₀)
    (hen : ∀ (z : K _⦋0⦌) (n : DeltaOp.{u}), A.IsEnrichedFiberDiagram n
      (nerveMap (jPoFiber n) ≫ lift (𝟙 _) (SSet.const z) ≫ F)) :
    ∃ r : nerve DeltaOp.{u} ⊗ K ⟶ A.EndOpG G₀ hG₀,
      r ≫ A.q_G G₀ hG₀ = fst _ _ ∧
      r ≫ pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι = stringFamily A F hF := by
  let g := stringFamily A F hF
  let l := A.StrM_en.lift g (stringFamily_enriched A hF hen)
  have hl : l ≫ A.StrM_en.ι = g := Subcomplex.lift_ι _ _
  have hm : l ≫ A.restEn = fst _ _ ≫ A.constStr0 G₀ hG₀ := by
    rw [SimplicialMonoidAction.restEn, ← Category.assoc, hl]
    exact stringFamily_rest A hF G₀ hG₀ h₀
  exact ⟨pullback.lift l (fst _ _) hm, pullback.lift_snd _ _ _,
    (pullback.lift_fst_assoc _ _ _ _).trans hl⟩

private theorem length_whole :
    nerveMap sPo.{u} ≫ nerveMap jPo = 𝟙 _ := by
  rw [SimplicialMonoidAction.nerveMap_comp_eq]
  have h : sPo.{u} ⋙ jPo = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro m n f
    change HigherAlgebra.BarrBeck.DeltaOpHom.mk _ = HigherAlgebra.BarrBeck.DeltaOpHom.mk f.down
    congr 1
    ext t
    change (f.down ⟨0 + t.val, _⟩).val - 0 = (f.down t).val
    rw [Nat.sub_zero]
    congr 2
    exact Fin.ext (Nat.zero_add _)
  rw [h]
  rfl

private def readWhole (z : K ⟶ A.StrM_all) : K ⟶ A.M0 :=
  pullback.lift (z ≫ A.q_all ≫ nerveMap sPo) (𝟙 K)
    (by rw [Category.assoc, Category.assoc, Category.id_comp]; rfl) ≫ A.strAllTranspose z

private theorem readWhole_over (z : K ⟶ A.StrM_all) :
    readWhole A z ≫ A.p0 = z ≫ A.q_all := by
  rw [readWhole, Category.assoc, A.strAllTranspose_over, pullback.lift_fst_assoc,
    Category.assoc, Category.assoc, length_whole, Category.comp_id]

private theorem readWhole_precomp {L : SSet.{u}} (i : L ⟶ K) (z : K ⟶ A.StrM_all) :
    readWhole A (i ≫ z) = i ≫ readWhole A z := by
  rw [readWhole, readWhole, A.strAllTranspose_precomp, ← Category.assoc, ← Category.assoc i]
  congr 1
  apply pullback.hom_ext <;> simp [pullback.map]

private theorem readWhole_stringFamily {F : nerve DeltaOp.{u} ⊗ K ⟶ A.M0}
    (hF : F ≫ A.p0 = fst _ _) : readWhole A (stringFamily A F hF) = F := by
  rw [readWhole, stringFamily_transpose, intervalData, ← Category.assoc, comp_lift]
  simp only [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc,
    length_whole, Category.comp_id, Category.id_comp, stringFamily_over]
  simp

private theorem readWhole_zero (z : K ⟶ A.StrM_all)
    (hz : z ≫ A.q_all = SSet.const (nerveVertex (deltaObj 0)))
    (G₀ : A.M0 _⦋0⦌) (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (hr : z ≫ A.restAll = (z ≫ A.q_all) ≫ A.constStr0 G₀ hG₀) :
    readWhole A z = SSet.const G₀ := by
  have ht := A.str0Transpose_precomp_eq (z ≫ A.q_all) (A.constStr0 G₀ hG₀)
    (z ≫ A.restAll) hr.symm
  rw [A.str0Transpose_comp_restAll] at ht
  unfold SimplicialMonoidAction.constStr0 at ht
  rw [A.str0Transpose_str0Lift, SSet.comp_const, SSet.comp_const] at ht
  let v : HigherAlgebra.BarrBeck.Po0Op.{u} := ⟨deltaObj 0, 0⟩
  let j : K ⟶ pullback (nerveMap πPo0) ((z ≫ A.restAll) ≫ A.q_0) :=
    pullback.lift (SSet.const (nerveVertex v)) (𝟙 K)
      (by rw [Category.id_comp, Category.assoc, A.restAll_comp_q_0, hz, SSet.const_comp]; rfl)
  rw [readWhole, ← SSet.comp_const j G₀, ← ht, ← Category.assoc j, ← Category.assoc (j ≫ _) ]
  congr 1
  apply pullback.hom_ext
  · simp only [j, po0ToPoPullback, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, Category.id_comp, ← Category.assoc z A.q_all, hz,
      SSet.const_comp]
    rfl
  · simp [j, po0ToPoPullback, pullback.map]

open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)
open HigherAlgebra.BarrBeck (overMappingSpaceHomEquiv_nat)

private theorem sectionAtVertex {S : SSet.{u}} (X Y : Over S)
    (g : K ⟶ overMappingSpace X Y) (v : K _⦋0⦌) :
    (overMappingSpaceVertexEquiv X Y (g.app (op ⦋0⦌) v)).left =
      lift (𝟙 _) (SSet.const v) ≫ (overMappingSpaceHomEquiv X Y K g).val := by
  change lift (𝟙 X.left) (stdSimplex.isTerminalObj₀.from X.left) ≫
    (overMappingSpaceHomEquiv X Y Δ[0] (SSet.yonedaEquiv.symm (g.app (op ⦋0⦌) v))).val = _
  rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, overMappingSpaceHomEquiv_nat,
    ← Category.assoc]
  congr 1

private theorem readSection {G₀ : A.M0 _⦋0⦌}
    {hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0)}
    (r : nerve DeltaOp.{u} ⊗ K ⟶ A.EndOpG G₀ hG₀)
    (hr : r ≫ A.q_G G₀ hG₀ = fst _ _) :
    let z := r ≫ pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι
    readWhole A z ≫ A.p0 = fst _ _ ∧
    lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 K) ≫ readWhole A z = SSet.const G₀ := by
  intro z
  have hr' : z ≫ A.restAll = fst _ _ ≫ A.constStr0 G₀ hG₀ := by
    rw [← hr]
    dsimp only [z, SimplicialMonoidAction.q_G]
    rw [Category.assoc, Category.assoc, Category.assoc]
    exact congrArg (r ≫ ·) (pullback.condition (f := A.restEn) (g := A.constStr0 G₀ hG₀))
  have hz : z ≫ A.q_all = fst _ _ := by
    rw [← A.restAll_comp_q_0, ← Category.assoc, hr', Category.assoc,
      A.constStr0_comp_q_0, Category.comp_id]
  refine ⟨(readWhole_over A z).trans hz, ?_⟩
  rw [← readWhole_precomp]
  apply readWhole_zero A _ _ G₀ hG₀
  · rw [Category.assoc, hr', Category.assoc _ z, hz, Category.assoc]
  · rw [Category.assoc, hz, lift_fst]

/-- Transport a section filler back to planar modules, keeping its prescribed
underlying module constant.  The interval extension is needed only on the boundary. -/
private theorem planarFiller {m : ℕ} {F : nerve DeltaOp.{u} ⊗ (∂Δ[m+1] : SSet.{u}) ⟶ A.M0}
    (hF : F ≫ A.p0 = fst _ _) (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (h₀ : lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 _) ≫ F = SSet.const G₀)
    (hen : ∀ (z : (∂Δ[m+1] : SSet.{u}) _⦋0⦌) (n : DeltaOp.{u}),
      A.IsEnrichedFiberDiagram n (nerveMap (jPoFiber n) ≫ lift (𝟙 _) (SSet.const z) ≫ F))
    (hfin : ∀ v : (overMappingSpace (Over.mk (𝟙 (nerve DeltaOp.{u})))
        (Over.mk (A.q_G G₀ hG₀))) _⦋0⦌,
      (overMappingSpaceVertexEquiv _ _ v).left ≫
          pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι =
        lift (𝟙 _) (SSet.const (boundaryLastVertex m)) ≫ stringFamily A F hF → IsFinal _ v) :
    ∃ L : nerve DeltaOp.{u} ⊗ (Δ[m + 1] : SSet.{u}) ⟶ A.M0,
      L ≫ A.p0 = fst _ _ ∧ lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 _) ≫ L =
        SSet.const G₀ ∧ (nerve DeltaOp.{u} ◁ ∂Δ[m+1].ι) ≫ L = F := by
  obtain ⟨r, hr, he⟩ := exists_intervalSections A hF G₀ hG₀ h₀ hen
  let X := Over.mk (𝟙 (nerve DeltaOp.{u}))
  let Y := Over.mk (A.q_G G₀ hG₀)
  let a := (overMappingSpaceHomEquiv X Y (∂Δ[m+1] : SSet.{u})).symm
    ⟨r, hr.trans (Category.comp_id _).symm⟩
  have ha : (overMappingSpaceHomEquiv X Y _ a).val = r := by
    unfold a
    rw [Equiv.apply_symm_apply]
  have hv : IsFinal _ (a.app (op ⦋0⦌) (boundaryLastVertex m)) := by
    apply hfin
    rw [sectionAtVertex, ha, Category.assoc, he]
    rfl
  obtain ⟨b, hb⟩ := hv m a rfl
  let R := (overMappingSpaceHomEquiv X Y _ b).val
  have hR : R ≫ A.q_G G₀ hG₀ = fst _ _ :=
    (overMappingSpaceHomEquiv X Y _ b).property.trans (Category.comp_id _)
  have hR' : (nerve DeltaOp.{u} ◁ ∂Δ[m+1].ι) ≫ R = r :=
    (overMappingSpaceHomEquiv_nat X Y ∂Δ[m+1].ι b).symm.trans
      ((congrArg (fun g ↦ (overMappingSpaceHomEquiv X Y _ g).val) hb).trans ha)
  obtain ⟨hL, hL'⟩ := readSection A R hR
  refine ⟨_, hL, hL', ?_⟩
  rw [← readWhole_precomp, ← Category.assoc, hR', he, readWhole_stringFamily]

open HigherAlgebra.BarrBeck (poFiberToPo nervePoFiberTensorIso)
open HigherAlgebra.Quasicategory (functionSpaceVertexEquiv_symm_mapsOverInclusion)

private theorem strictDiagram_all (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (n : DeltaOp.{u}) (x : (strictFiber (A.q_G G₀ hG₀) (nerveVertex n)) _⦋0⦌) :
    ∃ y : (strictFiber A.q_all (nerveVertex n)) _⦋0⦌,
      (pullback.fst A.q_all (SSet.const (nerveVertex n))).app (op ⦋0⦌) y =
        (pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex n)) ≫
          pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι).app (op ⦋0⦌) x ∧
      A.strictStringDiagram G₀ hG₀ n x =
        (overMappingSpaceVertexEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0)
          ((A.strictFiberQAllIso n).hom.app (op ⦋0⦌) y)).left := by
  let t : strictFiber (A.q_G G₀ hG₀) (nerveVertex n) ⟶ strictFiber A.q_all (nerveVertex n) :=
    pullback.lift (pullback.fst (A.q_G G₀ hG₀) (SSet.const (nerveVertex n)) ≫
      pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.StrM_en.ι)
      (pullback.snd (A.q_G G₀ hG₀) (SSet.const (nerveVertex n))) (by
        rw [Category.assoc, Category.assoc, ← A.restAll_comp_q_0,
          ← Category.assoc A.StrM_en.ι]
        change _ ≫ pullback.fst A.restEn (A.constStr0 G₀ hG₀) ≫ A.restEn ≫ A.q_0 = _
        rw [← Category.assoc (pullback.fst A.restEn _), pullback.condition, Category.assoc,
          A.constStr0_comp_q_0, Category.comp_id]
        exact pullback.condition)
  refine ⟨t.app (op ⦋0⦌) x, ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
    unfold t
    rw [pullback.lift_fst]
  unfold SimplicialMonoidAction.strictStringDiagram SimplicialMonoidAction.diagramOfString
    SimplicialMonoidAction.stringDiagram
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
  dsimp only [SimplicialMonoidAction.strictFiberQGIso]
  rw [pullback.lift_fst_assoc]
  change (functionSpaceVertexEquiv _ _).symm
    ((HigherAlgebra.Quasicategory.mapsOverInclusion _ _ _).app (op ⦋0⦌) _) = _
  rw [functionSpaceVertexEquiv_symm_mapsOverInclusion]
  rfl

private theorem allDiagram_stringFamily {F : nerve DeltaOp.{u} ⊗ K ⟶ A.M0}
    (hF : F ≫ A.p0 = fst _ _) (v : K _⦋0⦌)
    (n : DeltaOp.{u}) (x : (strictFiber A.q_all (nerveVertex n)) _⦋0⦌)
    (hx : (pullback.fst A.q_all (SSet.const (nerveVertex n))).app (op ⦋0⦌) x =
      (stringFamily A F hF).app (op ⦋0⦌) (nerveVertex n, v)) :
    (overMappingSpaceVertexEquiv (Over.mk (nerveMap (jPoFiber n))) (Over.mk A.p0)
        ((A.strictFiberQAllIso n).hom.app (op ⦋0⦌) x)).left =
      nerveMap (jPoFiber n) ≫ lift (𝟙 _) (SSet.const v) ≫ F := by
  let P := nerve (PoFiber n)
  let w : (nerve DeltaOp.{u} ⊗ K) _⦋0⦌ := (nerveVertex n, v)
  let g : P ⟶ A.StrM_all := SSet.const w ≫ stringFamily A F hF
  have hp : nerveMap (poFiberToPo n) ≫ nerveMap πPo = 𝟙 P ≫ g ≫ A.q_all := by
    rw [Category.id_comp]
    unfold g
    rw [Category.assoc, stringFamily_over, SSet.const_comp]
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
    refine ComposableArrows.ext (fun _ ↦ rfl) fun i hi ↦ ?_
    change 𝟙 n = (𝟙 n ≫ 𝟙 n) ≫ 𝟙 n
    simp
  let j := pullback.lift (nerveMap (poFiberToPo n)) (𝟙 P) hp
  have h := A.strAllTranspose_precomp_eq (SSet.const x : P ⟶ _)
    (pullback.fst A.q_all (SSet.const (nerveVertex n))) g
    (by rw [SSet.const_comp, hx]; exact (SSet.const_comp _ _).symm)
  trans j ≫ A.strAllTranspose g
  · rw [sectionAtVertex, h]
    dsimp only [SimplicialMonoidAction.strictFiberQAllIso]
    rw [Equiv.apply_symm_apply]
    dsimp only
    simp only [← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp [nervePoFiberTensorIso, pullback.map, j]
  · have hg := A.strAllTranspose_precomp_eq (SSet.const w) (stringFamily A F hF) g rfl
    rw [hg, stringFamily_transpose, intervalData]
    simp only [← Category.assoc]
    congr 1
    rw [comp_lift, comp_lift]
    simp only [j, Category.assoc, pullback.map, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      Category.comp_id, SSet.const_comp, SSet.comp_const,
      SimplicialMonoidAction.nerveMap_comp_eq]
    rfl

/-- In a family of enriched planar modules over a boundary, a final
one-interval action at the last vertex suffices for a fixed-module filler. -/
private theorem planarFiller_of_one [A.E.Quasicategory] [A.M.Quasicategory]
    {m : ℕ} {F : nerve DeltaOp.{u} ⊗ (∂Δ[m+1] : SSet.{u}) ⟶ A.M0}
    (hF : F ≫ A.p0 = fst _ _) (G₀ : A.M0 _⦋0⦌)
    (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (h₀ : lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 _) ≫ F = SSet.const G₀)
    (hen : ∀ (z : (∂Δ[m+1] : SSet.{u}) _⦋0⦌) (n : DeltaOp.{u}),
      A.IsEnrichedFiberDiagram n (nerveMap (jPoFiber n) ≫ lift (𝟙 _) (SSet.const z) ≫ F))
    (hfin : ∀ y : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌,
      A.strictStringDiagram G₀ hG₀ (deltaObj 1) y =
        nerveMap (jPoFiber (deltaObj 1)) ≫ lift (𝟙 _) (SSet.const (boundaryLastVertex m)) ≫ F →
          IsFinal _ y) :
    ∃ L : nerve DeltaOp.{u} ⊗ (Δ[m + 1] : SSet.{u}) ⟶ A.M0,
      L ≫ A.p0 = fst _ _ ∧ lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 _) ≫ L =
        SSet.const G₀ ∧ (nerve DeltaOp.{u} ◁ ∂Δ[m+1].ι) ≫ L = F := by
  apply planarFiller A hF G₀ hG₀ h₀ hen
  intro v hv
  apply A.isFinal_sectionSpace_q_G_of_adjacent G₀ hG₀ v
  intro n x hx w hw y hy
  obtain ⟨z, hz, he⟩ := strictDiagram_all A G₀ hG₀ n x
  have hz' : (pullback.fst A.q_all (SSet.const (nerveVertex n))).app (op ⦋0⦌) z =
      (stringFamily A F hF).app (op ⦋0⦌) (nerveVertex n, boundaryLastVertex m) := by
    rw [hz, NatTrans.comp_app, ConcreteCategory.comp_apply, hx,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hv, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
    rfl
  apply hfin
  rw [hy, he, allDiagram_stringFamily A hF (boundaryLastVertex m) n z hz',
    ← Category.assoc, SimplicialMonoidAction.adjacentIntervals_projection]

end IntervalSections

/-! ### The two legs of the actual one-interval comparison -/

section OneInterval

open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherAlgebra.BarrBeck (DeltaOp jPoFiber inclPo0Fiber PoFiber po1_u1 po1_u0 po1_01
  deltaFace0 deltaFace1 jPoFiber_po1_u1 jPoFiber_po1_u0 relNerveArrowToSrcMap relNerveArrowToIso
  relNerveArrowToIso_hom_fst relNerveArrowToEdgeMap fixedTargetArrowEq
  fixedTargetArrowEdge_relNerveArrowToIso_hom)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction
  (pre_comp_evalAtVertex_eq fixedTargetArrowFiberIso fixedTargetArrowFiberIso_source
   fixedTargetArrowEdge_fixedTargetArrowFiberIso)
open HigherAlgebra.Quasicategory (mapsOverInclusion)

variable (A : SimplicialMonoidAction.{u}) (G₀ : A.M0 _⦋0⦌)
  (hG₀ : A.p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))

private abbrev stringsOne :=
  pullback
    (pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
      (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
      (pre (nerveMap (inclPo0Fiber (deltaObj 1)))).app A.M0)
    (functionSpaceDiagramPoint (A.constFiber0Map G₀ (deltaObj 1)))

private def eraseOne : A.EnrichedStringFiber G₀ (deltaObj 1) ⟶ stringsOne A G₀ :=
  pullback.map _ _ _ _ (A.EnrichedFiberMaps (deltaObj 1)).ι (𝟙 Δ[0]) (𝟙 _)
    (by rfl) (by simp)

private abbrev legOne := A.fiberOneRawToLeg G₀ hG₀ rfl po1_u1 deltaFace1
  (by change (jPoFiber (deltaObj 1)).map po1_u1 ≫ 𝟙 _ = deltaFace1
      rw [Category.comp_id]; exact jPoFiber_po1_u1)
  ⟨Discrete.mk ⟨⟨0, by decide⟩⟩, rfl⟩

private abbrev legZero := A.fiberOneRawToLeg G₀ hG₀ rfl po1_u0 deltaFace0
  (by change (jPoFiber (deltaObj 1)).map po1_u0 ≫ 𝟙 _ = deltaFace0
      rw [Category.comp_id]; exact jPoFiber_po1_u0)
  ⟨Discrete.mk ⟨⟨1, by decide⟩⟩, rfl⟩

private def rawSrc : stringsOne A G₀ ⟶ A.F0.obj (deltaObj 1) :=
  legOne A G₀ hG₀ ≫ relNerveArrowToSrcMap A.F0 deltaFace1 (A.m0ZeroFib G₀ hG₀)

private theorem rawSrc_inclusion :
    rawSrc A G₀ hG₀ ≫ relativeNerveFiberInclusion A.F0 (deltaObj 1) =
      pullback.fst _ _ ≫ pullback.fst ((ihom (nerve (PoFiber (deltaObj 1)))).map A.p0)
        (functionSpaceDiagramPoint (nerveMap (jPoFiber (deltaObj 1)))) ≫
        evalAtVertex (nerveVertex po1_01) A.M0 := by
  unfold rawSrc
  rw [Category.assoc, relNerveArrowToSrcMap, IsPullback.lift_fst]
  change legOne A G₀ hG₀ ≫ relNerveArrowToEdgeMap A.F0 deltaFace1 (A.m0ZeroFib G₀ hG₀) ≫
    arrowEndpoint A.M0 0 = _
  rw [← Category.assoc, legOne]
  erw [A.fiberOneRawToLeg_comp_edgeMap G₀ hG₀]
  rw [Category.assoc, Category.assoc, arrowEndpoint_eq_evalAtVertex,
    pre_comp_evalAtVertex_eq]
  exact congrArg (fun x ↦ _ ≫ _ ≫ evalAtVertex x A.M0)
    (ComposableArrows.ext₀ rfl)

private theorem rawSrc_zero :
    legZero A G₀ hG₀ ≫ relNerveArrowToSrcMap A.F0 deltaFace0 (A.m0ZeroFib G₀ hG₀) =
      rawSrc A G₀ hG₀ := by
  apply (isPullback_relativeNerveFiber A.F0 (deltaObj 1)).hom_ext
  · rw [rawSrc_inclusion, Category.assoc, relNerveArrowToSrcMap, IsPullback.lift_fst]
    change legZero A G₀ hG₀ ≫ relNerveArrowToEdgeMap A.F0 deltaFace0 (A.m0ZeroFib G₀ hG₀) ≫
      arrowEndpoint A.M0 0 = _
    rw [← Category.assoc, legZero]
    erw [A.fiberOneRawToLeg_comp_edgeMap G₀ hG₀]
    rw [Category.assoc, Category.assoc, arrowEndpoint_eq_evalAtVertex,
      pre_comp_evalAtVertex_eq]
    exact congrArg (fun x ↦ _ ≫ _ ≫ evalAtVertex x A.M0)
      (ComposableArrows.ext₀ rfl)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option maxHeartbeats 450000 in
private theorem rawPair :
    let G := A.m0ZeroVertex G₀ hG₀
    (A.fiberOneRawIso G₀ hG₀).hom ≫
      pullback.fst (A.actMapWithArrow G) (fixedTargetSource (SSet.const G)) ≫
      A.E ◁ fixedTargetSource (SSet.const G) = rawSrc A G₀ hG₀ ≫ A.f0OneIso.hom := by
  intro G
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
    dsimp only [SimplicialMonoidAction.fiberOneRawIso]
    rw [← Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.lift_fst,
      ← Category.assoc (relNerveArrowToIso _ _ _).hom, relNerveArrowToIso_hom_fst,
      rawSrc, Category.assoc]
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
    rw [← Category.assoc (pullback.fst _ _), ← Category.assoc, A.fiberOneRawIso_hom_arr0]
    simp only [Category.assoc, G, SimplicialMonoidAction.m0ZeroVertex]
    rw [fixedTargetArrowFiberIso_source, ← Category.assoc (pullback.snd _ _),
      ← pullback.condition, Category.assoc, ← Category.assoc (relNerveArrowToIso _ _ _).hom,
      relNerveArrowToIso_hom_fst]
    rw [← A.f0OneIso_inv_comp_d0, Iso.hom_inv_id_assoc, ← rawSrc_zero, Category.assoc]

variable [A.E.Quasicategory] [A.M.Quasicategory]

private theorem enriched_pair :
    let G := A.m0ZeroVertex G₀ hG₀
    (A.enrichedStringFiberOneIso G₀ hG₀).hom ≫
      pullback.fst (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G)) ≫
      A.E ◁ ((fixedTargetArrowEq G).ι ≫ fixedTargetSource (SSet.const G)) =
    eraseOne A G₀ ≫ rawSrc A G₀ hG₀ ≫ A.f0OneIso.hom := by
  intro G
  rw [← rawPair]
  dsimp only [SimplicialMonoidAction.enrichedStringFiberOneIso]
  rw [← Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.lift_whiskerLeft,
    ← Category.assoc (Subcomplex.lift _ _), Subcomplex.lift_ι]
  rfl

private theorem enriched_action :
    let G := A.m0ZeroVertex G₀ hG₀
    let a := A.m0ZeroFib G₀ hG₀
    (A.enrichedStringFiberOneIso G₀ hG₀).hom ≫
      pullback.snd (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G)) =
    (eraseOne A G₀ ≫ legOne A G₀ hG₀) ≫
      ((relNerveArrowToIso A.F0 deltaFace1 a).hom ≫
        pullback.snd (A.F0.map deltaFace1) (fixedTargetSource (SSet.const a))) ≫
      (fixedTargetArrowFiberIso A.f0ZeroIso a).hom := by
  intro G a
  rw [Category.assoc, Category.assoc (relNerveArrowToIso _ _ _).hom,
    legOne, ← A.fiberOneRawIso_hom_arr1]
  dsimp only [SimplicialMonoidAction.enrichedStringFiberOneIso]
  rw [pullback.lift_snd, Category.assoc]
  rfl

omit [A.E.Quasicategory] [A.M.Quasicategory] in
private theorem src_vertex (y : (A.EnrichedStringFiber G₀ (deltaObj 1)) _⦋0⦌) :
    (relativeNerveFiberInclusion A.F0 (deltaObj 1)).app (op ⦋0⦌)
      ((eraseOne A G₀ ≫ rawSrc A G₀ hG₀).app (op ⦋0⦌) y) =
      (A.diagramOfString y).app (op ⦋0⦌) (nerveVertex po1_01) := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc,
    rawSrc_inclusion]
  dsimp only [eraseOne, pullback.map]
  rw [pullback.lift_fst_assoc]
  change (A.stringDiagram G₀ (deltaObj 1) ≫ evalAtVertex (nerveVertex po1_01) A.M0).app
    (op ⦋0⦌) y = _
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    ← (functionSpaceVertexEquiv _ _).apply_symm_apply
      ((A.stringDiagram G₀ (deltaObj 1)).app (op ⦋0⦌) y), evalAtVertex_app_functionSpaceVertexEquiv]
  rfl

omit [A.E.Quasicategory] [A.M.Quasicategory] in
private theorem leg_vertex (y : (A.EnrichedStringFiber G₀ (deltaObj 1)) _⦋0⦌) :
    (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) A.M0).symm
      ((relNerveArrowToEdgeMap A.F0 deltaFace1 (A.m0ZeroFib G₀ hG₀)).app (op ⦋0⦌)
        ((eraseOne A G₀ ≫ legOne A G₀ hG₀).app (op ⦋0⦌) y)) =
      nerveEdge po1_u1 ≫ A.diagramOfString y := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, legOne]
  erw [A.fiberOneRawToLeg_comp_edgeMap G₀ hG₀]
  dsimp only [eraseOne, pullback.map]
  rw [pullback.lift_fst_assoc]
  change (functionSpaceVertexEquiv _ _).symm
    ((A.stringDiagram G₀ (deltaObj 1) ≫ (pre (nerveEdge po1_u1)).app A.M0).app (op ⦋0⦌) y) = _
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    ← (functionSpaceVertexEquiv _ _).apply_symm_apply
      ((A.stringDiagram G₀ (deltaObj 1)).app (op ⦋0⦌) y), functionSpaceVertexEquiv_pre,
    Equiv.symm_apply_apply]
  rfl

private theorem enriched_edge (y : (A.EnrichedStringFiber G₀ (deltaObj 1)) _⦋0⦌) :
    let G := A.m0ZeroVertex G₀ hG₀
    let z := (A.enrichedStringFiberOneIso G₀ hG₀).hom.app (op ⦋0⦌) y
    let e := nerveEdge po1_u1 ≫ A.diagramOfString y
    ∀ he : (yonedaEquiv e).base.obj 1 = deltaObj 0,
      fixedTargetArrowEdge G ((pullback.snd (A.actMapWithEquiv G)
        (fixedTargetSource (SSet.const G))).app (op ⦋0⦌) z) =
        RelativeNerve.edgeTargetValue e ≫ A.F0.map (eqToHom he) ≫ A.f0ZeroIso.hom := by
  intro G z e
  unfold z
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, enriched_action,
    ← Category.assoc, NatTrans.comp_app]
  erw [ConcreteCategory.comp_apply]
  unfold G SimplicialMonoidAction.m0ZeroVertex
  rw [fixedTargetArrowEdge_fixedTargetArrowFiberIso, NatTrans.comp_app]
  erw [ConcreteCategory.comp_apply]
  have h := fixedTargetArrowEdge_relNerveArrowToIso_hom A.F0 deltaFace1 (A.m0ZeroFib G₀ hG₀)
    ((eraseOne A G₀ ≫ legOne A G₀ hG₀).app (op ⦋0⦌) y)
  dsimp only at h
  rw [leg_vertex] at h
  intro he
  rw [h he, Category.assoc]

private theorem degreeOne_coordinates
    (y : (strictFiber (A.q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌)
    (U : nerve DeltaOp.{u} ⟶ A.M0)
    (hy : A.strictStringDiagram G₀ hG₀ (deltaObj 1) y = nerveMap (jPoFiber (deltaObj 1)) ≫ U) :
    let G := A.m0ZeroVertex G₀ hG₀
    let z := (A.degreeOneIso G₀ hG₀).hom.app (op ⦋0⦌) y
    let p := (pullback.fst (A.actMapWithEquiv G) (fixedTargetSource (SSet.const G))).app
        (op ⦋0⦌) z
    let e := nerveEdge deltaFace1 ≫ U
    (relativeNerveFiberInclusion A.F0 (deltaObj 1)).app (op ⦋0⦌)
        (A.f0OneIso.inv.app (op ⦋0⦌) (p.1, (fixedTargetSource (SSet.const G)).app (op ⦋0⦌) p.2.1)) =
      U.app (op ⦋0⦌) (nerveVertex (deltaObj 1)) ∧
    ∀ he : (yonedaEquiv e).base.obj 1 = deltaObj 0,
      fixedTargetArrowEdge G ((pullback.snd (A.actMapWithEquiv G)
        (fixedTargetSource (SSet.const G))).app (op ⦋0⦌) z) =
        RelativeNerve.edgeTargetValue e ≫ A.F0.map (eqToHom he) ≫ A.f0ZeroIso.hom := by
  intro G z p e
  let x := (A.strictFiberQGIso G₀ hG₀ (deltaObj 1)).hom.app (op ⦋0⦌) y
  change A.diagramOfString x = _ at hy
  constructor
  · have h := ConcreteCategory.congr_hom (congr_app (enriched_pair A G₀ hG₀) (op ⦋0⦌)) x
    change (relativeNerveFiberInclusion A.F0 (deltaObj 1)).app (op ⦋0⦌)
      (A.f0OneIso.inv.app (op ⦋0⦌)
        (((A.enrichedStringFiberOneIso G₀ hG₀).hom ≫ pullback.fst (A.actMapWithEquiv G)
          (fixedTargetSource (SSet.const G)) ≫ A.E ◁ ((fixedTargetArrowEq G).ι ≫
            fixedTargetSource (SSet.const G))).app (op ⦋0⦌) x)) = _
    have hm : A.f0OneIso.inv.app (op ⦋0⦌)
        ((eraseOne A G₀ ≫ rawSrc A G₀ hG₀ ≫ A.f0OneIso.hom).app (op ⦋0⦌) x) =
        (eraseOne A G₀ ≫ rawSrc A G₀ hG₀).app (op ⦋0⦌) x := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [h, hm, src_vertex, hy]
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact congrArg (U.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · have h := enriched_edge A G₀ hG₀ x
    dsimp only at h
    rw [hy, ← Category.assoc, SimplicialMonoidAction.nerveEdge_comp_nerveMap_eq,
      jPoFiber_po1_u1] at h
    exact h

end OneInterval

section ConcreteAction
open HigherAlgebra.BarrBeck (DeltaOp cutTrue deltaFace1)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (nerveEdge_comp_nerveMap_eq)
open HigherToposTheory.RelativeNerve

private theorem cutOne : cutTrue.{u}.obj (deltaObj 1) = operators.obj objAM := rfl

private theorem cutZero : cutTrue.{u}.obj (deltaObj 0) = operators.obj objM := by
  change HigherAlgebra.BarrBeck.LMObj.mk _ _ = HigherAlgebra.BarrBeck.LMObj.mk _ _
  congr 1
  funext i
  rcases i with ⟨i⟩
  fin_cases i
  rfl

private theorem cutFace :
    nerveEdge (cutTrue.{u}.map deltaFace1) = nerveEdge actMor ≫ operatorIso.hom := by
  change _ = _ ≫ nerveMap operators
  rw [nerveEdge_comp_nerveMap_eq]
  unfold nerveEdge
  apply congrArg SSet.yonedaEquiv.symm
  refine ComposableArrows.ext ?_ ?_
  · intro i
    fin_cases i
    · exact cutOne
    · exact cutZero
  · intro i hi
    have hi' : i = 0 := by omega
    subst i
    apply Subtype.ext
    let H := HigherAlgebra.BarrBeck.lmToAssoc.{u}
    change H.map (cutTrue.map deltaFace1) = H.map
      (eqToHom cutOne ≫ operators.map actMor ≫ eqToHom cutZero.symm)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map,
      eqToHom_map]
    change H.map (cutTrue.map deltaFace1) = 𝟙 _ ≫ H.map (operators.map actMor) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply Subtype.ext; apply Prod.ext
    · apply Pointed.Hom.ext; funext o
      rcases o with _ | ⟨i⟩
      · rfl
      · fin_cases i <;> rfl
    · funext i
      rcases i with ⟨i⟩
      fin_cases i
      rfl

private theorem face_action {C D : SSet.{u}} (x : (LModFun C D : SSet.{u}) _⦋0⦌) :
    (nerveEdge deltaFace1 ≫ modulePlanar x) ≫
      relativeNerveReindex cutTrue (action C D).functor =
        (nerveEdge actMor ≫ overMap x.1) ≫ (actionIso C D).hom := by
  rw [modulePlanar, planarSection_edge, cutFace, moduleSection, Category.assoc,
    Iso.hom_inv_id_assoc, Category.assoc]

private theorem face_value {I J L : Type u} [SmallCategory I] [SmallCategory J] [SmallCategory L]
    (U : I ⥤ L) (V : J ⥤ L) (F : L ⥤ SSet.{u}) {T : J ⥤ SSet.{u}} (ht : T = V ⋙ F)
    (x : Simplex (U ⋙ F) 1) (y : Simplex T 1)
    (he : (relativeNerveReindex U F).app (op ⦋1⦌) x =
      (eqToHom (congrArg relativeNerve ht) ≫ relativeNerveReindex V F).app (op ⦋1⦌) y)
    (i : Fin 2) {a : I} {b : J}
    (ha : x.base.obj i = a) (hb : y.base.obj i = b) (hab : U.obj a = V.obj b) :
    (x.value i ≫ (U ⋙ F).map (eqToHom ha)) ≫ F.map (eqToHom hab) =
      (y.value i ≫ T.map (eqToHom hb)) ≫ eqToHom (congrArg (fun R : J ⥤ SSet.{u} ↦ R.obj b) ht) := by
  subst T a b
  rw [eqToHom_refl, Category.id_comp] at he
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Category.comp_id]
  have aux (s t : Simplex F 1) (hst : s = t) (h : s.base.obj i = t.base.obj i) :
      s.value i ≫ F.map (eqToHom h) = t.value i := by
    subst t
    rw [eqToHom_refl, F.map_id, Category.comp_id]
  exact aux _ _ he hab

private theorem source_transport {I : Type u} [SmallCategory I] (F : I ⥤ SSet.{u})
    {a : I} (s : Simplex F 1) (ha : s.base.obj 0 = a)
    (v : (F.obj a) _⦋0⦌)
    (he : (relativeNerve F).δ 1 s = (relativeNerveFiberInclusion F a).app (op ⦋0⦌) v) :
    SSet.yonedaEquiv (s.value 0 ≫ F.map (eqToHom ha)) = v := by
  have aux (x y : Simplex F 0) (h : x = y) (h₀ : x.base.obj 0 = y.base.obj 0) :
      x.value 0 ≫ F.map (eqToHom h₀) = y.value 0 := by
    subst y
    rw [eqToHom_refl, F.map_id, Category.comp_id]
  have h' := aux _ _ he ha
  change (stdSimplex.map (prefixRestriction (SimplexCategory.δ (1 : Fin 2)) 0) ≫ s.value 0) ≫
    F.map (eqToHom ha) = _ at h'
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  have id₀ (k : (Δ[0] : SSet.{u}) ⟶ Δ[0]) : k = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  change _ = stdSimplex.map (prefixInclusion (Nat.le_refl 0)) ≫ SSet.yonedaEquiv.symm v at h'
  erw [id₀ (stdSimplex.map (prefixRestriction (SimplexCategory.δ (1 : Fin 2)) 0)),
    Category.id_comp, id₀ (stdSimplex.map (prefixInclusion (Nat.le_refl 0))),
    Category.id_comp] at h'
  exact h'

private theorem right_coordinate (A : SimplicialMonoidAction.{u})
    (c d : ULift.{u} (Fin 1) → Bool) (h : c = d) (i : ULift.{u} (Fin 1)) (hd : d i = true)
    {k : SimplexCategoryᵒᵖ}
    (x : (A.functor.obj ⟨FinitePointed.obj 1, c⟩).obj k) :
    let y := (A.functor.map (eqToHom (congrArg
      (fun b ↦ HigherAlgebra.BarrBeck.LMObj.mk (FinitePointed.obj 1) b) h))).app k x
    getRight (y.1 i) ((y.2 i).trans hd) =
      SimplicialMonoidAction.getRight (x.1 i)
        ((x.2 i).trans ((congrFun h i).trans hd)) := by
  subst d
  intro y
  have he : y = x := by
    dsimp only [y]
    rw [eqToHom_refl, A.functor.map_id]
    rfl
  have aux (s t : A.E.obj k ⊕ A.M.obj k) (hs : s.isRight = true) (ht : t.isRight = true)
      (hst : s = t) : getRight s hs = SimplicialMonoidAction.getRight t ht := by
    subst t
    cases s with
    | inl _ => cases hs
    | inr _ => rfl
  exact aux _ _ _ _ (congrArg (fun w ↦ w.1 i) he)

private theorem projection_cutZero (C D : SSet.{u}) :
    (action C D).functor.map (eqToHom cutZero) ≫
      projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D) =
      (action C D).f0ZeroIso.hom := by
  apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro x
  exact right_coordinate (action C D) (fun i ↦ decide (i.down.val = 0)) (fun _ ↦ true)
    (by funext i; rcases i with ⟨i⟩; fin_cases i; rfl) ⟨0⟩ rfl x

variable {C D : SSet.{u}}

private theorem moduleAction_base (x : (LModFun C D : SSet.{u}) _⦋0⦌) :
    (SSet.yonedaEquiv (nerveEdge actMor ≫ overMap x.1)).base = ComposableArrows.mk₁ actMor := by
  change (ActFunProj C D).app (op ⦋1⦌) (SSet.yonedaEquiv (nerveEdge actMor ≫ overMap x.1)) = _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, overMap_over, Category.comp_id]
  rfl

private theorem planarAction_base (x : (LModFun C D : SSet.{u}) _⦋0⦌) :
    (SSet.yonedaEquiv (nerveEdge deltaFace1 ≫ modulePlanar x)).base =
      ComposableArrows.mk₁ deltaFace1 := by
  change ((action C D).p0.app (op ⦋1⦌) (SSet.yonedaEquiv
    (nerveEdge deltaFace1 ≫ modulePlanar x))) = _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, modulePlanar_over, Category.comp_id]
  rfl

private theorem face_values (x : (LModFun C D : SSet.{u}) _⦋0⦌)
    (i : Fin 2) {a : DeltaOp.{u}} {b : LMObj.{u}}
    (ha : (SSet.yonedaEquiv (nerveEdge deltaFace1 ≫ modulePlanar x)).base.obj i = a)
    (hb : (SSet.yonedaEquiv (nerveEdge actMor ≫ overMap x.1)).base.obj i = b)
    (hab : cutTrue.obj a = operators.obj b) :
    ((SSet.yonedaEquiv (nerveEdge deltaFace1 ≫ modulePlanar x)).value i ≫
        (action C D).F0.map (eqToHom ha)) ≫ (action C D).functor.map (eqToHom hab) =
      (SSet.yonedaEquiv (nerveEdge actMor ≫ overMap x.1)).value i ≫ (FFun C D).map (eqToHom hb) := by
  have h := congrArg SSet.yonedaEquiv (face_action x)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h
  have hv := face_value cutTrue operators (action C D).functor (actionFunctor C D)
    (SSet.yonedaEquiv (nerveEdge deltaFace1 ≫ modulePlanar x))
    (SSet.yonedaEquiv (nerveEdge actMor ≫ overMap x.1)) h i ha hb hab
  exact hv.trans (Category.comp_id _)

private theorem action_edge_eq (x : (LModFun C D : SSet.{u}) _⦋0⦌)
    (ha : (SSet.yonedaEquiv (nerveEdge deltaFace1 ≫ modulePlanar x)).base.obj 1 = deltaObj 0) :
    RelativeNerve.edgeTargetValue (nerveEdge deltaFace1 ≫ modulePlanar x) ≫
      (action C D).F0.map (eqToHom ha) ≫ (action C D).f0ZeroIso.hom =
        SSet.yonedaEquiv.symm (actionEdge x).edge := by
  have hb : (SSet.yonedaEquiv (nerveEdge actMor ≫ overMap x.1)).base.obj 1 = objM :=
    congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 1) (moduleAction_base x)
  have h := face_values x 1 ha hb cutZero
  have h' := congrArg (· ≫ projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D)
    (@actOnFun_nat C D)) h
  erw [Category.assoc, Category.assoc, projection_cutZero, Category.assoc] at h'
  refine h'.trans ?_
  unfold actionEdge
  dsimp only
  erw [Equiv.symm_apply_apply]
  rfl

private theorem action_pair_eq (x : (LModFun C D : SSet.{u}) _⦋0⦌)
    (p : ((action C D).E ⊗ (action C D).M) _⦋0⦌)
    (hp : (relativeNerveFiberInclusion (action C D).F0 (deltaObj 1)).app (op ⦋0⦌)
        ((action C D).f0OneIso.inv.app (op ⦋0⦌) p) =
      (modulePlanar x).app (op ⦋0⦌) (nerveVertex (deltaObj 1))) :
    p = actionPair x := by
  let A := action C D
  let s := SSet.yonedaEquiv (nerveEdge deltaFace1 ≫ modulePlanar x)
  have ha : s.base.obj 0 = deltaObj 1 :=
    congrArg (fun c : ComposableArrows DeltaOp 1 ↦ c.obj 0) (planarAction_base x)
  have hb : (SSet.yonedaEquiv (nerveEdge actMor ≫ overMap x.1)).base.obj 0 = objAM :=
    congrArg (fun c : ComposableArrows LMObj 1 ↦ c.obj 0) (moduleAction_base x)
  have h := face_values x 0 ha hb cutOne
  have hi : (action C D).functor.map (eqToHom cutOne) = 𝟙 _ :=
    (action C D).functor.map_id _
  erw [hi, Category.comp_id] at h
  have hδ : A.M0.δ 1 s = (modulePlanar x).app (op ⦋0⦌) (nerveVertex (deltaObj 1)) := by
    unfold s
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg ((modulePlanar x).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hv := source_transport A.F0 s ha (A.f0OneIso.inv.app (op ⦋0⦌) p) (hδ.trans hp.symm)
  have hm := congrArg (A.f0OneIso.hom.app (op ⦋0⦌)) hv
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id] at hm
  refine Eq.trans hm.symm ?_
  unfold s
  rw [h]
  rfl

private theorem final_match [C.Quasicategory] (x : (LModFun C D : SSet.{u}) _⦋0⦌)
    (hc : isClassifyingEndomorphism (actionPair x).1 (actionPair x).2
      ((forgetFun C D).app (op ⦋0⦌) x) (actionEdge x))
    {T : ((ihom C).obj C) _⦋0⦌} {G' G : ((ihom D).obj C) _⦋0⦌}
    (z : (fixedTargetArrowFiber (SSet.const G : (Δ[0] : SSet.{u}) ⟶ _)) _⦋0⦌)
    (hp : (T, G') = actionPair x)
    (he : fixedTargetArrowEdge G z = SSet.yonedaEquiv.symm (actionEdge x).edge)
    {P : Prop} (hh : ∀ a : ((ihom D).obj C).Edge (actOnFun T G') G,
      fixedTargetArrowEdge G z = SSet.yonedaEquiv.symm a.edge →
      (P ↔ isClassifyingEndomorphism T G' G a)) : P := by
  have hT : T = (actionPair x).1 := congrArg Prod.fst hp
  have hG' : G' = (actionPair x).2 := congrArg Prod.snd hp
  have hG : G = (forgetFun C D).app (op ⦋0⦌) x := by
    have h := HigherAlgebra.BarrBeck.fixedTargetArrowEdge_target G z
    rw [he] at h
    refine h.symm.trans ?_
    have h' : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (actionEdge x).edge =
        SSet.yonedaEquiv.symm ((forgetFun C D).app (op ⦋0⦌) x) := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, (actionEdge x).tgt_eq]
    replace h' := congrArg SSet.yonedaEquiv h'
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    exact h'
  subst T G' G
  exact (hh (actionEdge x) he).2 hc

set_option maxHeartbeats 650000 in
private theorem degreeOne_classifying [C.Quasicategory] {G : D ⟶ C}
    {x : (LModFun C D : SSet.{u}) _⦋0⦌} (hx : IsEndomorphismMonad G x)
    (G₀ : (action C D).M0 _⦋0⦌)
    (hG₀ : (action C D).p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0))
    (y : (strictFiber ((action C D).q_G G₀ hG₀) (nerveVertex (deltaObj 1))) _⦋0⦌)
    (hy : (action C D).strictStringDiagram G₀ hG₀ (deltaObj 1) y =
      nerveMap (HigherAlgebra.BarrBeck.jPoFiber (deltaObj 1)) ≫ modulePlanar x) :
    LeanFormalizations.Quasicategories.IsFinal _ y := by
  have h := degreeOne_coordinates (action C D) G₀ hG₀ y (modulePlanar x) hy
  have ha : (SSet.yonedaEquiv (nerveEdge deltaFace1 ≫ modulePlanar x)).base.obj 1 = deltaObj 0 :=
    congrArg (fun c : ComposableArrows DeltaOp 1 ↦ c.obj 1) (planarAction_base x)
  exact final_match x hx.2 _ (action_pair_eq x _ h.1) ((h.2 ha).trans (action_edge_eq x ha))
    (degreeOne_final_iff_classifying G₀ hG₀ y)

open LeanFormalizations.Quasicategories (boundaryLastVertex)
open HigherAlgebra.BarrBeck (jPoFiber)

/-- The planar restriction of an endomorphism monad admits every terminal
filler among planar modules with fixed underlying value. -/
private theorem planarFiller_of_classifying [C.Quasicategory] {G : D ⟶ C}
    {x : (LModFun C D : SSet.{u}) _⦋0⦌} (hx : IsEndomorphismMonad G x)
    {m : ℕ} (F : nerve DeltaOp.{u} ⊗ (∂Δ[m+1] : SSet.{u}) ⟶ (action C D).M0)
    (hF : F ≫ (action C D).p0 = fst _ _)
    (G₀ : (action C D).M0 _⦋0⦌)
    (h₀ : lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 _) ≫ F = SSet.const G₀)
    (hen : ∀ (z : (∂Δ[m+1] : SSet.{u}) _⦋0⦌) (n : DeltaOp.{u}),
      (action C D).IsEnrichedFiberDiagram n
        (nerveMap (jPoFiber n) ≫ lift (𝟙 _) (SSet.const z) ≫ F))
    (hl : lift (𝟙 _) (SSet.const (boundaryLastVertex m)) ≫ F = modulePlanar x) :
    ∃ L : nerve DeltaOp.{u} ⊗ (Δ[m + 1] : SSet.{u}) ⟶ (action C D).M0,
      L ≫ (action C D).p0 = fst _ _ ∧
      lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 _) ≫ L = SSet.const G₀ ∧
      (nerve DeltaOp.{u} ◁ ∂Δ[m+1].ι) ≫ L = F := by
  have hG₀ : (action C D).p0.app (op ⦋0⦌) G₀ = ComposableArrows.mk₀ (deltaObj 0) := by
    have h := congrArg (· ≫ (action C D).p0) h₀
    rw [Category.assoc, hF, CartesianMonoidalCategory.lift_fst, SSet.const_comp] at h
    trans nerveVertex (deltaObj 0)
    · simpa using ConcreteCategory.congr_hom (congr_app h.symm (op ⦋0⦌)) (boundaryLastVertex m)
    · exact ComposableArrows.ext₀ rfl
  apply planarFiller_of_one (action C D) hF G₀ hG₀ h₀ hen
  intro y hy
  rw [hl] at hy
  exact degreeOne_classifying hx G₀ hG₀ y hy

end ConcreteAction
/-! ### Descent to the fiber over the prescribed module functor -/

section ModuleDescent

open HigherAlgebra.BarrBeck (DeltaOp cutTrue jPoFiber)
open LeanFormalizations.Quasicategories (boundaryLastVertex)

open HigherAlgebra.Recollements (categoricalEquivalences_httRightMappingSpaceMap_iff
  categoricalEquivalences_rightMappingSpaceMap_of_isPullback)

/-- Full faithfulness descends to the fixed-object fibers of inner fibrations. -/
private theorem fixedObject_ff {B X Y : SSet.{u}} [B.Quasicategory]
    {p : X ⟶ B} {q : Y ⟶ B} [InnerFibration p] [InnerFibration q]
    (v : B _⦋0⦌) (f : X ⟶ Y) (hf : SimplicialMap.IsFullyFaithful f) (h : f ≫ q = p)
    (g : strictFiber p v ⟶ strictFiber q v)
    (hg : g ≫ pullback.fst q (SSet.const v) = pullback.fst p (SSet.const v) ≫ f) :
    SimplicialMap.IsFullyFaithful g := by
  have := SSet.quasicategory_of_innerFibration p
  have := SSet.quasicategory_of_innerFibration q
  have := quasicategory_strictFiber (p := p) v
  have := quasicategory_strictFiber (p := q) v
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
  intro x y
  rw [← categoricalEquivalences_httRightMappingSpaceMap_iff]
  refine categoricalEquivalences_rightMappingSpaceMap_of_isPullback
    (IsPullback.of_hasPullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _))
    (IsPullback.of_hasPullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _))
    (mB := f) (mD := 𝟙 _) (mE := 𝟙 _) hg.symm (stdSimplex.isTerminalObj₀.hom_ext _ _)
    ((Category.comp_id p).trans h.symm) (by simp) x y ?_ ?_ ?_
  · rw [categoricalEquivalences_httRightMappingSpaceMap_iff]
    exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
      f).1 hf _ _
  all_goals
    rw [categoricalEquivalences_httRightMappingSpaceMap_iff,
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_id]
    exact hasSimplicialHomotopyInverse_of_isIso _

variable (A : SimplicialMonoidAction.{u})

private abbrev Planar := FunOver (𝟙 (nerve DeltaOp.{u})) A.p0
private abbrev mixedProjection := pullback.fst ((ihom (nerve DeltaOp.{u})).map A.p0)
  (functionSpaceDiagramPoint (𝟙 (nerve DeltaOp.{u})))

private def atZero := mixedProjection A ≫ evalAtVertex (nerveVertex (deltaObj 0)) A.M0
private def moduleIn : A.M ⟶ A.M0 :=
  A.f0ZeroIso.inv ≫ relativeNerveFiberInclusion A.F0 (deltaObj 0)

private theorem mono_moduleIn : Mono (moduleIn A) := by
  constructor
  intro K f g h
  apply (cancel_mono A.f0ZeroIso.inv).1
  apply (isPullback_relativeNerveFiber A.F0 (deltaObj 0)).hom_ext
  · rw [Category.assoc, Category.assoc]
    exact h
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem exists_planarForget [A.E.Quasicategory] [A.M.Quasicategory] :
    ∃ p : Planar A ⟶ A.M, InnerFibration p ∧ p ≫ moduleIn A = atZero A := by
  let z := nerveVertex (deltaObj.{u} 0)
  let i : (Δ[0] : SSet.{u}) ⟶ nerve DeltaOp.{u} := SSet.const z
  have : Mono i := stdSimplex.isTerminalObj₀.mono_from i
  let r := sectionSpaceRestrictTo A.p0 i (Category.comp_id i)
  have hr : categoricalFibrations r :=
    categoricalFibrations_sectionSpaceRestrictTo
      A.isCocartesianFibration_p0.categoricalFibrations_of_arbitrary_base i (Category.comp_id i)
  have : InnerFibration r := ((SSet.quasicategoryIsofibrations_iff r).1
    (categoricalFibrations_le_quasicategoryIsofibrations r hr)).1
  let o := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  obtain ⟨e, he⟩ := exists_overMappingSpace_iso_fiber
    (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext) o i A.p0 (by simp [i] : i.app (op ⦋0⦌) o = z)
  let t : A.F0.obj (deltaObj 0) ≅ pullback A.p0 i := (isPullback_relativeNerveFiber A.F0 (deltaObj 0)).isoPullback
  refine ⟨r ≫ e.hom ≫ t.inv ≫ A.f0ZeroIso.hom, (SSet.innerFibration_iff _).2
    (SSet.innerFibrations.comp_mem r _ (mem_innerFibrations r) (SSet.innerFibrations.of_isIso _)),
    ?_⟩
  have ht : t.inv ≫ relativeNerveFiberInclusion A.F0 (deltaObj 0) = pullback.fst A.p0 i :=
    (isPullback_relativeNerveFiber A.F0 (deltaObj 0)).isoPullback_inv_fst
  rw [moduleIn, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ht, he, ← Category.assoc, sectionSpaceRestrictTo_fst, Category.assoc, atZero,
    HigherAlgebra.BarrBeck.SimplicialMonoidAction.pre_comp_evalAtVertex_eq]
  simp [i, z, mixedProjection]

variable {C D : SSet.{u}}
private abbrev cutBase : nerve DeltaOp.{u} ⟶ LM.{u} := nerveMap cutTrue ≫ operatorIso.inv
private abbrev cutTotal (C D : SSet.{u}) : (action C D).M0 ⟶ ActFun C D :=
  relativeNerveReindex cutTrue (action C D).functor ≫ (actionIso C D).inv

private theorem cutPullback :
    IsPullback (cutTotal C D) (action C D).p0 (ActFunProj C D) cutBase := by
  have h : IsPullback (actionIso C D).inv (relativeNerveProjection (action C D).functor)
      (ActFunProj C D) operatorIso.inv := by
    apply IsPullback.of_horiz_isIso
    constructor
    rw [← cancel_mono operatorIso.hom, Category.assoc, ← actionIso_projection,
      Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (isPullback_relativeNerveReindex cutTrue (action C D).functor).paste_horiz h

private theorem cutBase_zero :
    cutBase.{u}.app (op ⦋0⦌) (nerveVertex (deltaObj 0)) = nerveEquiv.symm objM := by
  apply (ConcreteCategory.bijective_of_isIso (operatorIso.hom.app (op ⦋0⦌))).injective
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, cutBase, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact ComposableArrows.ext₀ cutZero

private theorem fiber_change {I : Type u} [SmallCategory I]
    {F T : I ⥤ SSet.{u}} (h : F = T) (a : I) :
    relativeNerveFiberInclusion F a ≫ eqToHom (congrArg relativeNerve h) =
      eqToHom (congrArg (fun R : I ⥤ SSet.{u} ↦ R.obj a) h) ≫ relativeNerveFiberInclusion T a := by
  subst T
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

private theorem cutTotal_zero :
    relativeNerveFiberInclusion (FFun C D) objM =
      projM (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D) (@actOnFun_nat C D) ≫
        moduleIn (action C D) ≫ cutTotal C D := by
  rw [← cancel_mono (actionIso C D).hom]
  have hab : (action C D).functor.map (eqToHom cutZero) ≫
      relativeNerveFiberInclusion (action C D).functor (operators.obj objM) =
    relativeNerveFiberInclusion (action C D).functor (cutTrue.obj (deltaObj 0)) := by
    have aux {a b : HigherAlgebra.BarrBeck.LMObj.{u}} (h : a = b) :
        (action C D).functor.map (eqToHom h) ≫ relativeNerveFiberInclusion (action C D).functor b =
        relativeNerveFiberInclusion (action C D).functor a := by
      subst b
      rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
    exact aux cutZero
  have hh := fiber_change (actionFunctor C D) objM
  have h : relativeNerveFiberInclusion (FFun C D) objM ≫ (actionIso C D).hom =
      relativeNerveFiberInclusion (action C D).functor (operators.obj objM) := by
    erw [actionIso, Iso.trans_hom, eqToIso.hom, asIso_hom, ← Category.assoc, hh,
      eqToHom_refl, Category.id_comp]
    rfl
  have ht : cutTotal C D ≫ (actionIso C D).hom =
      relativeNerveReindex cutTrue (action C D).functor := by
    rw [cutTotal, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h, Category.assoc]
  erw [Category.assoc (moduleIn _), ht]
  apply (cancel_epi ((action C D).functor.map (eqToHom cutZero))).1
  erw [hab, ← Category.assoc,
    projection_cutZero]
  erw [moduleIn, Category.assoc, Iso.hom_inv_id_assoc]
  exact (relativeNerveFiberInclusion_reindex cutTrue (action C D).functor _).symm

private abbrev moduleMap (C D : SSet.{u}) :=
  (LModFun C D).ι ≫ pullback.fst ((ihom LM.{u}).map (ActFunProj C D))
    (functionSpaceDiagramPoint (𝟙 LM.{u}))

set_option maxHeartbeats 450000 in
private theorem moduleMap_zero :
    moduleMap C D ≫ evalAtVertex (nerveEquiv.symm objM) (ActFun C D) =
      forgetFun C D ≫ moduleIn (action C D) ≫ cutTotal C D := by
  rw [forgetFun, forgetModule]
  rw [Category.assoc (IsPullback.lift _ _ _ _)]
  erw [← cutTotal_zero (C := C) (D := D)]
  erw [IsPullback.lift_fst, comp_evalAtVertex]

private abbrev restrictCut (C D : SSet.{u}) : (LModFun C D : SSet.{u}) ⟶
    FunOver cutBase (ActFunProj C D) :=
  (LModFun C D).ι ≫ sectionSpaceRestrictTo (ActFunProj C D) cutBase (Category.comp_id cutBase)

private theorem exists_planarRestriction
    (h : SimplicialMap.IsFullyFaithful (restrictCut C D)) :
    ∃ r : (LModFun C D : SSet.{u}) ⟶ Planar (action C D),
      SimplicialMap.IsFullyFaithful r ∧
      r ≫ mixedProjection (action C D) ≫ (ihom (nerve DeltaOp.{u})).map (cutTotal C D) =
        moduleMap C D ≫ (pre cutBase).app (ActFun C D) := by
  obtain ⟨e, he⟩ := HigherAlgebra.Quasicategory.exists_overMappingSpace_iso_of_isPullback
    (cutPullback (C := C) (D := D)) (Category.id_comp cutBase)
  refine ⟨restrictCut C D ≫ e.inv,
    h.comp ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1, ?_⟩
  rw [mixedProjection, ← he, Category.assoc, Iso.inv_hom_id_assoc,
    restrictCut, Category.assoc]
  erw [sectionSpaceRestrictTo_fst, moduleMap, Category.assoc]
  rfl

variable {r : (LModFun C D : SSet.{u}) ⟶ Planar (action C D)}
  (hr : r ≫ mixedProjection (action C D) ≫ (ihom (nerve DeltaOp.{u})).map (cutTotal C D) =
    moduleMap C D ≫ (pre cutBase).app (ActFun C D))

set_option maxHeartbeats 450000 in
include hr in
private theorem restriction_zero :
    r ≫ atZero (action C D) = forgetFun C D ≫ moduleIn (action C D) := by
  apply cutPullback.hom_ext
  · rw [atZero, Category.assoc, Category.assoc]
    erw [Category.assoc (forgetFun C D), ← moduleMap_zero (C := C) (D := D)]
    erw [← ihom_map_comp_evalAtVertex, ← Category.assoc (mixedProjection _),
      ← Category.assoc r, hr, Category.assoc,
      HigherAlgebra.BarrBeck.SimplicialMonoidAction.pre_comp_evalAtVertex_eq, cutBase_zero]
  · have hh : moduleIn (action C D) ≫ (action C D).p0 =
        SSet.const (nerveVertex (deltaObj 0)) := by
      rw [moduleIn, Category.assoc, SimplicialMonoidAction.p0,
        (isPullback_relativeNerveFiber (action C D).F0 (deltaObj 0)).w]
      erw [SSet.comp_const]
      rfl
    erw [Category.assoc (forgetFun C D), hh, SSet.comp_const, Category.assoc, atZero,
      Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc (mixedProjection _),
      mixedProjection, pullback.condition]
    simp [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, evalAtVertex_app_functionSpaceVertexEquiv]

open HigherAlgebra.Quasicategory (functionSpaceVertexEquiv_symm_fst)
private theorem modulePlanar_cut (x : (LModFun C D : SSet.{u}) _⦋0⦌) :
    modulePlanar x ≫ cutTotal C D = cutBase ≫ overMap x.1 := by
  rw [modulePlanar, cutTotal, ← Category.assoc, planarSection, IsPullback.lift_fst,
    moduleSection, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    cutBase, Category.assoc]

private theorem overMap_eq {S P X : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S}
    (v : (FunOver a p) _⦋0⦌) :
    overMap v = (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) v).left := by
  have h := overMappingSpaceVertexEquiv_symm_apply (Over.mk a) (Over.mk p)
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) v)
  rw [Equiv.symm_apply_apply] at h
  change (sectionSpaceHomEquiv p a Δ[0] (SSet.yonedaEquiv.symm v)).val =
    fst P Δ[0] ≫ _ at h
  rw [overMap, h, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

include hr in
private theorem restriction_vertex (x : (LModFun C D : SSet.{u}) _⦋0⦌) :
    overMap (r.app (op ⦋0⦌) x) = modulePlanar x := by
  apply cutPullback.hom_ext
  · rw [modulePlanar_cut]
    rw [overMap_eq, overMap_eq]
    rw [← functionSpaceVertexEquiv_symm_fst, ← functionSpaceVertexEquiv_symm_fst]
    apply (functionSpaceVertexEquiv _ _).injective
    rw [← SSet.functionSpaceVertexEquiv_post, Equiv.apply_symm_apply,
      ← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (congr_app hr _) x
  · rw [overMap_over, modulePlanar_over]

private theorem final_of_full_image_fillers {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {j : X ⟶ Y} (h : SimplicialMap.IsFullyFaithful j) (x : X _⦋0⦌)
    (hf : ∀ (m : ℕ) (f : (∂Δ[m+1] : SSet.{u}) ⟶ Y),
      (∀ z, ∃ y, j.app (op ⦋0⦌) y = f.app (op ⦋0⦌) z) →
      f.app (op ⦋0⦌) (boundaryLastVertex m) = j.app (op ⦋0⦌) x →
      ∃ l : Δ[m+1] ⟶ Y, ∂Δ[m+1].ι ≫ l = f) : IsFinal _ x := by
  have : (fullVertexImage j : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  apply isFinal_of_isFullyFaithful
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      ((isCategoricalEquivalence_toFullVertexImage_iff j).2 h)).1
  intro m g hg
  let i := (fullVertexImage j).ι
  have hi : toFullVertexImage j ≫ i = j := toFullVertexImage_ι j
  have hmem (z : (∂Δ[m+1] : SSet.{u}) _⦋0⦌) :
      ∃ y, j.app (op ⦋0⦌) y = (g ≫ i).app (op ⦋0⦌) z := by
    obtain ⟨y,hy⟩ := surjective_toFullVertexImage_vertices j (g.app (op ⦋0⦌) z)
    exact ⟨y, (ConcreteCategory.congr_hom (congr_app hi.symm _) y).trans
      (congrArg (i.app (op ⦋0⦌)) hy)⟩
  obtain ⟨l, hl⟩ := hf m (g ≫ i) hmem (by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hg, ← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app, hi])
  have hl' : Subcomplex.range l ≤ fullVertexImage j := by
    refine range_le_fullSubcategory_of_vertices _ l fun z ↦ ?_
    let z' : (∂Δ[m+1] : SSet.{u}) _⦋0⦌ :=
      ⟨z, by rw [boundary_obj_eq_univ 0 (m+1) m.succ_pos]; trivial⟩
    obtain ⟨y, hy⟩ := hmem z'
    rw [← hl] at hy
    exact ⟨y, hy⟩
  exact ⟨Subcomplex.lift l hl', (cancel_mono i).1 (by
    rw [Category.assoc, show i = (fullVertexImage j).ι from rfl, Subcomplex.lift_ι]
    exact hl)⟩

private abbrev planarUncurry {K : SSet.{u}} (f : K ⟶ Planar A) :=
  (overMappingSpaceHomEquiv (Over.mk (𝟙 (nerve DeltaOp.{u}))) (Over.mk A.p0) K f).val

private theorem atZero_family {K : SSet.{u}} (f : K ⟶ Planar A) :
    lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 _) ≫ planarUncurry A f =
      f ≫ atZero A := by
  rw [atZero, ← Category.assoc, comp_evalAtVertex]
  rfl

private theorem planar_lift {p : Planar A ⟶ A.M} (hp : p ≫ moduleIn A = atZero A)
    {v : A.M _⦋0⦌} {m : ℕ} (g : (∂Δ[m+1] : SSet.{u}) ⟶ strictFiber p v)
    (L : nerve DeltaOp.{u} ⊗ (Δ[m+1] : SSet.{u}) ⟶ A.M0)
    (hL : L ≫ A.p0 = fst _ _)
    (h₀ : lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 _) ≫ L =
      SSet.const ((moduleIn A).app (op ⦋0⦌) v))
    (he : (nerve DeltaOp.{u} ◁ ∂Δ[m+1].ι) ≫ L =
      planarUncurry A (g ≫ pullback.fst p (SSet.const v))) :
    ∃ l : Δ[m+1] ⟶ strictFiber p v, ∂Δ[m+1].ι ≫ l = g := by
  let H := overMappingSpaceHomEquiv (Over.mk (𝟙 (nerve DeltaOp.{u}))) (Over.mk A.p0)
  let l := (H Δ[m+1]).symm ⟨L, hL.trans (Category.comp_id _).symm⟩
  have hl : planarUncurry A l = L := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have := mono_moduleIn A
  have hw : l ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const v := by
    apply (cancel_mono (moduleIn A)).1
    rw [Category.assoc, hp, ← atZero_family, hl, h₀, SSet.comp_const, SSet.const_comp]
  refine ⟨pullback.lift l (stdSimplex.isTerminalObj₀.from _) hw, pullback.hom_ext ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  rw [Category.assoc, pullback.lift_fst]
  apply (H (∂Δ[m+1] : SSet.{u})).injective
  apply Subtype.ext
  change planarUncurry A _ = _
  rw [planarUncurry, HigherAlgebra.BarrBeck.overMappingSpaceHomEquiv_nat]
  exact (congrArg ((_ ◁ ∂Δ[m+1].ι) ≫ ·) hl).trans he

include hr in
private theorem fixedFiller [C.Quasicategory] {G : D ⟶ C}
    {x : (LModFun C D : SSet.{u}) _⦋0⦌} (hx : IsEndomorphismMonad G x)
    (p : Planar (action C D) ⟶ (ihom D).obj C)
    (hp : p ≫ moduleIn (action C D) = atZero (action C D))
    {m : ℕ} (g : (∂Δ[m+1] : SSet.{u}) ⟶ strictFiber p (functionSpaceVertexEquiv D C G))
    (hmem : ∀ z, ∃ x, r.app (op ⦋0⦌) x =
      (g ≫ pullback.fst p (SSet.const (functionSpaceVertexEquiv D C G))).app (op ⦋0⦌) z)
    (hlast : (g ≫ pullback.fst p (SSet.const (functionSpaceVertexEquiv D C G))).app (op ⦋0⦌)
      (boundaryLastVertex m) = r.app (op ⦋0⦌) x) :
    ∃ l : Δ[m+1] ⟶ strictFiber p (functionSpaceVertexEquiv D C G), ∂Δ[m+1].ι ≫ l = g := by
  let A := action C D
  let v := functionSpaceVertexEquiv D C G
  let t := g ≫ pullback.fst p (SSet.const v)
  let F := planarUncurry A t
  have hF : F ≫ A.p0 = fst _ _ := (overMappingSpaceHomEquiv (Over.mk (𝟙 (nerve DeltaOp.{u})))
    (Over.mk A.p0) _ t).property.trans (Category.comp_id _)
  have h₀ : lift (SSet.const (nerveVertex (deltaObj 0))) (𝟙 _) ≫ F =
      SSet.const ((moduleIn A).app (op ⦋0⦌) v) := by
    unfold F
    erw [atZero_family, ← hp, ← Category.assoc, show t ≫ p = SSet.const v by
      unfold t
      rw [Category.assoc, pullback.condition, SSet.comp_const,
        SSet.comp_const], SSet.const_comp]
    rfl
  have hvertex (z : (∂Δ[m+1] : SSet.{u}) _⦋0⦌) {y : (LModFun C D : SSet.{u}) _⦋0⦌}
      (hy : t.app (op ⦋0⦌) z = r.app (op ⦋0⦌) y) :
      lift (𝟙 _) (SSet.const z) ≫ F = modulePlanar y := by
    rw [← restriction_vertex hr, ← hy, overMap_eq, sectionAtVertex]
  obtain ⟨L,hL,hL₀,hLe⟩ := planarFiller_of_classifying hx F hF _ h₀
    (fun z n ↦ by
      obtain ⟨y, hy⟩ := hmem z
      erw [hvertex z hy.symm]
      exact modulePlanar_enriched y n)
    (hvertex _ hlast)
  exact planar_lift A hp g L hL hL₀ hLe

private theorem isFinal_of_restrictCut [C.Quasicategory]
    (h : SimplicialMap.IsFullyFaithful (restrictCut C D)) (G : D ⟶ C)
    (x : (LModFunOverG C D G) _⦋0⦌)
    (hx : IsEndomorphismMonad G ((pullback.fst (forgetFun C D)
      (SSet.const (functionSpaceVertexEquiv D C G) : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋0⦌) x)) :
    IsFinal _ x := by
  let A := action C D
  let v := functionSpaceVertexEquiv D C G
  obtain ⟨r, hr, he⟩ := exists_planarRestriction h
  have : (action C D).E.Quasicategory := inferInstanceAs ((ihom C).obj C).Quasicategory
  have : (action C D).M.Quasicategory := inferInstanceAs ((ihom D).obj C).Quasicategory
  obtain ⟨p, hp, hp'⟩ := exists_planarForget (action C D)
  change Planar (action C D) ⟶ (ihom D).obj C at p
  have : InnerFibration p := hp
  have hpr : r ≫ p = forgetFun C D := by
    have := mono_moduleIn (action C D)
    apply (cancel_mono (moduleIn (action C D))).1
    erw [Category.assoc, hp']
    exact restriction_zero he
  let i := SSet.const v (X := (Δ[0] : SSet.{u}))
  let π := pullback.fst (forgetFun C D) i
  let π' := pullback.fst p i
  let j : LModFunOverG C D G ⟶ strictFiber p v :=
    pullback.lift (π ≫ r) (pullback.snd (forgetFun C D) i)
      (by rw [Category.assoc, hpr]; exact pullback.condition)
  have hj : j ≫ π' = π ≫ r := pullback.lift_fst _ _ _
  obtain ⟨_, hf, _⟩ := actionFibration C D
  have : InnerFibration (forgetFun C D) :=
    innerFibration_forget (@actOnFun C D) (@actOnFun_one C D) (@actOnFun_mul C D)
      (@actOnFun_nat C D) hf
  have : (LModFunOverG C D G).Quasicategory := (quasicategory_fibers C D G).1
  have : (strictFiber p v).Quasicategory := quasicategory_strictFiber (p := p) _
  apply final_of_full_image_fillers (fixedObject_ff v r hr hpr j hj) x
  intro m g hmem hlast
  apply fixedFiller he hx p hp' g
  · intro z
    obtain ⟨y, hy⟩ := hmem z
    refine ⟨π.app (op ⦋0⦌) y, ?_⟩
    change (π ≫ r).app (op ⦋0⦌) y = _
    rw [← hj, NatTrans.comp_app, ConcreteCategory.comp_apply, hy]
    rfl
  · change (g ≫ π').app (op ⦋0⦌) _ = (π ≫ r).app (op ⦋0⦌) x
    rw [← hj, NatTrans.comp_app, ConcreteCategory.comp_apply, hlast]
    rfl

end ModuleDescent

/-- The only remaining comparison is full faithfulness of restriction of
LM modules to the true side of the planar operator category. -/
private theorem endomorphismMonad_of_restrictCut
    (h : ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
      SimplicialMap.IsFullyFaithful (restrictCut C D)) :
    HASpec.endomorphismMonad.{u} := by
  intro C D _ _ G
  obtain ⟨he, hE⟩ := endFibration C
  obtain ⟨ho, hO⟩ := objectFibration C
  obtain ⟨hf, hF⟩ := actionFibration C D
  obtain ⟨hq, hm, ha⟩ := quasicategory_actions C D
  obtain ⟨hg, ht⟩ := quasicategory_fibers C D G
  exact ⟨he, ho, hf, hE, hO, hF, hq, hm, ha, hg, ht, isFinal_of_restrictCut (h C D) G⟩
/-! ### CoCartesian descent along the inclusion of the mixed planar diagrams -/

section TrueSide

open HigherAlgebra.BarrBeck (DeltaOp deltaObj cutTrue)

open HigherAlgebra.BarrBeck (LMPlanar LMPlanarHom inclTrue cutLM
  composableArrows_map_eq_of_eq)
open HigherAlgebra.BarrBeck.SimplicialMonoidAction (nerveMap_comp_eq nerveEdge_comp_nerveMap_eq)

private def planarBase : LMPlanar.{u} ⥤ DeltaOp.{u} where
  obj x := x.simplex
  map f := f.hom

private theorem planar_chain_ext {n : ℕ} {x y : ComposableArrows LMPlanar.{u} n}
    (h : x ⋙ planarBase = y ⋙ planarBase)
    (hc : ∀ i, (x.obj i).isMod = (y.obj i).isMod) : x = y := by
  have hobj (i : Fin (n+1)) : x.obj i = y.obj i :=
    congrArg₂ LMPlanar.mk (hc i)
      (congrArg (fun z : ComposableArrows DeltaOp n ↦ z.obj i) h)
  have hi {a b : LMPlanar.{u}} (f g : a ⟶ b) (hf : planarBase.map f = planarBase.map g) :
      f = g := by
    rcases f with ⟨u,f⟩
    rcases g with ⟨v,g⟩
    change f = g at hf
    subst g
    cases u; cases v; rfl
  refine CategoryTheory.Functor.ext hobj (fun i j f ↦ hi _ _ ?_)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    eqToHom_map, eqToHom_map]
  exact composableArrows_map_eq_of_eq h (leOfHom f)

/-- During contraction to the true face the simplex coordinate stays fixed. -/
private def changeColor {n : ℕ} (x : ComposableArrows LMPlanar.{u} n)
    (t : Fin (n+1) →o Fin 2) : ComposableArrows LMPlanar.{u} n where
  obj i := ⟨decide (t i = 0) || (x.obj i).isMod, (x.obj i).simplex⟩
  map {i j} u := ⟨⟨by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rintro (h|h)
    · left
      exact le_antisymm (h ▸ t.monotone (leOfHom u)) (Fin.zero_le _)
    · exact .inr ((x.map u).colorLe.down h)⟩, (x.map u).hom⟩
  map_id i := by simp; rfl
  map_comp f g := by simp; rfl

private def toTrueCylinder :
    nerve LMPlanar.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ nerve LMPlanar.{u} where
  app d := ↾fun x ↦ changeColor x.1 (stdSimplex.objEquiv x.2).toOrderHom
  naturality := by
    intro a b f
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    rfl

private def toTrue : SSet.Homotopy (nerveMap planarBase.{u} ≫ nerveMap inclTrue) (𝟙 _) := by
  apply LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder toTrueCylinder
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact planar_chain_ext rfl (fun _ ↦ rfl)
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact planar_chain_ext rfl (fun _ ↦ rfl)

private theorem toTrue_fix :
    nerveMap inclTrue.{u} ▷ Δ[1] ≫ toTrue.h = fst _ _ ≫ nerveMap inclTrue := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x,t⟩
  refine planar_chain_ext rfl fun i ↦ ?_
  change (decide (_ = (0 : Fin 2)) || true) = true
  exact Bool.or_true _

private theorem toTrue_base : toTrue.{u}.h ≫ nerveMap planarBase = fst _ _ ≫ nerveMap planarBase := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x,t⟩
  rfl

private def constantEdge (e : (Δ[1] : SSet.{u}) ⟶ nerve DeltaOp.{u}) : Prop :=
  ∃ z, e = SSet.const z

private theorem vertical {e : (Δ[1] : SSet.{u}) ⟶ nerve LMPlanar.{u}}
    (he : constantEdge (e ≫ nerveMap planarBase)) :
    (∃ z, e = SSet.const z) ∨ (∃ a, e = nerveEdge (HigherAlgebra.BarrBeck.dropModNat.app a)) := by
  obtain ⟨z, hz⟩ := he
  obtain ⟨n, rfl⟩ : ∃ n : DeltaOp.{u}, nerveVertex n = z := ⟨z.obj 0, ComposableArrows.ext₀ rfl⟩
  let x := SSet.yonedaEquiv e
  have hb : x ⋙ planarBase = (CategoryTheory.Functor.const _).obj n := by
    have h := congrArg SSet.yonedaEquiv hz
    rw [SSet.yonedaEquiv_comp] at h
    exact h
  have hc (h : (x.obj 0).isMod = (x.obj 1).isMod) :
      ∃ z, e = SSet.const z := by
    use nerveVertex (LMPlanar.mk (x.obj 0).isMod n)
    apply SSet.yonedaEquiv.injective
    refine planar_chain_ext hb fun i ↦ ?_
    fin_cases i
    · rfl
    · exact h.symm
  cases h₀ : (x.obj 0).isMod <;> cases h₁ : (x.obj 1).isMod
  · exact .inl (hc (h₀.trans h₁.symm))
  · have t := (x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).colorLe.down h₁
    exact False.elim (Bool.noConfusion (t.symm.trans h₀))
  · refine .inr ⟨n, ?_⟩
    apply SSet.yonedaEquiv.injective
    unfold nerveEdge
    erw [Equiv.apply_symm_apply]
    refine planar_chain_ext ?_ fun i ↦ ?_
    · exact hb.trans (by
        refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
        have hi' : i = 0 := by change i < 1 at hi; omega
        subst i
        rfl)
    · fin_cases i
      · exact h₀
      · exact h₁
  · exact .inl (hc (h₀.trans h₁.symm))

private abbrev fullCut : nerve LMPlanar.{u} ⟶ LM.{u} := nerveMap cutLM ≫ operatorIso.inv
private abbrev cutAll (C D : SSet.{u}) : (LModFun C D : SSet.{u}) ⟶
    FunOver fullCut (ActFunProj C D) :=
  (LModFun C D).ι ≫ sectionSpaceRestrictTo (ActFunProj C D) fullCut (Category.comp_id fullCut)

private theorem cutAll_vertical {C D : SSet.{u}} [C.Quasicategory]
    (x : (LModFun C D : SSet.{u}) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ nerve LMPlanar.{u})
    (he : constantEdge (e ≫ nerveMap planarBase)) :
    IsCocartesianEdge (ActFunProj C D) (e ≫ fullCut ≫ overMap x.1) := by
  have pb : IsPullback (actionIso C D).hom (ActFunProj C D)
      (relativeNerveProjection (action C D).functor) operatorIso.hom :=
    IsPullback.of_horiz_isIso ⟨actionIso_projection⟩
  rcases vertical he with ⟨z,rfl⟩ | ⟨a,rfl⟩
  · have hf := (actionFibration C D).choose_spec.1
    have : InnerFibration (ActFunProj C D) :=
      ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hf).1
    rw [SSet.const_comp]
    exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _)
  · apply isCocartesianEdge_of_isPullback pb
    rw [Category.assoc, fullCut, Category.assoc, Category.assoc, ← Category.assoc (nerveEdge _),
      nerveEdge_comp_nerveMap_eq]
    apply moduleSection_inert x
    have hh := cut_drop_inert (𝟙 a) 0 (fun i ↦ (Nat.zero_add i.val).symm)
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at hh
    exact hh

open HigherAlgebra.Quasicategory (mapsOverSubcomplex mapsOverInclusion
  exists_categoricalEquivalence_cocartesianRestriction functionSpaceVertexEquiv_symm_fst)

variable {C D : SSet.{u}}

private theorem cutAll_vertex (x : (LModFun C D : SSet.{u}) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk fullCut) (Over.mk (ActFunProj C D))
      ((cutAll C D).app (op ⦋0⦌) x)).left = fullCut ≫ overMap x.1 := by
  rw [overMap_eq, ← functionSpaceVertexEquiv_symm_fst, ← functionSpaceVertexEquiv_symm_fst]
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, cutAll, Category.assoc]
  erw [sectionSpaceRestrictTo_fst]
  rfl

private theorem inclTrue_fullCut : nerveMap inclTrue.{u} ≫ fullCut = cutBase := by
  rw [fullCut, ← Category.assoc, SimplicialMonoidAction.nerveMap_comp_eq]

private theorem trueSide_ff [C.Quasicategory]
    (h : SimplicialMap.IsFullyFaithful (cutAll C D)) :
    SimplicialMap.IsFullyFaithful (restrictCut C D) := by
  let q := ActFunProj C D
  let i := nerveMap inclTrue.{u}
  let p := nerveMap planarBase.{u}
  let P := fun f : nerve DeltaOp.{u} ⟶ ActFun C D ↦
    ∀ e, constantEdge e → IsCocartesianEdge q (e ≫ f)
  let Q := fun f : nerve LMPlanar.{u} ⟶ ActFun C D ↦
    ∀ e, constantEdge (e ≫ p) → IsCocartesianEdge q (e ≫ f)
  have hfix (x : (nerve LMPlanar.{u}) _⦋0⦌) :
      constantEdge ((lift (SSet.const x) (𝟙 _) ≫ toTrue.h) ≫ p) := by
    rw [Category.assoc, show toTrue.h ≫ p = fst _ _ ≫ p from toTrue_base,
      CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    exact ⟨_,rfl⟩
  obtain ⟨ht, hq, -⟩ := actionFibration C D
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  have : (FunOver cutBase q).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q _
  have : (FunOver fullCut q).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q _
  obtain ⟨R, hR, he⟩ := exists_categoricalEquivalence_cocartesianRestriction hq
    i p inclTrue_fullCut rfl toTrue toTrue_fix constantEdge hfix P Q
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
  have hl : Subcomplex.range (cutAll C D) ≤ mapsOverSubcomplex fullCut q Q := by
    refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
    change Q (overMappingSpaceVertexEquiv (Over.mk fullCut) (Over.mk (ActFunProj C D))
      ((cutAll C D).app (op ⦋0⦌) x)).left
    rw [cutAll_vertex]
    exact cutAll_vertical x
  let l := Subcomplex.lift (cutAll C D) hl
  have hι : l ≫ (mapsOverSubcomplex fullCut q Q).ι = cutAll C D := Subcomplex.lift_ι _ _
  have hfl : SimplicialMap.IsFullyFaithful l := by
    apply SimplicialMap.IsFullyFaithful.of_comp (g := (mapsOverSubcomplex fullCut q Q).ι)
    · rwa [hι]
    · exact isFullyFaithful_fullSubcategory_ι _
  have hfR : SimplicialMap.IsFullyFaithful R :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences R).2 he)).1
  have h₁ : R ≫ (mapsOverSubcomplex cutBase q P).ι =
      (mapsOverSubcomplex fullCut q Q).ι ≫ sectionSpaceRestrictTo q i inclTrue_fullCut := by
    apply pullback.hom_ext
    · erw [Category.assoc, Category.assoc, sectionSpaceRestrictTo_fst]
      exact hR.trans (Category.assoc _ _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₂ : l ≫ R ≫ (mapsOverSubcomplex cutBase q P).ι = restrictCut C D := by
    rw [h₁, ← Category.assoc, hι, cutAll, Category.assoc, sectionSpaceRestrictTo_comp]
    exact congrArg ((LModFun C D).ι ≫ ·) (by congr 1)
  rw [← h₂]
  exact hfl.comp (hfR.comp (isFullyFaithful_fullSubcategory_ι _))

end TrueSide

/-! ### Full faithfulness of the fixed operadic base -/

section FixedBase

open HigherAlgebra (FinitePointed nerve_hom_ext_of_edges)
open HigherAlgebra.BarrBeck (assoc_list_eq_singleton_of_inert inertPreimage_eq
  composableArrows_map_eq_of_eq)

private theorem lmEnd_id (X : LMObj.{u}) (f : X ⟶ X) (hf : lmForget.map f = 𝟙 X.base) :
    f = 𝟙 X := by
  have hi : FinitePointed.IsInert (lmForget.map f) := by
    rw [hf]
    intro j
    exact ⟨some j, rfl, fun _ h ↦ h⟩
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · exact hf
  · funext j
    have h := assoc_list_eq_singleton_of_inert (operators.map f).1 hi j
    have hj := inertPreimage_eq hi (i := j) (j := j) (by rw [hf]; rfl)
    erw [hj] at h
    exact h

private theorem lmEdge_id (x : LM.{u} _⦋1⦌) (z : LM.{u} _⦋0⦌)
    (h₀ : LM.δ 0 x = z) (h₁ : LM.δ 1 x = z)
    (hp : lmMap.app (op ⦋1⦌) x = lmMap.app (op ⦋1⦌) (LM.σ 0 z)) :
    x = LM.σ 0 z := by
  have hv (i : Fin 2) : x.obj i = z.obj 0 := by
    fin_cases i
    · exact congrArg (fun w : LM.{u} _⦋0⦌ ↦ w.obj 0) h₁
    · exact congrArg (fun w : LM.{u} _⦋0⦌ ↦ w.obj 0) h₀
  have h : x ⋙ lmForget = (CategoryTheory.Functor.const _).obj (lmForget.obj (z.obj 0)) := by
    refine hp.trans ?_
    change (LM.σ 0 z) ⋙ lmForget = _
    have hσ : LM.σ 0 z = (CategoryTheory.Functor.const _).obj (z.obj 0) := by
      have h' : z = nerveVertex (z.obj 0) := ComposableArrows.ext₀ rfl
      conv => lhs; rw [h']
      rfl
    rw [hσ]
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
      change lmForget.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp)
  have hx : x = (CategoryTheory.Functor.const _).obj (z.obj 0) := by
    refine CategoryTheory.Functor.ext hv fun i j f ↦ ?_
    have hi := lmEnd_id (z.obj 0) (eqToHom (hv i).symm ≫ x.map f ≫ eqToHom (hv j)) (by
      have hf := composableArrows_map_eq_of_eq h (leOfHom f)
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        eqToHom_map, eqToHom_map]
      change _ ≫ (x ⋙ lmForget).map (homOfLE (leOfHom f)) ≫ _ = _
      rw [hf]
      simp; rfl)
    rw [← cancel_epi (eqToHom (hv i).symm), ← cancel_mono (eqToHom (hv j))]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      CategoryTheory.Functor.const_obj_map]
    rw [← Category.assoc (eqToHom (hv i).symm) (eqToHom (hv i)), eqToHom_trans, eqToHom_refl, Category.id_comp]
    exact hi
  rw [hx]
  have h' : z = nerveVertex (z.obj 0) := ComposableArrows.ext₀ rfl
  conv => rhs; rw [h']
  rfl

private theorem vertical_const {B K : SSet.{u}} (b : B ⟶ LM.{u}) (F : B ⊗ K ⟶ LM.{u})
    (hp : F ≫ lmMap = fst _ _ ≫ b ≫ lmMap)
    (hv : ∀ v : K _⦋0⦌, lift (𝟙 _) (SSet.const v) ≫ F = b)
    (a : B _⦋0⦌) (k : K _⦋1⦌) :
    F.app (op ⦋1⦌) (B.σ 0 a, k) = LM.σ 0 (b.app (op ⦋0⦌) a) := by
  have h (v : K _⦋0⦌) : F.app (op ⦋0⦌) (a,v) = b.app (op ⦋0⦌) a := by
    have h' := ConcreteCategory.congr_hom (congr_app (hv v) (op ⦋0⦌)) a
    change F.app (op ⦋0⦌) (a,(SSet.const v : B ⟶ K).app (op ⦋0⦌) a) = b.app (op ⦋0⦌) a at h'
    simpa using h'
  apply lmEdge_id
  · erw [← SSet.δ_naturality_apply F (0 : Fin 2)]
    change F.app (op ⦋0⦌) (B.δ 0 (B.σ 0 a), K.δ 0 k) = b.app (op ⦋0⦌) a
    rw [B.δ_comp_σ_self'_apply (by rfl), h]
  · erw [← SSet.δ_naturality_apply F (1 : Fin 2)]
    change F.app (op ⦋0⦌) (B.δ 1 (B.σ 0 a), K.δ 1 k) = b.app (op ⦋0⦌) a
    rw [B.δ_comp_σ_succ'_apply (by rfl), h]
  · rw [← SSet.σ_naturality_apply]
    exact ConcreteCategory.congr_hom (congr_app hp (op ⦋1⦌)) ((B.σ 0 a, k) : (B ⊗ K) _⦋1⦌)

private theorem lm_family_const {B K : SSet.{u}} (b : B ⟶ LM.{u}) (F : B ⊗ K ⟶ LM.{u})
    (hp : F ≫ lmMap = fst _ _ ≫ b ≫ lmMap)
    (hv : ∀ v : K _⦋0⦌, lift (𝟙 _) (SSet.const v) ≫ F = b) :
    F = fst _ _ ≫ b := by
  apply nerve_hom_ext_of_edges
  rintro ⟨a,k⟩
  let t := F.app (op ⦋2⦌) (B.σ 1 a, K.σ 0 k)
  have he : t = LM.σ 1 (b.app (op ⦋1⦌) a) := by
    apply HigherAlgebra.Quasicategory.nerve_two_ext
    · unfold t
      erw [← SSet.δ_naturality_apply F (0 : Fin 3)]
      change F.app (op ⦋1⦌) (B.δ 0 (B.σ 1 a), K.δ 0 (K.σ 0 k)) = LM.δ 0 (LM.σ 1 (b.app (op ⦋1⦌) a))
      have h : B.δ 0 (B.σ 1 a) = B.σ 0 (B.δ 0 a) :=
        B.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) a
      rw [h, K.δ_comp_σ_self'_apply (by rfl), vertical_const b F hp hv, SSet.δ_naturality_apply]
      exact (LM.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).symm
    · unfold t
      erw [← SSet.δ_naturality_apply F (2 : Fin 3)]
      change F.app (op ⦋1⦌) (B.δ 2 (B.σ 1 a), K.δ 2 (K.σ 0 k)) = LM.δ 2 (LM.σ 1 (b.app (op ⦋1⦌) a))
      have h : K.δ 2 (K.σ 0 k) = K.σ 0 (K.δ 1 k) :=
        K.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) k
      rw [h, B.δ_comp_σ_succ'_apply (by rfl), LM.δ_comp_σ_succ'_apply (by rfl)]
      change F.app (op ⦋1⦌) (a, K.map (SimplexCategory.σ 0).op (K.δ 1 k)) = b.app (op ⦋1⦌) a
      rw [Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
      exact ConcreteCategory.congr_hom (congr_app (hv (K.δ 1 k)) (op ⦋1⦌)) a
  have h := congrArg (LM.δ 1) he
  unfold t at h
  erw [← SSet.δ_naturality_apply F (1 : Fin 3)] at h
  change F.app (op ⦋1⦌) (B.δ 1 (B.σ 1 a), K.δ 1 (K.σ 0 k)) = LM.δ 1 (LM.σ 1 (b.app (op ⦋1⦌) a)) at h
  rw [B.δ_comp_σ_self'_apply (by rfl), K.δ_comp_σ_succ'_apply (by rfl), LM.δ_comp_σ_self'_apply (by rfl)] at h
  exact h

open HigherAlgebra.Quasicategory (functionSpaceDiagramPoint_comp_map
  functionSpaceVertexEquiv_symm_fst)
open HigherAlgebra.BarrBeck (overMappingSpaceHomEquiv_nat)

private abbrev opSections {B X : SSet.{u}} (b : B ⟶ LM.{u}) (p : X ⟶ LM.{u}) :=
  FunOver (b ≫ lmMap) (p ≫ lmMap)
private abbrev fixedSections {B X : SSet.{u}} (b : B ⟶ LM.{u}) (p : X ⟶ LM.{u}) :=
  FunOver b p

private abbrev forgetBase {B X : SSet.{u}} (b : B ⟶ LM.{u}) (p : X ⟶ LM.{u}) : fixedSections b p ⟶ opSections b p :=
  pullback.lift (pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b))
    (pullback.snd ((ihom B).map p) (functionSpaceDiagramPoint b)) (by
      dsimp only [Over.mk_left, Over.mk_hom]
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, pullback.condition,
        Category.assoc, functionSpaceDiagramPoint_comp_map])

/-- The fixed LM diagram has no nontrivial natural endomorphism over Fin*. -/
private theorem fixed_lift {B X : SSet.{u}} (b : B ⟶ LM.{u}) (p : X ⟶ LM.{u}) {K : SSet.{u}}
    (g : K ⟶ opSections b p)
    (h : ∀ z, ∃ y, (forgetBase b p).app (op ⦋0⦌) y = g.app (op ⦋0⦌) z) :
    ∃ l : K ⟶ fixedSections b p, l ≫ forgetBase b p = g := by
  let E := overMappingSpaceHomEquiv (Over.mk b) (Over.mk p) K
  let T := overMappingSpaceHomEquiv (Over.mk (b ≫ lmMap)) (Over.mk (p ≫ lmMap)) K
  let F := (T g).val
  have hF : (F ≫ p) ≫ lmMap = fst _ _ ≫ b ≫ lmMap :=
    (Category.assoc _ _ _).trans (T g).property
  have hv (z : K _⦋0⦌) : lift (𝟙 _) (SSet.const z) ≫ (F ≫ p) = b := by
    obtain ⟨y, hy⟩ := h z
    have he : lift (𝟙 B) (SSet.const z) ≫ F = overMap ((forgetBase b p).app (op ⦋0⦌) y) := by
      rw [hy, overMap_eq, sectionAtVertex]
      rfl
    erw [← Category.assoc, he, overMap_eq, ← functionSpaceVertexEquiv_symm_fst,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, forgetBase, pullback.lift_fst,
      functionSpaceVertexEquiv_symm_fst, ← overMap_eq, overMap_over]
  have hm := lm_family_const b (F ≫ p) hF hv
  let l := E.symm ⟨F, hm⟩
  have hl : (E l).val = (T g).val := congrArg Subtype.val (Equiv.apply_symm_apply E _)
  refine ⟨l, pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  erw [Category.assoc, forgetBase, pullback.lift_fst]
  apply uncurry_injective
  exact hl

private theorem forgetBase_ff {B X : SSet.{u}} (b : B ⟶ LM.{u}) (p : X ⟶ LM.{u})
    [InnerFibration p] [InnerFibration (p ≫ lmMap)] :
    SimplicialMap.IsFullyFaithful (forgetBase b p) := by
  have : (fixedSections b p).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  have : (opSections b p).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration (p ≫ lmMap) _
  let j := forgetBase b p
  let i := (fullVertexImage j).ι
  have : Mono j := by
    constructor
    intro T f g h
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have he := congrArg (· ≫ pullback.fst ((ihom B).map (p ≫ lmMap))
      (functionSpaceDiagramPoint (b ≫ lmMap))) h
    erw [Category.assoc, Category.assoc g, show j = forgetBase b p from rfl, forgetBase,
      pullback.lift_fst] at he
    exact he
  obtain ⟨l, hl⟩ := fixed_lift b p i (fun z ↦ (mem_fullSubcategory_obj_zero _ z.val).1 z.property)
  have hi : toFullVertexImage j ≫ i = j := toFullVertexImage_ι _
  have : IsIso (toFullVertexImage j) := by
    refine ⟨⟨l, (cancel_mono j).1 ?_, (cancel_mono i).1 ?_⟩⟩
    · rw [Category.assoc, Category.id_comp]
      exact (congrArg (toFullVertexImage j ≫ ·) hl).trans hi
    · rw [Category.assoc, hi, Category.id_comp]
      exact hl
  exact (isCategoricalEquivalence_toFullVertexImage_iff j).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

private theorem forgetBase_vertex {B X : SSet.{u}} (b : B ⟶ LM.{u}) (p : X ⟶ LM.{u})
    (x : (fixedSections b p) _⦋0⦌) :
    overMap ((forgetBase b p).app (op ⦋0⦌) x) = overMap x := by
  rw [overMap_eq, ← functionSpaceVertexEquiv_symm_fst,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, forgetBase]
  erw [pullback.lift_fst, functionSpaceVertexEquiv_symm_fst, ← overMap_eq]

private abbrev ambientCut (C D : SSet.{u}) :=
  (AlgOver (𝟙 FinitePointed.nerve) lmMap (ActFunProj C D ≫ lmMap)).ι ≫
    sectionSpaceRestrictTo (ActFunProj C D ≫ lmMap) fullCut rfl

set_option maxHeartbeats 500000 in
private theorem cutAll_ff {C D : SSet.{u}} [C.Quasicategory]
    (h : SimplicialMap.IsFullyFaithful (ambientCut C D)) :
    SimplicialMap.IsFullyFaithful (cutAll C D) := by
  let p := ActFunProj C D
  let B := AlgOver (𝟙 FinitePointed.nerve) (𝟙 LM ≫ lmMap) (p ≫ lmMap)
  let j := (LModFun C D).ι ≫ forgetBase (𝟙 LM) p
  have hj : Subcomplex.range j ≤ B := by
    refine range_le_fullSubcategory_of_vertices _ j fun x ↦ ?_
    have hx : isOperadMap (𝟙 LM.{u} ≫ lmMap) (p ≫ lmMap) (overMap x.1) :=
      (mem_fullSubcategory_obj_zero _ x.1).1 x.2
    change isOperadMap ((𝟙 LM ≫ lmMap) ≫ 𝟙 _) ((p ≫ lmMap) ≫ 𝟙 _)
      (overMap ((forgetBase (𝟙 LM) p).app (op ⦋0⦌) x.1))
    rw [Category.comp_id, Category.comp_id, forgetBase_vertex]
    exact hx
  let k := Subcomplex.lift j hj
  have hk : k ≫ B.ι = j := Subcomplex.lift_ι _ _
  obtain ⟨ht, hq, -⟩ := actionFibration C D
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  have : InnerFibration (p ≫ lmMap) :=
    (innerFibration_nerve_iff_quasicategory _).2 ht
  have : (fixedSections (𝟙 LM) p).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  have : (opSections (𝟙 LM) p).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration (p ≫ lmMap) _
  have hkff : SimplicialMap.IsFullyFaithful k := by
    apply SimplicialMap.IsFullyFaithful.of_comp (g := B.ι)
    · rw [hk]
      exact SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _)
        (forgetBase_ff (𝟙 LM) p)
    · exact isFullyFaithful_fullSubcategory_ι _
  have hh (b : LM.{u} ⟶ FinitePointed.nerve.{u}) (hb : b = lmMap) :
      SimplicialMap.IsFullyFaithful ((AlgOver (𝟙 FinitePointed.nerve) b (p ≫ lmMap)).ι ≫
        sectionSpaceRestrictTo (p ≫ lmMap) fullCut (congrArg (fullCut ≫ ·) hb)) := by
    subst b
    exact h
  let R := sectionSpaceRestrictTo (p ≫ lmMap) fullCut (congrArg (fullCut ≫ ·) (Category.id_comp lmMap))
  have hR : SimplicialMap.IsFullyFaithful (B.ι ≫ R) := hh _ (Category.id_comp _)
  have he : cutAll C D ≫ forgetBase fullCut p = k ≫ B.ι ≫ R := by
    rw [← Category.assoc k, hk]
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    unfold j cutAll R
    have hfst {Y : SSet.{u}} (a : Y ⟶ LM.{u}) :
        forgetBase a p ≫ pullback.fst ((ihom Y).map (p ≫ lmMap))
          (functionSpaceDiagramPoint (a ≫ lmMap)) =
        pullback.fst ((ihom Y).map p) (functionSpaceDiagramPoint a) :=
      pullback.lift_fst _ _ _
    erw [Category.assoc _ (forgetBase fullCut p), hfst fullCut,
      Category.assoc (LModFun C D).ι, sectionSpaceRestrictTo_fst]
    erw [Category.assoc ((LModFun C D).ι ≫ forgetBase (𝟙 LM) p), sectionSpaceRestrictTo_fst,
      Category.assoc (LModFun C D).ι (forgetBase (𝟙 LM) p)]
    exact congrArg ((LModFun C D).ι ≫ ·)
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (pre fullCut).app (ActFun C D)) (hfst (𝟙 LM)))).symm)
  apply SimplicialMap.IsFullyFaithful.of_comp (g := forgetBase fullCut p)
  · rw [he]
    exact hkff.comp hR
  · exact forgetBase_ff fullCut p

end FixedBase

private theorem endomorphismMonad_of_ambientCut
    (h : ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
      SimplicialMap.IsFullyFaithful (ambientCut C D)) :
    HASpec.endomorphismMonad.{u} :=
  endomorphismMonad_of_restrictCut (fun C D _ _ ↦ trueSide_ff (cutAll_ff (h C D)))

end

end HABook.EndomorphismMonad

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra (FinitePointed)
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.BarrBeck (cutLM LMPlanar)
open HigherAlgebra.BarrBeck.CutReplacement
open HASpec.BarrBeck
open scoped Simplicial

namespace HABook.EndomorphismMonad
noncomputable section
private abbrev replacedCut : nerve R.{u} ⟶ LM.{u} := nerveMap U ≫ operatorIso.inv

private theorem opInv : operatorIso.{u}.inv ≫ lmMap = HigherAlgebra.BarrBeck.lmMap :=
  (Iso.inv_comp_eq operatorIso).2 rfl

private theorem isOperad_lm : IsInfinityOperad lmMap.{u} :=
  MonoidalEnvelope.isInfinityOperad_of_iso operatorIso.symm opInv
    HigherAlgebra.BarrBeck.isInfinityOperad_lmMap

private theorem hasProjectionCut : HasProjectionLifts lmMap.{u} replacedCut := by
  have hi := isOperadMap_iso _ _ operatorIso.symm opInv
  unfold HasProjectionLifts replacedCut
  rw [Category.assoc, opInv]
  intro c N hN i
  obtain ⟨e, h₁,h₂,h₃,h₄⟩ := hasProjection c N hN i
  exact ⟨e,h₁,h₂,h₃,by rw [← Category.assoc]; exact hi.2 _ h₄⟩

private theorem hasActiveCut : HasActiveCartesianLifts lmMap.{u} replacedCut := by
  intro c α hα M
  have hm : operatorIso.{u}.hom ≫ HigherAlgebra.BarrBeck.lmMap = lmMap := rfl
  obtain ⟨m,n,g,hg,ha⟩ := M
  have hm' : (α ≫ operatorIso.hom) ≫ HigherAlgebra.BarrBeck.lmMap = nerveEdge g :=
    by rw [Category.assoc, hm, hg]
  have hα' : stdSimplex.δ 0 ≫ α ≫ operatorIso.hom =
      SSet.const ((nerveMap U).app (op ⦋0⦌) c) := by
    rw [← Category.assoc, hα, SSet.const_comp]
    change SSet.const ((replacedCut ≫ operatorIso.hom).app _ c) = _
    rw [replacedCut, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨e,he,hf,hc⟩ := hasActive c _ hα' ⟨m,n,g,hm',ha⟩
  have sq : IsPullback (𝟙 (nerve R)) replacedCut (nerveMap U) operatorIso.hom :=
    IsPullback.of_horiz_isIso ⟨by
      rw [replacedCut, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  exact ⟨e,he,by rw [replacedCut, ← Category.assoc, hf, Category.assoc, Iso.hom_inv_id,
    Category.comp_id],isCartesianEdge_of_isPullback sq _ (by rwa [Category.comp_id])⟩

private theorem unaryCut :
    categoricalEquivalences (nerveFiberMap fullCut (p := lmMap.{u}) rfl (FinitePointed.obj 1)) := by
  have w : fullCut.{u} ≫ lmMap = nerveMap cutLM ≫ HigherAlgebra.BarrBeck.lmMap := by
    rw [fullCut, Category.assoc, opInv]
  have h₀ : categoricalEquivalences (nerveFiberMap (nerveMap cutLM) w.symm (FinitePointed.obj 1)) := by
    generalize fullCut ≫ lmMap = r at w ⊢
    subst r
    have := HigherAlgebra.BarrBeck.isIso_cutLM_unary.{u}
    exact categoricalEquivalences.of_isIso _
  have h₁ := FinitePointed.categoricalEquivalences_nerveFiberMap_one opInv
    (categoricalEquivalences.of_isIso operatorIso.inv)
  have eq : nerveFiberMap fullCut (p := lmMap.{u}) rfl (FinitePointed.obj 1) =
      nerveFiberMap (nerveMap cutLM) w.symm (FinitePointed.obj 1) ≫
        nerveFiberMap operatorIso.inv opInv (FinitePointed.obj 1) := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [nerveFiberMap, fullCut, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  rw [eq]
  exact categoricalEquivalences.comp_mem _ _ h₀ h₁

private theorem fullCut_fac :
    nerveMap (incl cutLM.{u}) ≫ replacedCut = fullCut := by
  have e : nerveMap (incl cutLM.{u}) ≫ nerveMap U = nerveMap cutLM :=
    congrArg (fun G ↦ nerveMap G) (fac cutLM)
  rw [replacedCut, ← Category.assoc, e]

private theorem fullCut_fib : SimplicialMap.IsCategoricalFibration replacedCut.{u} :=
  (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2
    (categoricalFibrations.comp_mem _ _ (proj_nerve _) (categoricalFibrations.of_isIso _))

private theorem ambientFF (hcut : HasContractibleInertFactorizations lmMap.{u} replacedCut)
    (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful
      ((AlgOver (𝟙 FinitePointed.nerve) lmMap (ActFunProj C D ≫ lmMap)).ι ≫
        sectionSpaceRestrictTo (ActFunProj C D ≫ lmMap) fullCut rfl) := by
  obtain ⟨ht,hq⟩ := actionFibration C D
  let q := ActFunProj C D ≫ lmMap
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory _).2 ht
  have (K : SSet.{u}) (r : K ⟶ FinitePointed.nerve.{u}) : (FunOver r q).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q r
  obtain ⟨θ,hθ,hθe,-⟩ := HABook.weakApproximationAlgebraEquivalence.{u}.2 _ _ lmMap q isOperad_lm hq.2.1 _ fullCut _ _ _
    fullCut_fac (incl_nerve cutLM) fullCut_fib hasProjectionCut hcut
  have hff := ((SimplicialMap.isGeometricEquivalence_iff θ).1
    (hθe (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ unaryCut))).1
  let S := fullSubcategory (FunOver lmMap q) fun F ↦
    isOperadMap lmMap q (overMappingSpaceVertexEquiv (Over.mk lmMap) (Over.mk q)
      (HomotopyCategory.objEquiv F)).left
  have hS : AlgOver (𝟙 FinitePointed.nerve) lmMap q = S := by
    unfold AlgOver S
    rw [Category.comp_id, Category.comp_id]
    congr 1
    funext v
    rw [overMap_eq]
  change SimplicialMap.IsFullyFaithful ((AlgOver _ _ q).ι ≫ sectionSpaceRestrictTo q fullCut rfl)
  erw [hS]
  have aux {T : (FunOver (fullCut.{u} ≫ lmMap) q).Subcomplex}
      (t : (S : SSet.{u}) ⟶ (T : SSet.{u}))
      (ht : SimplicialMap.IsFullyFaithful t) (hT : SimplicialMap.IsFullyFaithful T.ι)
      (he : t ≫ T.ι ≫ pullback.fst _ _ = S.ι ≫ pullback.fst _ _ ≫ (pre fullCut).app _) :
      SimplicialMap.IsFullyFaithful (S.ι ≫ sectionSpaceRestrictTo q fullCut rfl) := by
    have w : S.ι ≫ sectionSpaceRestrictTo q fullCut rfl = t ≫ T.ι := by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      erw [Category.assoc, sectionSpaceRestrictTo_fst, Category.assoc, he]
      rfl
    rw [w]
    exact ht.comp hT
  exact aux θ hff (isFullyFaithful_fullSubcategory_ι _) hθ

/-- Higher Algebra 4.7.3.2. The endomorphism ∞-category and its actions are monoidal and left tensored
∞-categories, and every endomorphism monad of `G` is a final object of the fiber of left modules
over `G`. -/
public theorem _root_.HABook.endomorphismMonad : HASpec.endomorphismMonad.{u} :=
  endomorphismMonad_of_ambientCut fun C D _ _ ↦ ambientFF
    (HasActiveCartesianLifts.hasContractibleInertFactorizations _ _ isOperad_lm.1 hasActiveCut) C D

end
end HABook.EndomorphismMonad
