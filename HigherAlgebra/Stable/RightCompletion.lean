module

public import HigherAlgebra.Stable.LeftCompletionFunctor
public import HigherAlgebra.Stable.ReflectedDiagrams
import HigherAlgebra.Quasicategories.OppositeFullSubcategory
import HigherAlgebra.Quasicategories.OppositeHomotopies
import HigherAlgebra.Stable.TStructureOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# The right completion of a t-structure

Let `C` be a stable quasicategory with a t-structure `(P, Q)`. The right completion
`rightCompletion P` consists of the diagrams `F` indexed by the integers such that `F n` lies in
`C≥-n` and `F m` is the truncation `τ≥-m (F n)` for `m ≤ n`. A canonical functor `θ` from `C` to the
right completion sends `x` to the diagram of its truncations `τ≥-n x`, and `C` is right complete if
such a functor is an equivalence.

These notions are dual to those for the left completion. The opposite of a diagram `F`, composed
with the reflection `n ↦ -n` of the integers, is a tower in the opposite of `C` exactly when `F` is
in the right completion. So the opposite of the right completion of `C` is isomorphic to the left
completion of the opposite of `C` (`rightCompletionOpIso`). Under this isomorphism the canonical
functors correspond to each other (`isRightCompletionFunctor_iff`), and `C` is right complete
exactly when its opposite is left complete (`isRightComplete_iff_isLeftComplete_op`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open LeanFormalizations.Quasicategories (opEdgeMap)
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open SSet (opFunctor)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}}

section Definitions

/-- The condition on a diagram `F` indexed by the integers to be in the right completion for the
class `P`: the object `F n` lies in `P[-n]`, and for `m ≤ n` the map `F m ⟶ F n` is a localization
with respect to `P[-m]` in the opposite quasicategory. If `P` is the class `C≥0` of a t-structure,
then `F m` is the truncation `τ≥-m (F n)`. -/
@[expose] def IsCotower (P : ObjectProperty C.HomotopyCategory) (F : intNerve ⟶ C) : Prop :=
  (∀ n, shift P (-n) (mk (F.app (op ⦋0⦌) (intVertex n)))) ∧
    ∀ (m n : ℤ) (h : m ≤ n), IsLocalizationMorphism (oppositeObjectProperty (shift P (-m)))
      (opEdgeMap (intArrow m n h ≫ F))

/-- The right completion for the class `P`: the full subcategory of `Fun(ℤ, C)` on the diagrams that
satisfy `IsCotower P`. -/
@[expose] def rightCompletion (P : ObjectProperty C.HomotopyCategory) :
    ((ihom intNerve).obj C).Subcomplex :=
  fullSubcategory ((ihom intNerve).obj C) fun X ↦
    IsCotower P ((SSet.functionSpaceVertexEquiv intNerve C).symm
      (SSet.HomotopyCategory.objEquiv X))

/-- The objects of the right completion for the class `P` whose values lie in the class `R`. -/
@[expose] def rightCompletionClass (P R : ObjectProperty C.HomotopyCategory) :
    ObjectProperty (rightCompletion P : SSet.{u}).HomotopyCategory := fun X ↦
  SSet.Subcomplex.range ((SSet.functionSpaceVertexEquiv intNerve C).symm
    (SSet.HomotopyCategory.objEquiv
      ((SSet.mapHomotopyCategory (rightCompletion P).ι).obj X))) ≤ fullSubcategory C R

/-- A functor `θ` from `C` to the right completion for the class `P` is canonical if there is a
natural transformation `θ x n ⟶ x` whose components are localizations with respect to `P[-n]` in the
opposite quasicategory. If `P` is the class `C≥0` of a t-structure, then `θ x` is the diagram of the
truncations `τ≥-n x`. -/
@[expose] def IsRightCompletionFunctor (P : ObjectProperty C.HomotopyCategory)
    (θ : C ⟶ rightCompletion P) : Prop :=
  ∃ η : SSet.Homotopy (uncurry (θ ≫ (rightCompletion P).ι)) (snd intNerve C),
    ∀ (n : ℤ) (x : C _⦋0⦌), IsLocalizationMorphism (oppositeObjectProperty (shift P (-n)))
      (opEdgeMap (lift (SSet.const (intVertex n, x)) (𝟙 Δ[1]) ≫ η.h))

/-- The quasicategory `C` is right complete with respect to the class `P` if a canonical functor to
the right completion is a categorical equivalence. -/
@[expose] def IsRightComplete (P : ObjectProperty C.HomotopyCategory) : Prop :=
  ∃ θ : C ⟶ rightCompletion P, IsRightCompletionFunctor P θ ∧ SSet.categoricalEquivalences θ

end Definitions

/-- An object `x` of the right completion is in `rightCompletionClass P R` exactly when all its
values lie in `R`. -/
theorem rightCompletionClass_iff {P R : ObjectProperty C.HomotopyCategory}
    {x : (rightCompletion P : SSet.{u}) _⦋0⦌} :
    rightCompletionClass P R (mk x) ↔ ∀ n, R (mk (towerValue x.1 n)) := by
  refine ⟨fun h n ↦ (mem_fullSubcategory_obj_zero _ _).1 (h _ ⟨intVertex n, rfl⟩), fun h ↦
    range_le_fullSubcategory_of_vertices _ _ fun k ↦ ?_⟩
  have := h (level k)
  rw [towerValue, intVertex_level] at this
  exact this

variable [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- A diagram satisfies `IsCotower P` exactly when its opposite, composed with the reflection of the
integers, is a tower for the class `P` in the opposite quasicategory. -/
theorem isCotower_iff_isTower (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms)
    (F : intNerve ⟶ C) :
    IsCotower P F ↔
      IsTower (oppositeObjectProperty P) (intReflection.inv ≫ opFunctor.map F) := by
  have hv (n : ℤ) : (intReflection.inv ≫ opFunctor.map F).app (op ⦋0⦌) (intVertex n) =
      SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (intVertex (-n))) :=
    congrArg ((opFunctor.map F).app (op ⦋0⦌)) (intReflection_inv_app n)
  have ha {m n : ℤ} (h : m ≤ n) : intArrow m n h ≫ intReflection.inv ≫ opFunctor.map F =
      opEdgeMap (intArrow (-n) (-m) (neg_le_neg h) ≫ F) := by
    rw [← Category.assoc, intArrow_comp_intReflection_inv, opEdgeMap, opEdgeMap, Category.assoc,
      Functor.map_comp]
  simp only [IsTower, IsCotower, hv, ha, shift_oppositeObjectProperty hC hP,
    oppositeObjectProperty_mk]
  refine and_congr ⟨fun h n ↦ h (-n), fun h n ↦ ?_⟩ ⟨fun h m n hmn ↦ h (-n) (-m) _,
    fun h m n hmn ↦ ?_⟩
  · simpa only [neg_neg] using h (-n)
  · simpa only [neg_neg] using h (-n) (-m) (neg_le_neg hmn)

private theorem exists_rightCompletionOpIso (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms) :
    ∃ e : (rightCompletion P : SSet.{u}).op ≅
        (leftCompletion (oppositeObjectProperty P) : SSet.{u}),
      e.hom ≫ (leftCompletion (oppositeObjectProperty P)).ι =
        opFunctor.map (rightCompletion P).ι ≫ (reflectedDiagramIso C).hom := by
  refine exists_fullSubcategory_op_iso (reflectedDiagramIso C) fun x ↦ ?_
  refine (isCotower_iff_isTower hC hP _).trans (iff_of_eq (congrArg (IsTower _) ?_))
  exact (functionSpaceVertexEquiv_symm_oppositeDiagramIso intReflection.symm x).symm

/-- The isomorphism from the opposite of the right completion of `C` to the left completion of the
opposite of `C`. -/
noncomputable def rightCompletionOpIso (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms) :
    (rightCompletion P : SSet.{u}).op ≅ (leftCompletion (oppositeObjectProperty P) : SSet.{u}) :=
  (exists_rightCompletionOpIso hC hP).choose

/-- The isomorphism `rightCompletionOpIso` is the restriction of the isomorphism between the
opposite of `Fun(ℤ, C)` and `Fun(ℤ, C.op)`. -/
theorem rightCompletionOpIso_hom_ι (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms) :
    (rightCompletionOpIso hC hP).hom ≫ (leftCompletion (oppositeObjectProperty P)).ι =
      opFunctor.map (rightCompletion P).ι ≫ (reflectedDiagramIso C).hom :=
  (exists_rightCompletionOpIso hC hP).choose_spec

/-- The opposite of the evaluation map `(n, F) ↦ F n` of the right completion is the map
`(n, F) ↦ (e F) (-n)` for the isomorphism `e` from the opposite of the right completion to the left
completion of the opposite. -/
theorem opFunctor_map_uncurry_rightCompletion_ι (hC : IsStable C)
    (hP : P.IsClosedUnderIsomorphisms) :
    opFunctor.map (uncurry (rightCompletion P).ι) =
      lift (opFunctor.map (fst intNerve (rightCompletion P : SSet.{u})) ≫ intReflection.hom)
          (opFunctor.map (snd intNerve (rightCompletion P : SSet.{u}))) ≫
        uncurry ((rightCompletionOpIso hC hP).hom ≫
          (leftCompletion (oppositeObjectProperty P)).ι) := by
  rw [rightCompletionOpIso_hom_ι, uncurry_oppositeDiagramIso, ← Category.assoc]
  refine (Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_)
  change _ = _ ≫ (intReflection.inv ▷ _) ≫ (opTensorIso _ _).inv
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  exact (opTensorIso _ _).hom_inv_id.symm

/-- The two classes of diagrams with values in `R` correspond to each other under the isomorphism
`rightCompletionOpIso`. -/
theorem leftCompletionClass_rightCompletionOpIso (hC : IsStable C)
    (hP : P.IsClosedUnderIsomorphisms) (R : ObjectProperty C.HomotopyCategory)
    (x : (rightCompletion P : SSet.{u}) _⦋0⦌) :
    leftCompletionClass (oppositeObjectProperty P) (oppositeObjectProperty R)
      (mk ((rightCompletionOpIso hC hP).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x))) ↔
        rightCompletionClass P R (mk x) := by
  have h : ((rightCompletionOpIso hC hP).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)).1 =
      (reflectedDiagramIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x.1) :=
    ConcreteCategory.congr_hom (congr_app (rightCompletionOpIso_hom_ι hC hP) (op ⦋0⦌)) _
  simp only [leftCompletionClass_iff, rightCompletionClass_iff, h,
    towerValue_reflectedDiagramIso, oppositeObjectProperty_mk]
  exact ⟨fun h n ↦ by simpa only [neg_neg] using h (-n), fun h n ↦ h (-n)⟩

/-- The canonical functors from `C` to its right completion correspond to the canonical functors
from the opposite of `C` to its left completion. -/
theorem isRightCompletionFunctor_iff (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms)
    (θ : C ⟶ rightCompletion P) :
    IsRightCompletionFunctor P θ ↔ IsLeftCompletionFunctor (oppositeObjectProperty P)
      (opFunctor.map θ ≫ (rightCompletionOpIso hC hP).hom) := by
  let v := oppositeProductIso intReflection.{u}.symm C
  have hf : v.hom ≫ opFunctor.map (uncurry (θ ≫ (rightCompletion P).ι)) =
      uncurry ((opFunctor.map θ ≫ (rightCompletionOpIso hC hP).hom) ≫
        (leftCompletion (oppositeObjectProperty P)).ι) := by
    rw [Category.assoc, rightCompletionOpIso_hom_ι, ← Category.assoc, ← Functor.map_comp,
      uncurry_oppositeDiagramIso]
  have hg : v.hom ≫ opFunctor.map (snd intNerve C) = snd intNerve C.op := rfl
  have hv (n : ℤ) (x : C _⦋0⦌) : v.hom.app (op ⦋0⦌) (intVertex n, SSet.opObjEquiv.symm x) =
      SSet.opObjEquiv.symm (intVertex (-n), x) := by
    let pair (z : intNerve.{u}.op _⦋0⦌) : (intNerve.{u} ⊗ C).op _⦋0⦌ :=
      SSet.opObjEquiv.symm (SSet.opObjEquiv z, x)
    exact congrArg pair (intReflection_inv_app n)
  constructor
  · rintro ⟨η, hη⟩
    refine ⟨oppositeHomotopy v.hom hf hg η, fun n y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    rw [lift_const_oppositeHomotopy v.hom hf hg η (hv n x), shift_oppositeObjectProperty hC hP]
    exact hη (-n) x
  · rintro ⟨η, hη⟩
    obtain ⟨η, rfl⟩ := oppositeHomotopy_surjective v.hom hf hg η
    refine ⟨η, fun n x ↦ ?_⟩
    have := hη (-n) (SSet.opObjEquiv.symm x)
    rw [lift_const_oppositeHomotopy v.hom hf hg η (hv (-n) x),
      shift_oppositeObjectProperty hC hP] at this
    simpa only [neg_neg] using this

/-- Every functor from the opposite of `C` to the left completion of the opposite comes from a
functor from `C` to the right completion. -/
theorem exists_opFunctor_map_comp_rightCompletionOpIso (hC : IsStable C)
    (hP : P.IsClosedUnderIsomorphisms) (θ' : C.op ⟶ leftCompletion (oppositeObjectProperty P)) :
    ∃ θ : C ⟶ rightCompletion P,
      opFunctor.map θ ≫ (rightCompletionOpIso hC hP).hom = θ' := by
  have : opFunctor.{u}.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
  obtain ⟨θ, h⟩ := opFunctor.map_surjective (θ' ≫ (rightCompletionOpIso hC hP).inv)
  exact ⟨θ, by rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- A stable quasicategory is right complete with respect to a class `P` closed under isomorphism
exactly when its opposite is left complete with respect to `P`. -/
theorem isRightComplete_iff_isLeftComplete_op (hC : IsStable C)
    (hP : P.IsClosedUnderIsomorphisms) :
    IsRightComplete P ↔ IsLeftComplete (oppositeObjectProperty P) := by
  have hi : SSet.categoricalEquivalences (rightCompletionOpIso hC hP).hom :=
    SSet.categoricalEquivalences.of_isIso _
  have key (θ : C ⟶ rightCompletion P) :
      SSet.categoricalEquivalences (opFunctor.map θ ≫ (rightCompletionOpIso hC hP).hom) ↔
        SSet.categoricalEquivalences θ := by
    rw [← SSet.categoricalEquivalences_op_iff θ]
    exact ⟨SSet.categoricalEquivalences.of_postcomp _ _ hi,
      fun h ↦ SSet.categoricalEquivalences.comp_mem _ _ h hi⟩
  constructor
  · rintro ⟨θ, h, h'⟩
    exact ⟨_, (isRightCompletionFunctor_iff hC hP θ).1 h, (key θ).2 h'⟩
  · rintro ⟨θ', h, h'⟩
    obtain ⟨θ, rfl⟩ := exists_opFunctor_map_comp_rightCompletionOpIso hC hP θ'
    exact ⟨θ, (isRightCompletionFunctor_iff hC hP θ).2 h, (key θ).1 h'⟩

end HigherAlgebra.Stable
