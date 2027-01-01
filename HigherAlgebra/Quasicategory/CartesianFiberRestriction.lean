module

public import HigherAlgebra.Quasicategory.FunctorSubcategories
public import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
public import HigherToposTheory.Chapter3.LeftCofinalCartesianBaseChange
-- The comparison of precomposition and invariance under isomorphism are private in HTT.
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# Restriction to a fiber of a Cartesian fibration

Let `p : X ⟶ S` be a Cartesian fibration and `A` the fiber over a left cofinal vertex.
Restriction from functors on `X` inverting Cartesian edges to functors on `A` is a trivial
Kan fibration. One may also impose any property of the restriction to `A`.

HTT Lemma 3.3.4.1 gives a Cartesian equivalence of naturally marked simplicial sets over
the point. Mapping into a quasicategory with the equivalences marked gives the categorical
equivalence we need. The full subcategory of functors inverting Cartesian edges is closed
under equivalences, so the restriction is also a categorical fibration.

For HA Proposition 2.4.2.11 take the fiber over zero in a Cartesian interval correspondence
and impose the operadic monoid condition there.
-/

public section

open CategoryTheory Limits MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι)
open LeanFormalizations.Quasicategories (IsLeftCofinal quasicategoryIsofibrations_pre_of_mono)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X A S C : SSet.{u}}

/-- First restrict without imposing a condition on the functors on the fiber. -/
private theorem unrestricted_cartesianFiber {i : A ⟶ X} {p : X ⟶ S} {q : A ⟶ Δ[0]}
    {v : (Δ[0] : SSet.{u}) ⟶ S} (h : IsPullback i q p v) (hp : IsCartesianFibration p)
    (hv : IsLeftCofinal v) (C : SSet.{u}) [C.Quasicategory] :
    trivialKanFibrations ((functorSubcategory X C
      (fun F ↦ ∀ e, IsCartesianEdge p e → IsEquivalenceEdge (e ≫ F))).ι ≫ (pre i).app C) := by
  obtain rfl := stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from A) q
  have hA := isCartesianFibration_of_isPullback h hp
  let : InnerFibration (stdSimplex.isTerminalObj₀.from A) := hA.innerFibration
  let : A.Quasicategory := quasicategory_of_innerFibration (stdSimplex.isTerminalObj₀.from A)
  let : Mono i := h.mono_fst_of_mono (stdSimplex.isTerminalObj₀.mono_from v)
  let : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom X).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let U := overPointFunctor.obj (natural p hp)
  let U₀ := overPointFunctor.obj (naturalQuasicategory A)
  let V := MarkedSSetOver.mk (naturalQuasicategory C) (stdSimplex.isTerminalObj₀.from C)
  let m : U₀ ⟶ U := overPointFunctor.map (naturalBaseChangeMap h hp)
  let P := IsMapOver U V
  have hP : (fun F : X ⟶ C ↦ ∀ e, IsCartesianEdge p e → IsEquivalenceEdge (e ≫ F)) = P := by
    funext F
    refine propext ⟨fun hF ↦ ⟨stdSimplex.isTerminalObj₀.hom_ext _ _, fun e he ↦ ?_⟩,
      fun hF e he ↦ ?_⟩
    · exact (mem_naturalQuasicategory_marked_iff _).2
        ((isEquivalenceEdge_iff_nonempty_invStruct _).1 (hF e he))
    · exact (isEquivalenceEdge_iff_nonempty_invStruct _).2
        ((mem_naturalQuasicategory_marked_iff _).1 (hF.2 e he))
  rw [hP, trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  constructor
  · let R : ObjectProperty ((ihom X).obj C).HomotopyCategory := fun z ↦
      P ((functionSpaceVertexEquiv X C).symm (HomotopyCategory.objEquiv z))
    let : R.IsClosedUnderIsomorphisms := by
      constructor
      intro x y j hx
      induction x using HomotopyCategory.rec with
      | mk x =>
        induction y using HomotopyCategory.rec with
        | mk y =>
          obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv X C).surjective x
          obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv X C).surjective y
          change P ((functionSpaceVertexEquiv X C).symm (functionSpaceVertexEquiv X C F)) at hx
          change P ((functionSpaceVertexEquiv X C).symm (functionSpaceVertexEquiv X C G))
          rw [Equiv.symm_apply_apply] at hx ⊢
          exact isMapOver_of_isomorphic_functions U (isCartesianFibration_toPoint C) j.symm hx
    exact categoricalFibrations.comp_mem _ _ (categoricalFibrations_fullSubcategory_ι R)
      (categoricalFibrations_of_quasicategoryIsofibrations
        (quasicategoryIsofibrations_pre_of_mono i C))
  · have hm : IsCartesianEquivalence m :=
      absoluteCartesianEquivalences_naturalBaseChangeMap_of_isLeftCofinal h hp hv
    have ht : categoricalEquivalences (flatMapOverPrecomp m V) :=
      (hm _ (isCartesianFibration_toPoint C)).categoricalEquivalences
    have h₀ (F : A ⟶ C) : IsMapOver U₀ V F := by
      refine ⟨stdSimplex.isTerminalObj₀.hom_ext _ _, fun e he ↦ ?_⟩
      exact (mem_naturalQuasicategory_marked_iff _).2
        (((mem_naturalQuasicategory_marked_iff _).1 he).map fun J ↦
          (J.map F).ofEq (SSet.yonedaEquiv_comp _ _).symm)
    have : IsIso (mapOverFullSubcategory U₀ V).ι :=
      isIso_functorSubcategory_ι (R := IsMapOver U₀ V) h₀
    change categoricalEquivalences ((mapOverFullSubcategory U V).ι ≫ (pre i).app C)
    refine categoricalEquivalences.of_precomp (flatMapOverFullSubcategoryIso U V).hom _
      (categoricalEquivalences.of_isIso _) ?_
    change categoricalEquivalences ((flatMapOverFullSubcategoryIso U V).hom ≫
      (mapOverFullSubcategory U V).ι ≫ (pre m.left.hom).app V.left.obj)
    rw [← Category.assoc, flatMapOverFullSubcategoryIso_hom_ι,
      ← flatMapOverInclusion_precomp m V, ← flatMapOverFullSubcategoryIso_hom_ι]
    exact categoricalEquivalences.comp_mem _ _ ht (categoricalEquivalences.of_isIso _)

/-- A lift for the unrestricted map already satisfies the extra condition on the fiber,
since its restriction is the prescribed simplex in the full subcategory. -/
private theorem restrict_to_property (i : A ⟶ X) (P : (X ⟶ C) → Prop)
    (ht : trivialKanFibrations ((functorSubcategory X C P).ι ≫ (pre i).app C))
    (R : (A ⟶ C) → Prop) :
    trivialKanFibrations (restrictFunctors i (P := fun F ↦ P F ∧ R (i ≫ F))
      (Q := R) fun _ hF ↦ hF.2) := by
  let P' := fun F ↦ P F ∧ R (i ≫ F)
  let r := restrictFunctors i (P := P') (Q := R) fun _ hF ↦ hF.2
  let t := (functorSubcategory X C P).ι ≫ (pre i).app C
  let j := liftFunctors (R := P) (functorSubcategory X C P').ι
    (fun x ↦ ((mem_fullSubcategory_obj_zero _ _).1 x.property).1)
  have hj : j ≫ (functorSubcategory X C P).ι = (functorSubcategory X C P').ι :=
    liftFunctors_ι _ _
  have hr : r ≫ (functorSubcategory A C R).ι = j ≫ t := by
    dsimp only [t, r]
    rw [restrictFunctors_ι, ← Category.assoc, hj]
  apply (trivialKanFibrations_iff _).2
  intro n
  have H := (trivialKanFibrations_iff _).1 ht n
  constructor
  intro a b sq
  have w : a ≫ r = (∂Δ[n]).ι ≫ b := sq.w
  have sq' : CommSq (a ≫ j) (∂Δ[n]).ι t (b ≫ (functorSubcategory A C R).ι) := by
    constructor
    rw [Category.assoc, ← hr, ← Category.assoc, w, Category.assoc]
  let f := sq'.lift ≫ (functorSubcategory X C P).ι
  have hf : f ≫ (pre i).app C = b ≫ (functorSubcategory A C R).ι :=
    (Category.assoc _ _ _).trans sq'.fac_right
  have hf' (x : (Δ[n] : SSet.{u}) _⦋0⦌) :
      P' ((functionSpaceVertexEquiv X C).symm (f.app _ x)) := by
    refine ⟨property_of_hom sq'.lift x, ?_⟩
    rw [← functionSpaceVertexEquiv_symm_pre]
    change R ((functionSpaceVertexEquiv _ C).symm ((f ≫ (pre i).app C).app _ x))
    rw [hf]
    exact property_of_hom b x
  refine CommSq.HasLift.mk' ⟨liftFunctors f hf', ?_, ?_⟩
  · apply (cancel_mono (functorSubcategory X C P').ι).1
    dsimp only [f]
    rw [Category.assoc, liftFunctors_ι, ← Category.assoc, sq'.fac_left,
      Category.assoc, hj]
  · apply (cancel_mono (functorSubcategory A C R).ι).1
    rw [Category.assoc, restrictFunctors_ι, ← Category.assoc, liftFunctors_ι, hf]

/-- Restriction to the fiber at a left cofinal vertex is a trivial Kan fibration on the
functors inverting Cartesian edges. The property `R` of the restricted functor is arbitrary. -/
theorem trivialKanFibrations_restrictFunctors_of_cartesianFiber [C.Quasicategory]
    {i : A ⟶ X} {p : X ⟶ S} {q : A ⟶ Δ[0]} {v : (Δ[0] : SSet.{u}) ⟶ S}
    (h : IsPullback i q p v) (hp : IsCartesianFibration p) (hv : IsLeftCofinal v)
    (R : (A ⟶ C) → Prop) :
    trivialKanFibrations (restrictFunctors i
      (P := fun F ↦ (∀ e, IsCartesianEdge p e → IsEquivalenceEdge (e ≫ F)) ∧ R (i ≫ F))
      (Q := R) fun _ hF ↦ hF.2) :=
  restrict_to_property i _ (unrestricted_cartesianFiber h hp hv C) R

end HigherAlgebra.Quasicategory
