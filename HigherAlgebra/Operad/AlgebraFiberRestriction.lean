module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Quasicategory.FiberwiseEquivalence
import HigherAlgebra.Quasicategory.NerveFiberMap
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting

/-!
# Restriction of algebras to fibers

Maps over `N(Fin∗)` from `r` to `q` restrict to maps between the fibers over a finite pointed set
(`exists_restriction_nerveFiber`). For algebras over `r` in an ∞-operad `q`, the question whether
this restriction is an equivalence depends only on the equivalence class of `q`
(`isCategoricalEquivalence_restriction_of_equivalence`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge fullSubcategory overMappingSpace
  overMappingSpaceVertexEquiv)
open HigherToposTheory.CartesianIntervalCorrespondence (isCocartesianEdge_iff_of_equivalence_over)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence
  isCategoricalEquivalence_iff_categoricalEquivalences)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint sectionSpaceRestriction)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {O X Y : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {q : X ⟶ FinitePointed.nerve.{u}}
  {q' : Y ⟶ FinitePointed.nerve.{u}}

/-- Maps from `O` to `X` over `N(Fin∗)` restrict to maps between the fibers over an object. -/
theorem exists_restriction_nerveFiber (r : O ⟶ FinitePointed.nerve.{u})
    (q : X ⟶ FinitePointed.nerve.{u}) (M : FinitePointed.{u}) :
    ∃ R : overMappingSpace (Over.mk r) (Over.mk q) ⟶ (ihom (nerveFiber r M)).obj (nerveFiber q M),
      R ≫ (ihom (nerveFiber r M)).map (nerveFiberι q M) =
        pullback.fst ((ihom (Over.mk r).left).map (Over.mk q).hom)
          (functionSpaceDiagramPoint (Over.mk r).hom) ≫ (pre (nerveFiberι r M)).app X := by
  let ρ := sectionSpaceRestriction (nerveFiberι r M) q r
  have hρ : ρ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (pre (nerveFiberι r M)).app X :=
    pullback.lift_fst _ _ _
  obtain ⟨R, hR⟩ : ∃ R : LeanFormalizations.Quasicategories.sectionSpace q (nerveFiberι r M ≫ r) ⟶
      (ihom (nerveFiber r M)).obj (nerveFiber q M),
      R ≫ (ihom (nerveFiber r M)).map (nerveFiberι q M) = pullback.fst _ _ :=
    ⟨((ihom (nerveFiber r M)).map_isPullback (IsPullback.of_hasPullback q (SSet.const _))).lift
      (pullback.fst _ _)
      (pullback.snd _ _ ≫ functionSpaceDiagramPoint (pullback.snd r (SSet.const _))) (by
        rw [pullback.condition, Category.assoc, functionSpaceDiagramPoint_comp_map,
          pullback.condition]), IsPullback.lift_fst _ _ _ _⟩
  exact ⟨ρ ≫ R, by rw [Category.assoc, hR]; exact hρ⟩

private theorem isofibrations_ihom_map (K : SSet.{u}) [Y.Quasicategory] {f : X ⟶ Y}
    (hf : quasicategoryIsofibrations f) : quasicategoryIsofibrations ((ihom K).map f) :=
  LeanFormalizations.Quasicategories.quasicategoryIsofibrations_leibnizCotensor hf
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to K) f
      initialIsInitial)

section Equivalence

variable [X.Quasicategory] [Y.Quasicategory] {F : X ⟶ Y}

/-- An equivalence of ∞-operads preserves and detects inert edges. -/
theorem isInertEdge_comp_iff_of_isCategoricalEquivalence (hq : IsInfinityOperad q)
    (hq' : IsInfinityOperad q') (hF : F ≫ q' = q) (h : IsCategoricalEquivalence F)
    (e : (Δ[1] : SSet.{u}) ⟶ X) : IsInertEdge q' (e ≫ F) ↔ IsInertEdge q e := by
  have := isCocartesianEdge_iff_of_equivalence_over
    F q' hq'.categoricalFibrations (hF ▸ hq.categoricalFibrations)
      ((isCategoricalEquivalence_iff_categoricalEquivalences F).1 h) e
  rw [hF] at this
  rw [IsInertEdge, IsInertEdge, Category.assoc, hF, ← this]

omit [X.Quasicategory] in
private theorem vertex_left_eq (x : (overMappingSpace (Over.mk r) (Over.mk q)) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk q) x).left =
      (functionSpaceVertexEquiv O X).symm ((pullback.fst ((ihom (Over.mk r).left).map
        (Over.mk q).hom) (functionSpaceDiagramPoint (Over.mk r).hom)).app (op ⦋0⦌) x) :=
  (functionSpaceVertexEquiv_symm_mapsOverInclusion (a := r) (p := q) (Q := fun _ ↦ True)
    ⟨x, (HigherToposTheory.mem_fullSubcategory_obj_zero _ x).2 trivial⟩).symm

/-- Suppose that restriction to the fibers over `M` is an equivalence for the algebras in an
∞-operad `Y`. Then it is an equivalence for the algebras in every ∞-operad equivalent to `Y`. -/
theorem isCategoricalEquivalence_restriction_of_equivalence (r : O ⟶ FinitePointed.nerve.{u})
    (hq : IsInfinityOperad q) (hq' : IsInfinityOperad q') (hF : F ≫ q' = q)
    (h : IsCategoricalEquivalence F) (M : FinitePointed.{u})
    {R : (algebraSubcomplex r q : SSet.{u}) ⟶ (ihom (nerveFiber r M)).obj (nerveFiber q M)}
    {R' : (algebraSubcomplex r q' : SSet.{u}) ⟶ (ihom (nerveFiber r M)).obj (nerveFiber q' M)}
    (hR : R ≫ (ihom (nerveFiber r M)).map (nerveFiberι q M) = (algebraSubcomplex r q).ι ≫
      pullback.fst _ _ ≫ (pre (nerveFiberι r M)).app X)
    (hR' : R' ≫ (ihom (nerveFiber r M)).map (nerveFiberι q' M) = (algebraSubcomplex r q').ι ≫
      pullback.fst _ _ ≫ (pre (nerveFiberι r M)).app Y)
    (h' : IsCategoricalEquivalence R') : IsCategoricalEquivalence R := by
  have hF' : categoricalEquivalences F :=
    (isCategoricalEquivalence_iff_categoricalEquivalences F).1 h
  have fq := categoricalFibrations_le_quasicategoryIsofibrations q hq.categoricalFibrations
  have fq' := categoricalFibrations_le_quasicategoryIsofibrations q' hq'.categoricalFibrations
  -- The equivalence between the fibers.
  have h₁ : categoricalEquivalences (nerveFiberMap F hF M) :=
    categoricalEquivalences_of_isPullback fq fq' hF hF' (IsPullback.of_hasPullback q _)
      (IsPullback.of_hasPullback q' _) (by simp) (by simp)
  -- The equivalence between the simplicial sets of maps over `N(Fin∗)`.
  let Φ : overMappingSpace (Over.mk r) (Over.mk q) ⟶ overMappingSpace (Over.mk r) (Over.mk q') :=
    pullback.lift (pullback.fst _ _ ≫ (ihom O).map F) (pullback.snd _ _) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((ihom O).map_comp _ _).symm).trans ?_)
      exact (congrArg (fun t ↦ _ ≫ (ihom O).map t) hF).trans pullback.condition)
  have hΦ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (ihom O).map F := pullback.lift_fst _ _ _
  have h₂ : categoricalEquivalences Φ :=
    categoricalEquivalences_of_isPullback (isofibrations_ihom_map O fq)
      (isofibrations_ihom_map O fq') (by rw [← Functor.map_comp, hF])
      (HigherToposTheory.PresheafToposCotensors.categoricalEquivalences_ihom_map hF')
      (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) (pullback.lift_snd _ _ _) hΦ
  have hP (x : (overMappingSpace (Over.mk r) (Over.mk q)) _⦋0⦌) :
      operadMapProperty r q (HomotopyCategory.mk x) ↔
        operadMapProperty r q' (HomotopyCategory.mk (Φ.app (op ⦋0⦌) x)) := by
    have hx : (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk q') (Φ.app (op ⦋0⦌) x)).left =
        (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk q) x).left ≫ F := by
      rw [vertex_left_eq, vertex_left_eq, Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_post]
      exact (ConcreteCategory.congr_hom (congr_app hΦ (op ⦋0⦌)) x).trans
        (congrArg (((ihom O).map F).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _).symm)
    change IsOperadMap r q _ ↔ IsOperadMap r q' _
    refine and_congr ⟨fun _ ↦ Over.w (overMappingSpaceVertexEquiv _ _ _),
      fun _ ↦ Over.w (overMappingSpaceVertexEquiv _ _ x)⟩ (forall₂_congr fun e _ ↦ ?_)
    refine (isInertEdge_comp_iff_of_isCategoricalEquivalence hq hq' hF h _).symm.trans ?_
    rw [Category.assoc]
    exact iff_of_eq (congrArg (fun t ↦ IsInertEdge q' (e ≫ t)) hx.symm)
  obtain ⟨A, hA, h₃⟩ :
      ∃ A : (algebraSubcomplex r q : SSet.{u}) ⟶ (algebraSubcomplex r q' : SSet.{u}),
      A ≫ (algebraSubcomplex r q').ι = (algebraSubcomplex r q).ι ≫ Φ ∧ categoricalEquivalences A :=
    ⟨_, Subcomplex.lift_ι _ _,
      HigherToposTheory.AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff
        (operadMapProperty r q) (operadMapProperty r q') Φ h₂ hP
        fun ⟨i⟩ ↦ (operadMapProperty r q').prop_iff_of_iso i⟩
  have : Mono (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve) :=
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hc : R ≫ (ihom (nerveFiber r M)).map (nerveFiberMap F hF M) = A ≫ R' := by
    rw [← cancel_mono ((ihom (nerveFiber r M)).map (nerveFiberι q' M)), Category.assoc,
      Category.assoc, hR', ← Functor.map_comp, reassoc_of% hA, reassoc_of% hΦ, pullback.lift_fst,
      Functor.map_comp, reassoc_of% hR, (pre (nerveFiberι r M)).naturality]
  refine (isCategoricalEquivalence_iff_categoricalEquivalences R).2 ?_
  refine MorphismProperty.of_postcomp _ _ _
    (HigherToposTheory.PresheafToposCotensors.categoricalEquivalences_ihom_map h₁) ?_
  rw [hc]
  exact MorphismProperty.comp_mem _ _ _ h₃
    ((isCategoricalEquivalence_iff_categoricalEquivalences R').1 h')

end Equivalence

end HigherAlgebra.Operad
