module

public import HigherAlgebra.Operad.Generalized.Basic
public import HigherAlgebra.Operad.ReducedOperads
public import HigherToposTheory.Chapter1.SimplicialOvercategories
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.FinalObjects
import HigherAlgebra.Operad.Generalized.ContractibleZero
import HigherAlgebra.Operad.Generalized.FamilyCriterion
import HigherAlgebra.Operad.Generalized.Overcategories
import HigherAlgebra.Quasicategory.FiberwiseEquivalence
import HigherAlgebra.Quasicategory.NerveFiberMap
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter4.StrongRetractionColimit
import HigherToposTheory.Chapter6.GeneralizedHypercoverings
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Reduced generalized ∞-operads

A generalized ∞-operad `X ⟶ N(Fin∗)` is reduced if its fiber over `⟨0⟩` is a Kan complex and the
∞-operad `X_{/x}` is reduced for each object `x` over `⟨0⟩`.

* `isReduced_iff_isReducedGeneralized`: for ∞-operads this is the usual notion. Each object over
  `⟨0⟩` is final, so the projection from `X_{/x}` to `X` is an equivalence.
* `isReducedGeneralized_iff_of_categoricalEquivalences`: a categorical equivalence over `N(Fin∗)`
  preserves and reflects reduced generalized ∞-operads.
* `isReducedGeneralized_snd`: for a Kan complex `C`, the constant family `C × N(Fin∗)` is reduced.
  Its overcategories are equivalent to `N(Fin∗)`, because the projection to `N(Fin∗)` is a right
  fibration.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory (IsRightFibration isRightFibration_iff_rightFibrations overcategoryVertex
  simplicialOvercategory simplicialOvercategoryPostcomp simplicialOvercategoryPostcomp_projection
  simplicialOvercategoryProjection quasicategory_simplicialOvercategory)
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}

/-- A generalized ∞-operad is reduced if its fiber over `⟨0⟩` is a Kan complex and its overcategory
over each object over `⟨0⟩` is a reduced ∞-operad. -/
@[expose] def IsReducedGeneralized (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
  (nerveFiber p (FinitePointed.obj 0)).KanComplex ∧
    ∀ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      IsReduced (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p)

variable [X.Quasicategory] [Y.Quasicategory]

/-- An ∞-operad is reduced if and only if it is reduced as a generalized ∞-operad. -/
theorem isReduced_iff_isReducedGeneralized (hp : IsInfinityOperad p) :
    IsReduced p ↔ IsReducedGeneralized p := by
  obtain ⟨hfin, x₀, hx₀, -⟩ := finalObjectsOfOperad X p hp
  obtain ⟨hp', hK, -⟩ := isInfinityOperad_iff_isGeneralizedOperad.1 hp
  have key (x : X _⦋0⦌) (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
      IsReduced (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ↔
        IsReduced p := by
    have := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
    exact isReduced_iff_of_categoricalEquivalences (isInfinityOperad_overcategory hp' hK hx) hp rfl
      (HigherToposTheory.categoricalEquivalences_simplicialOvercategoryProjection_of_isFinal
        ((hfin x).2 hx))
  exact ⟨fun h ↦ ⟨hK, fun x hx ↦ (key x hx).2 h⟩, fun h ↦ (key x₀ hx₀).1 (h.2 x₀ hx₀)⟩

private theorem categoricalEquivalences_of_trivialKanFibrations {A B : SSet.{u}} {f : A ⟶ B}
    (hf : HigherToposTheory.trivialKanFibrations f) : categoricalEquivalences f := by
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact categoricalEquivalence_of_rlp_monomorphisms hf

/-- Let `F` induce an equivalence from `X_{/x}` to `Y_{/y}`, where `y` is the image of `x`. Then one
overcategory is reduced if and only if the other is. -/
private theorem isReduced_iff_of_postcomp {X Y : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {q : Y ⟶ FinitePointed.nerve.{u}} [X.Quasicategory] [Y.Quasicategory] {F : X ⟶ Y}
    (h : F ≫ q = p) {x : X _⦋0⦌} {y : Y _⦋0⦌} (hxy : F.app (op ⦋0⦌) x = y)
    (hF : categoricalEquivalences
      (simplicialOvercategoryPostcomp (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) F))
    (hX : have := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
      IsInfinityOperad
      (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p))
    (hY : have := quasicategory_simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)
      IsInfinityOperad
      (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) ≫ q)) :
    IsReduced (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ↔
      IsReduced (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) ≫ q) := by
  obtain ⟨z, hz⟩ : ∃ z, z = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ F := ⟨_, rfl⟩
  have hz' : z = SSet.const y := by rw [hz, SSet.const_comp, hxy]
  obtain ⟨G, hG, hG'⟩ : ∃ G : simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶
      simplicialOvercategory z, categoricalEquivalences G ∧
        G ≫ simplicialOvercategoryProjection z = simplicialOvercategoryProjection _ ≫ F := by
    subst hz
    exact ⟨_, hF, simplicialOvercategoryPostcomp_projection _ _⟩
  subst hz'
  have := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  have := quasicategory_simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)
  exact isReduced_iff_of_categoricalEquivalences hX hY
    (by rw [← Category.assoc, hG', Category.assoc, h]) hG

/-- For two equivalent objects, one overcategory is reduced if and only if the other is. -/
private theorem isReduced_overcategory_of_isIso (hp : IsGeneralizedOperad p)
    (hK : (nerveFiber p (FinitePointed.obj 0)).KanComplex) {x y : X _⦋0⦌}
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0))
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 0)) (e : Edge x y)
    (he : IsIso (HomotopyCategory.homMk e)) :
    IsReduced (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) ↔
      IsReduced (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) := by
  -- Both are equivalent to the overcategory of `X_{/y}` over the object `e`.
  let r := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)
  have hqx := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  have hqy := quasicategory_simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)
  have hqe := quasicategory_simplicialOvercategory (SSet.const (overcategoryVertex e) :
    (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
  have hv : r.app (op ⦋0⦌) (overcategoryVertex e) = x :=
    HigherToposTheory.simplicialOvercategoryProjection_overcategoryVertex e
  have hoy := isInfinityOperad_overcategory hp hK hy
  have hoe := isInfinityOperad_overcategory (x := overcategoryVertex e)
    (isInfinityOperad_iff_isGeneralizedOperad.1 hoy).1
    (isInfinityOperad_iff_isGeneralizedOperad.1 hoy).2.1 ((congrArg _ hv).trans hx)
  refine Iff.trans (Iff.symm ?_) (isReduced_iff_of_categoricalEquivalences hoe hoy rfl
    (HigherToposTheory.categoricalEquivalences_simplicialOvercategoryProjection_of_isFinal
      ((HigherToposTheory.isFinal_overcategoryVertex_iff e).2 he)))
  have hr : IsRightFibration r :=
    HigherToposTheory.isRightFibration_simplicialOvercategoryProjection _
  exact isReduced_iff_of_postcomp rfl hv (categoricalEquivalences_of_trivialKanFibrations
    (hr.trivialKanFibrations_simplicialOvercategoryPostcomp_point _)) hoe
    (isInfinityOperad_overcategory hp hK hx)

/-- **Invariance of reduced generalized ∞-operads.** Let `F` be a map between generalized ∞-operads
over `N(Fin∗)` that is a categorical equivalence. Then the source is reduced if and only if the
target is reduced. -/
theorem isReducedGeneralized_iff_of_categoricalEquivalences (hp : IsGeneralizedOperad p)
    (hq : IsGeneralizedOperad q) {F : X ⟶ Y} (h : F ≫ q = p) (hF : categoricalEquivalences F) :
    IsReducedGeneralized p ↔ IsReducedGeneralized q := by
  have h₀ : categoricalEquivalences (nerveFiberMap F h (FinitePointed.obj 0)) :=
    categoricalEquivalences_of_isPullback
      (categoricalFibrations_le_quasicategoryIsofibrations p hp.1.categoricalFibrations)
      (categoricalFibrations_le_quasicategoryIsofibrations q hq.1.categoricalFibrations) h hF
      (IsPullback.of_hasPullback p _) (IsPullback.of_hasPullback q _) (by simp) (by simp)
  have hK := kanComplex_iff_of_categoricalEquivalences h₀
  refine and_congr_right_iff.2 (fun hX ↦ ?_) |>.trans (and_congr_left' hK)
  have hY := hK.1 hX
  have key (x : X _⦋0⦌) (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0))
      (hx' : q.app (op ⦋0⦌) (F.app (op ⦋0⦌) x) = ComposableArrows.mk₀ (FinitePointed.obj 0)) :=
    isReduced_iff_of_postcomp h rfl
      (HigherToposTheory.categoricalEquivalences_simplicialOvercategoryPostcomp (SSet.const x) F hF)
      (isInfinityOperad_overcategory hp hX hx) (isInfinityOperad_overcategory hq hY hx')
  have hF₀ (x : X _⦋0⦌) : q.app (op ⦋0⦌) (F.app (op ⦋0⦌) x) = p.app (op ⦋0⦌) x :=
    ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) x
  refine ⟨fun H y hy ↦ ?_, fun H x hx ↦
    (key x hx ((hF₀ x).trans hx)).2 (H _ ((hF₀ x).trans hx))⟩
  -- The object `y` is equivalent to the image of an object of `X` over `⟨0⟩`.
  obtain ⟨y, rfl⟩ := exists_nerveFiber_vertex hy
  have := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 h₀).1
  obtain ⟨x, k, hx, -, ⟨hk⟩⟩ := (essImage_nerveFiberMap_iff F h y).1
    (Functor.EssSurj.mem_essImage _ _)
  exact (isReduced_overcategory_of_isIso hq hY ((hF₀ x).trans hx) hy k
    ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 ⟨hk⟩)).1
    ((key x hx ((hF₀ x).trans hx)).1 (H x hx))

section

variable (C : SSet.{u})

/-- The constant family on a quasicategory is a generalized ∞-operad. -/
theorem isGeneralizedOperad_snd [C.Quasicategory] :
    IsGeneralizedOperad (snd C FinitePointed.nerve.{u}) :=
  ((isOperadFamily_iff_isGeneralizedOperad (isOperadFamily_id C).1).1
    (isOperadFamily_id C)).1.choose_spec

/-- For a Kan complex `C`, the constant family `C × N(Fin∗)` is a reduced generalized ∞-operad. -/
theorem isReducedGeneralized_snd [C.KanComplex] :
    IsReducedGeneralized (snd C FinitePointed.nerve.{u}) := by
  have h : IsRightFibration (snd C FinitePointed.nerve.{u}) :=
    (isRightFibration_iff_rightFibrations _).2 (MorphismProperty.of_isPullback
      (.of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _)
        terminalIsTerminal)
      ((isRightFibration_iff_rightFibrations _).1
        ((HigherToposTheory.isRightFibration_terminal_iff_kanComplex C).2 ‹_›)))
  have hK : (nerveFiber (snd C FinitePointed.nerve.{u}) (FinitePointed.obj 0)).KanComplex := by
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    refine (HigherToposTheory.isRightFibration_terminal_iff_kanComplex _).1
      ((isRightFibration_iff_rightFibrations _).2 ?_)
    rw [terminal.hom_ext (terminal.from _) (pullback.snd _ _ ≫ terminal.from (Δ[0] : SSet.{u})),
      MorphismProperty.cancel_right_of_respectsIso
        LeanFormalizations.Quasicategories.rightFibrations]
    exact MorphismProperty.pullback_snd _ _ ((isRightFibration_iff_rightFibrations _).1 h)
  have : (C ⊗ FinitePointed.nerve.{u}).Quasicategory :=
    quasicategory_of_innerFibration (snd C FinitePointed.nerve.{u})
  have hg := isGeneralizedOperad_snd C
  refine ⟨hK, fun x hx ↦ ?_⟩
  have h₀ : NatTrans.app (𝟙 FinitePointed.nerve.{u}) (op ⦋0⦌)
      (ComposableArrows.mk₀ (FinitePointed.obj 0)) = ComposableArrows.mk₀ (FinitePointed.obj 0) :=
    rfl
  obtain ⟨h₁, h₂, -⟩ := isInfinityOperad_iff_isGeneralizedOperad.1 isInfinityOperad_id.{u}
  exact (isReduced_iff_of_postcomp (Category.comp_id _) hx
    (categoricalEquivalences_of_trivialKanFibrations
      (h.trivialKanFibrations_simplicialOvercategoryPostcomp_point _))
    (isInfinityOperad_overcategory hg hK hx) (isInfinityOperad_overcategory h₁ h₂ h₀)).2
    (((isReduced_iff_isReducedGeneralized isInfinityOperad_id).1 isReduced_id).2 _ h₀)

end

end HigherAlgebra.Operad
