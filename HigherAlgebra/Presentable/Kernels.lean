module

public import HigherAlgebra.Pointed.ZeroObjects
public import HigherToposTheory.Chapter2.FinalVertexSubcategory
public import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Limits.UniverseLift
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Presentable.UniverseLift
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.PresentableJoyalPullbacks
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.UniverseLiftAdjunction
import HigherToposTheory.Chapter6.PresheafMappingContractibility
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.ZeroToposTheorem
import HigherToposTheory.Chapter7.ClosedComplementSubtopos
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Presentability of reflective localizations and of kernels

A reflective localization of a presentable ∞-category is presentable if its inclusion preserves
`κ`-filtered colimits for some small regular cardinal `κ`. The kernel of a functor between
presentable ∞-categories that preserves small colimits is presentable if the target has a zero
object. Here the kernel is the full subcategory of the objects with zero image.

For the first statement, a presentable ∞-category is a reflective localization of an ∞-category of
presheaves, and such localizations can be composed. For the second one, the kernel is the pullback
of the full subcategory of zero objects, which is a contractible Kan complex.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory Opposite
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.UniverseLift
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsZero quasicategory_ulift_iff)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe w a

namespace HigherAlgebra.Presentable

/-- A reflective localization of a presentable ∞-category is presentable if the inclusion preserves
small `κ`-filtered colimits for some small regular cardinal `κ`. This extends
`IsPresentableQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous` to larger ambient
universes. -/
theorem isPresentableQuasicategory_of_isQuasicategoryLeftAdjoint {C D : SSet.{max (w + 1) a}}
    [C.Quasicategory] [D.Quasicategory] (hC : IsPresentableQuasicategory.{w} C) {L : C ⟶ D}
    {G : D ⟶ C} (h : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hGκ : PreservesSmallKappaFilteredColimits.{max (w + 1) a, w, w} G κ) :
    IsPresentableQuasicategory.{w} D := by
  obtain ⟨A, hA, L₀, G₀, h₀, hG₀, τ, hτ, hGτ⟩ :=
    IsPresentableQuasicategory.hasAccessiblePresheafLocalization.{w, a} hC
  have hL := isQuasicategoryLeftAdjoint_comp _ _ _ _ h₀ h
  have hμ : (max κ τ).IsRegular := by
    rcases max_choice κ τ with h | h <;> rw [h] <;> assumption
  have hc : PreservesSmallKappaFilteredColimits.{max (w + 1) a, w, w}
      ((L₀ ≫ L) ≫ G ≫ G₀) (max κ τ) := fun {K} _ hK c hc ↦ by
    have h₁ := hGτ (hK.of_le hτ (le_max_right _ _)) _ (hGκ (hK.of_le hκ (le_max_left _ _)) _
      (hL.isColimitDiagram_comp c hc))
    exact (congrArg IsColimitDiagram (Category.assoc c (L₀ ≫ L) (G ≫ G₀))).mp h₁
  have key : HasKappaContinuousPresheafLocalization.{w, a} D :=
    ⟨A, hA, L₀ ≫ L, G ≫ G₀, hL, SimplicialMap.IsFullyFaithful.comp hG hG₀, max κ τ, hμ, hc⟩
  exact ((isPresentableQuasicategory_tfae.{w, a} D).out 1 5).2 key

/-- The point is a presentable ∞-category. -/
private theorem isPresentableQuasicategory_point :
    IsPresentableQuasicategory.{w} (Δ[0] : SSet.{max (w + 1) a}) := by
  have h₀ : IsPresentableQuasicategory.{w} (Δ[0] : SSet.{w + 1}) := by
    refine (isPresentableQuasicategory_iff_exists_completeLattice
      (isNCategory_stdSimplex_zero 0)).2 ⟨PUnit, inferInstance, fun _ ↦ ⟨.unit, ?_, ?_⟩,
        ⟨SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso (IsTerminal.ofUniqueHom (fun X ↦
          { app _ := TypeCat.ofHom fun _ ↦ ULift.up ((Functor.const _).obj .unit) })
            fun X m ↦ ?_)⟩⟩
    · exact fun _ _ ↦ le_rfl
    · exact fun _ _ ↦ le_rfl
    · ext n x
      exact ULift.down_injective (ComposableArrows.ext (fun _ ↦ rfl) fun _ _ ↦ rfl)
  have i := LeanFormalizations.Quasicategories.uliftStdIso.{w + 1, a} ⦋0⦌
  have : ((SSet.uliftFunctor.{a, w + 1}).obj (Δ[0] : SSet.{w + 1})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  exact (isPresentableQuasicategory_uliftFunctor_obj.{w, a, w + 1} h₀).of_categoricalEquivalences
    (MorphismProperty.of_isIso SSet.categoricalEquivalences i.hom)

/-- The full subcategory of the zero objects of a pointed ∞-category is presentable. -/
private theorem isPresentableQuasicategory_zeroObjects {D : SSet.{max (w + 1) a}} [D.Quasicategory]
    {z : D _⦋0⦌} (hz : IsZero D z) :
    IsPresentableQuasicategory.{w}
      (fullSubcategory D (stronglyFinal D) : SSet.{max (w + 1) a}) := by
  have hT := (fullSubcategory_stronglyFinal_contractibleKan
    ⟨mk z, (stronglyFinal_iff_isFinal _).2 hz.2⟩).2
  have hT' : SSet.categoricalEquivalences
      (terminal.from (fullSubcategory D (stronglyFinal D) : SSet.{max (w + 1) a})) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hT
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms hT
  let i : (⊤_ SSet.{max (w + 1) a}) ≅ Δ[0] :=
    terminalIsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have : (fullSubcategory D (stronglyFinal D) : SSet.{max (w + 1) a}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact (isPresentableQuasicategory_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.comp_mem _ _ hT'
      (MorphismProperty.of_isIso _ i.hom))).2 isPresentableQuasicategory_point

/-- The zero objects of a pointed ∞-category are closed under colimits. -/
private theorem stableUnderColimitsOfShape_stronglyFinal {D : SSet.{a}} [D.Quasicategory]
    {z : D _⦋0⦌} (hz : IsZero D z) (K : SSet.{a}) :
    StableUnderColimitsOfShape (stronglyFinal D) K := by
  refine stableUnderColimitsOfShape_iff.2 fun q hq h ↦ (stronglyFinal_iff_isFinal _).2
    (isZero_of_isInitial ⟨z, hz⟩ ((isInitial_iff_isWeaklyContractible_leftMappingSpace _).2
      fun y ↦ ?_)).2
  have hv : (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{a}) _⦋0⦌) =
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
    SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have key := ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram
    q hq y fun k ↦ (isInitial_iff_isWeaklyContractible_leftMappingSpace _).1
      (isZero_of_isFinal hz ((stronglyFinal_iff_isFinal _).1 (h k))).1 y
  rw [hv] at key
  exact key

/-- An object is in the preimage of the class of final objects exactly when its image is final. -/
theorem inverseImage_stronglyFinal_mk_iff {C D : SSet.{a}} (F : C ⟶ D) (x : C _⦋0⦌) :
    (stronglyFinal D).inverseImage (SSet.mapHomotopyCategory F) (mk x) ↔
      IsFinal D (F.app (op ⦋0⦌) x) :=
  stronglyFinal_iff_isFinal (mk (F.app (op ⦋0⦌) x))

/-- Let `F` be a functor between presentable ∞-categories that preserves small colimits. If the
target has a zero object, then the full subcategory of the objects with zero image is
presentable. -/
theorem isPresentableQuasicategory_kernel {C D : SSet.{max (w + 1) a}} [C.Quasicategory]
    [D.Quasicategory] (hC : IsPresentableQuasicategory.{w} C)
    (hD : IsPresentableQuasicategory.{w} D) {z : D _⦋0⦌} (hz : IsZero D z) {F : C ⟶ D}
    (hF : PresheafAmbient.PreservesSmallColimits.{w} F) :
    IsPresentableQuasicategory.{w} (fullSubcategory C
      ((stronglyFinal D).inverseImage (SSet.mapHomotopyCategory F)) : SSet.{max (w + 1) a}) := by
  have hiso : (stronglyFinal D).IsClosedUnderIsomorphisms := ⟨fun {X Y} i hX ↦
    (stronglyFinal_iff_isFinal Y).2 (isFinal_of_nonempty_iso ((stronglyFinal_iff_isFinal X).1 hX)
      ⟨i⟩)⟩
  have : (fullSubcategory D (stronglyFinal D) : SSet.{max (w + 1) a}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hZ := isPresentableQuasicategory_zeroObjects.{w, a} hz
  have hpre : (fullSubcategory D (stronglyFinal D)).preimage F =
      fullSubcategory C ((stronglyFinal D).inverseImage (SSet.mapHomotopyCategory F)) := by
    ext n x
    refine forall_congr' fun α ↦ iff_of_eq (congrArg (fun y ↦ stronglyFinal D (mk y)) ?_)
    exact (ConcreteCategory.congr_hom (F.naturality _) x).symm
  rw [← hpre]
  refine isPresentableQuasicategory_of_isPullback_categoricalFibration.{w, max (w + 1) a}
    (SSet.Subcomplex.isPullback_fromPreimage (fullSubcategory D (stronglyFinal D)) F)
    (categoricalFibrations_fullSubcategory_ι _) hZ hC hD (fun {K} _ q hq ↦ ?_) hF
  exact (stableUnderColimitsOfShape_stronglyFinal hz K).isColimitDiagram_comp_ι (fun d ↦ hD.2 d) hq

/-- Let `L` be a reflection of an ∞-category `C` onto a reflective subcategory with a zero object.
Suppose that the inclusion of the subcategory preserves small `κ`-filtered colimits for some small
regular cardinal `κ`, and that `C` is presentable in the next universe. Then the full subcategory of
the objects of `C` with zero image is presentable. -/
theorem isPresentableQuasicategory_kernel_of_isQuasicategoryLeftAdjoint {C D : SSet.{max w a}}
    [C.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{w} ((SSet.uliftFunctor.{w + 1, max w a}).obj C))
    {L : C ⟶ D} {G : D ⟶ C} (h : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G) {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hGκ : PreservesSmallKappaFilteredColimits.{max w a, w, w} G κ) {z : D _⦋0⦌}
    (hz : IsZero D z) :
    IsPresentableQuasicategory.{w} (fullSubcategory C
      ((stronglyFinal D).inverseImage (SSet.mapHomotopyCategory L)) : SSet.{max w a}) := by
  let U := SSet.uliftFunctor.{w + 1, max w a}
  have : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  have hU : IsQuasicategoryLeftAdjoint (U.map L) (U.map G) := h.uliftFunctor_map
  have hD : IsPresentableQuasicategory.{w} (U.obj D) :=
    isPresentableQuasicategory_of_isQuasicategoryLeftAdjoint.{w, a} hC hU
      ((isFullyFaithful_ulift_iff.{max w a, w + 1} G).2 hG) hκ
        (preservesSmallKappaFilteredColimits_ulift.{w, a} hGκ)
  have hzU : IsZero (U.obj D) (ULift.up z) :=
    ⟨isInitial_ulift_iff.2 hz.1, isFinal_ulift_iff.2 hz.2⟩
  have key := isPresentableQuasicategory_kernel.{w, a} hC hD hzU (F := U.map L)
    fun {_} _ q hq ↦ hU.isColimitDiagram_comp q hq
  obtain ⟨e, -⟩ := nonempty_uliftFullSubcategoryIso.{w + 1, max w a}
    ((stronglyFinal D).inverseImage (SSet.mapHomotopyCategory L))
    ((stronglyFinal (U.obj D)).inverseImage (SSet.mapHomotopyCategory (U.map L))) fun x ↦
      (inverseImage_stronglyFinal_mk_iff (U.map L) _).trans
        (isFinal_ulift_iff.trans (inverseImage_stronglyFinal_mk_iff L x).symm)
  have : (fullSubcategory C ((stronglyFinal D).inverseImage
    (SSet.mapHomotopyCategory L)) : SSet.{max w a}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory (U.obj C) ((stronglyFinal (U.obj D)).inverseImage
    (SSet.mapHomotopyCategory (U.map L))) : SSet.{max (w + 1) a}).Quasicategory :=
      fullSubcategory_quasicategory _
  have : (U.obj (fullSubcategory C ((stronglyFinal D).inverseImage
    (SSet.mapHomotopyCategory L)) : SSet.{max w a})).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
  exact isPresentableQuasicategory_of_uliftFunctor.{w, w + 1}
    ((isPresentableQuasicategory_iff_of_categoricalEquivalences
      (MorphismProperty.of_isIso SSet.categoricalEquivalences e.hom)).2 key)

end HigherAlgebra.Presentable
