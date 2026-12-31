module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter6.EssentialImageClosure
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Limits.FullSubcategory
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.TruncationFiniteProducts
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.SheafStalks

/-!
# Recollements of quasicategories

Let `C` be a quasicategory admitting finite limits. A reflective full subcategory `C₀ ⊆ C` closed
under equivalences is closed under all limits that exist in `C`, and in particular admits finite
limits.

A pair of reflective full subcategories `P₀, P₁` closed under equivalences exhibits `C` as a
recollement when their left adjoints `L₀, L₁` preserve finite limits, `L₁` carries every object of
`P₀` to a final object of `C`, and `L₀` and `L₁` jointly detect equivalences. These conditions are
independent of the choice of left adjoints, and when `P₀` and `P₁` are the essential images of two
localization endofunctors `L₀, L₁ : C ⟶ C`, they are equivalent to `L₀` and `L₁` preserving finite
limits, sending `L₁ (L₀ x)` to a final object for every `x`, and jointly detecting equivalences.

Finally, for any functor out of a quasicategory admitting finite limits, preservation of all finite
limit diagrams coincides with left exactness in the sense of HTT §5.3.2.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.LeftExactInfinityCategories
  (AdmitsFiniteLimits admitsFiniteLimits_iff_exists_isLimitDiagram)
open HigherToposTheory.LocalEquivalences (IsLocal isLocal_of_isLimitDiagram)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Recollements

/-! ### Definitions -/

/-- A functor preserves finite limit diagrams if it carries every limit diagram indexed by a finite
simplicial set to a limit diagram. -/
@[expose] def PreservesFiniteLimitDiagrams {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
    IsLimitDiagram c → IsLimitDiagram (c ≫ F)

/-- The recollement axioms (c), (d), and (e) for a chosen pair of left adjoints `L₀` and `L₁` to
the inclusions of the full subcategories on `P₀` and `P₁`. -/
@[expose] def IsRecollementWitness {C : SSet.{u}}
    (P₀ P₁ : ObjectProperty C.HomotopyCategory)
    (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u}))
    (L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})) : Prop :=
  (PreservesFiniteLimitDiagrams L₀ ∧ PreservesFiniteLimitDiagrams L₁) ∧
  (∀ x : C _⦋0⦌, P₀ (mk x) → IsFinal C ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x)) ∧
  ∀ f : (Δ[1] : SSet.{u}) ⟶ C,
    IsEquivalenceEdge (f ≫ L₀) → IsEquivalenceEdge (f ≫ L₁) → IsEquivalenceEdge f

/-- A quasicategory `C` is a recollement of the full subcategories on `P₀` and `P₁` if `C` admits
finite limits, `P₀` and `P₁` are closed under equivalences, and their inclusions admit left
adjoints satisfying the recollement axioms. -/
@[expose] def IsRecollement (C : SSet.{u}) (P₀ P₁ : ObjectProperty C.HomotopyCategory) : Prop :=
  AdmitsFiniteLimits C ∧
  (P₀.IsClosedUnderIsomorphisms ∧ P₁.IsClosedUnderIsomorphisms) ∧
  ∃ (L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})) (L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})),
    (IsQuasicategoryLeftAdjoint L₀ (fullSubcategory C P₀).ι ∧
      IsQuasicategoryLeftAdjoint L₁ (fullSubcategory C P₁).ι) ∧
    IsRecollementWitness P₀ P₁ L₀ L₁

/-- Two endofunctors `L₀, L₁ : C ⟶ C` satisfy the complementary localization conditions when both
preserve finite limit diagrams, `L₀ ≫ L₁` sends every object to a final object, and `L₀` and `L₁`
jointly detect equivalence edges. -/
@[expose] def IsComplementaryLocalization {C : SSet.{u}} (L₀ L₁ : C ⟶ C) : Prop :=
  (PreservesFiniteLimitDiagrams L₀ ∧ PreservesFiniteLimitDiagrams L₁) ∧
  (∀ x : C _⦋0⦌, IsFinal C ((L₀ ≫ L₁).app (op ⦋0⦌) x)) ∧
  ∀ f : (Δ[1] : SSet.{u}) ⟶ C,
    IsEquivalenceEdge (f ≫ L₀) → IsEquivalenceEdge (f ≫ L₁) → IsEquivalenceEdge f

/-! ### Left exactness -/

/-- For a functor out of a quasicategory admitting finite limits, preserving finite limit diagrams
is equivalent to left exactness in the sense of HTT §5.3.2. -/
theorem preservesFiniteLimitDiagrams_iff_isLeftExact {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (hC : AdmitsFiniteLimits C) (F : C ⟶ D) :
    PreservesFiniteLimitDiagrams F ↔ IsLeftExact F :=
  (isLeftExact_iff_preservesFiniteLimitDiagrams hC F).symm

/-! ### Limits in reflective full subcategories -/

/-- A reflective full subcategory closed under equivalences is closed under all limits that exist
in the ambient quasicategory. -/
theorem range_le_fullSubcategory_of_isLimitDiagram_of_reflective {C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    {L : C ⟶ (fullSubcategory C P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι)
    {K : SSet.{u}} (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (hc : IsLimitDiagram c)
    (hr : Subcomplex.range (simplicialJoinInr Δ[0] K ≫ c) ≤ fullSubcategory C P) :
    Subcomplex.range c ≤ fullSubcategory C P := by
  have hM : IsLocalizationEndofunctor (L ≫ (fullSubcategory C P).ι) :=
    isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hL
  have hMP : essentialImageProperty (L ≫ (fullSubcategory C P).ι) = P :=
    essentialImageProperty_of_leftAdjoint_fullSubcategory hL
  have hloc (z : C _⦋0⦌) : IsLocal (invertedArrows (L ≫ (fullSubcategory C P).ι)) z ↔ P (mk z) :=
    (hM.isLocal_invertedArrows_iff z).trans (iff_of_eq (congrArg (fun Q ↦ Q (mk z)) hMP))
  refine simplicialJoin_range_le_fullSubcategory P c ?_ hr
  apply range_le_fullSubcategory_of_vertices
  intro v
  have hv : v = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  subst hv
  have hapex : IsLocal (invertedArrows (L ≫ (fullSubcategory C P).ι))
      (c.app (op ⦋0⦌) (simplicialLeftConeVertex K)) :=
    isLocal_of_isLimitDiagram (invertedArrows (L ≫ (fullSubcategory C P).ι)) hc fun k ↦
      (hloc _).2 ((mem_fullSubcategory_obj_zero P _).1 (hr _ ⟨k, rfl⟩))
  rw [simplicialLeftConeVertex_eq] at hapex
  exact (hloc _).1 hapex

/-- A reflective full subcategory closed under equivalences of a quasicategory admitting finite
limits also admits finite limits. -/
theorem admitsFiniteLimits_fullSubcategory_of_reflective {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteLimits C) {P : ObjectProperty C.HomotopyCategory}
    [P.IsClosedUnderIsomorphisms] {L : C ⟶ (fullSubcategory C P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι) :
    AdmitsFiniteLimits (fullSubcategory C P : SSet.{u}) := by
  rw [admitsFiniteLimits_iff_exists_isLimitDiagram]
  intro K _ p
  obtain ⟨c, hcp, hc⟩ := (admitsFiniteLimits_iff_exists_isLimitDiagram C).1 hC K
    (p ≫ (fullSubcategory C P).ι)
  have hbase : Subcomplex.range (simplicialJoinInr Δ[0] K ≫ c) ≤ fullSubcategory C P := by
    rw [hcp]
    rintro n _ ⟨x, rfl⟩
    exact (p.app n x).property
  have hrange : Subcomplex.range c ≤ fullSubcategory C P :=
    range_le_fullSubcategory_of_isLimitDiagram_of_reflective hL c hc hbase
  obtain ⟨q, ⟨_, hqp, hqlim⟩, _⟩ :=
    HigherAlgebra.Limits.existsUnique_limitLift ⟨P, rfl⟩ p c hcp hc hrange
  exact ⟨q, hqp, hqlim⟩

/-! ### Independence of the choice of left adjoints -/

/-- A fully faithful functor between quasicategories preserves and reflects equivalence edges. -/
theorem isEquivalenceEdge_comp_iff_of_isFullyFaithful {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : SimplicialMap.IsFullyFaithful F)
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (f ≫ F) ↔ IsEquivalenceEdge f := by
  obtain ⟨φ⟩ := hF.ordinary
  have h : (Edge.mk' (SSet.yonedaEquiv (f ≫ F))).edge =
      ((Edge.mk' (SSet.yonedaEquiv f)).map F).edge := SSet.yonedaEquiv_comp f F
  refine ⟨fun k ↦ ?_, fun k ↦ isIso_homMk_of_edge_eq _ _ h.symm ?_⟩
  · have : IsIso ((SSet.mapHomotopyCategory F).map (homMk (Edge.mk' (SSet.yonedaEquiv f)))) :=
      isIso_homMk_of_edge_eq _ _ h k
    exact φ.isIso_of_isIso_map _
  · have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv f))) := k
    exact inferInstanceAs
      (IsIso ((SSet.mapHomotopyCategory F).map (homMk (Edge.mk' (SSet.yonedaEquiv f)))))

/-- The recollement conditions on a pair of functors are invariant under homotopy. -/
theorem isRecollementWitness_of_areHomotopic {C : SSet.{u}} [C.Quasicategory]
    {P₀ P₁ : ObjectProperty C.HomotopyCategory}
    {L₀ L₀' : C ⟶ (fullSubcategory C P₀ : SSet.{u})}
    {L₁ L₁' : C ⟶ (fullSubcategory C P₁ : SSet.{u})}
    (h₀ : AreHomotopic L₀ L₀') (h₁ : AreHomotopic L₁ L₁')
    (h : IsRecollementWitness P₀ P₁ L₀ L₁) :
    IsRecollementWitness P₀ P₁ L₀' L₁' := by
  have : (fullSubcategory C P₀ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P₀
  have : (fullSubcategory C P₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P₁
  refine ⟨⟨fun K _ c hc ↦ (isLimitDiagram_iff_of_areHomotopic (h₀.comp_left c)).1 (h.1.1 K c hc),
    fun K _ c hc ↦ (isLimitDiagram_iff_of_areHomotopic (h₁.comp_left c)).1 (h.1.2 K c hc)⟩,
    fun x hx ↦ isFinal_of_nonempty_iso (h.2.1 x hx)
      ((h₁.comp_right (fullSubcategory C P₁).ι).iso_app_zero x),
    fun f hf₀ hf₁ ↦ h.2.2 f
      ((isEquivalenceEdge_iff_of_areHomotopic (h₀.comp_left f)).2 hf₀)
      ((isEquivalenceEdge_iff_of_areHomotopic (h₁.comp_left f)).2 hf₁)⟩

/-- In a recollement, the recollement conditions hold for any choice of left adjoints to the
full subcategory inclusions. -/
theorem IsRecollement.witness {C : SSet.{u}} [C.Quasicategory]
    {P₀ P₁ : ObjectProperty C.HomotopyCategory} (h : IsRecollement C P₀ P₁)
    {L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})} {L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})}
    (hL₀ : IsQuasicategoryLeftAdjoint L₀ (fullSubcategory C P₀).ι)
    (hL₁ : IsQuasicategoryLeftAdjoint L₁ (fullSubcategory C P₁).ι) :
    IsRecollementWitness P₀ P₁ L₀ L₁ := by
  have : (fullSubcategory C P₀ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P₀
  have : (fullSubcategory C P₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P₁
  obtain ⟨_, _, L₀', L₁', ⟨hL₀', hL₁'⟩, hW⟩ := h
  exact isRecollementWitness_of_areHomotopic
    (hL₀'.areHomotopic_of_commonRightAdjoint hL₀)
    (hL₁'.areHomotopic_of_commonRightAdjoint hL₁) hW

/-! ### Complementary localization endofunctors -/

/-- A reflector onto a full subcategory preserves finite limit diagrams if and only if the
associated localization endofunctor does. -/
theorem preservesFiniteLimitDiagrams_comp_ι_iff_of_reflective {C : SSet.{u}}
    {P : ObjectProperty C.HomotopyCategory} {L : C ⟶ (fullSubcategory C P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι) :
    PreservesFiniteLimitDiagrams (L ≫ (fullSubcategory C P).ι) ↔
      PreservesFiniteLimitDiagrams L := by
  constructor
  · intro h K _ c hc
    have h' := h K c hc
    rw [← Category.assoc] at h'
    exact isLimitDiagram_of_fullSubcategory P (c ≫ L) h'
  · intro h K _ c hc
    rw [← Category.assoc]
    exact hL.isLimitDiagram_comp (c ≫ L) (h K c hc)

private theorem isClosedUnderIsomorphisms_essentialImageProperty {C : SSet.{u}} (L : C ⟶ C) :
    (essentialImageProperty L).IsClosedUnderIsomorphisms where
  of_iso i := fun ⟨y, ⟨e⟩⟩ ↦ ⟨y, ⟨e ≪≫ i⟩⟩

/-- Two localization endofunctors on a quasicategory with finite limits exhibit it as a recollement
of their essential images if and only if they satisfy the complementary localization conditions. -/
theorem isRecollement_essentialImage_iff {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteLimits C) {L₀ L₁ : C ⟶ C}
    (hL₀ : IsLocalizationEndofunctor L₀) (hL₁ : IsLocalizationEndofunctor L₁) :
    IsRecollement C (essentialImageProperty L₀) (essentialImageProperty L₁) ↔
      IsComplementaryLocalization L₀ L₁ := by
  have : (essentialImageSubcategory L₀ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (essentialImageSubcategory L₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hr₀ : IsQuasicategoryLeftAdjoint (toEssentialImage L₀) (essentialImageSubcategory L₀).ι :=
    ((localizationUnitCriterion L₀).out 1 2).1 hL₀
  have hr₁ : IsQuasicategoryLeftAdjoint (toEssentialImage L₁) (essentialImageSubcategory L₁).ι :=
    ((localizationUnitCriterion L₁).out 1 2).1 hL₁
  have hRec_iff : IsRecollement C (essentialImageProperty L₀) (essentialImageProperty L₁) ↔
      IsRecollementWitness (essentialImageProperty L₀) (essentialImageProperty L₁)
        (toEssentialImage L₀) (toEssentialImage L₁) :=
    ⟨fun h ↦ h.witness hr₀ hr₁, fun hW ↦ ⟨hC,
      ⟨isClosedUnderIsomorphisms_essentialImageProperty L₀,
        isClosedUnderIsomorphisms_essentialImageProperty L₁⟩,
      toEssentialImage L₀, toEssentialImage L₁, ⟨hr₀, hr₁⟩, hW⟩⟩
  rw [hRec_iff]
  have hlex₀ : PreservesFiniteLimitDiagrams (toEssentialImage L₀) ↔
      PreservesFiniteLimitDiagrams L₀ := by
    rw [← preservesFiniteLimitDiagrams_comp_ι_iff_of_reflective hr₀, toEssentialImage_ι]
  have hlex₁ : PreservesFiniteLimitDiagrams (toEssentialImage L₁) ↔
      PreservesFiniteLimitDiagrams L₁ := by
    rw [← preservesFiniteLimitDiagrams_comp_ι_iff_of_reflective hr₁, toEssentialImage_ι]
  have hfin : (∀ x : C _⦋0⦌, essentialImageProperty L₀ (mk x) →
        IsFinal C ((toEssentialImage L₁ ≫ (essentialImageSubcategory L₁).ι).app (op ⦋0⦌) x)) ↔
      ∀ x : C _⦋0⦌, IsFinal C ((L₀ ≫ L₁).app (op ⦋0⦌) x) := by
    rw [toEssentialImage_ι]
    constructor
    · intro h x
      exact h (L₀.app (op ⦋0⦌) x) ⟨mk x, ⟨Iso.refl _⟩⟩
    · intro h x ⟨y, ⟨e⟩⟩
      induction y using SSet.HomotopyCategory.rec with
      | mk a =>
        exact isFinal_of_nonempty_iso (h a) ⟨(SSet.mapHomotopyCategory L₁).mapIso e⟩
  have heq₀ (f : (Δ[1] : SSet.{u}) ⟶ C) :
      IsEquivalenceEdge (f ≫ toEssentialImage L₀) ↔ IsEquivalenceEdge (f ≫ L₀) := by
    rw [← toEssentialImage_ι L₀, ← Category.assoc]
    exact (isEquivalenceEdge_comp_iff_of_isFullyFaithful
      (isFullyFaithful_fullSubcategory_ι _) (f ≫ toEssentialImage L₀)).symm
  have heq₁ (f : (Δ[1] : SSet.{u}) ⟶ C) :
      IsEquivalenceEdge (f ≫ toEssentialImage L₁) ↔ IsEquivalenceEdge (f ≫ L₁) := by
    rw [← toEssentialImage_ι L₁, ← Category.assoc]
    exact (isEquivalenceEdge_comp_iff_of_isFullyFaithful
      (isFullyFaithful_fullSubcategory_ι _) (f ≫ toEssentialImage L₁)).symm
  refine and_congr (and_congr hlex₀ hlex₁) (and_congr hfin ?_)
  exact forall_congr' fun f ↦ imp_congr (heq₀ f) (imp_congr (heq₁ f) Iff.rfl)

end HigherAlgebra.Recollements
