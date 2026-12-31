module

public import HigherAlgebra.Recollements.Reflections
public import HigherAlgebra.Stable.ClosedUnderFiberSequences
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter1.WeakContractibility
public import LeanFormalizations.Quasicategories.RightMappingSpaces
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Localization.ReflectiveSubcategory
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.RepresentedMorphisms
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Recollements.Coreflection
import HigherAlgebra.Stable.CofiberOfTruncatedColimits
import HigherAlgebra.Stable.CoreflectiveSubcategory
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.LeftExactLocalization
import HigherAlgebra.Stable.TruncationFunctors
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.FiniteLimitsFromPullbacks
import HigherToposTheory.Chapter7.ToposShape.PointInitiality

/-!
# Recollements of stable quasicategories

Let `C` be a stable quasicategory, and let `P₀` be a class of objects closed under isomorphisms. We
show that there is a class `P₁` for which `C` is a recollement of the full subcategories on `P₀`
and `P₁` if and only if the inclusion of the full subcategory on `P₀` has a left adjoint and a right
adjoint: `exists_isRecollement_iff`. The class `P₁` is then determined by `P₀`. It consists of
the objects `y` such that the mapping spaces from the objects of `P₀` to `y` are weakly
contractible: `IsRecollement.prop_right_iff`.

Suppose that both adjoints exist. The class `P₀` is closed under fibers, since it is reflective, and
under cofibers, since it is coreflective. So its full subcategory is stable. Let `P₁` be the class
of the objects without nonzero maps from objects of `P₀`. By the theorem on truncation pairs, every
object `x` is the middle term of a fiber sequence `a ⟶ x ⟶ b` with `a` in `P₀` and `b` in `P₁`.
Hence `P₁` is reflective. It is also closed under fibers and cofibers. The two reflections are
left adjoints between stable quasicategories, so they preserve finite limits. An edge that they
both invert has a cofiber `b` for which `L₀ b` and `L₁ b` are zero. Then `b` belongs to `P₀`, so it
is equivalent to `L₀ b`, and the edge is an equivalence.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open HigherToposTheory hiding rightMappingSpace
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty_mk)
open HigherToposTheory.SliceClassification (homEdge)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open HigherAlgebra.Pointed HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsZero rightMappingSpace)
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Recollements

variable {C : SSet.{u}} [C.Quasicategory] {P P₀ P₁ : ObjectProperty C.HomotopyCategory}

/-- In a stable quasicategory a class of objects is closed under fiber sequences if the inclusion of
its full subcategory has a left adjoint and a right adjoint. -/
theorem isClosedUnderFiberSequences_of_isQuasicategoryLeftAdjoint [P.IsClosedUnderIsomorphisms]
    (hC : IsStable C) {L R : C ⟶ (fullSubcategory C P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι)
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C P).ι R) :
    IsClosedUnderFiberSequences P := by
  have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have h := Localization.isStableUnderFiniteLimits_of_isQuasicategoryLeftAdjoint hL
  have h' := Localization.isStableUnderFiniteLimits_oppositeObjectProperty hR
  have hz {z : C _⦋0⦌} (hz : IsZero C z) : P (mk z) := h.prop_of_isFinal hz.2
  obtain ⟨z, hz'⟩ := hC.1
  refine ⟨⟨z, hz', hz hz'⟩, fun σ hσ h₁ ↦ ⟨fun h₀ ↦ ?_, fun h₂ ↦ ?_⟩⟩
  · have hσ' := (hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ
    have hσ'' := (Limits.isPullbackSquare_oppositeSquare_iff σ).2 hσ'.2
    exact (oppositeObjectProperty_mk P _).1 (h'.prop_of_isPullbackSquare hσ''
      ((oppositeObjectProperty_mk P _).2 h₁) ((oppositeObjectProperty_mk P _).2 (hz hσ.1))
      ((oppositeObjectProperty_mk P _).2 h₀))
  · exact h.prop_of_isPullbackSquare hσ.2 h₁ (hz hσ.1) h₂

/-- A coreflective class that is closed under fiber sequences is the first class of a truncation
pair. The second class consists of the objects without nonzero maps from the first class. -/
private theorem isTruncationPair_of_rightAdjoint (hC : IsStable C)
    (hP : IsClosedUnderFiberSequences P) {R : C ⟶ (fullSubcategory C P : SSet.{u})}
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C P).ι R) :
    IsTruncationPair P fun Y ↦ ∀ x : C _⦋0⦌, P (mk x) → Subsingleton (mk x ⟶ Y) := by
  have := hP.isClosedUnderIsomorphisms
  obtain ⟨ε, hε⟩ := Quasicategory.exists_homotopy_isColocalizing hR
  have h := IsExact.isTruncationPair (hP.isStable_fullSubcategory hC) hC (hP.isExact_ι hC)
    (isFullyFaithful_fullSubcategory_ι P).ordinary fun x ↦ ⟨R.app _ x, homEdge ε x, fun z ↦
      (hε x).bijective_comp_homMk (Quasicategory.prop_fullSubcategory z)⟩
  convert h using 1
  · funext X
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    refine propext ⟨fun hx ↦ ⟨⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩, ⟨Iso.refl _⟩⟩, ?_⟩
    rintro ⟨c, ⟨i⟩⟩
    exact P.prop_of_iso i (Quasicategory.prop_fullSubcategory c)
  · funext Y
    exact propext ⟨fun hY z ↦ hY z.val (Quasicategory.prop_fullSubcategory z),
      fun hY x hx ↦ hY ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩⟩

/-- If the first class of a truncation pair is closed under fiber sequences, then so is the second
class. -/
theorem _root_.HigherAlgebra.Stable.IsTruncationPair.isClosedUnderFiberSequences_right
    (hC : IsStable C) (h : IsTruncationPair P₀ P₁) (h₀ : IsClosedUnderFiberSequences P₀) :
    IsClosedUnderFiberSequences P₁ := by
  obtain ⟨z, hz⟩ := hC.1
  refine ⟨⟨z, hz, h.right_of_isFinal hC hz.2⟩, fun σ hσ h₁ ↦ ?_⟩
  obtain ⟨f, g, hfg⟩ := hσ.exists_hasFiberSequence
  refine ⟨fun ha ↦ (h.right_iff hC).2 fun t ht ↦ ?_, h.right_of_hasFiberSequence_left hC hfg h₁⟩
  obtain ⟨c, k, hgk, hc⟩ := hfg.exists_rotate hC
  obtain ⟨t', ht'⟩ := hC.exists_isSuspension_left t
  have ht₀ : P₀ (mk t') := by
    obtain ⟨τ, hτ, hτ', rfl, rfl⟩ := ht'
    exact (h₀.2 τ ((hC.isFiberSequence_iff_isCofiberSequence τ).2 hτ) (h₀.prop_of_isZero hτ')).2 ht
  exact hgk.subsingleton_hom (h.subsingleton_hom ht h₁)
    ((ht'.subsingleton_hom_iff hC hc).2 (h.subsingleton_hom ht₀ ha))

private theorem preservesFiniteLimits_of_isClosedUnderFiberSequences (hC : IsStable C)
    (hP : IsClosedUnderFiberSequences P) {L : C ⟶ (fullSubcategory C P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι) : PreservesFiniteLimits L :=
  (preservesFiniteLimits_iff_isLeftExact hC).2
    (isLeftExact_of_leftAdjoint hC (hP.isStable_fullSubcategory hC) hL)

/-- Maps from `x` to objects of a reflective class are maps from the reflection of `x`. -/
private theorem subsingleton_hom_iff [P.IsClosedUnderIsomorphisms]
    {L : C ⟶ (fullSubcategory C P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι) (x : C _⦋0⦌) {y : C _⦋0⦌}
    (hy : P (mk y)) : Subsingleton (mk ((L ≫ (fullSubcategory C P).ι).app (op ⦋0⦌) x) ⟶ mk y) ↔
      Subsingleton (mk x ⟶ mk y) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  exact (Equiv.ofBijective _ (((Localization.isUnit_iff_forall_isLocalizationMorphism η).1 hη
    x).bijective_homMk_comp hy)).subsingleton_congr

omit [C.Quasicategory] in
/-- The image of the cofiber of an edge under an exact functor that inverts the edge is zero. -/
private theorem isZero_app_of_isEquivalenceEdge {D : SSet.{u}} [D.Quasicategory]
    (hC : IsStable C) (hD : IsStable D) {F : C ⟶ D} (hF : IsExact F)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ)
    (h : IsEquivalenceEdge (squareTopEdge σ ≫ F)) :
    IsZero D (F.app (op ⦋0⦌) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) :=
  isZero_cofiber_of_isEquivalenceEdge (hF.isCofiberSequence_comp hC hD hσ) h

/-- Let `P₀` and `P₁` be a truncation pair in a stable quasicategory, and let `P₀` be closed under
fiber sequences. Then left adjoints of the inclusions of the full subcategories define a
recollement. -/
theorem _root_.HigherAlgebra.Stable.IsTruncationPair.isRecollementWith (hC : IsStable C)
    (h : IsTruncationPair P₀ P₁) (h₀ : IsClosedUnderFiberSequences P₀)
    {L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})} {L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})}
    (hL₀ : IsQuasicategoryLeftAdjoint L₀ (fullSubcategory C P₀).ι)
    (hL₁ : IsQuasicategoryLeftAdjoint L₁ (fullSubcategory C P₁).ι) : IsRecollementWith L₀ L₁ := by
  have i₀ := h.isClosedUnderIsomorphisms_left
  have i₁ := h.isClosedUnderIsomorphisms_right
  have h₁ := h.isClosedUnderFiberSequences_right hC h₀
  have p₀ := preservesFiniteLimits_of_isClosedUnderFiberSequences hC h₀ hL₀
  have p₁ := preservesFiniteLimits_of_isClosedUnderFiberSequences hC h₁ hL₁
  have s₀ := h₀.isStable_fullSubcategory hC
  have s₁ := h₁.isStable_fullSubcategory hC
  have hlim : AdmitsFiniteLimits C := by
    have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
    exact (isStable_op_iff.2 hC).admitsFiniteColimits
  refine IsRecollementWitness.isRecollementWith ⟨⟨p₀, p₁⟩, fun x hx ↦ ?_, fun f hf₀ hf₁ ↦ ?_⟩
    hlim i₀ i₁ hL₀ hL₁
  · have hy := Quasicategory.prop_fullSubcategory (L₁.app _ x)
    exact (hC.isZero_of_subsingleton
      ((subsingleton_hom_iff hL₁ x hy).2 (h.subsingleton_hom hx hy))).2
  -- The cofiber `b` of an edge that both functors invert is carried to zero objects.
  obtain ⟨σ, hσ, rfl⟩ := hC.hasCofiber f
  have z₀ := (h₀.isExact_ι hC).isZero_app (isZero_app_of_isEquivalenceEdge hC s₀
    ((preservesFiniteLimits_iff_isExact hC s₀).1 p₀) hσ hf₀)
  have z₁ := (h₁.isExact_ι hC).isZero_app (isZero_app_of_isEquivalenceEdge hC s₁
    ((preservesFiniteLimits_iff_isExact hC s₁).1 p₁) hσ hf₁)
  -- So `b` belongs to `P₀`, and it is zero.
  have hb : P₀ (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := (h.left_iff hC).2 fun y hy ↦
    (subsingleton_hom_iff hL₁ _ hy).1 ⟨hom_ext_of_isZero_left z₁⟩
  obtain ⟨i⟩ := Localization.nonempty_iso_of_isQuasicategoryLeftAdjoint hL₀ hb
  have hb' := isZero_of_nonempty_iso z₀ ⟨i.symm⟩
  obtain ⟨_, _, _, b, hs⟩ := Limits.exists_isSquareWithSides σ
  have hb₁ : IsIso (homMk b) := ⟨(nonempty_edge_of_isZero_left hb' _).some |> homMk,
    hom_ext_of_isZero_left hσ.1 _ _, hom_ext_of_isZero_left hb' _ _⟩
  exact (isPullbackSquare_iff_isEquivalenceEdge_ι₀ σ
    ((Quasicategories.Represents.isEquivalenceEdge_iff ⟨b, hs.right, rfl⟩).2 hb₁)).1
      ((hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ).2

/-- Let `P₀` be a class of objects of a stable quasicategory `C` that is closed under isomorphisms.
There is a class `P₁` such that `C` is a recollement of the full subcategories on `P₀` and `P₁` if
and only if the inclusion of the full subcategory on `P₀` has a left adjoint and a right adjoint. -/
theorem exists_isRecollement_iff (hC : IsStable C) (hP : P₀.IsClosedUnderIsomorphisms) :
    (∃ P₁, IsRecollement C P₀ P₁) ↔
      (∃ L, IsQuasicategoryLeftAdjoint L (fullSubcategory C P₀).ι) ∧
        ∃ R, IsQuasicategoryLeftAdjoint (fullSubcategory C P₀).ι R := by
  constructor
  · rintro ⟨P₁, h⟩
    obtain ⟨L₀, L₁, h⟩ := h.exists_isRecollementWith
    obtain ⟨v, hv⟩ :=
      (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.isLeftAdjoint_right
    obtain ⟨R, -, hR, -⟩ := h.exists_rightAdjoint hC.1 hv
    exact ⟨⟨L₀, h.isLeftAdjoint_left⟩, R, hR⟩
  · rintro ⟨⟨L₀, hL₀⟩, R, hR⟩
    have h₀ := isClosedUnderFiberSequences_of_isQuasicategoryLeftAdjoint hC hL₀ hR
    have h := isTruncationPair_of_rightAdjoint hC h₀ hR
    obtain ⟨L₁, hL₁⟩ := h.isReflectiveSubcategory hC
    exact ⟨_, (h.isRecollementWith hC h₀ hL₀ hL₁).isRecollement⟩

/-- In a stable recollement the second class is determined by the first class. It consists of the
objects `y` such that the mapping spaces from the objects of the first class to `y` are weakly
contractible. -/
theorem IsRecollement.prop_right_iff (hC : IsStable C) (h : IsRecollement C P₀ P₁) (y : C _⦋0⦌) :
    P₁ (mk y) ↔ ∀ x : C _⦋0⦌, P₀ (mk x) → IsWeaklyContractible (rightMappingSpace x y) := by
  obtain ⟨L₀, L₁, h⟩ := h.exists_isRecollementWith
  have := h.isClosedUnderIsomorphisms_right
  refine ⟨fun hy x hx ↦ h.isWeaklyContractible_rightMappingSpace hC.1 hx hy, fun hy ↦ ?_⟩
  obtain ⟨v, hv⟩ :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.isLeftAdjoint_right
  obtain ⟨R, ε, -, hε⟩ := h.exists_rightAdjoint hC.1 hv
  obtain ⟨hε, σ, hσ, ht, hr⟩ := hε y
  have hR := Quasicategory.prop_fullSubcategory (R.app _ y)
  -- The object `R y` is zero, since it has only one map to `y`.
  have hz : IsZero C ((R ≫ (fullSubcategory C P₀).ι).app (op ⦋0⦌) y) := by
    obtain ⟨e⟩ := ToposShape.nonempty_unique_hom_of_isWeaklyContractible
      ((ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace
        _ _).2 (hy _ hR))
    exact hC.isZero_of_subsingleton
      ⟨fun a b ↦ (hε.bijective_comp_homMk hR).1 ((e.uniq _).trans (e.uniq _).symm)⟩
  obtain ⟨f, g, hfg⟩ := hσ.exists_hasFiberSequence
  have e₀ : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = _ :=
    (ConcreteCategory.congr_hom (congr_app ht (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (Quasicategories.edge_app_zero _)
  have e₁ : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = _ :=
    (ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (Quasicategories.edge_app_zero _)
  have e₂ : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = _ :=
    (ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 1)).trans (Quasicategories.edge_app_one _)
  obtain ⟨i⟩ := hfg.nonempty_iso_of_isZero_left hC (e₀ ▸ hz)
  rw [e₁, e₂] at i
  exact P₁.prop_of_iso i.symm (Quasicategory.prop_fullSubcategory (L₁.app _ y))

end HigherAlgebra.Recollements
