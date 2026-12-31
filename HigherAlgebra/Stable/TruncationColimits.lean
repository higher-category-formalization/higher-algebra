module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Stable.HeartFunctors
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Quasicategories.TransformationComponents
import HigherAlgebra.Stable.ColimitsOfCofiberSequences
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.PointwiseSquares
import HigherAlgebra.Stable.Rotation
import HigherAlgebra.Stable.SuspensionSquares
import HigherAlgebra.Stable.TStructureColimits
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Truncations and colimits of one shape

Let `(A, B)` be a truncation pair on a stable quasicategory `C`, and let `K` be a simplicial set.
The class `A` is closed under all colimits. The reflection to `B` preserves colimits, because it is
a left adjoint. If `B` is closed under colimits of shape `K`, then the coreflection to `A` preserves
colimits of shape `K` too (`IsTruncationPair.preservesColimitsOfShape_rightAdjoint`). So the double
truncations and the homotopy object functors of a t-structure preserve them.

For the proof we choose a fiber sequence of functors `F ⟶ 𝟙 ⟶ L`, where the second map is the unit
of the reflection to `B`. In a stable quasicategory a fiber sequence is a cofiber sequence, and
colimits of shape `K` are preserved by `𝟙` and by `L`, so they are preserved by `F`. At each object
the map `F ⟶ 𝟙` is universal among the maps from `A`. So `F` is homotopic to the coreflection.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight sliceLeft_uncurry
  sliceRight_uncurry)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open HigherAlgebra.SimplicialSet
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {K : SSet.{u}}

/-! ### The first corner of a family of cofiber sequences -/

/-- If the last two terms of a family of cofiber sequences form colimit cones, then so do the first
terms. -/
private theorem isColimitConeAt_first (hC : IsStable C) {X : SSet.{u}}
    {v : (Δ[0] : SSet.{u}) ⟶ X} (hv : IsRightConePoint v)
    (R : X ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) (hR : ∀ x, IsCofiberSequence (sliceRight R x))
    (h : IsColimitConeAt v (sliceLeft R (squareShapeVertex 1 0)))
    (h' : IsColimitConeAt v (sliceLeft R (squareShapeVertex 1 1))) :
    IsColimitConeAt v (sliceLeft R (squareShapeVertex 0 0)) := by
  obtain ⟨W, O, hW, hO, h₁, h₂, h₃⟩ := hC.exists_family_rotation R hR
  have h₁₀ : sliceLeft W (squareShapeVertex 1 0) = sliceLeft R (squareShapeVertex 0 0) :=
    congrArg (SSet.ι₀ ≫ ·) h₁
  have h₁₁ : sliceLeft W (squareShapeVertex 1 1) = sliceLeft R (squareShapeVertex 1 0) :=
    congrArg (SSet.ι₁ ≫ ·) h₁
  rw [← h₁₀]
  refine (isColimitConeAt_middle_iff hC hv W hW ?_).2 (by rwa [h₁₁])
  rw [← h₂, isColimitConeAt_iff_of_isSuspensionSquare hC hv O hO, h₃]
  exact h'

/-- If the last two terms of a family of cofiber sequences are functors that preserve colimits of
shape `K`, then so are the first terms. -/
private theorem preservesColimitsOfShape_first (hC : IsStable C) {D : SSet.{u}}
    (R : D ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) (hR : ∀ x, IsCofiberSequence (sliceRight R x))
    (h : PreservesColimitsOfShape K (sliceLeft R (squareShapeVertex 1 0)))
    (h' : PreservesColimitsOfShape K (sliceLeft R (squareShapeVertex 1 1))) :
    PreservesColimitsOfShape K (sliceLeft R (squareShapeVertex 0 0)) := fun c hc ↦ by
  have key (y) : sliceLeft ((c ⊗ₘ 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])) ≫ R) y = c ≫ sliceLeft R y :=
    sliceLeft_tensorHom_comp _ _ _ _
  rw [← key, ← isColimitConeAt_simplicialJoinInr_iff]
  refine isColimitConeAt_first hC (isRightConePoint_simplicialJoinInr K) _ (fun x ↦ ?_) ?_ ?_
  · rw [sliceRight_tensorHom_comp, Category.id_comp]
    exact hR _
  · rw [key, isColimitConeAt_simplicialJoinInr_iff]
    exact h c hc
  · rw [key, isColimitConeAt_simplicialJoinInr_iff]
    exact h' c hc

/-! ### The fiber sequence of functors -/

omit [C.Quasicategory] in
/-- The first and the last edge of a fiber sequence, with given names. -/
private theorem hasFiberSequence_of_edges {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsFiberSequence σ) {a x x' b : C _⦋0⦌} {f : Edge a x} {g : Edge x' b}
    (hf : SSet.yonedaEquiv.symm f.edge = squareTopEdge σ)
    (hg : SSet.yonedaEquiv.symm g.edge = squareRightEdge σ) :
    ∃ g' : Edge x b, g'.edge = g.edge ∧ HasFiberSequence f g' := by
  obtain ⟨f', p, g', q, h⟩ := exists_isSquareWithSides σ
  have h₁ : f.edge = f'.edge := SSet.yonedaEquiv.symm.injective (hf.trans h.left.symm)
  have h₂ : g.edge = g'.edge := SSet.yonedaEquiv.symm.injective (hg.trans h.bottom.symm)
  obtain rfl := f.src_eq.symm.trans ((congrArg _ h₁).trans f'.src_eq)
  obtain rfl := f.tgt_eq.symm.trans ((congrArg _ h₁).trans f'.tgt_eq)
  obtain rfl := g.src_eq.symm.trans ((congrArg _ h₂).trans g'.src_eq)
  obtain rfl := g.tgt_eq.symm.trans ((congrArg _ h₂).trans g'.tgt_eq)
  obtain rfl : f = f' := Edge.ext h₁
  exact ⟨g', h₂.symm, σ, _, p, q, hσ, h⟩

namespace IsTruncationPair

variable {A B : ObjectProperty C.HomotopyCategory}

/-- In a fiber sequence `a ⟶ x ⟶ b` whose second arrow is universal among the maps to the second
class of a truncation pair, the object `a` is in the first class. -/
private theorem left_of_bijective (h : IsTruncationPair A B) (hC : IsStable C) {a x b : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} (hfg : HasFiberSequence f g) (hb : B (mk b))
    (hg : ∀ Z, B Z → Function.Bijective fun φ : mk b ⟶ Z ↦ homMk g ≫ φ) : A (mk a) := by
  obtain ⟨a₀, b₀, f₀, g₀, h₀, ha₀, hb₀⟩ := h.exists_hasFiberSequence x
  obtain ⟨k, hk⟩ := exists_iso_of_comp_bijective hb₀ hb
    (fun Z hZ ↦ h.bijective_homMk_comp hC h₀ ha₀ hb₀ (w := SSet.HomotopyCategory.objEquiv Z) hZ) hg
  obtain ⟨σ, z, p, q, hσ, hs⟩ := hfg
  obtain ⟨σ₀, z₀, p₀, q₀, hσ₀, hs₀⟩ := h₀
  obtain ⟨i⟩ := nonempty_iso_of_isFiberSequence hσ₀ hσ hs₀ hs (Iso.refl _) k
    (hk.trans (Category.id_comp _).symm)
  have := h.isClosedUnderIsomorphisms_left
  exact A.prop_of_iso i ha₀

/-- Let `L` be a left adjoint of the inclusion of the second class. There is a family of cofiber
sequences `F ⟶ 𝟙 ⟶ L`, and the first map is universal among the maps from the first class. -/
private theorem exists_family (h : IsTruncationPair A B) (hC : IsStable C)
    {L : C ⟶ (fullSubcategory C B : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι) :
    ∃ (S : C ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C) (F : C ⟶ (fullSubcategory C A : SSet.{u}))
      (t : SSet.Homotopy (F ≫ (fullSubcategory C A).ι) (𝟙 C)),
      (∀ x, IsCofiberSequence (sliceRight S x)) ∧
      sliceLeft S (squareShapeVertex 0 0) = F ≫ (fullSubcategory C A).ι ∧
      sliceLeft S (squareShapeVertex 1 0) = 𝟙 C ∧
      sliceLeft S (squareShapeVertex 1 1) = L ≫ (fullSubcategory C B).ι ∧
      ∀ x Z, A Z → Function.Bijective fun φ : Z ⟶ mk _ ↦ φ ≫ homMk (homEdge t x) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  obtain ⟨σ, hσ, hs⟩ := (hC.functorCategory C).hasFiber (curry η.h)
  have hσ' := ((hC.functorCategory C).isFiberSequence_iff_isCofiberSequence σ).1 hσ
  let S := uncurry σ
  have hS : ∀ x, IsCofiberSequence (sliceRight S x) :=
    (isCofiberSequence_iff_sliceRight_uncurry hC σ).1 hσ'
  have hr : C ◁ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S = η.h := by
    rw [← uncurry_natural_left]
    exact (congrArg uncurry hs).trans (uncurry_curry _)
  have h₁₀ : sliceLeft S (squareShapeVertex 1 0) = 𝟙 C :=
    (congrArg (SSet.ι₀ ≫ ·) hr).trans η.h₀
  have h₁₁ : sliceLeft S (squareShapeVertex 1 1) = L ≫ (fullSubcategory C B).ι :=
    (congrArg (SSet.ι₁ ≫ ·) hr).trans η.h₁
  let t₀ : SSet.Homotopy (sliceLeft S (squareShapeVertex 0 0)) (𝟙 C) :=
    { h := C ◁ SSet.ι₀ ≫ S
      h₀ := rfl
      h₁ := h₁₀
      rel := by ext n ⟨⟨x, hx⟩, t⟩; exact hx.elim }
  have key (x : C _⦋0⦌) : A (mk ((sliceLeft S (squareShapeVertex 0 0)).app (op ⦋0⦌) x)) ∧
      ∀ Z, A Z → Function.Bijective fun φ : Z ⟶ mk _ ↦ φ ≫ homMk (homEdge t₀ x) := by
    have hF := (hC.isFiberSequence_iff_isCofiberSequence _).2 (hS x)
    obtain ⟨g, hg, hfg⟩ := hasFiberSequence_of_edges hF (homEdge_yoneda t₀ x)
      ((homEdge_yoneda η x).trans (congrArg (lift (SSet.const x) (𝟙 _) ≫ ·) hr.symm))
    obtain rfl : g = homEdge η x := Edge.ext hg
    have hb : B (mk ((L ≫ (fullSubcategory C B).ι).app (op ⦋0⦌) x)) :=
      (mem_fullSubcategory_obj_zero B _).1 (L.app (op ⦋0⦌) x).2
    have ha := h.left_of_bijective hC hfg hb fun Z hZ ↦ by
      have := bijective_natTransComponent_unit_comp hη (isFullyFaithful_fullSubcategory_ι B) x
        ⟨SSet.HomotopyCategory.objEquiv Z, (mem_fullSubcategory_obj_zero B _).2 hZ⟩
      rwa [natTransComponent_natTransHom] at this
    exact ⟨ha, fun Z hZ ↦
      h.bijective_comp_homMk hC hfg ha hb (w := SSet.HomotopyCategory.objEquiv Z) hZ⟩
  have hr : SSet.Subcomplex.range (sliceLeft S (squareShapeVertex 0 0)) ≤ fullSubcategory C A :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦ (key x).1
  exact ⟨S, SSet.Subcomplex.lift _ hr, t₀, hS, rfl, h₁₀, h₁₁, fun x ↦ (key x).2⟩

/-- The components of the map `a ≫ f ⟶ b` that corresponds to a map `a ⟶ b ≫ g`. -/
private theorem natTransComponent_whiskerRight_comp_counit {D E : SSet.{u}} [D.Quasicategory]
    [E.Quasicategory] {f : D ⟶ E} {g : E ⟶ D} {η : AdjunctionUnitTransformation f g}
    (hη : η.IsUnit) (a : K ⟶ D) (b : K ⟶ E)
    (φ : functorHomotopyObj a ⟶ functorHomotopyObj (b ≫ g)) (x : K _⦋0⦌) :
    natTransComponent (natTransWhiskerRight f rfl (Category.assoc b g f) φ ≫
        natTransWhiskerLeft b rfl (Category.comp_id b) hη.counit) x =
      (mapHomotopyCategory f).map (natTransComponent φ x) ≫
        natTransComponent hη.counit (b.app (op ⦋0⦌) x) := by
  rw [natTransComponent_comp]
  exact congrArg₂ (· ≫ ·) (natTransComponent_whiskerRight f φ x)
    (natTransComponent_whiskerLeft b hη.counit x)

/-- Two functors to the first class are homotopic if both have transformations to the identity that
are universal among the maps from the first class. Here the second functor is a right adjoint of
the inclusion. -/
private theorem areHomotopic_rightAdjoint {F R : C ⟶ (fullSubcategory C A : SSet.{u})}
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R)
    (t : SSet.Homotopy (F ≫ (fullSubcategory C A).ι) (𝟙 C))
    (ht : ∀ x Z, A Z → Function.Bijective fun φ : Z ⟶ mk _ ↦ φ ≫ homMk (homEdge t x)) :
    AreHomotopic F R := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hR
  obtain ⟨θ, hθ⟩ := (bijective_natTransWhiskerRight_comp_counit hη F (𝟙 C)).2 (natTransHom t)
  suffices h : IsIso θ by
    unfold AreHomotopic
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact ⟨@asIso _ _ _ _ θ h⟩
  refine (isIso_iff_isIso_natTransComponent θ).2 fun x ↦ ?_
  obtain ⟨hG⟩ := (isFullyFaithful_fullSubcategory_ι A).ordinary
  have key := (natTransComponent_whiskerRight_comp_counit hη F (𝟙 C) θ x).symm.trans
    ((congrArg (natTransComponent · x) hθ).trans (natTransComponent_natTransHom t x))
  have := isIso_of_bijective_comp (S := A)
    ((mem_fullSubcategory_obj_zero A _).1 (F.app (op ⦋0⦌) x).2)
    ((mem_fullSubcategory_obj_zero A _).1 (R.app (op ⦋0⦌) x).2) (ht x) (fun Z hZ ↦
      bijective_comp_natTransComponent_counit hη (isFullyFaithful_fullSubcategory_ι A)
        ⟨SSet.HomotopyCategory.objEquiv Z, (mem_fullSubcategory_obj_zero A _).2 hZ⟩ x) key
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ hG _ _ _ this

/-! ### Colimits -/

/-- If `B` is closed under colimits of shape `K`, then the reflection to `B`, as a functor to `C`,
preserves them. -/
theorem preservesColimitsOfShape_leftAdjoint_comp_ι (hC : IsStable C) (h : IsTruncationPair A B)
    (hK : HasColimitsOfShape K C) (hB : StableUnderColimitsOfShape B K)
    {L : C ⟶ (fullSubcategory C B : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι) :
    PreservesColimitsOfShape K (L ≫ (fullSubcategory C B).ι) :=
  (PreservesColimitsOfShape.of_isQuasicategoryLeftAdjoint hL).comp
    ((stableUnderColimitsOfShape_iff_preservesColimitsOfShape h.isClosedUnderIsomorphisms_right hK
      (hK.of_isReflectiveSubcategory (h.isReflectiveSubcategory hC))).1 hB)

/-- **The coreflection preserves colimits.** Let `(A, B)` be a truncation pair on a stable
quasicategory with colimits of shape `K`. If `B` is closed under these colimits, then each right
adjoint of the inclusion of the full subcategory on `A` preserves them. -/
theorem preservesColimitsOfShape_rightAdjoint (hC : IsStable C) (h : IsTruncationPair A B)
    (hK : HasColimitsOfShape K C) (hB : StableUnderColimitsOfShape B K)
    {R : C ⟶ (fullSubcategory C A : SSet.{u})}
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R) :
    PreservesColimitsOfShape K R := by
  obtain ⟨L, hL⟩ := h.isReflectiveSubcategory hC
  obtain ⟨S, F, t, hS, h₀₀, h₁₀, h₁₁, ht⟩ := h.exists_family hC hL
  have key : PreservesColimitsOfShape K (F ≫ (fullSubcategory C A).ι) := by
    rw [← h₀₀]
    refine preservesColimitsOfShape_first hC S hS ?_ ?_
    · rw [h₁₀]
      exact fun c hc ↦ by rwa [Category.comp_id]
    · rw [h₁₁]
      exact h.preservesColimitsOfShape_leftAdjoint_comp_ι hC hK hB hL
  exact .of_areHomotopic (areHomotopic_rightAdjoint hR t ht) fun c hc ↦
    isColimitDiagram_of_fullSubcategory A _ (key c hc)

end IsTruncationPair

namespace IsDoubleTruncation

variable {A A' B B' : ObjectProperty C.HomotopyCategory}
  {π : C ⟶ (fullSubcategory C (A ⊓ B) : SSet.{u})}

/-- The double truncations of two truncation pairs `(A, A')` and `(B', B)` preserve colimits of
shape `K` if `A'` and `B` are closed under them. -/
theorem preservesColimitsOfShape (hC : IsStable C) (h : IsTruncationPair A A')
    (h' : IsTruncationPair B' B) (hK : HasColimitsOfShape K C)
    (hA' : StableUnderColimitsOfShape A' K) (hB : StableUnderColimitsOfShape B K)
    (hπ : IsDoubleTruncation A B π) : PreservesColimitsOfShape K π := by
  obtain ⟨L, R, hL, hR, e⟩ := hπ
  have key : PreservesColimitsOfShape K (π ≫ (fullSubcategory C (A ⊓ B)).ι) := by
    rw [e]
    exact ((h.preservesColimitsOfShape_rightAdjoint hC hK hA' hR).comp
      (.of_isQuasicategoryLeftAdjoint hR)).comp
        (h'.preservesColimitsOfShape_leftAdjoint_comp_ι hC hK hB hL)
  exact fun c hc ↦ isColimitDiagram_of_fullSubcategory _ _ (key c hc)

/-- On the full subcategory on `A`, a double truncation to `A` and `B` is a left adjoint of the
inclusion of the full subcategory on `A ⊓ B`. -/
theorem isQuasicategoryLeftAdjoint (hπ : IsDoubleTruncation A B π)
    {i : (fullSubcategory C (A ⊓ B) : SSet.{u}) ⟶ (fullSubcategory C A : SSet.{u})}
    (hi : i ≫ (fullSubcategory C A).ι = (fullSubcategory C (A ⊓ B)).ι) :
    IsQuasicategoryLeftAdjoint ((fullSubcategory C A).ι ≫ π) i := by
  obtain ⟨L, R, hL, hR, e⟩ := hπ
  let k : (fullSubcategory C (A ⊓ B) : SSet.{u}) ⟶ (fullSubcategory C B : SSet.{u}) :=
    SSet.Subcomplex.lift (fullSubcategory C (A ⊓ B)).ι (range_le_fullSubcategory_of_vertices _ _
      fun x ↦ ((mem_fullSubcategory_obj_zero _ _).1 x.2).2)
  have hk : k ≫ (fullSubcategory C B).ι = (fullSubcategory C (A ⊓ B)).ι := rfl
  have e' : π ≫ k = (R ≫ (fullSubcategory C A).ι) ≫ L := by
    rw [← cancel_mono (fullSubcategory C B).ι, Category.assoc, hk, e, Category.assoc _ L]
  refine isQuasicategoryLeftAdjoint_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι A)
    (SimplicialMap.IsFullyFaithful.of_comp (hk ▸ isFullyFaithful_fullSubcategory_ι _)
      (isFullyFaithful_fullSubcategory_ι B)) hL ?_ ?_
  · have key := (areHomotopic_ι_comp_rightAdjoint (P := A) le_rfl hR).comp_right L
    rw [Category.assoc, e', ← Category.assoc]
    exact key.symm
  · rw [hk, hi]
    exact AreHomotopic.refl _

end IsDoubleTruncation

/-- The shift functors of a stable quasicategory preserve colimits of every shape. -/
theorem IsStable.preservesColimitsOfShape_shiftFunctor (hC : IsStable C)
    {σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ)
    (hτ : IsLoopSection τ) (n : ℤ) : PreservesColimitsOfShape K (shiftFunctor σ τ n) := by
  have h (m : ℤ) := hC.areHomotopic_shiftFunctor_add hσ hτ m (-m)
  have h₁ := h n
  have h₂ := h (-n)
  rw [add_neg_cancel] at h₁ h₂
  rw [neg_neg] at h₂
  exact .of_isQuasicategoryLeftAdjoint (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂)

/-! ### t-structures -/

namespace IsTStructure

variable {P Q : ObjectProperty C.HomotopyCategory}

/-- The heart of a t-structure has the colimits of shape `K` of the stable quasicategory. -/
theorem hasColimitsOfShape_heart (hC : IsStable C) (h : IsTStructure P Q)
    (hK : HasColimitsOfShape K C) :
    HasColimitsOfShape K (fullSubcategory C (P ⊓ Q) : SSet.{u}) := by
  have hP := (h.isTruncationPair_left hC).hasColimitsOfShape_fullSubcategory_left hC hK
  obtain ⟨π, hπ⟩ := (h.isTruncationPair_left hC).exists_isDoubleTruncation hC
    (h.isTruncationPair_right hC) (.inl h.2.2.2.1.2)
  let i : (fullSubcategory C (P ⊓ Q) : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}) :=
    SSet.Subcomplex.lift (fullSubcategory C (P ⊓ Q)).ι (range_le_fullSubcategory_of_vertices _ _
      fun x ↦ ((mem_fullSubcategory_obj_zero _ _).1 x.2).1)
  exact IsLocalizationFunctor.hasColimitsOfShape
    ⟨i, hπ.isQuasicategoryLeftAdjoint (i := i) rfl,
      SimplicialMap.IsFullyFaithful.of_comp (isFullyFaithful_fullSubcategory_ι (P ⊓ Q))
        (isFullyFaithful_fullSubcategory_ι P)⟩ hP

/-- If the class of coconnective objects is closed under colimits of shape `K`, then the inclusion
of the heart preserves these colimits. -/
theorem preservesColimitsOfShape_heart_ι (hC : IsStable C) (h : IsTStructure P Q)
    (hK : HasColimitsOfShape K C) (hQ : StableUnderColimitsOfShape Q K) :
    PreservesColimitsOfShape K (fullSubcategory C (P ⊓ Q)).ι := by
  have hP := (h.isTruncationPair_left hC).stableUnderColimitsOfShape_left (K := K) hC
  have := h.1
  have := h.2.1
  refine (stableUnderColimitsOfShape_iff_preservesColimitsOfShape inferInstance hK
    (h.hasColimitsOfShape_heart hC hK)).1 ?_
  rw [stableUnderColimitsOfShape_iff] at hP hQ ⊢
  exact fun c hc hk ↦ ⟨hP c hc fun k ↦ (hk k).1, hQ c hc fun k ↦ (hk k).2⟩

end IsTStructure

/-- **Homotopy objects of colimits.** If the class of coconnective objects of a t-structure is
closed under colimits of shape `K`, then the homotopy object functors preserve these colimits. -/
theorem IsHomotopyObjectFunctor.preservesColimitsOfShape (hC : IsStable C)
    {P Q : ObjectProperty C.HomotopyCategory} (h : IsTStructure P Q)
    (hK : HasColimitsOfShape K C) (hQ : StableUnderColimitsOfShape Q K) {n : ℤ}
    {π : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})} (hπ : IsHomotopyObjectFunctor P Q n π) :
    PreservesColimitsOfShape K π := by
  obtain ⟨σ, τ, π₀, hσ, hτ, hπ₀, rfl⟩ := hπ
  exact (hC.preservesColimitsOfShape_shiftFunctor hσ hτ (-n)).comp
    (hπ₀.preservesColimitsOfShape hC (h.isTruncationPair_left hC) (h.isTruncationPair_right hC) hK
      (stableUnderColimitsOfShape_shift hC h.2.1 hQ (-1)) hQ)

end HigherAlgebra.Stable
