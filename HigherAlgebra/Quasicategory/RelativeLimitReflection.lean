module

public import HigherAlgebra.Quasicategory.RelativeLimitArrows
import HigherAlgebra.Quasicategory.RelativeLimitFamilies

/-!
# Relative limits of families with a prescribed value on a reflective subobject

Let `i : P ⟶ O` be a monomorphism with a retraction `T : O ⟶ P` and a homotopy `h` from the
identity of `O` to `T ≫ i` that is constant on `P`. For an ordinary category `O` and a reflective
full subcategory `P`, this is the unit of the reflection.

Consider families in `X` over `S` with parameter `O`, and let their restriction to `P` be given. We
show that a limit of such families is computed at each vertex `x` of `O` as a limit of arrows from
the value at `x` to the given value at `T x`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (simplicialLeftCone simplicialLeftConeDiagram evalAtVertex)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram boundaryFamilyComparison)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose transpose_evalAtVertex)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {K X S O P Z Z' : SSet.{u}}

/-- A retraction of `i : P ⟶ O` with a homotopy from the identity that is constant on `P`. -/
structure ReflectionHomotopy (i : P ⟶ O) where
  /-- The retraction. -/
  retraction : O ⟶ P
  /-- The homotopy from the identity to the retraction. -/
  homotopy : O ⊗ (Δ[1] : SSet.{u}) ⟶ O
  /-- The homotopy starts at the identity. -/
  ι₀_homotopy : ι₀ ≫ homotopy = 𝟙 O
  /-- The homotopy ends at the retraction. -/
  ι₁_homotopy : ι₁ ≫ homotopy = retraction ≫ i
  /-- The homotopy is constant on the subobject. -/
  whiskerRight_homotopy : i ▷ Δ[1] ≫ homotopy = fst P Δ[1] ≫ i

namespace ReflectionHomotopy

variable {i : P ⟶ O} (h : ReflectionHomotopy i)

/-- The edge from a vertex `x` of `O` to its image in `P`. -/
@[expose] def unit (x : O _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ O :=
  lift (SSet.const x) (𝟙 _) ≫ h.homotopy

/-- The arrows from the values of a family to its values on the image of the retraction. -/
@[expose] def arrows (F : Z ⊗ O ⟶ X) : (Z ⊗ O) ⊗ (Δ[1] : SSet.{u}) ⟶ X :=
  (α_ Z O Δ[1]).hom ≫ Z ◁ h.homotopy ≫ F

/-- The sources of the arrows are the values of the family. -/
theorem ι₀_arrows (F : Z ⊗ O ⟶ X) : ι₀ ≫ h.arrows F = F := by
  have : (ι₀ : Z ⊗ O ⟶ _) ≫ (α_ Z O Δ[1]).hom = Z ◁ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [arrows, reassoc_of% this, ← whiskerLeft_comp_assoc, h.ι₀_homotopy, whiskerLeft_id,
    Category.id_comp]

/-- The targets of the arrows are the values on the image of the retraction. -/
theorem ι₁_arrows (F : Z ⊗ O ⟶ X) :
    ι₁ ≫ h.arrows F = Z ◁ h.retraction ≫ Z ◁ i ≫ F := by
  have : (ι₁ : Z ⊗ O ⟶ _) ≫ (α_ Z O Δ[1]).hom = Z ◁ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [arrows, reassoc_of% this, ← whiskerLeft_comp_assoc, h.ι₁_homotopy, whiskerLeft_comp_assoc]

/-- The arrows are natural in the parameters of the family. -/
theorem whiskerRight_arrows (e : Z' ⟶ Z) (F : Z ⊗ O ⟶ X) :
    (e ▷ O) ▷ Δ[1] ≫ h.arrows F = h.arrows (e ▷ O ≫ F) := by
  simp only [arrows, associator_naturality_left_assoc, whisker_exchange_assoc]

/-- The arrows are natural in the target of the family. -/
theorem arrows_comp (F : Z ⊗ O ⟶ X) (q : X ⟶ S) : h.arrows F ≫ q = h.arrows (F ≫ q) := by
  simp only [arrows, Category.assoc]

/-- The arrows at the subobject are constant. -/
theorem whiskerLeft_arrows (F : Z ⊗ O ⟶ X) :
    (Z ◁ i) ▷ Δ[1] ≫ h.arrows F = fst _ _ ≫ Z ◁ i ≫ F := by
  rw [arrows, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    h.whiskerRight_homotopy, whiskerLeft_comp_assoc, ← Category.assoc]
  congr 1

/-- The arrows at a vertex `x` are the values of the family on the edge `h.unit x`. -/
theorem lift_arrows (F : Z ⊗ O ⟶ X) (x : O _⦋0⦌) :
    lift (𝟙 Z) (SSet.const x) ▷ Δ[1] ≫ h.arrows F = Z ◁ h.unit x ≫ F := by
  rw [arrows, unit, whiskerLeft_comp_assoc, ← Category.assoc]
  congr 1

/-- The retraction is the identity on the subobject. -/
theorem comp_retraction [Mono i] : i ≫ h.retraction = 𝟙 P := by
  rw [← cancel_mono i, Category.assoc, ← h.ι₁_homotopy, ← ι₁_comp_assoc, h.whiskerRight_homotopy,
    ι₁_fst_assoc, Category.id_comp]

/-- The arrow at a vertex of the subobject is constant. -/
theorem unit_app (y : P _⦋0⦌) : h.unit (i.app (op ⦋0⦌) y) = SSet.const (i.app (op ⦋0⦌) y) := by
  have : lift (SSet.const (i.app (op ⦋0⦌) y)) (𝟙 (Δ[1] : SSet.{u})) =
      lift (SSet.const y) (𝟙 _) ≫ i ▷ Δ[1] := by
    rw [lift_whiskerRight, SSet.const_comp]
  rw [unit, this, Category.assoc, h.whiskerRight_homotopy, lift_fst_assoc, SSet.const_comp]

/-- The value of a family on the arrow at a vertex of the subobject is constant. -/
theorem whiskerLeft_unit_app (y : P _⦋0⦌) (F : Z ⊗ O ⟶ X) :
    Z ◁ h.unit (i.app (op ⦋0⦌) y) ≫ F = fst _ _ ≫ sliceLeft F (i.app (op ⦋0⦌) y) := by
  rw [h.unit_app]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  congr 1

/-- The arrows at a vertex `x` start at the value at `x`. -/
theorem ι₀_whiskerLeft_unit (x : O _⦋0⦌) (F : Z ⊗ O ⟶ X) :
    ι₀ ≫ Z ◁ h.unit x ≫ F = sliceLeft F x := by
  rw [← h.lift_arrows, ι₀_comp_assoc, h.ι₀_arrows]
  rfl

/-- The arrows at a vertex `x` end at the value at the image of `x`. -/
theorem ι₁_whiskerLeft_unit (x : O _⦋0⦌) (F : Z ⊗ O ⟶ X) :
    ι₁ ≫ Z ◁ h.unit x ≫ F = sliceLeft F (i.app _ (h.retraction.app _ x)) := by
  rw [← h.lift_arrows, ι₁_comp_assoc, h.ι₁_arrows, lift_whiskerLeft_assoc, lift_whiskerLeft_assoc,
    SSet.const_comp, SSet.const_comp]
  rfl

/-- The retraction fixes the vertices of the subobject. -/
theorem retraction_app_app [Mono i] (y : P _⦋0⦌) :
    h.retraction.app (op ⦋0⦌) (i.app (op ⦋0⦌) y) = y :=
  ConcreteCategory.congr_hom (congr_app h.comp_retraction (op ⦋0⦌)) y

end ReflectionHomotopy

variable {i : P ⟶ O}

/-- Let `g` be a cone of families with parameter `O`. If for every vertex `x` of `O` the arrows from
the value at `x` to the value at the image of `x` in `P` form a limit cone, then `g` is a limit
relative to the restriction to `P` and the image in `S`. -/
theorem isRelativeLimitDiagram_of_arrows [Mono i] (h : ReflectionHomotopy i) {q : X ⟶ S}
    (hq : IsCategoricalFibration q) (g : simplicialLeftCone K ⊗ O ⟶ X)
    (hg : ∀ x : O _⦋0⦌, IsArrowLimitDiagram q (simplicialLeftCone K ◁ h.unit x ≫ g)) :
    IsRelativeLimitDiagram (boundaryFamilyComparison i q).π (transpose g) := by
  let p := arrowTargetComparison q
  have hp : IsCategoricalFibration p := isCategoricalFibration_boundaryFamilyComparison _ hq
  have hl : IsRelativeLimitDiagram (boundaryFamilyComparison i p).π
      (transpose (transpose (h.arrows g))) := by
    refine isRelativeLimitDiagram_boundaryFamilyComparison i hp _ fun x ↦ ?_
    rw [transpose_evalAtVertex, sliceLeft, comp_transpose, h.lift_arrows]
    exact (isArrowLimitDiagram_iff _ _).1 (hg x)
  rw [isRelativeLimitDiagram_boundaryFamilyComparison_iff] at hl ⊢
  intro n A β σ hσ h₁ h₂ ha
  have hσ' : (_ ◁ h.retraction ≫ β) ≫ q = ι₁ ≫ h.arrows σ := by
    rw [Category.assoc, hσ, h.ι₁_arrows]
  have hβ : transpose (fst _ Δ[1] ≫ β) ≫ p = _ ◁ i ≫ arrowTargetBase q _ (h.arrows σ) hσ' := by
    rw [comp_arrowTargetBase]
    refine (transpose_comp_arrowTargetComparison_iff _).2 ⟨?_, ?_⟩
    · rw [ι₁_fst_assoc, ← whiskerLeft_comp_assoc, h.comp_retraction, whiskerLeft_id,
        Category.id_comp]
    · rw [Category.assoc, hσ, h.whiskerLeft_arrows]
  obtain ⟨l, hl₁, hl₃, hl₄⟩ := hl n (transpose (h.arrows A)) (transpose (fst _ Δ[1] ≫ β))
    (arrowTargetBase q _ (h.arrows σ) hσ') hβ
    (by rw [comp_transpose, comp_transpose, h.whiskerLeft_arrows, h₁, whiskerRight_fst_assoc])
    (by
      rw [comp_arrowTargetBase]
      refine (transpose_comp_arrowTargetComparison_iff _).2 ⟨?_, ?_⟩
      · rw [h.ι₁_arrows, h₁, whisker_exchange_assoc]
      · rw [h.arrows_comp, h₂, h.whiskerRight_arrows])
    (by rw [comp_transpose, h.whiskerRight_arrows, ha]; rfl)
  obtain ⟨l, rfl⟩ := transpose_bijective.2 l
  obtain ⟨-, hl₅⟩ := (transpose_comp_arrowTargetComparison_iff _).1 hl₄
  rw [comp_transpose] at hl₁ hl₃
  have hl₁ := transpose_bijective.1 hl₁
  have hl₃ := transpose_bijective.1 hl₃
  refine ⟨ι₀ ≫ l, ?_, ?_, ?_⟩
  · rw [← ι₀_comp_assoc, hl₁, h.ι₀_arrows]
  · rw [← ι₀_comp_assoc, hl₃, ι₀_fst_assoc]
  · rw [Category.assoc, hl₅, h.ι₀_arrows]

/-- Let a diagram `f` of families with parameter `O` be given together with a cone `b` on its
restriction to `P` and a cone `σ` on its image in `S`. Suppose that for each vertex `x` of `O` the
arrows from the value of `f` at `x` to its value at the image of `x` in `P` have a limit cone with
targets in `b`. Then these limit cones can be chosen as a family `G`, so that `G` consists of
identities over `P`. The sources of `G` form a cone that extends `f` and `b`. -/
theorem exists_family_of_arrows [Mono i] (h : ReflectionHomotopy i) {q : X ⟶ S}
    [S.Quasicategory] (hq : IsCategoricalFibration q) (f : K ⊗ O ⟶ X)
    (b : simplicialLeftCone K ⊗ P ⟶ X) (σ : simplicialLeftCone K ⊗ O ⟶ S)
    (hf : f ≫ q = simplicialLeftConeDiagram.app K ▷ O ≫ σ)
    (hb : b ≫ q = simplicialLeftCone K ◁ i ≫ σ)
    (hfb : K ◁ i ≫ f = simplicialLeftConeDiagram.app K ▷ P ≫ b)
    (hx : ∀ x : O _⦋0⦌, ∃ c : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ c = K ◁ h.unit x ≫ f ∧
      ι₁ ≫ c = sliceLeft b (h.retraction.app (op ⦋0⦌) x) ∧
      c ≫ q = simplicialLeftCone K ◁ h.unit x ≫ σ ∧ IsArrowLimitDiagram q c) :
    ∃ G : (simplicialLeftCone K ⊗ O) ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      (simplicialLeftConeDiagram.app K ▷ O) ▷ Δ[1] ≫ G = h.arrows f ∧
      (simplicialLeftCone K ◁ i) ▷ Δ[1] ≫ G = fst _ _ ≫ b ∧
      ι₁ ≫ G = simplicialLeftCone K ◁ h.retraction ≫ b ∧ G ≫ q = h.arrows σ ∧
      ∀ x : O _⦋0⦌, IsArrowLimitDiagram q (lift (𝟙 _) (SSet.const x) ▷ Δ[1] ≫ G) := by
  let p := arrowTargetComparison q
  have hp : IsCategoricalFibration p := isCategoricalFibration_boundaryFamilyComparison _ hq
  have : InnerFibration p := IsCategoricalFibration.innerFibration hp
  have : InnerFibration q := IsCategoricalFibration.innerFibration hq
  have hσ : (_ ◁ h.retraction ≫ b) ≫ q = ι₁ ≫ h.arrows σ := by
    rw [Category.assoc, hb, h.ι₁_arrows]
  have hr (x : O _⦋0⦌) : lift (𝟙 _) (SSet.const x) ≫ simplicialLeftCone K ◁ h.retraction ≫ b =
      sliceLeft b (h.retraction.app (op ⦋0⦌) x) := by
    rw [lift_whiskerLeft_assoc, SSet.const_comp]
    rfl
  obtain ⟨G, hG₁, hG₂, hG₃, hG₄⟩ := extendsLimitFamilies p i (transpose (h.arrows f))
    (arrowTargetBase q _ (h.arrows σ) hσ) (by
      rw [comp_arrowTargetBase]
      refine (transpose_comp_arrowTargetComparison_iff _).2 ⟨?_, ?_⟩
      · rw [h.ι₁_arrows, hfb, whisker_exchange_assoc]
      · rw [h.arrows_comp, hf, h.whiskerRight_arrows]) (fun x ↦ by
      obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := hx x
      refine ⟨transpose c, ?_, ?_, (isArrowLimitDiagram_iff _ _).1 hc₄⟩
      · rw [sliceLeft, comp_transpose, comp_transpose, h.lift_arrows, hc₁]
      · rw [sliceLeft, comp_arrowTargetBase]
        refine (transpose_comp_arrowTargetComparison_iff _).2 ⟨?_, ?_⟩
        · rw [hr, hc₂]
        · rw [h.lift_arrows, hc₃])
    (transpose (fst _ Δ[1] ≫ b))
    (by
      rw [comp_transpose, comp_transpose, h.whiskerLeft_arrows, hfb, whiskerRight_fst_assoc]
      rfl)
    (by
      rw [comp_arrowTargetBase]
      refine (transpose_comp_arrowTargetComparison_iff _).2 ⟨?_, ?_⟩
      · rw [ι₁_fst_assoc, ← whiskerLeft_comp_assoc, h.comp_retraction, whiskerLeft_id,
          Category.id_comp]
      · rw [Category.assoc, hb, h.whiskerLeft_arrows])
    (fun v ↦ by
      rw [sliceLeft, comp_transpose, whiskerRight_fst_assoc]
      exact (isArrowLimitDiagram_iff _ _).1 (isArrowLimitDiagram_fst q _))
  obtain ⟨G, rfl⟩ := transpose_bijective.2 G
  obtain ⟨hG₅, hG₆⟩ := (transpose_comp_arrowTargetComparison_iff _).1 hG₂
  rw [comp_transpose] at hG₁ hG₄
  refine ⟨G, transpose_bijective.1 hG₁, transpose_bijective.1 hG₄, hG₅, hG₆, fun x ↦ ?_⟩
  rw [isArrowLimitDiagram_iff, ← comp_transpose]
  exact hG₃ x

end

end HigherAlgebra.Quasicategory
