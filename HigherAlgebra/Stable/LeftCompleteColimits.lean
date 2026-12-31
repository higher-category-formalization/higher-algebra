module

public import HigherAlgebra.Stable.LeftCompletionFunctor
import HigherAlgebra.Limits.LocalizedCones
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter6.RTopPullbacks.SmallRexClosure
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Colimits in a left complete stable quasicategory

Let `C` be a stable quasicategory with a left complete t-structure. A cone in `C` is a colimit cone
exactly when its truncation to `C≤n` is a colimit cone in `C≤n` for each integer `n`. A diagram in
`C` has a colimit if all its truncations have one.

Indeed, `C` is equivalent to the quasicategory of towers `⋯ ⟶ x₁ ⟶ x₀ ⟶ x₋₁ ⟶ ⋯` in which each `xₙ`
is a truncation of `xₙ₊₁`. Such towers are closed under the colimits formed in each `C≤n`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open SSet (Edge Subcomplex)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- The class of the values at `s` of a tower for `Q`. -/
private abbrev levelClass (Q : ObjectProperty C.HomotopyCategory) (s : intNerve.{u} _⦋0⦌) :
    ObjectProperty C.HomotopyCategory :=
  shift Q (-level s)

omit [C.Quasicategory] in
private theorem leftCompletion_le :
    leftCompletion Q ≤ pointwiseFullSubcategory (levelClass Q) := by
  have key (X : ((ihom intNerve.{u}).obj C).HomotopyCategory) (hX : IsTower Q
      ((SSet.functionSpaceVertexEquiv intNerve C).symm (SSet.HomotopyCategory.objEquiv X)))
      (s : intNerve.{u} _⦋0⦌) :
      levelClass Q s ((SSet.mapHomotopyCategory (evalAtVertex s C)).obj X) := by
    induction X using SSet.HomotopyCategory.rec with
    | mk x =>
      obtain ⟨n, rfl⟩ : ∃ n, intVertex n = s := ⟨level s, intVertex_level s⟩
      change shift Q (-n) (mk ((evalAtVertex (intVertex n) C).app (op ⦋0⦌) x))
      rw [evalAtVertex_app_eq_towerValue]
      exact hX.1 n
  exact fun _ _ hs v ↦ key _ (hs v)

omit [C.Quasicategory] in
private theorem mem_leftCompletion {x : ((ihom intNerve.{u}).obj C) _⦋0⦌} :
    x ∈ (leftCompletion Q).obj (op ⦋0⦌) ↔
      IsTower Q ((SSet.functionSpaceVertexEquiv intNerve C).symm x) :=
  mem_fullSubcategory_obj_zero _ _

/-- The value at `s` of a canonical functor to the left completion is the truncation to the class
at `s`. -/
private theorem areHomotopic_comp_pointwiseEval (hC : IsStable C) (h : IsTStructure P Q)
    {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ) (s : intNerve.{u} _⦋0⦌)
    {L : C ⟶ (fullSubcategory C (levelClass Q s) : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C (levelClass Q s)).ι) :
    AreHomotopic L ((θ ≫ Subcomplex.homOfLE leftCompletion_le) ≫ pointwiseEval _ s) := by
  obtain ⟨η, hη⟩ := hθ
  have := (h.isTruncationPair_add_one hC (-level s)).isClosedUnderIsomorphisms_right
  refine areHomotopic_leftAdjoint_of_mem_arrowsInvertedBy hL
    ((lift (SSet.const s) (𝟙 C) ▷ Δ[1]) ≫ η.h) ?_ ?_ fun x ↦ ?_
  · refine (SSet.ι₀_comp_assoc _ _).trans ?_
    rw [η.h₀, CartesianMonoidalCategory.lift_snd]
  · refine (SSet.ι₁_comp_assoc _ _).trans ?_
    rw [η.h₁, Category.assoc, pointwiseEval_ι, ← comp_evalAtVertex, Category.assoc]
    rfl
  · rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    have h₁ := hη (level s) x
    rw [intVertex_level] at h₁
    exact ((isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).1 h₁).2

namespace IsTStructure

variable {K : SSet.{u}}

/-- Let `C` be left complete, and let `p` be a diagram in `C`. If the truncation of `p` to `C≤n`
has a colimit in `C≤n` for each integer `n`, then `p` has a colimit. -/
theorem exists_isColimitDiagram_of_isLeftComplete (hC : IsStable C) (h : IsTStructure P Q)
    (hQ : IsLeftComplete Q) {L : ∀ n : ℤ, C ⟶ (fullSubcategory C (shift Q n) : SSet.{u})}
    (hL : ∀ n, IsQuasicategoryLeftAdjoint (L n) (fullSubcategory C (shift Q n)).ι) (p : K ⟶ C)
    (hp : ∀ n, ∃ c : simplicialRightCone K ⟶ (fullSubcategory C (shift Q n) : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ c = p ≫ L n ∧ IsColimitDiagram c) :
    ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c := by
  obtain ⟨θ, hθ, hθe⟩ := hQ
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (pointwiseFullSubcategory (levelClass Q) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hD {s t : intNerve.{u} _⦋0⦌} (e : Edge s t) : levelClass Q t ≤ levelClass Q s :=
    h.shift_right_mono hC (neg_le_neg (level_le e))
  let κ : (leftCompletion Q : SSet.{u}) ⟶ (pointwiseFullSubcategory (levelClass Q) : SSet.{u}) :=
    Subcomplex.homOfLE leftCompletion_le
  -- the colimit of the towers of truncations
  obtain ⟨c, hc, hc', hcs⟩ := exists_isColimitDiagram_pointwiseFullSubcategory hD (p ≫ θ ≫ κ)
    fun s ↦ by
      have : (fullSubcategory C (levelClass Q s) : SSet.{u}).Quasicategory :=
        fullSubcategory_quasicategory _
      obtain ⟨c, hc, hc'⟩ := hp (-level s)
      have hh := (areHomotopic_comp_pointwiseEval hC h hθ s (hL _)).comp_left p
      obtain ⟨c₁, h₁, h₂, -⟩ := RTopPullbacks.exists_homotopic_cone_same_apex_of_base_homotopy c
        (d := (p ≫ θ ≫ κ) ≫ pointwiseEval _ s) (by rw [hc]; exact hh)
      exact ⟨c₁, h₁, (isColimitDiagram_iff_of_areHomotopic h₂).1 hc'⟩
  -- this colimit is a tower of truncations
  have hr : Subcomplex.range (c ≫ (pointwiseFullSubcategory (levelClass Q)).ι) ≤
      leftCompletion Q := by
    refine range_le_fullSubcategory_of_vertices _ _ fun w ↦ ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
    · have hw := mem_pointwiseFullSubcategory.1 (c.app (op ⦋0⦌) w).2 (intVertex n)
      rw [evalAtVertex_app_eq_towerValue] at hw
      exact hw
    · refine isLocalizationMorphism_of_isColimitDiagram_pointwiseEval hD
        (fun s ↦ (h.isTruncationPair_add_one hC (-level s)).isClosedUnderIsomorphisms_right)
        (fun s ↦ (h.isTruncationPair_add_one hC (-level s)).isReflectiveSubcategory hC) hcs
        (intEdge hmn) (fun k ↦ ?_) w
      rw [hc]
      exact (mem_leftCompletion.1 (θ.app (op ⦋0⦌) (p.app (op ⦋0⦌) k)).2).2 m n hmn
  let c' := Subcomplex.lift _ hr
  have e : c' ≫ κ = c := by
    rw [← cancel_mono (pointwiseFullSubcategory (levelClass Q)).ι, Category.assoc,
      Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
  have hcol : IsColimitDiagram c' :=
    isColimitDiagram_of_fullSubcategory_le _ leftCompletion_le c' (by
      exact (congrArg IsColimitDiagram e).mpr hc')
  have hbase : simplicialRightConeDiagram.app K ≫ c' = p ≫ θ := by
    rw [← cancel_mono κ, Category.assoc, e, hc, Category.assoc]
  -- transport to `C`
  obtain ⟨g, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse θ).1 hθe
  have hg : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨θ, h₂, h₁⟩
  have hh := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁).comp_left p
  rw [Category.comp_id] at hh
  obtain ⟨c₁, h₃, h₄, -⟩ := RTopPullbacks.exists_homotopic_cone_same_apex_of_base_homotopy (c' ≫ g)
    (d := p) (by rw [reassoc_of% hbase]; exact hh)
  exact ⟨c₁, h₃, (isColimitDiagram_iff_of_areHomotopic h₄).1
    ((isColimitDiagram_comp_iff_of_categoricalEquivalences hg c').2 hcol)⟩

/-- Let `C` be left complete. A cone in `C` is a colimit cone exactly when its truncation to `C≤n`
is a colimit cone in `C≤n` for each integer `n`. -/
theorem isColimitDiagram_iff_of_isLeftComplete (hC : IsStable C) (h : IsTStructure P Q)
    (hQ : IsLeftComplete Q) {L : ∀ n : ℤ, C ⟶ (fullSubcategory C (shift Q n) : SSet.{u})}
    (hL : ∀ n, IsQuasicategoryLeftAdjoint (L n) (fullSubcategory C (shift Q n)).ι)
    (c : simplicialRightCone K ⟶ C) :
    IsColimitDiagram c ↔ ∀ n, IsColimitDiagram (c ≫ L n) := by
  refine ⟨fun hc n ↦ (hL n).isColimitDiagram_comp c hc, fun hc ↦ ?_⟩
  obtain ⟨θ, hθ, hθe⟩ := hQ
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (pointwiseFullSubcategory (levelClass Q) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  refine (isColimitDiagram_comp_iff_of_categoricalEquivalences hθe c).1
    (isColimitDiagram_of_fullSubcategory_le _ leftCompletion_le _
      (isColimitDiagram_of_forall_pointwiseEval
        (fun e ↦ h.shift_right_mono hC (neg_le_neg (level_le e))) fun s ↦ ?_))
  have : (fullSubcategory C (levelClass Q s) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact (isColimitDiagram_comp_iff_of_areHomotopic
    (areHomotopic_comp_pointwiseEval hC h hθ s (hL _)) c).1 (hc _)

end IsTStructure

end HigherAlgebra.Stable
