module

public import HASpec.Ch02.S03.S04.I002
import HigherAlgebra.Operad.Generalized.ContractibleZero
import HigherAlgebra.Operad.Generalized.Overcategories
import HigherAlgebra.Operad.Generalized.ReducedOperads
import HigherAlgebra.Operad.Generalized.SectionRestriction
import HigherAlgebra.Quasicategory.OverMappingPrecomposition
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter4.QuillenTheoremA

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory MonoidalCategory
  Opposite SSet
open HigherToposTheory (IsCocartesianEdge quasicategory_simplicialOvercategory)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 2.3.4.2, p. 274. -/
public theorem HABook.reducedOperadFamily : HASpec.reducedOperadFamily.{u} := by
  unfold HASpec.reducedOperadFamily
  intro inert ρ β zero one fiber mapOver isInf isSq K incK isGen inertEdge isOperadMap isUnital
    isReduced isReducedGen
  have hsq (σ) : isSq σ ↔ ∃ (M N M' N' : FinitePointed.{u}) (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N')
      (k : M' ⟶ N'), FinitePointed.IsInertPushoutSquare f g h k ∧ IsSquareOf f g h k σ := by
    constructor
    · rintro ⟨M, N, M', N', f, g, h, k, hc, hf, hg, hh, hk, h₁, h₂, h₃, h₄, h₅, h₆⟩
      exact ⟨M, N, M', N', f, g, h, k, ⟨hc, hf, hg, hh, hk, fun x ↦ ⟨h₅ x, h₆ x⟩⟩, h₁, h₂, h₃, h₄⟩
    · rintro ⟨M, N, M', N', f, g, h, k, ⟨hc, hf, hg, hh, hk, H⟩, h₁, h₂, h₃, h₄⟩
      exact ⟨M, N, M', N', f, g, h, k, hc, hf, hg, hh, hk, h₁, h₂, h₃, h₄, fun x ↦ (H x).1,
        fun x ↦ (H x).2⟩
  have hinc : HigherToposTheory.bookCospanInSquare.{u} = incK :=
    HigherAlgebra.Limits.simplicialJoinInr_horn22LeftConeIsoSquare_hom.symm
  have hmap {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) (σ) (h) (θ) :=
    comp_mapsOverInclusion_iff (i := incK) (b := σ) (q := q)
      (Q := fun F ↦ ∀ e, IsCocartesianEdge q (e ≫ F))
      (Q' := fun F ↦ ∀ e, IsCocartesianEdge q (e ≫ F)) h θ
  have hgen (X : SSet.{u}) [X.Quasicategory] (q : X ⟶ FinitePointed.nerve.{u}) :
      isGen X q ↔ IsGeneralizedOperad q := by
    rw [isGeneralizedOperad_iff_restriction]
    refine and_congr Iff.rfl (and_congr ⟨fun H M N M' N' f g h k h₁ σ h₂ ↦ ?_, fun H σ hσ ↦ ?_⟩
      ⟨fun H M N M' N' f g h k h₁ σ σ' h₂ h₃ ht hl hr hb ↦ ?_, fun H σ σ' hσ h₁ h₂ ↦ ?_⟩)
    · rw [hinc]
      obtain ⟨θ, hθ, hθ'⟩ := H σ ((hsq σ).2 ⟨_, _, _, _, _, _, _, _, h₁, h₂⟩)
      exact ⟨θ, (hmap q σ _ θ).2 hθ, hθ'⟩
    · obtain ⟨M, N, M', N', f, g, h, k, h₁, h₂⟩ := (hsq σ).1 hσ
      have H' := H _ _ _ _ _ _ _ _ h₁ σ h₂
      rw [hinc] at H'
      obtain ⟨θ, hθ, hθ'⟩ := H'
      exact ⟨θ, (hmap q σ _ θ).1 hθ, hθ'⟩
    · exact H σ σ' ((hsq σ).2 ⟨_, _, _, _, _, _, _, _, h₁, h₂⟩) h₃
        (isCocartesianEdge_comp_square (Fin.forall_fin_two.2 ⟨ht, hb⟩)
          (Fin.forall_fin_two.2 ⟨hl, hr⟩))
    · obtain ⟨M, N, M', N', f, g, h, k, h₃, h₄⟩ := (hsq σ).1 hσ
      exact H _ _ _ _ _ _ _ _ h₃ σ σ' h₄ h₁ (h₂ _) (h₂ _) (h₂ _) (h₂ _)
  have hr (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) :
      isReduced X p ↔ IsReduced p := by
    refine and_congr_left' (forall₄_congr fun x y hx hy ↦ ?_)
    exact HigherToposTheory.isWeaklyContractible_iff_shared _
  have hrg (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) :
      isReducedGen X p ↔ IsReducedGeneralized p :=
    and_congr_right' (forall₂_congr fun x _ ↦
      ⟨fun ⟨_, h⟩ ↦ (hr _ _).1 h, fun h ↦ ⟨quasicategory_simplicialOvercategory _, by
        have := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
        exact (hr _ _).2 h⟩⟩)
  refine ⟨fun X _ q hq hK x hx ↦ ⟨quasicategory_simplicialOvercategory _,
      isInfinityOperad_overcategory ((hgen X q).1 hq) hK hx⟩,
    fun X _ q hq ↦ ⟨(hgen X q).2 (isInfinityOperad_iff_isGeneralizedOperad.1 hq).1,
      (hr X q).trans ((isReduced_iff_isReducedGeneralized hq).trans (hrg X q).symm)⟩,
    fun X Y _ _ p q F hp hq hF h ↦ (hrg X p).trans
      ((isReducedGeneralized_iff_of_categoricalEquivalences ((hgen X p).1 hp) ((hgen Y q).1 hq)
        hF.1 h).trans (hrg Y q).symm),
    fun C _ ↦ ?_⟩
  have : (C ⊗ FinitePointed.nerve.{u}).Quasicategory :=
    quasicategory_of_innerFibration (CartesianMonoidalCategory.snd C FinitePointed.nerve.{u})
  exact ⟨this, (hgen _ _).2 (isGeneralizedOperad_snd C), (hrg _ _).2 (isReducedGeneralized_snd C)⟩
