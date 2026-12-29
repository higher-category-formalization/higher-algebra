module

public import HASpec.Ch02.S01.S02.I019
import HigherAlgebra.Operad.SymmetricMonoidal

public section

open CategoryTheory Limits

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.2.19. -/
theorem symmetricMonoidalCriterion : HASpec.symmetricMonoidalCriterion.{u} := by
  intro X _ p hp
  have e : HigherAlgebra.Operad.IsInfinityOperad (p ≫ 𝟙 _) ↔
      HigherAlgebra.Operad.IsInfinityOperad p := by rw [Category.comp_id]
  refine (and_iff_right hp).trans ((e.trans
    (HigherAlgebra.Operad.isInfinityOperad_iff_exists_categoricalEquivalences hp)).trans
      ⟨fun h n ↦ ?_, fun h N ↦ ?_⟩)
  · obtain ⟨F, hF, hF'⟩ := h (.obj n)
    refine ⟨Pi.lift F, fun i ↦ ?_, hF'⟩
    rw [Pi.lift_comp_π]
    exact hF i
  · obtain ⟨G, hG, hG'⟩ := h N.arity
    refine ⟨fun i ↦ G ≫ Pi.π _ i, hG, ?_⟩
    rwa [show Pi.lift (fun i ↦ G ≫ Pi.π _ i) = G from Pi.hom_ext _ _ fun i ↦ Pi.lift_comp_π _ i]

end HABook
