module

public import HASpec.Ch01.S02.S04.I002
import HigherAlgebra.FilteredObjects.GeometricRealization
import HigherAlgebra.Stable.FiniteLimits

public section

open HigherAlgebra.FilteredObjects HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Remark 1.2.4.2. The stage `k` of the filtered object is the colimit of the
`k`-skeleton because the row `k` of the associated functor and the skeleton have a common extension.
The colimit of the filtered object is the geometric realization because both are the value of one
left Kan extension on the pairs with a last stage. -/
theorem doldKanSkeleta : HASpec.doldKanSkeleta.{u} := by
  unfold HASpec.doldKanSkeleta
  intro vertex Stable N along ob ho C _ hS
  have hS : IsStable C := by
    refine ⟨hS.1, fun f ↦ ?_, fun σ hσ ↦ ?_⟩
    · obtain ⟨⟨σ, h₁, h₂, h₃⟩, τ, h₄, h₅, h₆⟩ := hS.2.1 f
      exact ⟨⟨σ, ⟨h₁, h₂⟩, h₃⟩, τ, ⟨h₄, h₅⟩, h₆⟩
    · exact ⟨fun h ↦ ⟨hσ, (hS.2.2 σ hσ).1 h.2⟩, fun h ↦ ⟨hσ, (hS.2.2 σ hσ).2 h.2⟩⟩
  have hC := hS.admitsFiniteColimits
  intro LeftKan ConstantOn Component Δop Aug empty incl upTo augUpTo IsColimitOf IsSkeleton Pos Plus
    j i row Associated PosTop PlusTop coe finite jTop iTop last IsSequentialColimit X
  refine ⟨exists_isAssociated hC X, fun F hF ↦ ?_⟩
  have hF : IsAssociated X F := hF
  exact ⟨hF.isPointwiseLeftKan_truncatedRow hC, fun k ↦ exists_isSkeletonOf hC k X,
    fun k Y hY ↦ hF.exists_isRealization hC hY,
    fun k Y Y' V V' hY hY' hV hV' h h' ↦ ⟨IsRealization.exists_homotopy hY hY' hV hV',
      fun α hα ↦ hF.exists_edge hC h h' α hα⟩,
    fun V hV ↦ hF.exists_isCompatible_of_augmented hV,
    fun d hd ↦ hF.exists_isCompatible_of_sequence hd,
    fun V d h ↦ IsCompatible.isRealization_iff h hF, hF.exists_isRealization_iff⟩

end HABook
