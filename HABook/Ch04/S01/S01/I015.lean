module

public import HASpec.Ch04.S01.S01.I015
import HigherToposTheory.Chapter5.AdjunctionEquivalences

public section

open CategoryTheory HigherToposTheory MonoidalCategory SSet
open CartesianMonoidalCategory (fst lift snd)
open scoped Simplicial

universe u

namespace HABook

/-- Having right adjoints after fixing one input depends only on the homotopy class of the tensor
functor. The same right adjoint works after transport. -/
private theorem tensorAdjoints_iff {C : SSet.{u}} [C.Quasicategory]
    {T T' : C ⊗ C ⟶ C} (h : AreHomotopic T T') (insertion : (C _⦋0⦌) → (C ⟶ C ⊗ C)) :
    (∀ c, ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint (insertion c ≫ T) G) ↔
      (∀ c, ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint (insertion c ≫ T') G) := by
  constructor
  · intro closed c
    obtain ⟨G, hG⟩ := closed c
    exact ⟨G, hG.of_areHomotopic_left (h.comp_left (insertion c))⟩
  · intro closed c
    obtain ⟨G, hG⟩ := closed c
    exact ⟨G, hG.of_areHomotopic_left (h.symm.comp_left (insertion c))⟩

/-- Swapping the inputs exchanges the two insertions, so a homotopy from the swapped tensor
to the original tensor identifies the left and right closedness conditions. -/
private theorem leftClosed_iff_rightClosed {C : SSet.{u}} [C.Quasicategory]
    {T : C ⊗ C ⟶ C} (h : AreHomotopic (lift (snd C C) (fst C C) ≫ T) T) :
    (∀ c : C _⦋0⦌, ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint
      (lift (SSet.const c) (𝟙 C) ≫ T) G) ↔
    (∀ c : C _⦋0⦌, ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint
      (lift (𝟙 C) (SSet.const c) ≫ T) G) := by
  have swap (c : C _⦋0⦌) :
      lift (𝟙 C) (SSet.const c) ≫ lift (snd C C) (fst C C) =
        lift (SSet.const c) (𝟙 C) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  simpa only [← Category.assoc, swap] using
    tensorAdjoints_iff h (fun c ↦ lift (𝟙 C) (SSet.const c))

end HABook
