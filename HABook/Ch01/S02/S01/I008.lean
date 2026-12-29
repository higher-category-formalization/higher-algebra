module

public import HASpec.Ch01.S02.S01.I008
import HigherAlgebra.Stable.TruncationSequence

public section

open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Remark 1.2.1.8. The truncation functors preserve `C≤m`, the functor `τ≤n` is the
identity on `C≤m` for `m ≤ n`, and each object `x` is the middle term of a fiber sequence
`τ≥n x ⟶ x ⟶ τ≤n-1 x`. -/
theorem truncationPreserves : HASpec.truncationPreserves.{u} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) below above τle τge hle hge
  have mono : Monotone (shift Q) := h.shift_right_mono hC
  refine ⟨fun n m ↦ ⟨?_, ?_⟩, fun n m hmn ↦ areHomotopic_ι_comp_leftAdjoint (mono hmn) (hle n),
    fun n m hnm _ _ hs v ↦ mono hnm _ (hs v), fun n x ↦
      IsTruncationPair.exists_isFiberSequence_of_adjoints hC (h.isTruncationPair hC n)
        (hle (n - 1)) (hge n) x⟩
  · exact (IsTruncationPair.range_comp_adjoints_le hC (h.isTruncationPair_add_one hC n)
      (h.isTruncationPair_add_one hC m) ((le_total n m).imp (@mono _ _) (@mono _ _))
      (hle n) (hge (n + 1))).1
  · exact (IsTruncationPair.range_comp_adjoints_le hC (h.isTruncationPair hC n)
      (h.isTruncationPair_add_one hC m) ((le_total (n - 1) m).imp (@mono _ _) (@mono _ _))
      (hle (n - 1)) (hge n)).2

end HABook
