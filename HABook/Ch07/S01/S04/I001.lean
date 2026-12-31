module

public import HASpec.Ch07.S01.S04.I001

universe u v

namespace HABook

/-- Higher Algebra, Definition 7.1.4.1. The homogeneous differential extends uniquely over
the graded direct sum, and commutation with this extension can be checked on each summand. -/
public theorem differentialGradedAlgebraCharacterization :
    HASpec.differentialGradedAlgebraCharacterization.{u, v} := by
  intro R _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ _ 𝒜 _ d
    constructor
    · rintro ⟨square, leibniz⟩
      let total : A →ₗ[R] A :=
        (DirectSum.toModule R ℤ A fun n ↦ (𝒜 (n - 1)).subtype.comp (d n)).comp
          (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
      have onComponent (n : ℤ) (x : 𝒜 n) : total (x : A) = (d n x : A) := by
        simp [total]
      refine ⟨total, ⟨onComponent, ?_, ?_⟩, ?_⟩
      · apply DirectSum.decompose_lhom_ext 𝒜
        intro n
        apply LinearMap.ext
        intro x
        change total (total (x : A)) = 0
        rw [onComponent n x, onComponent (n - 1) (d n x)]
        exact congrArg Subtype.val (DFunLike.congr_fun (square n) x)
      · intro m n x y
        let xy : 𝒜 (m + n) := ⟨(x : A) * (y : A), SetLike.mul_mem_graded x.2 y.2⟩
        change total (xy : A) =
          total (x : A) * (y : A) + (m.negOnePow : ℤ) • ((x : A) * total (y : A))
        rw [onComponent (m + n) xy, onComponent m x, onComponent n y]
        exact leibniz m n x y
      · intro other h
        apply DirectSum.decompose_lhom_ext 𝒜
        intro n
        apply LinearMap.ext
        intro x
        exact (h.1 n x).trans (onComponent n x).symm
    · rintro ⟨total, ⟨onComponent, square, leibniz⟩, _⟩
      constructor
      · intro n
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        have h := DFunLike.congr_fun square (x : A)
        change total (total (x : A)) = 0 at h
        rw [onComponent n x, onComponent (n - 1) (d n x)] at h
        exact h
      · intro m n x y
        let xy : 𝒜 (m + n) := ⟨(x : A) * (y : A), SetLike.mul_mem_graded x.2 y.2⟩
        have h := leibniz m n x y
        change total (xy : A) = _ at h
        rw [onComponent (m + n) xy, onComponent m x, onComponent n y] at h
        exact h
  · intro A B _ _ _ _ 𝒜 ℬ _ _ dA dB f
    constructor
    · intro h
      apply DirectSum.decompose_lhom_ext 𝒜
      intro n
      exact LinearMap.ext (h n)
    · intro h n x
      exact DFunLike.congr_fun h (x : A)
  · intro A _ _ 𝒜 _ d
    exact LinearMap.ext fun _ ↦ rfl
  · intro A B C _ _ _ _ _ _ 𝒜 ℬ 𝒞 _ _ _ dA dB dC f g hf hg
    apply LinearMap.ext
    intro x
    change g (f (dA x)) = dC (g (f x))
    calc
      g (f (dA x)) = g (dB (f x)) := congrArg g (DFunLike.congr_fun hf x)
      _ = dC (g (f x)) := DFunLike.congr_fun hg (f x)

end HABook
