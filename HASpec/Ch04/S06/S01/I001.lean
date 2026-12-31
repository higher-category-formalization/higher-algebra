module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

open CategoryTheory MonoidalCategory

universe v u

/-- Higher Algebra, Definition 4.6.1.1 (September 2017, p. 616).

In an ordinary monoidal category, the coevaluation from the tensor unit to
`X ⊗ Y` and the evaluation from `Y ⊗ X` to the tensor unit form a duality
datum when the two indicated composites are identities on `X` and `Y`.
This is equivalent to a Mathlib exact pairing with those same morphisms.
`Y` is the right dual of `X`. -/
@[expose] public def HASpec.dualityDatumIffExactPairing : Prop :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] (X Y : C)
    (c : 𝟙_ C ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ C),
    ((λ_ X).inv ≫ c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e ≫ (ρ_ X).hom = 𝟙 X ∧
      (ρ_ Y).inv ≫ Y ◁ c ≫ (α_ Y X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom = 𝟙 Y) ↔
    ∃ pairing : ExactPairing X Y,
      letI := pairing
      ExactPairing.coevaluation X Y = c ∧ ExactPairing.evaluation X Y = e
