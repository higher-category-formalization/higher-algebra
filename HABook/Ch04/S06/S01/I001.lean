module

public import HASpec.Ch04.S06.S01.I001

open CategoryTheory MonoidalCategory

universe v u

/-- The specified duality datum gives an exact pairing with the same two maps. -/
public theorem HABook.dualityDatumIffExactPairing :
    HASpec.dualityDatumIffExactPairing.{v, u} := by
  intro C _ _ X Y c e
  constructor
  · rintro ⟨hX, hY⟩
    refine ⟨{
      coevaluation' := c
      evaluation' := e
      coevaluation_evaluation' := by
        rw [← cancel_epi (ρ_ Y).inv, ← cancel_mono (λ_ Y).hom]
        simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hY
      evaluation_coevaluation' := by
        rw [← cancel_epi (λ_ X).inv, ← cancel_mono (ρ_ X).hom]
        simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hX }, rfl, rfl⟩
  · rintro ⟨pairing, hc, he⟩
    let _ : ExactPairing X Y := pairing
    have hX := ExactPairing.evaluation_coevaluation X Y
    have hY := ExactPairing.coevaluation_evaluation X Y
    rw [hc, he] at hX hY
    constructor
    · simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
        congrArg (fun f => (λ_ X).inv ≫ f ≫ (ρ_ X).hom) hX
    · simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
        congrArg (fun f => (ρ_ Y).inv ≫ f ≫ (λ_ Y).hom) hY
