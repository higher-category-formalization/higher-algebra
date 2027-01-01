module

public import HASpec.Ch02.S03.S04.I006
import HigherToposTheory.Chapter4.CofinalKanComplex

open HigherToposTheory

universe u

/-- Higher Algebra, Lemma 2.3.4.6, p. 277. By the convention on p. 13, HA left
cofinality is HTT cofinality, tested against right fibrations. -/
public theorem HABook.leftCofinalIntoKanOfWeakEquivalence :
    HASpec.LeftCofinalIntoKanOfWeakEquivalence.{u} := by
  intro X Y f hf hY
  let : Y.KanComplex := hY
  change HigherToposTheory.IsCofinal f
  exact (isCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex f).2 hf
