module

public import HASpec.AppB.S02.I009
import HigherAlgebra.MarkedSimplicialSet.PatternBaseChange

universe u v w

/-- Higher Algebra, Proposition B.2.9 (pp. 1488–1489). For compatible categorical
patterns, postcomposition is left Quillen with right adjoint marked pullback. -/
public theorem HABook.categoricalPatternPushforwardLeftQuillen :
    HASpec.categoricalPatternPushforwardLeftQuillen.{u, v, w} := by
  unfold HASpec.categoricalPatternPushforwardLeftQuillen
  intro isPattern respects cocartesian limitClassified oneToFour limitSections over
    toOver fromOver characterized B B' T T' A A' K L p q _ hq f ht hc
    sourceModel targetModel hs ht'
  exact HigherAlgebra.MarkedOver.isQuillenAdjunction_pattern (p := p) (p' := q) (T := T)
    (T' := T') hq f ht hc hs.1 hs.2 ht'.1 ht'.2
