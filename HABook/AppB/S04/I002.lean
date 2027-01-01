module

public import HASpec.AppB.S04.I002
import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen

universe u

open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

/-- HA B.4.2. The functor induced by a correspondence of marked simplicial sets is
left Quillen for the two specified categorical pattern model structures. -/
public theorem HABook.markedCorrespondenceLeftQuillen :
    HASpec.markedCorrespondenceLeftQuillen.{u} := by
  unfold HASpec.markedCorrespondenceLeftQuillen
  intro isPattern cocartesian limitClassified oneToFour limitSections isFibered over
    toOver fromOver compositionClosed flat characterized C C' K _ _ T T' A A' D D' d d'
    hP hP' π π' hπ hflat _ _ hKeq hcomp hT hTeq h4 h5 h6 h7 h8
    sourceModel targetModel hs ht
  exact ⟨correspondenceRightFunctor π π', correspondenceAdjunction π π',
    isQuillenAdjunction_correspondence (T := T) (T' := T') (d := d) (d' := d')
      hP hP' π π' hπ hflat hKeq hcomp hT hTeq h4 h5 h6 h7 h8 hs.1 ht.1 hs.2 ht.2⟩
