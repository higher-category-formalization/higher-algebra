module

public import HASpec.Ch02.S03.S01.I009
import HigherAlgebra.Operad.UnitalEssentialImage

open HigherAlgebra.Operad

universe u

/-- Higher Algebra, Proposition 2.3.1.9, p. 246. -/
public theorem HABook.unitalOperadEssentialImage : HASpec.unitalOperadEssentialImage.{u} :=
  fun _ _ F h action M hC hW hSM hOp_qc cof L G adj q he hAdj U hUV hLoc X _ p hp ↦
    unital_iff_essentialImage_pointedLocalization F h action M hC hW hSM hOp_qc cof L G adj q
      he hAdj U hUV hLoc X p hp
