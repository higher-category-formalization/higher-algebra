module

public import HASpec.Ch05.S02.S01.I001
import HigherAlgebra.Quasicategories.TwistedArrowConstruction

open HigherAlgebra.Quasicategories

universe u v

/-- Higher Algebra, Construction 5.2.1.1 (p. 804). The twisted arrow simplicial set `twistedArrow X`
is obtained by precomposing `X` with `twistedArrowOrdinal`, the unique endofunctor of
`SimplexCategory` sending each ordinal `I` naturally to `I ⋆ Iᵒᵖ`. Its vertices are the edges of
`X`, and vertex `i` of an `n`-simplex `s` is the edge of `s` from `i` to `2n + 1 - i`. -/
public theorem HABook.twistedArrows : HASpec.twistedArrows.{u, v} :=
  ⟨sumLex_linearOrder_iff, inferInstance, eq_twistedArrowOrdinal_iff, twistedArrowOrdinal_obj,
    fun X ↦ ⟨rfl, bijective_twistedArrow_edge X, twistedArrow_map_const X⟩⟩
