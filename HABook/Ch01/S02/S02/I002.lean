module

public import HASpec.Ch01.S02.S02.I002
import HigherAlgebra.Gap.Complex
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Gap HigherToposTheory MonoidalCategory Opposite
open SSet (functionSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Definition 1.2.2.2. Complexes are detected by their cofiber
squares and form a full quasicategory stable under change of index. -/
theorem gapComplexes : HASpec.gapComplexes.{u} := by
  intro C _ _ I _
  let D := (ihom (nerve (Pairs I))).obj C
  let P : ObjectProperty D.HomotopyCategory := fun A =>
    IsComplex ((functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv A))
  have : D.Quasicategory := quasicategory_ihom _ _
  refine ⟨fun _ _ => Iff.rfl, ?_, isComplex_iff_strict, isComplex_iff_pullback,
    fun _ _ e h => IsComplex.of_areHomotopic h e, ?_, fullSubcategory_quasicategory P,
    fun _ _ f _ h => IsComplex.reindex h f⟩
  · intro F
    refine (isComplex_iff_cofiber F).trans ?_
    exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun k =>
      forall_congr' fun a => forall_congr' fun b =>
        Pointed.isCofiberSequence_iff_isCofiberSquare (square F a b)
  · intro K H
    refine ⟨fun h x => ?_, range_le_fullSubcategory_of_vertices P H⟩
    exact (mem_fullSubcategory_obj_zero P (H.app (op ⦋0⦌) x)).mp (h _ ⟨x, rfl⟩)

end HABook
