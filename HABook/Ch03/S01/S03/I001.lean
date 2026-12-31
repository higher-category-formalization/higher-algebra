module

public import HASpec.Ch03.S01.S03.I001
import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Quasicategory.MapsOverHomotopy

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open MonoidalClosed SSet

universe u

namespace HABook

/-- Precomposition by the operad map (i) on the relative algebra full subcomplexes. -/
private theorem exists_freeAlgebraRestriction {A B C O : SSet.{u}}
    {r : O ⟶ FinitePointed.nerve.{u}} {sA : A ⟶ FinitePointed.nerve.{u}}
    {sB : B ⟶ FinitePointed.nerve.{u}} {i : A ⟶ B} {j : B ⟶ O} {q : C ⟶ O}
    (hi : IsOperadMap sA sB i) (hj : IsOperadMap sB r j) :
    ∃ θ : (relativeAlgebraSubcomplex r j q : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex r (i ≫ j) q : SSet.{u}),
      θ ≫ mapsOverInclusion (i ≫ j) q (IsOperadMap ((i ≫ j) ≫ r) (q ≫ r)) =
        mapsOverInclusion j q (IsOperadMap (j ≫ r) (q ≫ r)) ≫ (pre i).app C := by
  apply exists_mapsOverSubcomplex_precomp i rfl
  intro F _ hF
  have hIJ : IsOperadMap ((i ≫ j) ≫ r) (j ≫ r) i :=
    ⟨(Category.assoc _ _ _).symm, fun e he ↦ by
      rw [hj.1]
      apply hi.2 e
      rwa [(hi.comp hj).1] at he⟩
  exact hIJ.comp hF

end HABook
