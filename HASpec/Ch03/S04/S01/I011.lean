module

public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter4.FiberwiseKanExtensionMaps

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 3.4.1.11 (p. 404). A functor between Cartesian fibrations
over the same base that preserves Cartesian edges is left cofinal if its restriction
to every fiber is left cofinal.

Left cofinality in HA (p. 13) is HTT cofinality, tested against right fibrations.
The equality `w` induces the map between the pullbacks over each vertex `s`. -/
@[expose] public def HASpec.LeftCofinalOfFiberwiseLeftCofinal : Prop :=
  ∀ (C D E : SSet.{u}) [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (p : C ⟶ E) (q : D ⟶ E) (F : C ⟶ D) (w : F ≫ q = p),
    IsCartesianFibration p → IsCartesianFibration q →
    (∀ e : Δ[1] ⟶ C, IsCartesianEdge p e → IsCartesianEdge q (e ≫ F)) →
    (∀ s : E _⦋0⦌, IsCofinal (FiberwiseKanMap.fiberMap w s)) →
    IsCofinal F
