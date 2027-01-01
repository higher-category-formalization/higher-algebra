module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

@[expose] public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory SSet

universe u z v w

namespace HASpec

/-- Higher Algebra, Lemma 1.3.4.21. A left Quillen equivalence between combinatorial
model categories induces a weak equivalence on the nerves of their full subcategories
of cofibrant objects, marked by the inherited weak equivalences. -/
def leftQuillenEquivalenceCofibrantMarkedNerve : Prop :=
  ∀ (C D : Type u) [Category.{z} C] [Category.{z} D] [ModelCategory C] [ModelCategory D],
    IsCombinatorialModelCategory.{v} C → IsCombinatorialModelCategory.{w} D →
    ∀ (F : C ⥤ D) (G : D ⥤ C) (adj : F ⊣ G) (q : IsQuillenAdjunction adj),
      q.WeakEquivalenceCriterion →
      let N (A : Type u) [Category.{z} A] [ModelCategory A] : MarkedSSet.{max u z} :=
        { obj := nerve (CofibrantObject A)
          marked := {e | WeakEquivalence
            (ComposableArrows.hom (C := CofibrantObject A) (n := 1) (yonedaEquiv e))}
          const_mem := by
            intro x
            let a : ComposableArrows (CofibrantObject A) 0 := x
            change WeakEquivalence (a.map (𝟙 (0 : Fin 1)))
            rw [a.map_id]
            infer_instance }
      let Fc := (cofibrantObjects D).lift (CofibrantObject.ι ⋙ F)
        (fun X ↦ q.isCofibrant_obj X.obj)
      let f : N C ⟶ N D :=
        { hom := nerveMap Fc
          map_mem := by
            intro e he
            let a := ComposableArrows.hom (C := CofibrantObject C) (n := 1) (yonedaEquiv e)
            change WeakEquivalence a at he
            change WeakEquivalence (Fc.map a)
            have := (weakEquivalence_iff_of_objectProperty C a).mp he
            exact (weakEquivalence_iff_of_objectProperty D _).mpr
              (q.map_cofibrant_weakEquivalence a.hom) }
      MarkedSSet.absoluteCartesianEquivalences f

end HASpec
