module

public import HASpec.Ch02.S04.S01.I009
import HigherAlgebra.Operad.Cartesian.CartesianCategories

public section

open CategoryTheory HigherAlgebra HigherAlgebra.MarkedOver HigherAlgebra.Operad MonoidalClosed
open HigherAlgebra.Operad.SmallInfinityOperad Opposite SSet
open HigherToposTheory (NerveEdgeSatisfies SmallSimplicialCategory catInfinity
  catInfinitySimplicial coherentNerveEdgeEquiv nerveEdgeSatisfies_iff simplicialNerveFunctor
  simplicialULiftExpComparison)
open scoped Simplicial

universe u

namespace HABook

/-- The formula for the restriction of maps of ∞-operads to the fibers over `⟨1⟩` determines the
maps of mapping spaces. -/
private theorem eq_underlyingMap (k : ∀ P Q : simplicialCategory.{u}, (P ⟶[SSet.{u + 1}] Q) ⟶
      ((underlying P : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] underlying Q))
    (h : ∀ P Q : SmallInfinityOperad.{u}, k P Q ≫
      catInfinity.homInclusion P.underlying Q.underlying ≫
        (ihom (SSet.uliftFunctor.{u + 1, u}.obj P.underlying.1)).map
          (SSet.uliftFunctor.{u + 1, u}.map (fiberι vertexOne Q.preoperad)) =
      SSet.uliftFunctor.{u + 1, u}.map (homInclusion P.preoperad Q.preoperad) ≫
        simplicialULiftExpComparison.{u, u + 1} P.preoperad.obj.left.obj
            Q.preoperad.obj.left.obj ≫
          (pre (SSet.uliftFunctor.{u + 1, u}.map (fiberι vertexOne P.preoperad))).app
            (SSet.uliftFunctor.{u + 1, u}.obj Q.preoperad.obj.left.obj)) :
    k = underlyingMap := by
  funext P Q
  have := mono_homInclusion_comp_map (underlying P) Q
  exact (cancel_mono _).1 ((h P Q).trans (underlyingMap_comp_homInclusion P Q).symm)

/-- Equal subcomplexes have the same restricted maps. -/
private theorem exists_restriction {X Y : SSet.{u}} {g : X ⟶ Y} {A A' : X.Subcomplex}
    {B B' : Y.Subcomplex} (hA : A' = A) (hB : B' = B)
    (h : ∃ θ : (A : SSet.{u}) ⟶ (B : SSet.{u}), θ ≫ B.ι = A.ι ≫ g ∧ categoricalEquivalences θ) :
    ∃ θ : (A' : SSet.{u}) ⟶ (B' : SSet.{u}), θ ≫ B'.ι = A'.ι ≫ g ∧ categoricalEquivalences θ := by
  subst hA hB
  exact h

/-- A property of the vertices of the mapping spaces, for an edge of the simplicial nerve that is
given as a simplex. -/
private theorem nerveEdgeSatisfies_symm_iff {C : SmallSimplicialCategory.{u}}
    (R : ∀ x y : C, (x ⟶[SSet.{u}] y) _⦋0⦌ → Prop) (s : (simplicialNerveFunctor.obj C) _⦋1⦌) :
    NerveEdgeSatisfies R (SSet.yonedaEquiv.symm s) ↔
      R _ _ (coherentNerveEdgeEquiv _ _ ⟨SSet.yonedaEquiv.symm s, rfl, rfl⟩) :=
  nerveEdgeSatisfies_iff ⟨SSet.yonedaEquiv.symm s, rfl, rfl⟩

/-- Higher Algebra, Corollary 2.4.1.9. The functor from ∞-operads to underlying ∞-categories exists
and is unique. It gives an equivalence from the Cartesian symmetric monoidal ∞-categories to the
∞-categories with finite products. -/
theorem cartesianSymmetricMonoidalEquivalence :
    HASpec.cartesianSymmetricMonoidalEquivalence.{u} := by
  refine ⟨?_, fun q k h ↦ ?_⟩
  · exact ⟨fun P ↦ (underlying P).2, underlyingMap, eId_comp_underlyingMap,
      eComp_comp_underlyingMap, underlyingMap_comp_homInclusion⟩
  have hk : k = underlyingMap := eq_underlyingMap k h.2.2
  subst hk
  refine exists_restriction ?_ ?_ exists_categoricalEquivalences_isCartesian.{u}
  · refine Subfunctor.ext (funext fun n ↦ Set.ext fun s ↦ ?_)
    refine and_congr (forall_congr' fun v ↦ ⟨fun h ↦ ⟨h.1.1, ?_⟩,
      fun h ↦ ⟨⟨h.1, isInfinityOperad _⟩, ?_⟩⟩)
      (forall_congr' fun e ↦ (nerveEdgeSatisfies_symm_iff PreservesCocartesianEdges _).symm)
    · exact fun e T K₀ H₀ K H hK₀ hH₀ hK hH ↦ h.2 e T K₀ H₀ K H
        ⟨fun i ↦ i.down.elim0, hK₀.isCocartesianFamily.1, hK₀.isCocartesianFamily.2⟩ hH₀
        ⟨fun i ↦ ⟨⟨(hK.isCocartesianFamily_ρ i).1, (hK.isCocartesianFamily_ρ i).2⟩, hK.ι₀_comp i,
          hK.ι₁_comp i⟩, hK.isCocartesianFamily.1, hK.isCocartesianFamily.2⟩ hH
    · exact fun e T K₀ H₀ K H hK₀ hH₀ hK hH ↦ h.2 e T K₀ H₀ K H
        ⟨fun i ↦ i.down.elim0, fun i ↦ i.down.elim0, fun i ↦ i.down.elim0, hK₀.2.1, hK₀.2.2⟩ hH₀
        ⟨fun i ↦ ⟨(hK.1 i).1.1, (hK.1 i).1.2⟩, fun i ↦ (hK.1 i).2.1, fun i ↦ (hK.1 i).2.2,
          hK.2.1, hK.2.2⟩ hH
  · exact Subfunctor.ext (funext fun n ↦ Set.ext fun s ↦ and_congr Iff.rfl
      (forall_congr' fun e ↦ (nerveEdgeSatisfies_symm_iff PreservesFiniteProducts _).symm))

end HABook
