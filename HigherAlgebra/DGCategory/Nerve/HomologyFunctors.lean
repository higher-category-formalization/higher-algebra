module

public import HigherAlgebra.DGCategory.Nerve.DerivedHomology
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories

/-!
# The homology functors on the derived quasicategory

Let `M` be the nerve of the complexes of projective objects of an abelian category `A` that vanish
in low degrees. An edge of `M` is a family of morphisms, and it is given by one chain map
(`exists_isChainMapOfFamily_iff`). There is exactly one functor from the homotopy category of `M`
to `A` that sends the class of an edge to the map on homology in degree `n` of its chain map
(`existsUnique_homologyFunctor`).
-/

public section

open CategoryTheory HigherAlgebra.Homology
open HomologicalComplex (homologyMap)
open SSet (Edge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]

section

variable {Q : ObjectProperty (ChainComplex (isProjective A).FullSubcategory ℤ)}
  {M : (fullChainComplexDGCategory Q).NerveModel}

/-- The map of complexes `f` is given by the morphisms of the family `F` of an edge. -/
@[expose] def IsChainMapOfFamily (F : (fullChainComplexDGCategory Q).Family 1)
    (f : ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj (F.1 0).obj ⟶
      ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj (F.1 1).obj) : Prop :=
  ∀ k : ℤ, f.f k ≫ ((((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj
    (F.1 1).obj).XIsoOfEq (add_zero k).symm).hom =
      (F.2 .univ DGNerve.hasEnds_edge k).hom

/-- The family of an edge is given by exactly one map of complexes, the chain map of the edge. The
statement is about the map on homology in degree `n`. -/
theorem exists_isChainMapOfFamily_iff {x y : M.toSSet _⦋0⦌} (t : Edge x y) (n : ℤ)
    {a : ComposableArrows A 1} :
    (∃ f, IsChainMapOfFamily (M.equiv 1 t.edge).1 f ∧
      a = ComposableArrows.mk₁ (homologyMap f n)) ↔
        a = ComposableArrows.mk₁ (homologyMap (((isProjective A).ι.mapHomologicalComplex
          (.down ℤ)).map (M.edgeEquivFullChainMap x y t).hom) n) := by
  suffices key : ∀ (F : (fullChainComplexDGCategory Q).Family 1) {X Y : Q.FullSubcategory}
      (g : X ⟶ Y), F = ofComposableArrows fullChainMapEquivZeroCycles
        (ComposableArrows.mk₁ g) → ((∃ f, IsChainMapOfFamily F f ∧
          a = ComposableArrows.mk₁ (homologyMap f n)) ↔ a = ComposableArrows.mk₁
            (homologyMap (((isProjective A).ι.mapHomologicalComplex (.down ℤ)).map g.hom) n)) from
    key _ _ (equiv_edge_eq_ofComposableArrows_fullChainMap t)
  intro F X Y g h
  rw [ofComposableArrows_fullChainMapEquivZeroCycles] at h
  subst h
  have iso (K : ChainComplex (isProjective A).FullSubcategory ℤ) {i j : ℤ} (h : i = j) :
      ((((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj K).XIsoOfEq h).hom =
        (K.XIsoOfEq h).hom.hom := by
    subst h
    rfl
  have hd (k : ℤ) : (if _ : (Finset.univ : Finset (Fin 2)).card = 2 then
      g.hom.f k ≫ (Y.obj.XIsoOfEq (add_zero k).symm).hom else 0) = _ :=
    dite_eq_left (Finset.card_fin 2)
  have hg (k : ℤ) : (((isProjective A).ι.mapHomologicalComplex (.down ℤ)).map g.hom).f k ≫
      ((((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj Y.obj).XIsoOfEq
        (add_zero k).symm).hom = (if _ : (Finset.univ : Finset (Fin 2)).card = 2 then
          g.hom.f k ≫ (Y.obj.XIsoOfEq (add_zero k).symm).hom else 0).hom :=
    (congrArg (_ ≫ ·) (iso Y.obj _)).trans (congrArg (·.hom) (hd k).symm)
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain rfl : f = ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).map g.hom :=
      HomologicalComplex.hom_ext _ _ fun k ↦ (cancel_mono _).1 ((hf k).trans (hg k).symm)
    rfl
  · rintro rfl
    exact ⟨_, hg, rfl⟩

end

/-- There is exactly one functor from the homotopy category of the derived quasicategory to `A` that
sends the class of an edge to the map on homology in degree `n` of its chain map. -/
theorem existsUnique_homologyFunctor
    (M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel)
    (n : ℤ) :
    ∃! H : M.toSSet.HomotopyCategory ⥤ A, ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y),
      ComposableArrows.mk₁ (H.map (homMk t)) =
        ComposableArrows.mk₁ (homologyMap (complexMap t) n) := by
  obtain ⟨H, -, hH⟩ := M.exists_homologyFunctor n
  refine ⟨H, fun x y t ↦ congrArg ComposableArrows.arrowEquiv.symm (hH x y t), fun H' hH' ↦ ?_⟩
  exact Quasicategories.homotopyCategory_functor_ext fun x y t ↦
    (congrArg ComposableArrows.arrowEquiv (hH' x y t)).trans (hH x y t).symm

end HigherAlgebra.DGCategory.NerveModel
