module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Precomposition with homotopic maps

Let `H` be a homotopy between two maps `a` and `b` from `K` to `B`. If all functors in a family of
functors from `B` to `D` carry the components of `H` to equivalences, then the restrictions of this
family along `a` and `b` are homotopic.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategories Limits MonoidalCategory MonoidalClosed Opposite
  SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsEquivalenceEdge)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K B M D : SSet.{u}} [D.Quasicategory]

/-- If the functors `φ m` carry the components of a homotopy from `a` to `b` to equivalences, then
the restrictions of the family `φ` along `a` and `b` are homotopic. -/
theorem areHomotopic_comp_pre_of_isIso {a b : K ⟶ B} (H : SSet.Homotopy a b)
    (φ : M ⟶ (ihom B).obj D)
    (h : ∀ (m : M _⦋0⦌) (x : K _⦋0⦌), IsIso ((mapHomotopyCategory
      ((SSet.functionSpaceVertexEquiv B D).symm (φ.app (op ⦋0⦌) m))).map (homMk (homEdge H x)))) :
    AreHomotopic (φ ≫ (pre a).app D) (φ ≫ (pre b).app D) := by
  rw [← curry_uncurry (φ ≫ (pre a).app D), ← curry_uncurry (φ ≫ (pre b).app D),
    uncurry_pre_app, uncurry_pre_app]
  refine (HigherToposTheory.areHomotopic_curry_iff _ _).2 ?_
  obtain ⟨G, hG⟩ : ∃ G : SSet.Homotopy (a ▷ M ≫ uncurry φ) (b ▷ M ≫ uncurry φ),
      G.h = lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ H.h) (fst _ _ ≫ snd _ _) ≫ uncurry φ :=
    ⟨homotopyOfCylinder _
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ uncurry φ)
        (CartesianMonoidalCategory.hom_ext _ _ (congrArg (fst K M ≫ ·) H.h₀) rfl)))
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ uncurry φ)
        (CartesianMonoidalCategory.hom_ext _ _ (congrArg (fst K M ≫ ·) H.h₁) rfl))), rfl⟩
  refine HigherToposTheory.SliceClassification.areHomotopic_of_homotopy G fun y ↦ ?_
  refine (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 ?_
  have hx := (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff
    ((homEdge H y.1).map ((SSet.functionSpaceVertexEquiv B D).symm (φ.app (op ⦋0⦌) y.2)))).2
      (h y.2 y.1)
  rw [yonedaEquiv_symm_edge_map, homEdge_yoneda] at hx
  rw [homEdge_yoneda, hG]
  refine (congrArg IsEquivalenceEdge ?_).mp hx
  rw [HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ uncurry φ) (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)

end HigherAlgebra.Quasicategory
