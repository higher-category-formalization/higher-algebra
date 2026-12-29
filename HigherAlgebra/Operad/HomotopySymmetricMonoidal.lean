module

public import HigherAlgebra.Monoidal.SymmetricMonoidalFiber
public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.HomotopyCategoryOver
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.HomotopyCategoryFiber
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The homotopy category of a symmetric monoidal ∞-category

Let `p : X ⟶ N(Fin∗)` be a coCartesian fibration of ∞-operads, and let `H` be its fiber over `⟨1⟩`.
We show that the homotopy category of `H` has a symmetric monoidal structure that is described by a
pairing of operations in the homotopy category of `X`
(`IsInfinityOperad.exists_symmetricCategory`). The coCartesian lifts and the decomposition of
mapping spaces of `X` give the same properties for the functor from the homotopy category of `X` to
the category of finite pointed sets (`IsInfinityOperad.isSymmetricMonoidalFibration`), so the result
for functors of ordinary categories applies.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (IsCocartesianFibration)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X H : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

/-- For a coCartesian fibration of ∞-operads `p : X ⟶ N(Fin∗)`, the functor from the homotopy
category of `X` to the category of finite pointed sets has coCartesian lifts, and it decomposes
objects and maps into their components. -/
theorem IsInfinityOperad.isSymmetricMonoidalFibration (hop : IsInfinityOperad p)
    (hp : IsCocartesianFibration p) :
    IsSymmetricMonoidalFibration (homotopyCategoryToBase p) where
  exists_lift s N f := by
    induction s using HomotopyCategory.rec with | mk s => ?_
    obtain ⟨t, e, he, hec⟩ := exists_cocartesian_edge hp (nerve.edgeMk f) (x := s)
      (homotopyCategoryToBase_obj_eq_iff.1 rfl)
    exact ⟨_, homMk e, IsCocartesianLift.isStronglyCocartesian_homMk ⟨he, hec⟩⟩
  exists_family N z hz := by
    obtain ⟨y, e, hy, he⟩ := hop.2.2 N (fun i ↦ HomotopyCategory.objEquiv (z i))
      fun i ↦ homotopyCategoryToBase_obj_eq_iff.1 (hz i)
    exact ⟨HomotopyCategory.mk y, fun i ↦ homMk (e i), homotopyCategoryToBase_obj_eq_iff.2 hy,
      fun i ↦ (he i).isStronglyCocartesian_homMk⟩
  existsUnique_hom {N z y} e hy he {s} f w hw := by
    induction s using HomotopyCategory.rec with | mk s => ?_
    induction y using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨z, rfl⟩ : ∃ z' : _ → X _⦋0⦌, z = fun i ↦ HomotopyCategory.mk (z' i) :=
      ⟨fun i ↦ HomotopyCategory.objEquiv (z i), rfl⟩
    choose e' he' using fun i ↦ exists_edge_of_homotopyCategory_hom (e i)
    choose w' hw' using fun i ↦ exists_edge_of_homotopyCategory_hom (w i)
    obtain rfl : (fun i ↦ homMk (e' i)) = e := funext he'
    obtain rfl : (fun i ↦ homMk (w' i)) = w := funext hw'
    have h := hop.2.1 _ N f s y (homotopyCategoryToBase_obj_eq_iff.1 rfl)
      (homotopyCategoryToBase_obj_eq_iff.1 hy) z e' fun i ↦
        (isStronglyCocartesian_homMk_iff hp).1 (he i)
    obtain ⟨g, hg, τ⟩ := h.exists_edge w' fun i ↦ isHomLift_homMk_iff.1 (hw i)
    refine ⟨homMk g, ⟨isHomLift_homMk_iff.2 hg, fun i ↦ homMk_comp_homMk (τ i).some⟩, ?_⟩
    rintro k ⟨hk, hk'⟩
    obtain ⟨k, rfl⟩ := exists_edge_of_homotopyCategory_hom k
    exact h.homMk_eq (isHomLift_homMk_iff.1 hk) hg fun i ↦
      (hk' i).trans (homMk_comp_homMk (τ i).some).symm

/-- Let `p : X ⟶ N(Fin∗)` be a coCartesian fibration of ∞-operads with fiber `H` over `⟨1⟩`. Then
the homotopy category of `H` has a symmetric monoidal structure that is described by a pairing of
operations in the homotopy category of `X`. -/
theorem IsInfinityOperad.exists_symmetricCategory [H.Quasicategory] (hop : IsInfinityOperad p)
    (hp : IsCocartesianFibration p) {U : H ⟶ X} {t : H ⟶ Δ[0]}
    (sq : IsPullback U t p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)))) :
    ∃ (_ : MonoidalCategory H.HomotopyCategory) (_ : SymmetricCategory H.HomotopyCategory),
      Nonempty (OperationPairing (homotopyCategoryToBase p) (mapHomotopyCategory U)) :=
  (hop.isSymmetricMonoidalFibration hp).exists_symmetricCategory
    (isFiberInclusion_mapHomotopyCategory sq)

end HigherAlgebra.Operad
