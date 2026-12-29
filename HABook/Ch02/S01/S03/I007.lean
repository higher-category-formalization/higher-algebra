module

public import HASpec.Ch02.S01.S03.I007
import HABook.Ch02.S01.S02.I013
import HABook.Ch02.S01.S02.I014
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.CocartesianFunctors
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Definition 2.1.3.7. The monoidal functors over an ∞-operad
are precisely the functors over the base preserving coCartesian edges. -/
theorem operadMonoidalFunctors : HASpec.operadMonoidalFunctors.{u} := by
  refine ⟨?_, Operad.isInfinityOperad_id, ?_⟩
  · intro O X Y _ _ _ r p q hr hp hq
    let preserves (F : X ⟶ Y) := ∀ e : (Δ[1] : SSet.{u}) ⟶ X,
      IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)
    let monoidal (F : X ⟶ Y) := F ≫ q = p ∧ Operad.IsOperadMap (p ≫ r) (q ≫ r) F ∧ preserves F
    -- An inert edge is coCartesian over its inert image. The two conditions
    -- together detect inertness in the target.
    have automatic (F : X ⟶ Y) (w : F ≫ q = p) (h : preserves F) :
        Operad.IsOperadMap (p ≫ r) (q ≫ r) F := by
      have lifts := (operadCocartesianFibration O r hr).1
      refine ⟨by rw [← Category.assoc, w], fun e he => ?_⟩
      apply (lifts Y q hq (e ≫ F)).2 (h e ((lifts X p hp e).1 he))
      rw [Category.assoc e F q, w]
      exact (operadCocartesianIsFibration O r hr X p hp).1.2 e he
    let V := overMappingSpace (Over.mk p) (Over.mk q)
    let φ := overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q)
    let P : ObjectProperty V.HomotopyCategory :=
      fun A => monoidal (φ (HomotopyCategory.objEquiv A)).left
    have equiv : P = cocartesianFunctorProperty p q := by
      funext A
      apply propext
      let F := φ (HomotopyCategory.objEquiv A)
      have w : F.left ≫ q = p := Over.w F
      exact ⟨fun h => h.2.2, fun h => ⟨w, automatic _ w h, h⟩⟩
    have : InnerFibration q :=
      SimplicialMap.IsCategoricalFibration.innerFibration hq.1.isCategoricalFibration
    refine ⟨?_, ?_, ?_, ?_, automatic, congrArg (fullSubcategory V) equiv⟩
    · intro F
      change monoidal F ↔ ∃ A ∈ (fullSubcategory V P).obj _, (φ A).left = F
      constructor
      · intro h
        refine ⟨φ.symm (Over.homMk F h.1), ?_, ?_⟩
        · apply (mem_fullSubcategory_obj_zero P _).mpr
          change monoidal (φ (φ.symm _)).left
          rw [Equiv.apply_symm_apply]
          exact h
        · rw [Equiv.apply_symm_apply]
          rfl
      · rintro ⟨A, hA, rfl⟩
        exact (mem_fullSubcategory_obj_zero P A).mp hA
    · change P.IsClosedUnderIsomorphisms
      rw [equiv]
      exact cocartesianFunctorProperty_isClosedUnderIsomorphisms p q
    · change (fullSubcategory V P : SSet.{u}).Quasicategory
      rw [equiv]
      exact quasicategory_cocartesianFunctors p q
    · intro d σ hσ v
      exact (hσ v).2.1
  · intro X Y _ _ p q _ _
    apply congrArg (fullSubcategory _)
    funext A
    let F := overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) (HomotopyCategory.objEquiv A)
    have w : F.left ≫ q = p := Over.w F
    apply propext
    exact ⟨fun h => ⟨w, h⟩, fun h => h.2⟩

end HABook
