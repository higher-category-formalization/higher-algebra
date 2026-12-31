module

public import HigherAlgebra.GappedObjects.BoundaryMaps
import HigherAlgebra.Pointed.TriangleHomotopies

/-!
# Gapped objects indexed by the integers

For gapped objects indexed by the integers we state the pushout condition and the condition for
boundary maps with integers instead of elements of the lifted type `ULift ℤ`. A boundary map is
described by a homotopy from the square of `i ≤ j ≤ k` to the suspension square that is constant at
the vertex 00.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- The pair of two integers `i ≤ j`. -/
abbrev OrderedPairs.int (i j : ℤ) (h : i ≤ j) : OrderedPairs (ULift.{u} ℤ) := ⟨(⟨i⟩, ⟨j⟩), h⟩

/-- The square of the pairs `(i, j)`, `(i, k)`, `(j, j)` and `(j, k)` of integers, at the vertices
00, 10, 01 and 11. -/
def OrderedPairs.intCorners {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k) :
    SquarePoset.{u} →o OrderedPairs (ULift.{u} ℤ) where
  toFun p := .int (if p.down.2 = 0 then i else j) (if p.down.1 = 0 then j else k) (by
    split_ifs <;> order)
  monotone' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
    dsimp only at ha hb
    refine ⟨show (if b = 0 then i else j) ≤ if b' = 0 then i else j from ?_,
      show (if a = 0 then j else k) ≤ if a' = 0 then j else k from ?_⟩ <;>
    split_ifs <;> first | order | (exfalso; omega)

namespace GappedObjects

variable {C : SSet.{u}} (F : nerve (OrderedPairs (ULift.{u} ℤ)) ⟶ C)

/-- The square of `intCorners` is the square `cornerSquare`. -/
theorem squareIsoNerve_hom_comp_intCorners {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k) :
    squareIsoNerve.hom ≫ nerveMap (OrderedPairs.intCorners hij hjk).monotone.functor ≫ F =
      cornerSquare F (i := ⟨i⟩) (j := ⟨j⟩) (k := ⟨k⟩) hij hjk :=
  congrArg (fun m : SquarePoset.{u} →o OrderedPairs (ULift.{u} ℤ) ↦
      squareIsoNerve.hom ≫ nerveMap m.monotone.functor ≫ F)
    (OrderHom.ext _ _ (funext fun _ ↦ Subtype.ext (Prod.ext (apply_ite ULift.up _ _ _)
      (apply_ite ULift.up _ _ _))))

/-- The conditions of a gapped object for integers. -/
theorem isGapped_iff_forall_int : IsGapped F ↔
    (∀ i : ℤ, IsZero C (F.app _ (nerveEquiv.symm (.int i i le_rfl)))) ∧
      ∀ (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k), IsPushoutSquare
        (squareIsoNerve.hom ≫ nerveMap (OrderedPairs.intCorners hij hjk).monotone.functor ≫ F) := by
  simp only [squareIsoNerve_hom_comp_intCorners]
  exact and_congr ⟨fun h i ↦ h ⟨i⟩, fun h i ↦ h i.down⟩
    ⟨fun h i j k ↦ h ⟨i⟩ ⟨j⟩ ⟨k⟩, fun h i j k ↦ h i.down j.down k.down⟩

variable {F} [C.Quasicategory]

/-- The boundary maps in terms of homotopies. The map `θ` is the boundary map of `i ≤ j ≤ k` exactly
when there is a homotopy from the square of `i ≤ j ≤ k` to the suspension square of `F (i, j)` that
is constant at 00 and represents `θ` at 11. -/
theorem isBoundary_iff_exists_homotopy_int (σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k) {θ : mk (F.app _ (nerveEquiv.symm (.int j k hjk))) ⟶
      (mapHomotopyCategory (suspension σ)).obj (mk (F.app _ (nerveEquiv.symm (.int i j hij))))} :
    IsBoundary σ F (i := ⟨i⟩) (j := ⟨j⟩) (k := ⟨k⟩) hij hjk θ ↔
      ∃ N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C,
        SSet.ι₀ ≫ N = squareIsoNerve.hom ≫
          nerveMap (OrderedPairs.intCorners hij hjk).monotone.functor ≫ F ∧
        SSet.ι₁ ≫ N = (SSet.functionSpaceVertexEquiv _ C).symm
          (σ.app _ (F.app _ (nerveEquiv.symm (.int i j hij)))) ∧
        lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N =
          SSet.const (F.app _ (nerveEquiv.symm (.int i j hij))) ∧
        Represents (lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N) θ := by
  rw [squareIsoNerve_hom_comp_intCorners]
  have key := hasSquareMap_iff_exists_homotopy_represents
    (σ := cornerSquare F (i := ⟨i⟩) (j := ⟨j⟩) (k := ⟨k⟩) hij hjk)
    (τ := (SSet.functionSpaceVertexEquiv _ C).symm
      (σ.app _ (F.app _ (nerveEquiv.symm (.int i j hij)))))
    (X := F.app _ (nerveEquiv.symm (.int i j hij))) (θ := θ)
  rwa [Equiv.apply_symm_apply] at key

end GappedObjects

end HigherAlgebra
