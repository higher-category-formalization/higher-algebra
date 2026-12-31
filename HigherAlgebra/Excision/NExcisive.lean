module

public import HigherAlgebra.Excision.Cubes
public import HigherAlgebra.Excision.Defs
import HigherAlgebra.Quasicategory.FullSubcategoryLift

/-!
# `n`-excisive functors

A functor is excisive for `S`-cubes if it sends every strongly coCartesian `S`-cube to a Cartesian
cube (`IsCubeExcisive`). This condition becomes weaker if `S` becomes larger
(`IsCubeExcisive.of_injective`). A functor is `n`-excisive if it is excisive for cubes on a set with
`n + 1` elements (`IsNExcisive`), so an `n`-excisive functor is `m`-excisive for all `m ≥ n`.

A functor is `0`-excisive exactly when it sends all edges to equivalences
(`isNExcisive_zero_iff`), and `1`-excisive exactly when it is excisive (`isNExcisive_one_iff`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open HigherAlgebra.SimplicialSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {S S' : Type u} {C D : SSet.{u}}

/-- A functor is excisive for `S`-cubes if it sends every strongly coCartesian `S`-cube to a
Cartesian cube. -/
@[expose] def IsCubeExcisive (S : Type u) (F : C ⟶ D) : Prop :=
  ∀ X : nerve (Set S) ⟶ C, IsStronglyCocartesianCube X → IsCartesianCube (X ≫ F)

/-- A functor is `n`-excisive if it sends every strongly coCartesian cube on a set with `n + 1`
elements to a Cartesian cube. -/
@[expose] def IsNExcisive (n : ℕ) (F : C ⟶ D) : Prop :=
  IsCubeExcisive (ULift.{u} (Fin (n + 1))) F

/-- The full subcategory of `Fun(C, D)` on the `n`-excisive functors. -/
@[expose] noncomputable def nExcisiveFunctors (C D : SSet.{u}) (n : ℕ) :
    ((ihom C).obj D).Subcomplex :=
  fullSubcategory _ fun x ↦
    IsNExcisive n ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x))

/-- A map to the quasicategory of functors factors uniquely through the `n`-excisive functors
exactly when all its vertices are `n`-excisive functors. -/
theorem existsUnique_comp_nExcisiveFunctors_ι_iff {K : SSet.{u}} (n : ℕ) (g : K ⟶ (ihom C).obj D) :
    (∃! h : K ⟶ (nExcisiveFunctors C D n : SSet.{u}), h ≫ (nExcisiveFunctors C D n).ι = g) ↔
      ∀ k : K _⦋0⦌, IsNExcisive n ((functionSpaceVertexEquiv C D).symm (g.app (op ⦋0⦌) k)) :=
  Quasicategory.existsUnique_comp_fullSubcategory_ι_iff _ g

variable [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}

/-- The `n`-excisive functors form a quasicategory. -/
instance quasicategory_nExcisiveFunctors (n : ℕ) :
    (nExcisiveFunctors C D n : SSet.{u}).Quasicategory :=
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  fullSubcategory_quasicategory _

/-- If `S'` embeds in `S`, then a functor that is excisive for `S'`-cubes is excisive for
`S`-cubes. -/
theorem IsCubeExcisive.of_injective (h : IsCubeExcisive S' F) {j : S' → S}
    (hj : Function.Injective j) : IsCubeExcisive S F := fun X hX ↦
  .of_faces hj fun A hA ↦ by
    rw [← Category.assoc]
    exact h _ (hX.face hj hA)

/-- An `n`-excisive functor is `m`-excisive for all `m ≥ n`. -/
theorem IsNExcisive.of_le {n m : ℕ} (h : IsNExcisive n F) (hnm : n ≤ m) : IsNExcisive m F :=
  have hj := Fin.castLE_injective (Nat.succ_le_succ hnm)
  h.of_injective (ULift.up_injective.comp (hj.comp ULift.down_injective))

/-- For a set with one element, a functor is excisive for `S`-cubes exactly when it sends all edges
to equivalences. -/
theorem isCubeExcisive_iff_isIso [Subsingleton S] [Nonempty S] :
    IsCubeExcisive S F ↔ ∀ (x y : C _⦋0⦌) (e : SSet.Edge x y), IsIso (homMk (e.map F)) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have h (f : Δ[1] ⟶ C) : IsCartesianCube ((subsetCoordinate s ≫ f) ≫ F) ↔
      IsEquivalenceEdge (f ≫ F) := by
    rw [Category.assoc, isCartesianCube_subsetCoordinate_comp_iff]
  constructor
  · intro hF x y e
    refine isIso_homMk_of_edge_eq _ (e.map F) ?_
      ((h (SSet.yonedaEquiv.symm e.edge)).1 (hF _ (isStronglyCocartesianCube_of_subsingleton _)))
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ F) = F.app _ e.edge
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · intro hF X _
    obtain ⟨f, rfl⟩ := exists_subsetCoordinate_comp_eq s X
    exact (h f).2 (isIso_homMk_of_edge_eq ((SSet.Edge.mk' (SSet.yonedaEquiv f)).map F) _
      (SSet.yonedaEquiv_comp f F).symm (hF _ _ _))

/-- For a set with two elements, a functor is excisive for `S`-cubes exactly when it sends pushout
squares to pullback squares. -/
theorem isCubeExcisive_iff_isExcisive {a b : S} (hab : a ≠ b) (h : ∀ x, x = a ∨ x = b) :
    IsCubeExcisive S F ↔ IsExcisive F := by
  constructor
  · intro hF τ hτ
    have := hF _ ((isStronglyCocartesianCube_pairCoordinates_comp_iff hab h τ).2 hτ)
    rwa [Category.assoc, isCartesianCube_pairCoordinates_comp_iff hab h] at this
  · intro hF X hX
    obtain ⟨τ, rfl⟩ := exists_pairCoordinates_comp_eq hab h X
    rw [Category.assoc, isCartesianCube_pairCoordinates_comp_iff hab h]
    exact hF τ ((isStronglyCocartesianCube_pairCoordinates_comp_iff hab h τ).1 hX)

/-- A functor is `0`-excisive exactly when it sends all edges to equivalences. -/
theorem isNExcisive_zero_iff :
    IsNExcisive 0 F ↔ ∀ (x y : C _⦋0⦌) (e : SSet.Edge x y), IsIso (homMk (e.map F)) :=
  have : Subsingleton (ULift.{u} (Fin (0 + 1))) :=
    ⟨fun _ _ ↦ ULift.ext (Subsingleton.elim (α := Fin 1) _ _)⟩
  isCubeExcisive_iff_isIso

/-- A functor is `1`-excisive exactly when it is excisive. -/
theorem isNExcisive_one_iff : IsNExcisive 1 F ↔ IsExcisive F :=
  isCubeExcisive_iff_isExcisive (a := ⟨0⟩) (b := ⟨1⟩)
    (fun h ↦ by simpa using congrArg ULift.down h) fun ⟨x⟩ ↦ by fin_cases x <;> simp

variable (C D) in
/-- The `1`-excisive functors are the excisive functors. -/
theorem nExcisiveFunctors_one : nExcisiveFunctors C D 1 = excisiveFunctors C D :=
  congrArg (fullSubcategory _) (funext fun _ ↦ propext isNExcisive_one_iff)

end HigherAlgebra.Excision
