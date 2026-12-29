module

public import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Maps of ∞-operads and chosen lifts

A map over the nerve of the category of finite pointed sets is a map of ∞-operads if it sends
coCartesian lifts of inert morphisms to coCartesian lifts. We show that it is enough to check this
for one lift for each inert morphism and each object over its source (`isOperadMap_of_exists_lift`),
because two coCartesian lifts with the same source differ by an invertible edge.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert)

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
  {q : Y ⟶ FinitePointed.nerve.{u}} {F : X ⟶ Y}

/-- A map over the nerve of the category of finite pointed sets is a map of ∞-operads if each inert
morphism `f` has, for each object over its source, one coCartesian lift that `F` sends to a
coCartesian lift. -/
theorem isOperadMap_of_exists_lift (hF : F ≫ q = p)
    (h : ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), IsInert f → ∀ x : X _⦋0⦌,
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M → ∃ (y : X _⦋0⦌) (e : Edge x y),
        IsCocartesianLift p e f ∧ IsCocartesianLift q (e.map F) f) : IsOperadMap p q F := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  refine ⟨hF, fun d hd ↦ ?_⟩
  obtain ⟨x, z, d, rfl⟩ : ∃ (x z : X _⦋0⦌) (k : Edge x z), SSet.yonedaEquiv.symm k.edge = d :=
    ⟨_, _, Edge.mk' (SSet.yonedaEquiv d), SSet.yonedaEquiv.symm_apply_apply d⟩
  obtain ⟨M, N, f, hf, hd⟩ := isInertEdge_iff.1 hd
  obtain ⟨y, e, he, he'⟩ := h M N f hf x hd.1.source
  obtain ⟨k, ⟨I⟩, ⟨τ⟩, -⟩ := he.exists_invStruct hd
  have : IsIso (HomotopyCategory.homMk (k.map F)) :=
    (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.map F⟩
  rw [SSet.yonedaEquiv_symm_comp]
  refine isInertEdge_iff (e := d.map F).2 ⟨M, N, f, hf, ?_,
    (isCocartesianEdge_iff_of_compStruct (τ.map F) he'.2).1 (isCocartesianEdge_of_isIso_homMk q _)⟩
  exact Eq.trans (ConcreteCategory.congr_hom (congr_app hF (op ⦋1⦌)) d.edge) hd.1

end HigherAlgebra.Operad
