module

public import HigherAlgebra.FinitePointed.InertFiberCard
public import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Semi-inert edges of an ∞-operad

Precomposing with an inert edge preserves and reflects semi-inertness. On the base, the
ordinary fibers of the second map are unchanged up to equivalence. For the coCartesian
condition we apply cancellation after each inert edge out of the target.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory Opposite SSet
open HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed

variable {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) {x y z : X _⦋0⦌}

/-- An edge is semi-inert if its projection has at most one preimage over each ordinary
element and each composite with an inert edge is inert whenever its projection is inert. -/
def IsSemiInertEdge (f : Edge x y) : Prop :=
  atMostOnePreimage (ComposableArrows.arrowEquiv (p.app (op ⦋1⦌) f.edge)).hom ∧
    ∀ {z : X _⦋0⦌} (g : Edge y z) (h : Edge x z), Edge.CompStruct f g h →
      IsInertEdge p (SSet.yonedaEquiv.symm g.edge) →
      IsInert (ComposableArrows.arrowEquiv (p.app (op ⦋1⦌) h.edge)).hom →
      IsInertEdge p (SSet.yonedaEquiv.symm h.edge)

variable {p} {f : Edge x y} {g : Edge y z} {h : Edge x z}

private theorem isInertEdge_iff_of_edgeOver {M N : FinitePointed.{u}} {α : M ⟶ N} (hf : EdgeOver p f α) :
    IsInertEdge p (SSet.yonedaEquiv.symm f.edge) ↔
      IsInert α ∧ HigherToposTheory.IsCocartesianEdge p (SSet.yonedaEquiv.symm f.edge) := by
  change p.app _ f.edge = ComposableArrows.mk₁ α at hf
  rw [isInertEdge_iff]
  constructor
  · rintro ⟨M', N', β, hβ, hβ', hc⟩
    have he : Arrow.mk β = Arrow.mk α := ComposableArrows.arrowEquiv.symm.injective
      (hβ'.symm.trans hf)
    have aux (a : Arrow FinitePointed.{u}) (ha : Arrow.mk β = a) : IsInert a.hom := ha ▸ hβ
    exact ⟨aux _ he, hc⟩
  · exact fun ⟨hi, hc⟩ ↦ ⟨_, _, α, hi, hf, hc⟩

private theorem compare_fibers {M N K : FinitePointed.{u}} {α : M ⟶ N} (hα : IsInert α)
    (β : N ⟶ K) :
    (atMostOnePreimage (α ≫ β) ↔ atMostOnePreimage β) ∧
    (IsInert (α ≫ β) ↔ IsInert β) := by
  choose s hs using fun i ↦ Nat.card_eq_one_iff_exists.mp ((isInert_iff_card_fiber α).mp hα i)
  have eq := fun k ↦ Nat.card_congr (fiberCompEquiv α s hs β k)
  simp only [atMostOnePreimage_iff_card_fiber, isInert_iff_card_fiber, eq, and_self]

variable [X.Quasicategory]

private theorem compare_composites (τ : Edge.CompStruct f g h)
    (hf : IsInertEdge p (SSet.yonedaEquiv.symm f.edge)) :
    (atMostOnePreimage (ComposableArrows.arrowEquiv (p.app (op ⦋1⦌) g.edge)).hom ↔
      atMostOnePreimage (ComposableArrows.arrowEquiv (p.app (op ⦋1⦌) h.edge)).hom) ∧
    (IsInert (ComposableArrows.arrowEquiv (p.app (op ⦋1⦌) g.edge)).hom ↔
      IsInert (ComposableArrows.arrowEquiv (p.app (op ⦋1⦌) h.edge)).hom) ∧
    (IsInertEdge p (SSet.yonedaEquiv.symm g.edge) ↔ IsInertEdge p (SSet.yonedaEquiv.symm h.edge)) := by
  let _ := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨M, N, α, hα, he, hc⟩ := isInertEdge_iff.mp hf
  obtain ⟨K, hK⟩ := nerveEquiv.symm.surjective (p.app _ z)
  obtain ⟨β, hb⟩ := exists_edgeOver g he.target hK.symm
  have hh := he.comp τ hb
  rw [isInertEdge_iff_of_edgeOver hb, isInertEdge_iff_of_edgeOver hh]
  obtain ⟨h₁, h₂⟩ := compare_fibers hα β
  rw [show p.app _ g.edge = ComposableArrows.mk₁ β from hb,
    show p.app _ h.edge = ComposableArrows.mk₁ (α ≫ β) from hh]
  exact ⟨h₁.symm, h₂.symm, and_congr h₂.symm (isCocartesianEdge_iff_of_compStruct τ hc)⟩

/-- In a commutative triangle with inert first edge, the second edge is semi-inert if and
only if the long edge is semi-inert. -/
theorem isSemiInertEdge_iff_of_compStruct (τ : Edge.CompStruct f g h)
    (hf : IsInertEdge p (SSet.yonedaEquiv.symm f.edge)) :
    IsSemiInertEdge p g ↔ IsSemiInertEdge p h := by
  -- A test on one side gives a test on the other, with the same inert postcomposition.
  -- The two chosen composites need only agree in the homotopy category.
  have reassoc {w : X _⦋0⦌} {k : Edge z w} {u : Edge y w} {v : Edge x w}
      (hu : Edge.CompStruct g k u) (hv : Edge.CompStruct h k v) :
      Nonempty (Edge.CompStruct f u v) := by
    apply nonempty_compStruct_iff.mpr
    rw [← homMk_comp_homMk hu, ← Category.assoc, homMk_comp_homMk τ, homMk_comp_homMk hv]
  refine and_congr (compare_composites τ hf).1 ⟨?_, ?_⟩
  · intro test w k v hv hk hp
    obtain ⟨u, ⟨hu⟩⟩ := exists_compStruct g k
    obtain ⟨t⟩ := reassoc hu hv
    obtain ⟨-, hbase, htotal⟩ := compare_composites t hf
    exact htotal.mp (test k u hu hk (hbase.mpr hp))
  · intro test w k u hu hk hp
    obtain ⟨v, ⟨hv⟩⟩ := exists_compStruct h k
    obtain ⟨t⟩ := reassoc hu hv
    obtain ⟨-, hbase, htotal⟩ := compare_composites t hf
    exact htotal.mpr (test k v hv hk (hbase.mp hp))

end HigherAlgebra.Operad
