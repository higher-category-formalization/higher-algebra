module

public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
-- The projection `interval_projection` from the product with the marked interval is private there.
import all HigherAlgebra.ModelCategory.RelativeNerveComparison

/-!
# Homotopy equivalences of marked simplicial sets

Let `X` and `Y` be marked simplicial sets. A homotopy `h : X × Δ[1] ⟶ Y` is marked if it sends every
pair of a marked edge of `X` and an arbitrary edge of `Δ[1]` to a marked edge of `Y`. Then `h` is a
map from the product of `X` with the interval in which all edges are marked. The projection from
this product to `X` is a weak equivalence. So the two ends of `h` agree after localization at the
weak equivalences (`map_eq_of_markedHomotopy`), and maps that are inverse to each other up to marked
homotopies are weak equivalences (`absoluteCartesianEquivalences_of_markedHomotopy`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherToposTheory HomotopicalAlgebra
open MonoidalCategory SSet
open HigherToposTheory.MarkedCartesianExcellentModel
open HigherToposTheory.MarkedSSet (absoluteCartesianEquivalences)
open scoped Simplicial

universe u v w

namespace HigherAlgebra

variable {X Y : MarkedSSet.{u}}

/-- A functor that inverts the weak equivalences of marked simplicial sets sends the two ends of a
marked homotopy to the same morphism. -/
theorem map_eq_of_markedHomotopy {T : Type v} [Category.{w} T] (L : MarkedSSet.{u} ⥤ T)
    (hL : absoluteCartesianEquivalences.IsInvertedBy L) {f g : X ⟶ Y}
    (h : X.obj ⊗ Δ[1] ⟶ Y.obj) (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom)
    (hm : ∀ a ∈ X.marked, ∀ t : (Δ[1] : SSet.{u}) ⟶ Δ[1], lift a t ≫ h ∈ Y.marked) :
    L.map f = L.map g := by
  let I := MarkedSSet.sharp.obj (Δ[1] : SSet.{u})
  let c : X ⊗ I ⟶ Y := ⟨h, fun {e} he ↦ by
    rw [← lift_comp_fst_snd e]
    exact hm _ he.1 _⟩
  have key (s : X.obj ⟶ X.obj ⊗ Δ[1]) (hs : s ≫ fst _ _ = 𝟙 _) :
      ∃ l : X ⟶ X ⊗ I, l.hom = s ∧ l ≫ fst X I = 𝟙 X :=
    ⟨⟨s, fun {e} he ↦ ⟨by
      change (e ≫ s) ≫ fst X.obj Δ[1] ∈ X.marked
      rwa [Category.assoc, hs, Category.comp_id], trivial⟩⟩, rfl, MarkedSSet.hom_ext hs⟩
  obtain ⟨l, hl, hl'⟩ := key ι₀ (ι₀_fst _)
  obtain ⟨r, hr, hr'⟩ := key ι₁ (ι₁_fst _)
  have := hL _ (ModelCategory.interval_projection X)
  have hlr : L.map l = L.map r := by
    rw [← cancel_mono (L.map (fst X I)), ← L.map_comp, ← L.map_comp, hl', hr']
  have hl : l ≫ c = f := MarkedSSet.hom_ext ((congrArg (· ≫ h) hl).trans h₀)
  have hr : r ≫ c = g := MarkedSSet.hom_ext ((congrArg (· ≫ h) hr).trans h₁)
  rw [← hl, ← hr, L.map_comp, L.map_comp, hlr]

/-- **Homotopy equivalences.** If `f ≫ g` and `g ≫ f` are connected to the identities by marked
homotopies, then `f` is a weak equivalence of marked simplicial sets. -/
theorem absoluteCartesianEquivalences_of_markedHomotopy (f : X ⟶ Y) (g : Y ⟶ X)
    (h : X.obj ⊗ Δ[1] ⟶ X.obj) (h₀ : ι₀ ≫ h = 𝟙 _) (h₁ : ι₁ ≫ h = f.hom ≫ g.hom)
    (hm : ∀ a ∈ X.marked, ∀ t : (Δ[1] : SSet.{u}) ⟶ Δ[1], lift a t ≫ h ∈ X.marked)
    (k : Y.obj ⊗ Δ[1] ⟶ Y.obj) (k₀ : ι₀ ≫ k = 𝟙 _) (k₁ : ι₁ ≫ k = g.hom ≫ f.hom)
    (km : ∀ a ∈ Y.marked, ∀ t : (Δ[1] : SSet.{u}) ⟶ Δ[1], lift a t ≫ k ∈ Y.marked) :
    absoluteCartesianEquivalences f := by
  let : ModelCategory MarkedSSet.{u} := absoluteCartesianModelCategory.{u}
  let L := (weakEquivalences MarkedSSet.{u}).Q
  have hL : absoluteCartesianEquivalences.IsInvertedBy L := by
    rw [← absoluteCartesianModelCategory_weakEquivalences]
    exact Localization.inverts _ _
  rw [← absoluteCartesianModelCategory_weakEquivalences, ← weakEquivalence_iff,
    weakEquivalence_iff_localization_isIso]
  refine ⟨⟨L.map g, ?_, ?_⟩⟩
  · rw [← L.map_comp, ← L.map_id]
    exact (map_eq_of_markedHomotopy L hL h h₀ h₁ hm).symm
  · rw [← L.map_comp, ← L.map_id]
    exact (map_eq_of_markedHomotopy L hL k k₀ k₁ km).symm

end HigherAlgebra
