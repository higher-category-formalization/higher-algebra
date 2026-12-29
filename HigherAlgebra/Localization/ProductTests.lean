module

public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
-- Unfold the component of the unit to identify the sides of its naturality square.
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
-- Reuse the existing identification of the arrows inverted by a localization.
import all HigherAlgebra.Localization.CocartesianFibration
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Testing inversion of families of edges

A functor on a finite product inverts a family of local equivalences if it
does so one variable at a time. For a product of any size it also suffices
to test families of localization morphisms, by naturality of the units.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {J : Type u} {C : J → SSet.{u}} {D : SSet.{u}} [D.Quasicategory]

/-- A localization inverts exactly the arrows inverted by its local objects. -/
theorem isEquivalenceEdge_iff_invertedBy_essentialImage {L : D ⟶ D}
    (hL : IsLocalizationEndofunctor L) (g : (Δ[1] : SSet.{u}) ⟶ D) :
    IsEquivalenceEdge (g ≫ L) ↔ g ∈ arrowsInvertedBy (essentialImageProperty L) :=
  isEquivalenceEdge_comp_iff hL g

private theorem mapEquiv {A : SSet.{u}} {g : (Δ[1] : SSet.{u}) ⟶ A}
    (h : IsEquivalenceEdge g) (F : A ⟶ D) : IsEquivalenceEdge (g ≫ F) := by
  let e := Edge.mk' (SSet.yonedaEquiv g)
  have : IsIso (HomotopyCategory.homMk e) := h
  exact isIso_homMk_of_edge_eq (e.map F) (Edge.mk' (SSet.yonedaEquiv (g ≫ F)))
    (SSet.yonedaEquiv_comp g F).symm ((mapHomotopyCategory F).map_isIso (HomotopyCategory.homMk e))

private theorem triangle (s : (Δ[2] : SSet.{u}) ⟶ D) :
    (IsEquivalenceEdge (stdSimplex.δ 2 ≫ s) → IsEquivalenceEdge (stdSimplex.δ 0 ≫ s) →
      IsEquivalenceEdge (stdSimplex.δ 1 ≫ s)) ∧
    (IsEquivalenceEdge (stdSimplex.δ 0 ≫ s) → IsEquivalenceEdge (stdSimplex.δ 1 ≫ s) →
      IsEquivalenceEdge (stdSimplex.δ 2 ≫ s)) := by
  have h := isSEquivalence_twoOfThree ∅ s
  simp only [isSEquivalence_empty_iff] at h
  exact ⟨h.1, h.2.2⟩

private theorem diagonalEquiv (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D)
    (a : IsEquivalenceEdge (ι₀ ≫ s)) (b : IsEquivalenceEdge (leftCylinderEndpoint 1 Δ[1] ≫ s)) :
    IsEquivalenceEdge (diagonal ≫ s) := by
  have h := (triangle (triangle10 ≫ s)).1
  simp only [← Category.assoc, δ₂_triangle10, δ₀_triangle10, δ₁_triangle10] at h
  exact h a b

private theorem topEquiv (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D)
    (a : IsEquivalenceEdge (leftCylinderEndpoint 0 Δ[1] ≫ s)) (b : IsEquivalenceEdge (ι₁ ≫ s))
    (c : IsEquivalenceEdge (leftCylinderEndpoint 1 Δ[1] ≫ s)) : IsEquivalenceEdge (ι₀ ≫ s) := by
  have h := (triangle (triangle01 ≫ s)).1
  have k := (triangle (triangle10 ≫ s)).2
  simp only [← Category.assoc, δ₂_triangle01, δ₀_triangle01, δ₁_triangle01, δ₂_triangle10,
    δ₀_triangle10, δ₁_triangle10] at h k
  exact k c (h a b)

private theorem lift_comp_piLift {A B : SSet.{u}} (f : A ⟶ B) (g : ∀ i, B ⟶ C i) :
    f ≫ Pi.lift g = Pi.lift fun i => f ≫ g i :=
  Pi.hom_ext _ _ fun i => by rw [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π]

/-- For a finite family it is enough to change one input at a time. The
endofunctors here need not be localizations. -/
theorem invertsFamilies_iff_oneVariable [∀ i, (C i).Quasicategory] [Finite J]
    (L : ∀ i, C i ⟶ C i) (F : (∏ᶜ C) ⟶ D) :
    (∀ g : ∀ i, (Δ[1] : SSet.{u}) ⟶ C i, (∀ i, IsEquivalenceEdge (g i ≫ L i)) →
      IsEquivalenceEdge (Pi.lift g ≫ F)) ↔
    ∀ j (g : ∀ i, (Δ[1] : SSet.{u}) ⟶ C i),
      (∀ i, i ≠ j → ∃ c, g i = SSet.const c) →
      IsEquivalenceEdge (g j ≫ L j) → IsEquivalenceEdge (Pi.lift g ≫ F) := by
  classical
  constructor
  · intro h j g hc hj
    apply h
    intro i
    by_cases e : i = j
    · exact e.symm ▸ hj
    obtain ⟨c, he⟩ := hc i e
    rw [he, SSet.const_comp]
    exact isEquivalenceEdge_const _
  · intro h g hg
    let := Fintype.ofFinite J
    suffices ∀ s : Finset J, ∀ a : ∀ i, (Δ[1] : SSet.{u}) ⟶ C i,
        (∀ i ∈ s, a i = g i) → (∀ i ∉ s, ∃ c, a i = SSet.const c) →
          IsEquivalenceEdge (Pi.lift a ≫ F) from
      this Finset.univ g (fun _ _ => rfl) (by simp)
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a _ ha
      choose c hc using fun i => ha i (Finset.notMem_empty i)
      have e : Pi.lift a =
          SSet.const ((Pi.lift a).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
        apply Pi.hom_ext
        intro i
        rw [Limits.Pi.lift_comp_π, SSet.const_comp]
        change a i = SSet.const (((Pi.lift a ≫ Pi.π C i).app _) _)
        rw [Limits.Pi.lift_comp_π, hc]
        simp
      rw [e, SSet.const_comp]
      exact isEquivalenceEdge_const _
    | @insert j s hj ih =>
      intro a ha hc
      -- The horizontal side changes the old inputs, the vertical one the new input.
      let t : ∀ i, (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C i :=
        fun i => if i = j then snd _ _ ≫ a i else fst _ _ ≫ a i
      have diag : diagonal ≫ Pi.lift t = Pi.lift a := by
        rw [lift_comp_piLift]
        congr 1
        funext i
        dsimp only [t]
        split <;> simp [diagonal]
      rw [← diag, Category.assoc]
      apply diagonalEquiv
      · rw [← Category.assoc, lift_comp_piLift]
        apply ih
        · intro i hi
          have ne : i ≠ j := by rintro rfl; exact hj hi
          simp [t, ne, ha i (Finset.mem_insert_of_mem hi)]
        · intro i hi
          by_cases e : i = j
          · simp [t, e, SSet.const_comp]
          · simpa [t, e] using hc i (by simp [e, hi])
      · rw [← Category.assoc, lift_comp_piLift]
        apply h j
        · intro i ne
          simp [t, ne, leftCylinderEndpoint, SSet.const_comp]
        · simpa [t, leftCylinderEndpoint, ha j (Finset.mem_insert_self _ _)] using hg j

variable [∀ i, (C i).Quasicategory]

/-- Inversion can be tested on families of localization morphisms. This test
does not require the family to be finite. -/
theorem invertsFamilies_iff_units (L : ∀ i, C i ⟶ C i)
    (hL : ∀ i, IsLocalizationEndofunctor (L i)) (F : (∏ᶜ C) ⟶ D) :
    (∀ g : ∀ i, (Δ[1] : SSet.{u}) ⟶ C i, (∀ i, IsEquivalenceEdge (g i ≫ L i)) →
      IsEquivalenceEdge (Pi.lift g ≫ F)) ↔
    ∀ g : ∀ i, (Δ[1] : SSet.{u}) ⟶ C i,
      (∀ i, IsLocalizationMorphism (essentialImageProperty (L i)) (g i)) →
        IsEquivalenceEdge (Pi.lift g ≫ F) := by
  constructor
  · intro h g hg
    exact h g fun i => (isEquivalenceEdge_comp_iff (hL i) _).mpr
      ((isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).mp (hg i)).2
  intro h g hg
  choose η hη using fun i => ((localizationUnitCriterion (L i)).out 1 3).mp (hL i)
  -- Apply the functor to the product of the naturality squares of the units.
  let t : ∀ i, (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C i := fun i => (g i ▷ Δ[1]) ≫ (η i).h
  have a : ι₀ ≫ Pi.lift t = Pi.lift g := by
    rw [lift_comp_piLift]
    congr 1
    funext i
    change g i ≫ ι₀ ≫ (η i).h = _
    rw [(η i).h₀, Category.comp_id]
  have b : ι₁ ≫ Pi.lift t = Pi.lift fun i => g i ≫ L i := by
    rw [lift_comp_piLift]
    congr 1
    funext i
    change g i ≫ ι₁ ≫ (η i).h = _
    rw [(η i).h₁]
  have side (j : Fin 2) : IsEquivalenceEdge (leftCylinderEndpoint j Δ[1] ≫ Pi.lift t ≫ F) := by
    rw [← Category.assoc, lift_comp_piLift]
    apply h
    intro i
    let x := (g i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)
    have e : leftCylinderEndpoint j Δ[1] ≫ (g i ▷ Δ[1]) = lift (SSet.const x) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, x, SSet.const_comp]
    unfold t
    rw [← Category.assoc, e, ← simplicialHomotopy_component_yoneda]
    exact (η i).isLocalizationMorphism_app (hη i) x
  rw [← a, Category.assoc]
  refine topEquiv _ (side 0) ?_ (side 1)
  rw [← Category.assoc, b]
  apply mapEquiv
  apply (isEquivalenceEdge_pi_iff _).mpr
  intro i
  rw [Limits.Pi.lift_comp_π]
  exact hg i

end HigherAlgebra.Localization
