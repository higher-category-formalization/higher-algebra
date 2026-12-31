module

public import HASpec.Ch02.S04.S01.I001
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HABook

private abbrev fiberPoint (n : ℕ) :
    (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  SSet.const (ComposableArrows.mk₀ (FinitePointed.obj n))

private abbrev fold (M : FinitePointed.{u}) : M ⟶ FinitePointed.obj 1 :=
  ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩

private theorem fold_active (M : FinitePointed.{u}) :
    (fold M).toFun ⁻¹' {none} = {none} := by
  ext x
  cases x <;> simp

private abbrev atVertex {A X : SSet.{u}} (H : A ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  lift (SSet.const a) (𝟙 _) ≫ H

private theorem source_atVertex {A X : SSet.{u}} (H : A ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) :
    stdSimplex.δ 1 ≫ atVertex H a = SSet.const a ≫ ι₀ ≫ H := by
  simp only [atVertex, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, ι₀_fst, Category.comp_id, SSet.comp_const]
  · simp only [Category.assoc, lift_snd, Category.comp_id, ι₀_snd, SSet.comp_const,
      stdSimplex.δ_one_eq_const]

private theorem target_atVertex {A X : SSet.{u}} (H : A ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) :
    stdSimplex.δ 0 ≫ atVertex H a = SSet.const a ≫ ι₁ ≫ H := by
  simp only [atVertex, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, ι₁_fst, Category.comp_id, SSet.comp_const]
  · simp only [Category.assoc, lift_snd, Category.comp_id, ι₁_snd, SSet.comp_const,
      stdSimplex.δ_zero_eq_const]

private theorem atVertex_over {A X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {M N : FinitePointed.{u}} {f : M ⟶ N} {H : A ⊗ Δ[1] ⟶ X}
    (h : H ≫ p = snd _ _ ≫ nerveEdge f) (a : A _⦋0⦌) :
    atVertex H a ≫ p = nerveEdge f := by
  simp [atVertex, Category.assoc, h]

private theorem transportSource_over {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {n : ℕ} {f : FinitePointed.obj.{u} n ⟶ FinitePointed.obj 1} {b : (Δ[1] : SSet.{u}) ⟶ X}
    (h : b ≫ p = nerveEdge f) :
    p.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ b)) =
      ComposableArrows.mk₀ (FinitePointed.obj n) := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, h, stdSimplex.yonedaEquiv_δ_comp,
    show SSet.yonedaEquiv (nerveEdge f) = (ComposableArrows.mk₁ f :
      FinitePointed.nerve.{u} _⦋1⦌) from Equiv.apply_symm_apply _ _]
  exact ComposableArrows.ext₀ rfl

private theorem final_image_of_equivalence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : categoricalEquivalences F) (e : C _⦋0⦌) :
    IsFinal C e ↔ IsFinal D (F.app (op ⦋0⦌) e) := by
  rw [isFinal_iff_isProductDiagram_emptyProductCone,
    isFinal_iff_isProductDiagram_emptyProductCone, ← emptyProductCone_comp]
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences hF _).symm

private theorem unit_isFinal {X D : SSet.{u}} [D.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} [InnerFibration p] (π : X ⟶ D)
    (hπ : categoricalEquivalences (pullback.fst p (fiberPoint 1) ≫ π))
    (e : (Δ[0] : SSet.{u}) ⟶ pullback p (fiberPoint 1))
    (H : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hOver : H ≫ p = snd _ _ ≫ nerveEdge (fold (FinitePointed.obj 0)))
    (hCocart : ∀ a : (Δ[0] : SSet.{u}) _⦋0⦌, IsCocartesianEdge p (atVertex H a))
    (hTarget : ι₁ ≫ H = e ≫ pullback.fst p (fiberPoint 1))
    (hActive : ∀ b : (Δ[1] : SSet.{u}) ⟶ X,
      b ≫ p = nerveEdge (fold (FinitePointed.obj 0)) → IsCocartesianEdge p b →
        IsEquivalenceEdge (b ≫ π))
    (hLax : ∀ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      ∃ g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin 0)))) ⟶ D,
        simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin 0)))) ≫ g =
          SSet.const (π.app (op ⦋0⦌) x) ∧ IsProductDiagram g) :
    IsFinal (pullback p (fiberPoint 1)) (SSet.yonedaEquiv e) := by
  let a : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  let b := atVertex H a
  let x := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ b)
  obtain ⟨g, hg, hProduct⟩ := hLax x (transportSource_over (atVertex_over hOver a))
  have hEmpty : Limits.IsInitial (nerve (Discrete (ULift.{u} (Fin 0)))) := by
    apply Nonempty.some
    apply nonempty_isInitial_iff_isEmpty.mpr
    exact ⟨fun v ↦ (v.obj 0).as.down.elim0⟩
  have hx : IsFinal D (π.app (op ⦋0⦌) x) := by
    simpa only [hg, SSet.yonedaEquiv_const] using
      (isLimitDiagram_iff_isFinal_of_isInitial hEmpty g).mp hProduct
  let F := pullback.fst p (fiberPoint 1) ≫ π
  let : (pullback p (fiberPoint 1)).Quasicategory :=
    HigherAlgebra.Quasicategory.quasicategory_strictFiber (p := p)
      (ComposableArrows.mk₀ (FinitePointed.obj 1))
  apply (final_image_of_equivalence hπ (SSet.yonedaEquiv e)).mpr
  let k := Edge.mk' (SSet.yonedaEquiv (b ≫ π))
  have hk : IsIso (HomotopyCategory.homMk k) := hActive b (atVertex_over hOver a) (hCocart a)
  have hs : D.δ 1 (SSet.yonedaEquiv (b ≫ π)) = π.app (op ⦋0⦌) x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
  have ht : D.δ 0 (SSet.yonedaEquiv (b ≫ π)) = F.app (op ⦋0⦌) (SSet.yonedaEquiv e) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, target_atVertex, Category.assoc,
      hTarget, show (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, Category.assoc]
    exact SSet.yonedaEquiv_comp e F
  have hf := isFinal_of_iso (asIso (HomotopyCategory.homMk k)) (hs.symm ▸ hx)
  exact ht ▸ hf

end HABook
