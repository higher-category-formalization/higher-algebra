module

public import HigherAlgebra.Fibrations.EdgeHomotopies
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Deformations into a subcomplex

Let `A` be a subcomplex of `B`. A homotopy on `B` from the identity to a map with values in `A` that
preserves `A` shows that `A ⟶ B` is a categorical equivalence, if the homotopy is constant at the
last vertex of each simplex outside `A`. The homotopy need not consist of equivalences.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.Fibrations

variable {B : SSet.{u}}

/-- Let `H` be a deformation of `B` into `A` that preserves `A`. If `H` is constant at the last
vertex of each simplex outside `A`, then each map from `A` to a quasicategory extends to `B`. -/
theorem exists_extension_of_deformation (A : B.Subcomplex) (H : B ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = 𝟙 B)
    (h₁ : Subcomplex.range (ι₁ ≫ H) ≤ A) (hA : Subcomplex.range (A.ι ▷ _ ≫ H) ≤ A)
    (hσ : ∀ (n : ℕ) (σ : Δ[n + 1] ⟶ B), SSet.yonedaEquiv σ ∉ A.obj (op ⦋n + 1⦌) →
      ∀ v, v = σ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) →
        lift (SSet.const v) (𝟙 _) ≫ H = SSet.const v)
    {Q : SSet.{u}} [Q.Quasicategory] (f : (A : SSet.{u}) ⟶ Q) : ∃ g : B ⟶ Q, A.ι ≫ g = f := by
  let r := A.lift _ h₁
  let k := A.lift _ hA
  have hT : IsTerminal (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀
  let p : Q ⟶ Δ[0] := hT.from Q
  have : InnerFibration p := (quasicategory_iff_of_isTerminal p hT).1 inferInstance
  have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  obtain ⟨G, -, hG, -⟩ := exists_cartesian_homotopy (p := p) A (r ≫ f) (k ≫ f) (hT.from _) (by
      rw [← Category.assoc, ← Category.assoc]
      congr 1) (hT.hom_ext _ _) (hT.hom_ext _ _) (fun n σ hn v hv ↦ by
      have : lift (SSet.const v) (𝟙 _) ≫ k = SSet.const v := by
        rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
          CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
        exact hσ n σ hn v.1 hv
      rw [← Category.assoc, this, SSet.const_comp]
      exact isPCartesianEdge_const p _) (fun v _ ↦
      ⟨SSet.const ((r ≫ f).app _ v), by simp, hT.hom_ext _ _,
        isPCartesianEdge_const p _⟩)
  refine ⟨ι₀ ≫ G, ?_⟩
  rw [← ι₀_comp_assoc, hG, ← Category.assoc]
  have : ι₀ ≫ k = 𝟙 _ := by
    rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, h₀, Category.comp_id,
      Category.id_comp]
  rw [this, Category.id_comp]

/-- Let `H` be a deformation of `B` into `A` that preserves `A`. If `H` is constant at the last
vertex of each simplex outside `A`, then the inclusion `A ⟶ B` is a categorical equivalence. -/
theorem categoricalEquivalences_of_deformation (A : B.Subcomplex) (H : B ⊗ Δ[1] ⟶ B)
    (h₀ : ι₀ ≫ H = 𝟙 B)
    (h₁ : Subcomplex.range (ι₁ ≫ H) ≤ A) (hA : Subcomplex.range (A.ι ▷ _ ≫ H) ≤ A)
    (hσ : ∀ (n : ℕ) (σ : Δ[n + 1] ⟶ B), SSet.yonedaEquiv σ ∉ A.obj (op ⦋n + 1⦌) →
      ∀ v, v = σ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) →
        lift (SSet.const v) (𝟙 _) ≫ H = SSet.const v) :
    categoricalEquivalences A.ι := by
  rw [categoricalEquivalences_iff_rlp_monomorphisms_pre]
  intro Q _
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  let j := (boundary.{u} m)
  let sq : (curriedTensor SSet.{u}).PushoutObjObj A.ι j.ι :=
    { pt := A.unionProd j
      inl := Subcomplex.unionProd.ι₁ A j
      inr := Subcomplex.unionProd.ι₂ A j
      isPushout := Subcomplex.unionProd.isPushout A j }
  have hι : sq.ι = (A.unionProd j).ι := sq.isPushout.hom_ext
    ((sq.inl_ι).trans (Subcomplex.unionProd.ι₁_ι A j).symm)
    ((sq.inr_ι).trans (Subcomplex.unionProd.ι₂_ι A j).symm)
  change HasLiftingProperty j.ι (Functor.PullbackObjObj.ofIsTerminal internalHom A.ι
    (terminal.from Q) terminalIsTerminal).π
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq
    (Functor.PullbackObjObj.ofIsTerminal internalHom A.ι (terminal.from Q) terminalIsTerminal), hι]
  refine ⟨fun {f _} _ ↦ ?_⟩
  let K : (B ⊗ Δ[m]) ⊗ Δ[1] ⟶ B ⊗ Δ[m] := lift (fst _ _ ▷ _ ≫ H) (fst _ _ ≫ snd _ _)
  suffices h : ∃ g : B ⊗ Δ[m] ⟶ Q, (A.unionProd j).ι ≫ g = f by
    obtain ⟨g, hg⟩ := h
    exact ⟨⟨⟨g, hg, Subsingleton.elim _ _⟩⟩⟩
  apply exists_extension_of_deformation (A.unionProd j) K
  · apply CartesianMonoidalCategory.hom_ext
    · exact congrArg (fst _ _ ≫ ·) h₀
    · rfl
  · rintro ⟨d⟩ _ ⟨⟨x, y⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (.inr (h₁ _ ⟨x, rfl⟩))
  · rintro ⟨d⟩ _ ⟨⟨⟨⟨x, y⟩, hx⟩, t⟩, rfl⟩
    obtain hy | hx := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (.inl hy)
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (.inr (hA _ ⟨⟨⟨x, hx⟩, t⟩, rfl⟩))
  · rintro n σ hn v rfl
    have hn' : SSet.yonedaEquiv (σ ≫ fst _ _) ∉ A.obj (op ⦋n + 1⦌) := fun h ↦
      hn ((Subcomplex.mem_unionProd_iff _ _ _).2 (.inr h))
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
        CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact hσ n _ hn' _ rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_fst_assoc]

end HigherAlgebra.Fibrations
