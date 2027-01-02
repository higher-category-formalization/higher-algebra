module

public import HigherAlgebra.Quasicategories.Collage
import HigherAlgebra.Fibrations.CartesianHomotopyUniqueness
import HigherAlgebra.Quasicategories.CollageSlices

/-!
# Extending a homotopy to a collage

Let `N` be a map from the collage of `i : A ⟶ B` and `g : Z ⟶ B` to `C`, and let `f` be a homotopy
of maps `A ⟶ C` which ends at the restriction of `N`. Then `f` extends to a homotopy of maps from
the collage which ends at `N` and is constant on `Z`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B C O Z : SSet.{u}} {i : A ⟶ B} {g : Z ⟶ B}

/-- A simplex of the interval whose last vertex is the first end is constant. -/
private theorem eq_const_of_last {n : ℕ} (c : (Δ[n] : SSet.{u}) ⟶ Δ[1])
    (h : c.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)) = stdSimplex.obj₀Equiv.symm 0) :
    c = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  obtain ⟨τ, rfl⟩ := stdSimplex.map_surjective c
  have h' : τ.toOrderHom (Fin.last n) = 0 := stdSimplex.obj₀Equiv.symm.injective h
  have : τ = SimplexCategory.const _ _ 0 := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun j ↦ Fin.le_zero_iff.1 (h' ▸ τ.toOrderHom.monotone (Fin.le_last j))))
  subst this
  exact SSet.yonedaEquiv.injective rfl

/-- Let `N` be a map from a collage to `C` and `f` a homotopy over `O` of maps `A ⟶ C` which ends at
the restriction of `N`. Then `f` extends to a homotopy over `O` which ends at `N` and is constant
on the second ∞-category of the collage. -/
theorem exists_collage_homotopy [O.Quasicategory] {q : C ⟶ O} [InnerFibration q]
    (N : collage i g ⟶ C)
    (f : A ⊗ Δ[1] ⟶ C) (hf : ι₁ ≫ f = collageInl i g ≫ N)
    (hfq : f ≫ q = fst _ _ ≫ (collageInl i g ≫ N) ≫ q) :
    ∃ H : collage i g ⊗ Δ[1] ⟶ C, ι₁ ≫ H = N ∧ collageInl i g ▷ _ ≫ H = f ∧
      collageInr i g ▷ _ ≫ H = fst _ _ ≫ collageInr i g ≫ N ∧ H ≫ q = fst _ _ ≫ N ≫ q := by
  let S₁ := Subcomplex.range (collageInl i g)
  let S₂ := Subcomplex.range (collageInr i g)
  let a₁ : A ⟶ (S₁ : SSet.{u}) := Subcomplex.toRange (collageInl i g)
  let a₂ : Z ⟶ (S₂ : SSet.{u}) := Subcomplex.toRange (collageInr i g)
  let j₁ := Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)
  let j₂ := Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)
  have : IsIso a₁ := inferInstance
  have : IsIso a₂ := inferInstance
  obtain ⟨k, hk₁, hk₂⟩ := Fibrations.exists_homotopy_sup S₁ S₂ (inv a₁ ▷ _ ≫ f)
    (inv a₂ ▷ _ ≫ fst _ _ ≫ collageInr i g ≫ N) (by
      ext n ⟨⟨x, ⟨a, ha⟩, z, hz⟩, _⟩
      let c : ⦋0⦌ ⟶ n.unop := SimplexCategory.const _ _ 0
      refine (collageInl_app_ne (i := i) (g := g) (A.map c.op a) (Z.map c.op z) ?_).elim
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, ha, hz])
  replace hk₁ : (a₁ ≫ j₁) ▷ _ ≫ k = f := by
    rw [comp_whiskerRight_assoc, hk₁, ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  replace hk₂ : (a₂ ≫ j₂) ▷ _ ≫ k = fst _ _ ≫ collageInr i g ≫ N := by
    rw [comp_whiskerRight_assoc, hk₂, ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  have hk {T : SSet.{u}} {k' k'' : ((S₁ ⊔ S₂ : (collage i g).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ T}
      (h₁ : (a₁ ≫ j₁) ▷ _ ≫ k' = (a₁ ≫ j₁) ▷ _ ≫ k'')
      (h₂ : (a₂ ≫ j₂) ▷ _ ≫ k' = (a₂ ≫ j₂) ▷ _ ≫ k'') : k' = k'' := by
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, cancel_epi] at h₁ h₂
    exact Fibrations.homotopy_sup_ext h₁ h₂
  have hinl : (a₁ ≫ j₁) ≫ (S₁ ⊔ S₂).ι = collageInl i g := rfl
  have hinr : (a₂ ≫ j₂) ≫ (S₁ ⊔ S₂).ι = collageInr i g := rfl
  have key := Fibrations.exists_cartesian_homotopy (p := q) (S₁ ⊔ S₂) N k
    (fst _ _ ≫ N ≫ q) ?_ (by rw [ι₁_fst_assoc]) ?_ ?_ ?_
  · obtain ⟨H, h₁, h₂, h₃, -⟩ := key
    refine ⟨H, h₁, ?_, ?_, h₃⟩
    · rw [← hinl, comp_whiskerRight_assoc, h₂, hk₁]
    · rw [← hinr, comp_whiskerRight_assoc, h₂, hk₂, hinr]
  · have h : fst _ Δ[1] ≫ (S₁ ⊔ S₂).ι ≫ N = fst _ _ ≫ ι₁ ≫ k := by
      apply hk <;> rw [CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, ← ι₁_comp_assoc]
      · rw [hk₁, hf, ← hinl, Category.assoc _ _ N]
      · rw [hk₂, ι₁_fst_assoc, ← hinr, Category.assoc _ _ N]
    simpa only [ι₀_fst_assoc] using congrArg (ι₀ ≫ ·) h
  · apply hk
    · rw [reassoc_of% hk₁, hfq, ← comp_whiskerRight_assoc, hinl,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc]
    · rw [reassoc_of% hk₂, ← comp_whiskerRight_assoc, hinr,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
  · intro n σ hσ v hv
    obtain ⟨v, ⟨a, ha⟩ | ⟨z, hz⟩⟩ := v
    · obtain ⟨a', ha'⟩ := exists_collageInl σ (eq_const_of_last _ (by
        refine (congrArg ((collageToJoin i g ≫ joinColor A Z).app (op ⦋0⦌))
          (hv.symm.trans ha.symm)).trans ?_
        exact collageInl_color_app a))
      refine (hσ (Or.inl ⟨SSet.yonedaEquiv a', ?_⟩)).elim
      rw [← ha', SSet.yonedaEquiv_comp]
    · subst hz
      have h : lift (SSet.const (X := Δ[1]) z) (𝟙 _) ≫ (a₂ ≫ j₂) ▷ _ ≫ k =
          SSet.const ((collageInr i g ≫ N).app _ z) := by
        rw [hk₂, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
      rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp] at h
      exact (congrArg (IsCartesianEdge q) h).mpr (isPCartesianEdge_const q _)
  · intro v hv
    refine (hv ?_).elim
    obtain ⟨a, ha⟩ | ⟨z, hz⟩ := collage_vertex_cases v
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨z, hz⟩

end HigherAlgebra.Quasicategory
