module

public import HigherAlgebra.SimplicialSet.RightMappingSpace
public import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# The simplices of the overcategory of a vertex

Let `y` be a vertex of a simplicial set `D`. An `n`-simplex of the overcategory of `y` is a map from
the join of `Δ[n]` and a point to `D`. This join is `Δ[n + 1]`, so the simplex gives an
`(n + 1)`-simplex of `D`. We show that the `n`-simplices of the overcategory are the same as the
`(n + 1)`-simplices of `D` with last vertex `y`. The projection to `D` is the face opposite to the
last vertex, and a monotone map acts by its extension that preserves the last vertex.
-/

@[expose] public section

open CategoryTheory LeanFormalizations.Quasicategories Opposite
open HigherAlgebra.RightMappingSpace (extendLast extendLast_castSucc extendLast_last)
open scoped Simplicial

universe u

namespace HigherAlgebra.Overcategory

variable {D : SSet.{u}} {y : D _⦋0⦌} {n : ℕ}

/-- The `(n + 1)`-simplex of `D` that belongs to an `n`-simplex of the overcategory of `y`. -/
noncomputable def toSimplex
    (s : (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) _⦋n⦌) : D _⦋n + 1⦌ :=
  SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ (leftJoinExtensionsSimplexEquiv _ ⦋n⦌ s).val)

private theorem inl_eq (n : ℕ) :
    AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌ = SimplexCategory.δ (Fin.last (n + 1)) := by
  ext i : 3
  rw [AugmentedSimplexCategory.inl'_eval]
  exact (Fin.succAbove_last_apply i).symm

private theorem inr_eq (n : ℕ) : AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌ =
    SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)) := by
  ext i : 3
  rw [AugmentedSimplexCategory.inr'_eval]
  fin_cases i
  rfl

/-- A simplex of the overcategory is determined by the simplex of `D`. -/
theorem toSimplex_injective : Function.Injective (toSimplex (y := y) (n := n)) := fun _ _ h =>
  (leftJoinExtensionsSimplexEquiv _ ⦋n⦌).injective
    (Subtype.ext ((cancel_epi _).1 (SSet.yonedaEquiv.injective h)))

/-- The simplices of `D` that come from the overcategory of `y` are those with last vertex `y`. -/
theorem exists_toSimplex_eq_iff (t : D _⦋n + 1⦌) :
    (∃ s : (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) _⦋n⦌, toSimplex s = t) ↔
      D.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op t = y := by
  have hr : simplicialJoinInr Δ[n] Δ[0] ≫ (simplicialJoinStdIso n 0).hom ≫
      SSet.yonedaEquiv.symm t = SSet.yonedaEquiv.symm
        (D.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op t) := by
    rw [← Category.assoc, simplicialJoinStdIso_inr, inr_eq]
    apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality]
    simp only [Equiv.apply_symm_apply]
  have key : simplicialJoinInr Δ[n] Δ[0] ≫ (simplicialJoinStdIso n 0).hom ≫
        SSet.yonedaEquiv.symm t = SSet.const y ↔
      D.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op t = y := by
    rw [hr, Equiv.symm_apply_eq, SSet.yonedaEquiv_const]
  rw [← key]
  constructor
  · rintro ⟨s, rfl⟩
    simp only [toSimplex, Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]
    exact (leftJoinExtensionsSimplexEquiv _ ⦋n⦌ s).property
  · intro h
    refine ⟨(leftJoinExtensionsSimplexEquiv _ ⦋n⦌).symm ⟨_, h⟩, ?_⟩
    simp [toSimplex]

/-- The projection to `D` is the face opposite to the last vertex. -/
theorem δ_last_toSimplex
    (s : (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) _⦋n⦌) :
    D.δ (Fin.last (n + 1)) (toSimplex s) =
      (leftJoinExtensionsProjection (SSet.const y)).app (op ⦋n⦌) s := by
  change D.map (SimplexCategory.δ (Fin.last (n + 1))).op (SSet.yonedaEquiv _) =
    SSet.yonedaEquiv (simplicialJoinInl Δ[n] Δ[0] ≫ (leftJoinExtensionsSimplexEquiv _ ⦋n⦌ s).val)
  rw [SSet.yonedaEquiv_naturality, ← inl_eq, ← simplicialJoinStdIso_inl, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- A map `α` acts on the simplices of the overcategory by its extension `extendLast α`. -/
theorem toSimplex_map {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (s : (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) _⦋n⦌) :
    toSimplex ((leftJoinExtensions (SSet.const y)).map α.op s) =
      D.map (SimplexCategory.mkHom (extendLast α.toOrderHom)).op (toSimplex s) := by
  let β : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.mkHom (extendLast α.toOrderHom)
  have hβ : β = AugmentedSimplexCategory.tensorHomOf α (𝟙 ⦋0⦌) := by
    apply AugmentedSimplexCategory.tensorObj_hom_ext (x := .of ⦋m⦌) (y := .of ⦋0⦌)
      (z := .of ⦋n + 1⦌)
    · refine Eq.trans ?_ (AugmentedSimplexCategory.inl_comp_tensorHom (x₁ := .of ⦋m⦌)
        (y₁ := .of ⦋n⦌) (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) α (𝟙 ⦋0⦌)).symm
      change AugmentedSimplexCategory.inl' ⦋m⦌ ⦋0⦌ ≫ β = α ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌
      rw [inl_eq, inl_eq]
      ext i : 3
      change extendLast α.toOrderHom ((Fin.last (m + 1)).succAbove i) =
        (Fin.last (n + 1)).succAbove (α.toOrderHom i)
      rw [Fin.succAbove_last_apply, Fin.succAbove_last_apply, extendLast_castSucc]
    · refine Eq.trans ?_ (AugmentedSimplexCategory.inr_comp_tensorHom (x₁ := .of ⦋m⦌)
        (y₁ := .of ⦋n⦌) (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) α (𝟙 ⦋0⦌)).symm
      change AugmentedSimplexCategory.inr' ⦋m⦌ ⦋0⦌ ≫ β =
        𝟙 _ ≫ AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌
      rw [inr_eq, inr_eq]
      ext i : 3
      exact extendLast_last α.toOrderHom
  have h := simplicialJoinStdIso_naturality.{u} α (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id, ← hβ] at h
  have h' : (simplicialJoinStdIso m 0).inv ≫ simplicialJoinBifunctor.map
      (Prod.mkHom (SSet.stdSimplex.map α) (𝟙 (Δ[0] : SSet.{u}))) =
      SSet.stdSimplex.map β ≫ (simplicialJoinStdIso n 0).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h
  change _ = D.map β.op (toSimplex s)
  rw [toSimplex, toSimplex, SSet.yonedaEquiv_naturality]
  exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ _) h').trans (Category.assoc _ _ _)))

/-- The identity of `y` belongs to the degenerate edge at `y`. -/
theorem toSimplex_pointOvercategoryIdentity (y : D _⦋0⦌) :
    toSimplex (pointOvercategoryIdentity y) = D.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y := by
  have h : (leftJoinExtensionsSimplexEquiv _ ⦋0⦌ (pointOvercategoryIdentity y)).val =
      SSet.const y := pointOvercategoryIdentity_right y
  rw [toSimplex, h, SSet.comp_const]
  exact congrArg (fun α : ⦋1⦌ ⟶ ⦋0⦌ ↦ D.map α.op y) (SimplexCategory.isTerminalZero.hom_ext _ _)

end HigherAlgebra.Overcategory
