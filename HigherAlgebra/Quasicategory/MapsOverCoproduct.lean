module

public import HigherAlgebra.Quasicategory.MapsOverEvaluation
import HigherAlgebra.Quasicategory.OverMappingPrecomposition

/-!
# Maps over a base from a coproduct with a point

Let `B` be the coproduct of a simplicial set `A` and a point `v`. Then a map `B ⟶ X` over `S` is a
pair of its restriction to `A` and its value at `v`, which is a vertex of the fiber of `X` over the
image of `v`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (comp_evalAtVertex overMappingSpace overMappingSpaceHomEquiv)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B S X : SSet.{u}} {j : A ⟶ B} {v : B _⦋0⦌} {b : B ⟶ S} {p : X ⟶ S}

private noncomputable def isColimitWhisker
    (h : IsColimit (BinaryCofan.mk j (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B))) (T : SSet.{u}) :
    IsColimit (BinaryCofan.mk (j ▷ T) ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ B) ▷ T)) :=
  mapIsColimitOfPreservesOfIsColimit (tensorRight T) _ _ h

private theorem lift_const_eq (T : SSet.{u}) : lift (SSet.const v) (𝟙 T) =
    lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫ (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B) ▷ T := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

/-- The maps from a coproduct of `A` and a point `v` are the pairs of a map from `A` and an object
of the fiber over the image of `v`. -/
theorem isIso_lift_restriction_evaluation
    (h : IsColimit (BinaryCofan.mk j (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B)))
    {f : overMappingSpace (Over.mk b) (Over.mk p) ⟶ overMappingSpace (Over.mk (j ≫ b)) (Over.mk p)}
    (hf : f ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint (j ≫ b)) =
      pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (pre j).app X)
    {g : overMappingSpace (Over.mk b) (Over.mk p) ⟶
      pullback p (SSet.const (b.app (op ⦋0⦌) v) : (Δ[0] : SSet.{u}) ⟶ S)}
    (hg : g ≫ pullback.fst _ _ = overEvaluation b p v) : IsIso (lift f g) := by
  have hf' {T : SSet.{u}} (s : T ⟶ overMappingSpace (Over.mk b) (Over.mk p)) :
      (overMappingSpaceHomEquiv (Over.mk (j ≫ b)) (Over.mk p) T (s ≫ f)).val =
        j ▷ T ≫ (overMappingSpaceHomEquiv (Over.mk b) (Over.mk p) T s).val := by
    rw [overMappingSpaceHomEquiv_val, overMappingSpaceHomEquiv_val, ← uncurry_pre_app]
    exact congrArg uncurry ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hf).trans
      (Category.assoc _ _ _).symm))
  have hg' {T : SSet.{u}} (s : T ⟶ overMappingSpace (Over.mk b) (Over.mk p)) :
      (s ≫ g) ≫ pullback.fst _ _ =
        lift (SSet.const v) (𝟙 T) ≫ (overMappingSpaceHomEquiv (Over.mk b) (Over.mk p) T s).val := by
    rw [overMappingSpaceHomEquiv_val, ← comp_evalAtVertex]
    exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hg).trans (Category.assoc _ _ _).symm)
  apply isIso_of_yoneda_map_bijective
  refine fun T ↦ ⟨fun s t hst ↦ ?_, fun w ↦ ?_⟩
  · have h₁ : s ≫ f = t ≫ f := by simpa using congrArg (· ≫ fst _ _) hst
    have h₂ : s ≫ g = t ≫ g := by simpa using congrArg (· ≫ snd _ _) hst
    apply (overMappingSpaceHomEquiv (Over.mk b) (Over.mk p) T).injective
    refine Subtype.ext (BinaryCofan.IsColimit.hom_ext (isColimitWhisker h T) ?_ ?_)
    · exact (hf' s).symm.trans ((congrArg (fun l ↦ (overMappingSpaceHomEquiv _ _ T l).val) h₁).trans
        (hf' t))
    · have := (hg' s).symm.trans ((congrArg (· ≫ pullback.fst _ _) h₂).trans (hg' t))
      rw [lift_const_eq, Category.assoc, Category.assoc] at this
      have i : IsIso (lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) : T ⟶ Δ[0] ⊗ T) :=
        ⟨snd _ _, by simp, CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)⟩
      exact (cancel_epi _).1 this
  · let w₁ := overMappingSpaceHomEquiv (Over.mk (j ≫ b)) (Over.mk p) T (w ≫ fst _ _)
    let w₂ := (w ≫ snd _ _) ≫ pullback.fst _ _
    obtain ⟨m, h₁, h₂⟩ := BinaryCofan.IsColimit.desc' (isColimitWhisker h T) w₁.val (snd _ _ ≫ w₂)
    have h₁' : j ▷ T ≫ m = w₁.val := h₁
    have h₂' : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B) ▷ T ≫ m = snd _ _ ≫ w₂ := h₂
    have hm : m ≫ p = fst _ _ ≫ b := by
      refine BinaryCofan.IsColimit.hom_ext (isColimitWhisker h T) ?_ ?_
      · change j ▷ T ≫ _ = j ▷ T ≫ _
        rw [← Category.assoc, h₁', CartesianMonoidalCategory.whiskerRight_fst_assoc]
        exact w₁.property
      · change (SSet.const v ▷ T) ≫ _ = (SSet.const v ▷ T) ≫ _
        rw [← Category.assoc, h₂', CartesianMonoidalCategory.whiskerRight_fst_assoc,
          SSet.const_comp, Category.assoc, Category.assoc, pullback.condition, SSet.comp_const,
          SSet.comp_const, SSet.comp_const, SSet.comp_const]
    let s := (overMappingSpaceHomEquiv (Over.mk b) (Over.mk p) T).symm ⟨m, hm⟩
    have hs : (overMappingSpaceHomEquiv (Over.mk b) (Over.mk p) T s).val = m :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    refine ⟨s, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
      apply (overMappingSpaceHomEquiv (Over.mk (j ≫ b)) (Over.mk p) T).injective
      exact Subtype.ext ((hf' s).trans ((congrArg (_ ≫ ·) hs).trans h₁'))
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
      refine pullback.hom_ext ((hg' s).trans ?_) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [hs, lift_const_eq, Category.assoc, h₂', CartesianMonoidalCategory.lift_snd_assoc,
        Category.id_comp]

end HigherAlgebra.Quasicategory
