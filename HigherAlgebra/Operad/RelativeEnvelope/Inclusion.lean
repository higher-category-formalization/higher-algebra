module

public import HigherAlgebra.Operad.RelativeEnvelope.Basic
import HigherAlgebra.Quasicategory.Cylinders
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange

/-!
# The inclusion of identity arrows in the relative envelope

An object of the relative envelope of `p : C ⟶ O` is an object of `C` with an active arrow of `O`
out of its image. The map `i` sends an object of `C` to the identity arrow of its image. It is a
section of the projection to `C`. Shortening an arrow to its initial part gives a natural
transformation from the composite of the projection and `i` to the identity
(`exists_inclusion_homotopy`). It is constant on the image of `i` and has constant image in `C`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.FilteredDiagonalBaseChange
open GiraudDisjointness (lift_const_one_intervalMin lift_const_zero_intervalMin
  lift_intervalMin_const_one lift_intervalMin_const_zero)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.RelativeEnvelope

noncomputable section

private abbrev I : SSet.{u} := Δ[1]

private abbrev endpoint (k : Fin 2) : (I : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm k

/-- In the transpose, replace the arrow coordinate `a` by `min a t`, where `t`
is the cylinder coordinate. -/
private def resample (X : SSet.{u}) : I ⊗ (X ⊗ I) ⟶ I ⊗ X :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin) (snd _ _ ≫ fst _ _)

/-- Restrict the universal arrow homotopy `shorten (𝟙 _)` to a family of arrows `f`. -/
private def shorten {X O : SSet.{u}} (f : X ⟶ (ihom I).obj O) : X ⊗ I ⟶ (ihom I).obj O :=
  curry (resample X ≫ uncurry f)

private theorem whisker_shorten {X Y O : SSet.{u}} (g : X ⟶ Y)
    (f : Y ⟶ (ihom I).obj O) : g ▷ I ≫ shorten f = shorten (g ≫ f) := by
  apply uncurry_injective
  simp only [shorten, uncurry_natural_left, uncurry_curry]; rfl

private theorem shorten_zero {X O : SSet.{u}} (f : X ⟶ (ihom I).obj O) :
    SSet.ι₀ ≫ shorten f = (f ≫ evalAtVertex (endpoint 0) O) ≫ diagonalFunctor I O := by
  apply uncurry_injective
  calc
    uncurry (SSet.ι₀ ≫ shorten f) =
        lift (lift (fst I X) (SSet.const (endpoint 0)) ≫ intervalMin) (snd I X) ≫ uncurry f := by
      rw [uncurry_natural_left, shorten, uncurry_curry]; rfl
    _ = snd I X ≫ (f ≫ evalAtVertex (endpoint 0) O) := by
      rw [lift_intervalMin_const_zero, comp_evalAtVertex (endpoint 0) f]; rfl
    _ = uncurry ((f ≫ evalAtVertex (endpoint 0) O) ≫ diagonalFunctor I O) := by
      rw [uncurry_natural_left, diagonalFunctor, uncurry_curry]; rfl

private theorem shorten_one {X O : SSet.{u}} (f : X ⟶ (ihom I).obj O) :
    SSet.ι₁ ≫ shorten f = f := by
  apply uncurry_injective
  rw [uncurry_natural_left, shorten, uncurry_curry]
  change lift (lift (fst I X) (SSet.const (endpoint 1)) ≫ intervalMin) (snd I X) ≫
    uncurry f = uncurry f
  rw [lift_intervalMin_const_one, lift_fst_snd, Category.id_comp]

private theorem shorten_evaluations {X O : SSet.{u}} (f : X ⟶ (ihom I).obj O) :
    (shorten f ≫ evalAtVertex (endpoint 0) O = fst _ _ ≫ f ≫ evalAtVertex (endpoint 0) O) ∧
    (shorten f ≫ evalAtVertex (endpoint 1) O = lift (snd X I) (fst X I) ≫ uncurry f) := by
  have ev (k : Fin 2) : shorten f ≫ evalAtVertex (endpoint k) O =
      lift (lift (SSet.const (endpoint k)) (snd X I) ≫ intervalMin) (fst X I) ≫ uncurry f := by
    rw [comp_evalAtVertex, shorten, uncurry_curry]; rfl
  constructor
  · rw [ev, lift_const_zero_intervalMin, comp_evalAtVertex (endpoint 0) f]; rfl
  · rw [ev, lift_const_one_intervalMin]

private theorem shorten_constant {X O : SSet.{u}} (f : X ⟶ O) :
    shorten (f ≫ diagonalFunctor I O) = fst _ _ ≫ f ≫ diagonalFunctor I O := by
  apply uncurry_injective
  simp only [shorten, diagonalFunctor, uncurry_natural_left, uncurry_curry]; rfl

/-- Include each object as its identity arrow and contract to these arrows over the source. -/
public theorem exists_inclusion_homotopy {O C : SSet.{u}}
    (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O) :
    ∃ (i : C ⟶ obj r p) (H : SSet.Homotopy (source r p ≫ i) (𝟙 (obj r p))),
      i ≫ source r p = 𝟙 C ∧
      i ≫ arrows r p ≫ (activeArrows r).ι = p ≫ curry (snd (Δ[1] : SSet.{u}) O) ∧
      i ≫ proj r p = p ∧
      H.h ≫ source r p = fst _ _ ≫ source r p ∧
      i ▷ (Δ[1] : SSet.{u}) ≫ H.h = fst _ _ ≫ i := by
  let P : ((ihom I).obj O).HomotopyCategory → Prop := fun x ↦
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      (functionSpaceVertexEquiv I O).symm (HomotopyCategory.objEquiv x) ≫ r =
        nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}
  let A : SSet.{u} := activeArrows r
  let j : A ⟶ (ihom I).obj O := (activeArrows r).ι
  let s : A ⟶ O := j ≫ evalAtVertex (endpoint 0) O
  have hδv (x : O _⦋0⦌) : P (HomotopyCategory.mk ((diagonalFunctor I O).app (op ⦋0⦌) x)) := by
    have hx :=
      (functorSimplicialSetVertexEquiv I O).eq_symm_apply.mpr (diagonalFunctor_vertex I O x)
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hx
    change ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      (functionSpaceVertexEquiv I O).symm ((diagonalFunctor I O).app (op ⦋0⦌) x) ≫ r =
        nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}
    rw [hx, Equiv.symm_apply_apply, SSet.const_comp]
    obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective (r.app (op ⦋0⦌) x)
    refine ⟨M, M, 𝟙 M, ?_, rfl⟩
    rw [hM]
    exact (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq M).symm).symm
  let D : O ⟶ A :=
    Subcomplex.lift (diagonalFunctor I O) (range_le_fullSubcategory_of_vertices P _ hδv)
  have hD : D ≫ j = diagonalFunctor I O := rfl
  have hDs : D ≫ s = 𝟙 O := by
    change (D ≫ j) ≫ evalAtVertex (endpoint 0) O = 𝟙 O
    rw [hD, diagonalFunctor_comp_evalAtVertex]
  -- A vertex of the active-arrow cylinder is at time zero or one.
  have hAv (z : (A ⊗ I) _⦋0⦌) : P (HomotopyCategory.mk ((shorten j).app (op ⦋0⦌) z)) := by
    refine HigherAlgebra.Quasicategory.forall_vertex_cylinder
      (p := fun w ↦ P (HomotopyCategory.mk ((shorten j).app (op ⦋0⦌) w)))
      (fun x ↦ ?_) (fun x ↦ ?_) z
    · change P (HomotopyCategory.mk ((SSet.ι₀ ≫ shorten j).app (op ⦋0⦌) x))
      rw [shorten_zero]
      exact hδv (s.app (op ⦋0⦌) x)
    · change P (HomotopyCategory.mk ((SSet.ι₁ ≫ shorten j).app (op ⦋0⦌) x))
      rw [shorten_one]
      have hx : j.app (op ⦋0⦌) x ∈ (fullSubcategory ((ihom I).obj O) P).obj (op ⦋0⦌) := x.property
      rw [mem_fullSubcategory_obj] at hx
      simpa using hx (𝟙 _)
  let J : A ⊗ I ⟶ A :=
    Subcomplex.lift (shorten j) (range_le_fullSubcategory_of_vertices P _ hAv)
  have hJ : J ≫ j = shorten j := rfl
  let : Mono j := inferInstanceAs (Mono (activeArrows r).ι)
  have hJ₀ : SSet.ι₀ ≫ J = s ≫ D := by
    apply (cancel_mono j).mp
    simpa only [Category.assoc, hJ, hD, s] using shorten_zero j
  have hJ₁ : SSet.ι₁ ≫ J = 𝟙 A := by
    apply (cancel_mono j).mp
    simpa only [Category.assoc, hJ, Category.id_comp] using shorten_one j
  have hJs : J ≫ s = fst _ _ ≫ s := by
    change (J ≫ j) ≫ evalAtVertex (endpoint 0) O = _
    rw [hJ]
    exact (shorten_evaluations j).1
  have hJD : D ▷ I ≫ J = fst _ _ ≫ D := by
    apply (cancel_mono j).mp
    simp only [Category.assoc, hJ, hD, whisker_shorten]
    simpa only [Category.id_comp] using shorten_constant (𝟙 O)
  -- Lift the active-arrow homotopy while keeping the chosen source in C.
  let a := source r p
  let b := arrows r p
  have hab : a ≫ p = b ≫ s := pullback.condition
  let i : C ⟶ obj r p := pullback.lift (𝟙 C) (p ≫ D) (by
    change 𝟙 C ≫ p = (p ≫ D) ≫ s
    rw [Category.id_comp, Category.assoc, hDs, Category.comp_id])
  have hi₀ : i ≫ a = 𝟙 C := pullback.lift_fst _ _ _
  have hi₁ : i ≫ b = p ≫ D := pullback.lift_snd _ _ _
  let F : obj r p ⊗ I ⟶ obj r p := pullback.lift (fst _ _ ≫ a) (b ▷ I ≫ J) (by
    change (fst _ _ ≫ a) ≫ p = (b ▷ I ≫ J) ≫ s
    rw [Category.assoc, hab, Category.assoc, hJs, whiskerRight_fst_assoc])
  have hFa : F ≫ a = fst _ _ ≫ a := pullback.lift_fst _ _ _
  have hFb : F ≫ b = b ▷ I ≫ J := pullback.lift_snd _ _ _
  have hF₀ : SSet.ι₀ ≫ F = a ≫ i := by
    apply pullback.hom_ext
    · change (SSet.ι₀ ≫ F) ≫ a = (a ≫ i) ≫ a
      simp only [Category.assoc, hFa, hi₀, Category.comp_id, ι₀_fst_assoc]
    · change (SSet.ι₀ ≫ F) ≫ b = (a ≫ i) ≫ b
      simp only [Category.assoc, hFb, hi₁]
      change b ≫ SSet.ι₀ ≫ J = a ≫ p ≫ D
      rw [hJ₀, ← Category.assoc b, ← hab, Category.assoc]
  have hF₁ : SSet.ι₁ ≫ F = 𝟙 (obj r p) := by
    apply pullback.hom_ext
    · change (SSet.ι₁ ≫ F) ≫ a = 𝟙 _ ≫ a
      simp only [Category.assoc, hFa, Category.id_comp]; rfl
    · change (SSet.ι₁ ≫ F) ≫ b = 𝟙 _ ≫ b
      simp only [Category.assoc, hFb, Category.id_comp]
      change b ≫ SSet.ι₁ ≫ J = b
      rw [hJ₁, Category.comp_id]
  have hFi : i ▷ I ≫ F = fst _ _ ≫ i := by
    apply pullback.hom_ext
    · change (i ▷ I ≫ F) ≫ a = (fst _ _ ≫ i) ≫ a
      simp only [Category.assoc, hFa, hi₀, Category.comp_id, whiskerRight_fst_assoc]
    · change (i ▷ I ≫ F) ≫ b = (fst _ _ ≫ i) ≫ b
      simp only [Category.assoc, hFb, hi₁]
      rw [← Category.assoc (i ▷ I), ← comp_whiskerRight, hi₁, comp_whiskerRight,
        Category.assoc, hJD]; rfl
  let H : SSet.Homotopy (a ≫ i) (𝟙 (obj r p)) :=
    HigherAlgebra.Quasicategory.homotopyOfCylinder F hF₀ hF₁
  refine ⟨i, H, hi₀, ?_, ?_, hFa, hFi⟩
  · change (i ≫ b) ≫ j = _
    rw [hi₁, Category.assoc, hD]; rfl
  · change ((i ≫ b) ≫ j) ≫ evalAtVertex (endpoint 1) O = p
    rw [hi₁, Category.assoc p D j, hD, Category.assoc, diagonalFunctor_comp_evalAtVertex,
      Category.comp_id]

end

end HigherAlgebra.Operad.RelativeEnvelope
