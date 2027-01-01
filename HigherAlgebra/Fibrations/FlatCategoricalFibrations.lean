module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.FlatInnerFibrations
import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen

/-!
# Base change along flat fibrations and composition of flat fibrations

Pullback along a flat categorical fibration between quasicategories preserves categorical
equivalences over the base (HA B.3.15). It follows that flat categorical fibrations are closed
under composition (HA B.3.16).
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.FlatFibration

open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

/-- Flatness over a 2-simplex `σ`, with the 2-simplex as the first factor of the pullbacks. -/
theorem isFlatOverTriangle_iff_pullbackMap {X S : SSet.{u}} (f : X ⟶ S)
    (σ : (Δ[2] : SSet.{u}) ⟶ S) :
    IsFlatOverTriangle f σ ↔ categoricalEquivalences
      (pullback.map ((horn 2 (1 : Fin 3)).ι ≫ σ) f σ f (horn 2 (1 : Fin 3)).ι (𝟙 X) (𝟙 S)
        (by simp) (by simp)) := by
  let i : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] := (horn 2 (1 : Fin 3)).ι
  let l : pullback f (i ≫ σ) ⟶ pullback f σ := pullback.lift (pullback.fst f (i ≫ σ))
    (pullback.snd f (i ≫ σ) ≫ i) (by rw [Category.assoc, pullback.condition])
  have h : pullback.map (i ≫ σ) f σ f i (𝟙 X) (𝟙 S) (by simp) (by simp) =
      (pullbackSymmetry (i ≫ σ) f).hom ≫ l ≫ (pullbackSymmetry f σ).hom := by
    apply pullback.hom_ext <;> simp [l]
  change categoricalEquivalences l ↔
    categoricalEquivalences (pullback.map (i ≫ σ) f σ f i (𝟙 X) (𝟙 S) _ _)
  rw [h, MorphismProperty.cancel_left_of_respectsIso categoricalEquivalences,
    MorphismProperty.cancel_right_of_respectsIso categoricalEquivalences]

/-- HA B.3.1. Over the identity 2-simplex, flatness is the printed criterion on the inverse image
of the middle horn. -/
theorem pullbackMap_id_iff_pullback_fst {X : SSet.{u}} (p : X ⟶ Δ[2]) :
    categoricalEquivalences (pullback.map ((horn 2 (1 : Fin 3)).ι ≫ 𝟙 Δ[2]) p (𝟙 Δ[2]) p
        (horn 2 (1 : Fin 3)).ι (𝟙 X) (𝟙 _) (by simp) (by simp)) ↔
      categoricalEquivalences (pullback.fst p (horn 2 (1 : Fin 3)).ι) :=
  (isFlatOverTriangle_iff_pullbackMap p (𝟙 _)).symm.trans
    (isFlatOverTriangle_id_iff_pullback_fst p)

/-- HA B.3.15. The map on pullbacks along a flat categorical fibration `p` that is induced by a
categorical equivalence `g : A ⟶ B` over the base is a categorical equivalence. -/
theorem categoricalEquivalences_pullbackMap_of_isFlat {C D : SSet.{u}} [D.Quasicategory]
    (p : C ⟶ D) (hp : categoricalFibrations p) (hflat : IsFlat p) {A B : SSet.{u}} (g : A ⟶ B)
    (hg : categoricalEquivalences g) (f : B ⟶ D) :
    categoricalEquivalences
      (pullback.map (g ≫ f) p f p g (𝟙 C) (𝟙 D) (by simp) (by simp)) := by
  let i : Over.mk (g ≫ f) ⟶ Over.mk f := Over.homMk g rfl
  have h : pullback.map (g ≫ f) p f p g (𝟙 C) (𝟙 D) (by simp) (by simp) =
      ((Over.pullback p).map i).left := by
    refine pullback.hom_ext (f := f) (g := p) ?_ ?_
    · exact (pullback.lift_fst _ _ _).trans
        (pullback.lift_fst (f := f) (g := p) (pullback.fst (g ≫ f) p ≫ g)
          (pullback.snd (g ≫ f) p) (by simp [pullback.condition])).symm
    · exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).trans
        (pullback.lift_snd (f := f) (g := p) (pullback.fst (g ≫ f) p ≫ g)
          (pullback.snd (g ≫ f) p) (by simp [pullback.condition])).symm
  rw [h]
  exact categoricalEquivalences_overPullback_of_isFlat p hp hflat i hg

/-- HA B.3.16. The composite of two flat maps is flat if the first one is a categorical
fibration over a quasicategory. -/
theorem isFlat_comp {C D E : SSet.{u}} [D.Quasicategory] (f : C ⟶ D) (g : D ⟶ E)
    (hf : categoricalFibrations f) (hflat : IsFlat f) (hg : IsFlat g) : IsFlat (f ≫ g) := by
  intro σ
  let i : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] := (horn 2 (1 : Fin 3)).ι
  let l : pullback g (i ≫ σ) ⟶ pullback g σ := pullback.lift (pullback.fst g (i ≫ σ))
    (pullback.snd g (i ≫ σ) ≫ i) (by rw [Category.assoc, pullback.condition])
  have hl : categoricalEquivalences l := hg σ
  have h := categoricalEquivalences_pullbackMap_of_isFlat f hf hflat l hl (pullback.fst g σ)
  have hlf : l ≫ pullback.fst g σ = pullback.fst g (i ≫ σ) := pullback.lift_fst _ _ _
  have s₁ : IsPullback (pullback.snd (l ≫ pullback.fst g σ) f)
      (pullback.fst (l ≫ pullback.fst g σ) f ≫ pullback.snd g (i ≫ σ)) (f ≫ g) (i ≫ σ) :=
    (IsPullback.of_hasPullback (l ≫ pullback.fst g σ) f).flip.paste_vert
      (by rw [hlf]; exact IsPullback.of_hasPullback g (i ≫ σ))
  have s₂ : IsPullback (pullback.snd (pullback.fst g σ) f)
      (pullback.fst (pullback.fst g σ) f ≫ pullback.snd g σ) (f ≫ g) σ :=
    (IsPullback.of_hasPullback (pullback.fst g σ) f).flip.paste_vert
      (IsPullback.of_hasPullback g σ)
  change categoricalEquivalences (pullback.lift (pullback.fst (f ≫ g) (i ≫ σ))
    (pullback.snd (f ≫ g) (i ≫ σ) ≫ i) (by rw [Category.assoc, pullback.condition]))
  rw [← MorphismProperty.cancel_left_of_respectsIso categoricalEquivalences s₁.isoPullback.hom,
    ← MorphismProperty.cancel_right_of_respectsIso categoricalEquivalences _ s₂.isoPullback.inv]
  convert h using 1
  rw [Iso.comp_inv_eq]
  apply pullback.hom_ext
  · simp
  · simp [l]

end HigherAlgebra.FlatFibration
