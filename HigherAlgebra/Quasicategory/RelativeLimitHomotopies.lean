module

public import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitFamilies

/-!
# Homotopies between relative limits

Let `p` be an inner fibration of simplicial sets. Two cones on `K` that are limits relative to `p`
and agree on `K` and under `p` are homotopic by a homotopy that is constant on `K` and under `p`
(`exists_homotopy_of_isRelativeLimitDiagram`). The homotopy is parametrized by the walking
isomorphism `SSet.coherentIso`.

For the proof, the two cones form a family over the two vertices of the walking isomorphism. This
family extends to the walking isomorphism by `extendsLimitFamilies`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open HigherToposTheory (simplicialLeftCone simplicialLeftConeDiagram)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

/-- The inclusion of the two vertices into the walking isomorphism. -/
abbrev coherentIsoEndpoints : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ coherentIso :=
  coprod.desc (SSet.const coherentIso.x₀) (SSet.const coherentIso.x₁)

instance mono_coherentIsoEndpoints : Mono coherentIsoEndpoints.{u} := by
  have h := HigherToposTheory.mono_coprod_desc_const_endpoints Δ[0] coherentIso.{u}
    HigherToposTheory.coherentIso_x₀_ne_x₁
  have h' : IsIso (snd (Δ[0] : SSet.{u}) coherentIso) :=
    ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _), CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp), lift_snd _ _⟩
  have : coherentIsoEndpoints.{u} =
      coprod.desc (lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const coherentIso.x₀))
        (lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const coherentIso.x₁)) ≫ snd _ coherentIso.{u} := by
    apply coprod.hom_ext <;> simp
  rw [this]
  exact mono_comp _ _

/-- A vertex of the walking isomorphism is one of its two endpoints. -/
theorem eq_x₀_or_eq_x₁ (x : coherentIso.{u} _⦋0⦌) : x = coherentIso.x₀ ∨ x = coherentIso.x₁ := by
  rcases hw : WalkingIso.equivBool (nerveEquiv x) with _ | _
  · exact .inl (nerveEquiv.injective (WalkingIso.equivBool.injective hw))
  · exact .inr (nerveEquiv.injective (WalkingIso.equivBool.injective hw))

private theorem const_eq_inl_or_inr (v : ((Δ[0] : SSet.{u}) ⨿ Δ[0] : SSet.{u}) _⦋0⦌) :
    SSet.const v = (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _) ∨
      SSet.const v = (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _) := by
  refine (eq_x₀_or_eq_x₁ (coherentIsoEndpoints.app _ v)).imp (fun h ↦ ?_) fun h ↦ ?_
  · rw [← cancel_mono coherentIsoEndpoints, SSet.const_comp, h, coprod.inl_desc]
  · rw [← cancel_mono coherentIsoEndpoints, SSet.const_comp, h, coprod.inr_desc]

/-- Let `c` and `c'` be two limits relative to an inner fibration `p`, with the same restriction to
`K` and the same image under `p`. Then there is a homotopy from `c` to `c'`, parametrized by the
walking isomorphism, that is constant on `K` and under `p`. -/
theorem exists_homotopy_of_isRelativeLimitDiagram {C D K : SSet.{u}} (p : C ⟶ D) [InnerFibration p]
    {c c' : simplicialLeftCone K ⟶ C} (hc : IsRelativeLimitDiagram p c)
    (hc' : IsRelativeLimitDiagram p c')
    (hi : simplicialLeftConeDiagram.app K ≫ c = simplicialLeftConeDiagram.app K ≫ c')
    (hb : c ≫ p = c' ≫ p) : ∃ H : simplicialLeftCone K ⊗ coherentIso ⟶ C,
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = c ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = c' ∧
      simplicialLeftConeDiagram.app K ▷ coherentIso ≫ H =
        fst _ _ ≫ simplicialLeftConeDiagram.app K ≫ c ∧ H ≫ p = fst _ _ ≫ c ≫ p := by
  let P (L : SSet.{u}) : IsColimit (BinaryCofan.mk
      (L ◁ (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0])) (L ◁ coprod.inr)) :=
    mapIsColimitOfPreservesOfIsColimit (tensorLeft L) _ _ (coprodIsCoprod _ _)
  have hom_ext {L Z : SSet.{u}} {f g : L ⊗ ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ Z}
      (h₀ : L ◁ coprod.inl ≫ f = L ◁ coprod.inl ≫ g)
      (h₁ : L ◁ coprod.inr ≫ f = L ◁ coprod.inr ≫ g) : f = g :=
    BinaryCofan.IsColimit.hom_ext (P L) h₀ h₁
  obtain ⟨a, ha₀, ha₁⟩ : ∃ a : simplicialLeftCone K ⊗ ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ C,
      _ ◁ coprod.inl ≫ a = fst _ _ ≫ c ∧ _ ◁ coprod.inr ≫ a = fst _ _ ≫ c' :=
    have ⟨a, h⟩ := BinaryCofan.IsColimit.desc' (P _) (fst _ _ ≫ c) (fst _ _ ≫ c')
    ⟨a, h⟩
  let t (L : SSet.{u}) : L ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from L
  have slice {L M : SSet.{u}} (m : M _⦋0⦌) :
      lift (𝟙 L) (SSet.const m) = lift (𝟙 L) (t L) ≫ L ◁ (SSet.const m : Δ[0] ⟶ M) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  obtain ⟨H, h₁, h₂, -, h₃⟩ := extendsLimitFamilies p coherentIsoEndpoints
    (fst K coherentIso ≫ simplicialLeftConeDiagram.app K ≫ c)
    (fst _ coherentIso ≫ c ≫ p) (by simp)
    (fun _ ↦ ⟨c, by simp [sliceLeft], by simp [sliceLeft], hc⟩) a
    (by
      apply hom_ext
      · rw [whisker_exchange_assoc, ha₀]; simp
      · rw [whisker_exchange_assoc, ha₁]; simp [hi])
    (by
      apply hom_ext
      · rw [reassoc_of% ha₀]; simp
      · rw [reassoc_of% ha₁]; simp [hb])
    (fun v ↦ by
      rw [sliceLeft, slice, Category.assoc]
      obtain h | h := const_eq_inl_or_inr v
      · rwa [h, ha₀, lift_fst_assoc, Category.id_comp]
      · rwa [h, ha₁, lift_fst_assoc, Category.id_comp])
  have e₀ : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ _) =
      coprod.inl ≫ coherentIsoEndpoints.{u} :=
    (coprod.inl_desc _ _).symm
  have e₁ : (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ _) =
      coprod.inr ≫ coherentIsoEndpoints.{u} :=
    (coprod.inr_desc _ _).symm
  refine ⟨H, ?_, ?_, h₁, h₂⟩
  · rw [slice, e₀, whiskerLeft_comp, Category.assoc, Category.assoc, h₃, ha₀,
      lift_fst_assoc, Category.id_comp]
  · rw [slice, e₁, whiskerLeft_comp, Category.assoc, Category.assoc, h₃, ha₁,
      lift_fst_assoc, Category.id_comp]

end

end HigherAlgebra.Quasicategory
