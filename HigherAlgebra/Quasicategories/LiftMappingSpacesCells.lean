module

public import HigherAlgebra.Quasicategories.LiftMappingSpaces
public import HigherAlgebra.Quasicategories.SectionsFromCells
import HigherAlgebra.Quasicategories.UniversalExtension

/-!
# Mapping spaces between lifts and simplices of the base

Let `X` lie over a join `K ⋆ B`, and compare the spaces of maps between two lifts on `X` and on the
part of `X` over `K`. We prove that the restriction map is a trivial Kan fibration if this holds
after base change to every simplex of `B`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C O X : SSet.{u}} {q : C ⟶ O} {h k : X ⟶ C} (w : h ≫ q = k ≫ q)

private theorem coprod_tensor_hom_ext {Y A B Z : SSet.{u}} {f g : (A ⨿ B) ⊗ Y ⟶ Z} :
    f = g ↔ coprod.inl ▷ Y ≫ f = coprod.inl ▷ Y ≫ g ∧ coprod.inr ▷ Y ≫ f = coprod.inr ▷ Y ≫ g := by
  refine ⟨fun e ↦ e ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦
    (cancel_epi (β_ Y (A ⨿ B)).hom).1 (curry_injective (coprod.hom_ext ?_ ?_))⟩ <;>
  rw [← curry_natural_left, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc] <;>
  simp only [h₁, h₂]

/-- The extensions of a family of maps between two lifts are classified by a simplicial set over
the parameters. -/
private theorem exists_liftHom_extension {Y₀ T T' : SSet.{u}} (y : Y₀ ⟶ X) (i : T' ⟶ T)
    (t : T' ⟶ liftHom w y) :
    ∃ (D : SSet.{u}) (r : D ⟶ Y₀) (σ : T ⟶ liftHom w (r ≫ y)),
      i ≫ σ = t ≫ liftHomMap w r rfl ∧
      (∀ {Y : SSet.{u}} (a : Y ⟶ Y₀) {y' : Y ⟶ X} (ha : a ≫ y = y') (s : T ⟶ liftHom w y'),
        i ≫ s = t ≫ liftHomMap w a ha →
          ∃ (g : Y ⟶ D) (hg : g ≫ r = a),
            σ ≫ liftHomMap w g (by rw [← Category.assoc, hg, ha]) = s) ∧
      ∀ {Y : SSet.{u}} (g g' : Y ⟶ D) {y' : Y ⟶ X} (hg : g ≫ r ≫ y = y') (hg' : g' ≫ r ≫ y = y'),
        g ≫ r = g' ≫ r → σ ≫ liftHomMap w g hg = σ ≫ liftHomMap w g' hg' → g = g' := by
  let J := simplicialJoin T (Δ[0] : SSet.{u})
  let J' := simplicialJoin T' (Δ[0] : SSet.{u})
  let j : J' ⟶ J := simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let κ : J' ⨿ T ⟶ J := coprod.desc j (simplicialJoinInl T Δ[0])
  let U : (J' ⨿ T) ⊗ Y₀ ⟶ C := (β_ _ Y₀).hom ≫
    uncurry (coprod.desc (curry (liftHomEquiv w y T' t).val) (curry (fst _ _ ≫ y ≫ h)))
  have hinr : simplicialJoinInr T' (Δ[0] : SSet.{u}) ≫ j = simplicialJoinInr T Δ[0] := by
    rw [simplicialJoinInr_naturality, Category.id_comp]
  have key {Y : SSet.{u}} (a : Y ⟶ Y₀) (f : J ⊗ Y ⟶ C) :
      (κ ▷ Y ≫ f = (J' ⨿ T) ◁ a ≫ U ∧ f ≫ q = J ◁ a ≫ snd _ _ ≫ y ≫ h ≫ q) ↔
        ∃ s : T ⟶ liftHom w (a ≫ y), i ≫ s = t ≫ liftHomMap w a rfl ∧
          f = (β_ J Y).hom ≫ (liftHomEquiv w _ T s).val := by
    obtain ⟨f, rfl⟩ : ∃ f', f = (β_ J Y).hom ≫ f' := ⟨(β_ J Y).inv ≫ f, by simp⟩
    have h₁ : coprod.inl ▷ Y ≫ κ ▷ Y ≫ (β_ J Y).hom ≫ f = (β_ J' Y).hom ≫ Y ◁ j ≫ f := by
      rw [← comp_whiskerRight_assoc, coprod.inl_desc,
        BraidedCategory.braiding_naturality_left_assoc]
    have h₂ : coprod.inr ▷ Y ≫ κ ▷ Y ≫ (β_ J Y).hom ≫ f =
        (β_ T Y).hom ≫ Y ◁ simplicialJoinInl T Δ[0] ≫ f := by
      rw [← comp_whiskerRight_assoc, coprod.inr_desc,
        BraidedCategory.braiding_naturality_left_assoc]
    have h₃ : coprod.inl ▷ Y ≫ (J' ⨿ T) ◁ a ≫ U =
        (β_ J' Y).hom ≫ a ▷ J' ≫ (liftHomEquiv w y T' t).val := by
      rw [BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_left_assoc, whisker_exchange_assoc,
        ← uncurry_natural_left, coprod.inl_desc, uncurry_curry]
    have h₄ : coprod.inr ▷ Y ≫ (J' ⨿ T) ◁ a ≫ U = (β_ T Y).hom ≫ fst _ _ ≫ (a ≫ y) ≫ h := by
      rw [← whisker_exchange_assoc, BraidedCategory.braiding_naturality_left_assoc,
        ← uncurry_natural_left, coprod.inr_desc, uncurry_curry]
      simp
    have h₅ : J ◁ a ≫ snd _ _ ≫ y ≫ h ≫ q = (β_ J Y).hom ≫ fst _ _ ≫ (a ≫ y) ≫ h ≫ q := by
      simp
    rw [coprod_tensor_hom_ext, h₁, h₂, h₃, h₄, h₅, Category.assoc]
    simp only [cancel_epi]
    have hs (s : T ⟶ liftHom w (a ≫ y)) : i ≫ s = t ≫ liftHomMap w a rfl ↔
        Y ◁ j ≫ (liftHomEquiv w _ T s).val = a ▷ J' ≫ (liftHomEquiv w y T' t).val := by
      rw [← liftHomEquiv_comp, ← liftHomEquiv_map w a rfl]
      exact ⟨fun e ↦ by rw [e], liftHom_hom_ext w⟩
    constructor
    · rintro ⟨⟨e₁, e₂⟩, e₃⟩
      let s := (liftHomEquiv w (a ≫ y) T).symm ⟨f,
        (cancel_epi (β_ J Y).hom).1 ((Category.assoc _ _ _).symm.trans e₃), e₂, by
        rw [← hinr, MonoidalCategory.whiskerLeft_comp, Category.assoc, e₁, whisker_exchange_assoc,
          (liftHomEquiv w y T' t).2.2.2, CartesianMonoidalCategory.whiskerRight_fst_assoc,
          Category.assoc]⟩
      have e : (liftHomEquiv w (a ≫ y) T s).val = f := by rw [Equiv.apply_symm_apply]
      exact ⟨s, (hs s).2 (by rw [e, e₁]), by rw [e]⟩
    · rintro ⟨s, hs', e⟩
      subst e
      exact ⟨⟨(hs s).1 hs', (liftHomEquiv w _ T s).2.2.1⟩, (Category.assoc _ _ _).trans
        (congrArg ((β_ J Y).hom ≫ ·) (liftHomEquiv w _ T s).2.1)⟩
  obtain ⟨D, r, e, he, heq, hD, huniq⟩ := exists_universalExtension κ q U (snd J _ ≫ y ≫ h ≫ q)
  obtain ⟨σ, hσ, rfl⟩ := (key r e).1 ⟨he, heq⟩
  have hg {Y : SSet.{u}} (g : Y ⟶ D) {y' : Y ⟶ X} (hg : g ≫ r ≫ y = y') :
      J ◁ g ≫ (β_ J D).hom ≫ (liftHomEquiv w _ T σ).val =
        (β_ J Y).hom ≫ (liftHomEquiv w _ T (σ ≫ liftHomMap w g hg)).val := by
    rw [liftHomEquiv_map, BraidedCategory.braiding_naturality_right_assoc]
  refine ⟨D, r, σ, hσ, fun a _ ha s hs ↦ ?_, fun g g' _ h₁ h₂ hr hgg ↦ huniq g g' hr ?_⟩
  · subst ha
    obtain ⟨h₁, h₂⟩ := (key a _).2 ⟨s, hs, rfl⟩
    obtain ⟨g, rfl, hge⟩ := hD a _ h₁ h₂
    refine ⟨g, rfl, liftHom_hom_ext w ((cancel_epi (β_ J _).hom).1 ?_)⟩
    rw [← hg g, hge]
  · rw [hg g h₁, hg g' h₂, hgg]

/-- Isomorphic maps give isomorphic restriction maps. -/
theorem trivialKanFibrations_liftHomMap_iff_of_iso {Y₁ Y₁' Y₂ Y₂' : SSet.{u}}
    {a₁ : Y₁' ⟶ Y₁} {a₂ : Y₂' ⟶ Y₂} (e : Y₁ ≅ Y₂) (e' : Y₁' ≅ Y₂')
    (he : a₁ ≫ e.hom = e'.hom ≫ a₂) {y₁ : Y₁ ⟶ X} {y₁' : Y₁' ⟶ X} {y₂ : Y₂ ⟶ X} {y₂' : Y₂' ⟶ X}
    (h₁ : a₁ ≫ y₁ = y₁') (h₂ : a₂ ≫ y₂ = y₂') (h : e.hom ≫ y₂ = y₁) (h' : e'.hom ≫ y₂' = y₁') :
    trivialKanFibrations (liftHomMap w a₁ h₁) ↔ trivialKanFibrations (liftHomMap w a₂ h₂) := by
  refine (trivialKanFibrations.arrow_mk_iso_iff (Arrow.isoMk
    (@asIso _ _ _ _ _ (isIso_liftHomMap w e.hom h))
    (@asIso _ _ _ _ _ (isIso_liftHomMap w e'.hom h')) ?_)).symm
  change liftHomMap w e.hom h ≫ liftHomMap w a₁ h₁ = liftHomMap w a₂ h₂ ≫ liftHomMap w e'.hom h'
  rw [liftHomMap_comp, liftHomMap_comp]
  exact liftHomMap_congr w he _

/-- A map has a section if it has the right lifting property for the boundary inclusions in the
dimensions of the nondegenerate simplices of its target. -/
private theorem exists_section {B Q : SSet.{u}} (p : Q ⟶ B)
    (h : ∀ n, (B.nonDegenerate n).Nonempty → HasLiftingProperty (boundary.{u} n).ι p) :
    ∃ s : B ⟶ Q, s ≫ p = 𝟙 B := by
  let P := MorphismProperty.ofHoms
    (fun n : {n : ℕ // (B.nonDegenerate n).Nonempty} ↦ (boundary.{u} n.1).ι)
  have hp : P.rlp p := by
    rintro _ _ _ ⟨n⟩
    exact h n.1 n.2
  let i := (⊥ : B.Subcomplex).ι
  have := MorphismProperty.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{u} P ℕ i
    ⟨(relativeCellComplexOfMono i).transfiniteCompositionOfShape' fun c ↦
      MorphismProperty.ofHoms.mk (⟨c.j, c.k.simplex, c.k.nonDegenerate⟩ :
        {n : ℕ // (B.nonDegenerate n).Nonempty})⟩ p hp
  have sq : CommSq (Subcomplex.isInitialBot.to Q) i p (𝟙 B) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

section

variable {K B X' : SSet.{u}} (π : X' ⟶ simplicialJoin K B) (z : X' ⟶ X)

/-- The restriction map between the parts of `X'` over `T'` and `T` is a trivial Kan fibration. -/
private abbrev RestrictsTrivially {W T T' : SSet.{u}} (π : X' ⟶ W) {t : T ⟶ W} {t' : T' ⟶ W}
    (f : T' ⟶ T) (hf : f ≫ t = t') : Prop :=
  trivialKanFibrations (liftHomMap w (pullbackMapLeft π f hf) (y := pullback.snd _ π ≫ z)
    (y' := pullback.snd _ π ≫ z) (by rw [pullback.lift_snd_assoc]))

private theorem trivialKanFibrations_liftHomMap_of_cells
    (hcell : ∀ n, (B.nonDegenerate n).Nonempty → ∀ x : (Δ[n] : SSet.{u}) ⟶ B,
      RestrictsTrivially w z π (joinMapRight K (boundary n).ι) (joinMapRight_comp _ (g := x) rfl)) :
    trivialKanFibrations (liftHomMap w (pullback.snd (simplicialJoinInl K B) π) (y := z) rfl) := by
  refine (trivialKanFibrations_iff _).2 fun m ↦ ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨D, r, σ, hσ, hD, huniq⟩ := exists_liftHom_extension w z (boundary m).ι t
  obtain ⟨s₀, hs₀, hb⟩ := hD (pullback.snd (simplicialJoinInl K B) π) rfl b sq.w.symm
  obtain ⟨Q, p, Φ, hΦ, hΦf, hΦi, hΦs⟩ := exists_joinClassifier π r s₀ hs₀
  obtain ⟨l, hl⟩ := exists_section p fun n hn ↦ ⟨fun {a x} sq' ↦ by
    obtain ⟨ha, ha'⟩ := hΦ _ a sq'.w
    have hsq : CommSq (t ≫ liftHomMap w (pullback.snd _ π) (y := z) rfl) (boundary m).ι
        (liftHomMap w (pullbackMapLeft π (joinMapRight K (boundary n).ι)
          (joinMapRight_comp _ (g := x) rfl)) (y := pullback.snd _ π ≫ z)
            (y' := pullback.snd _ π ≫ z) (by rw [pullback.lift_snd_assoc]))
        (σ ≫ liftHomMap w (Φ _ a sq'.w) (by rw [← Category.assoc, ha])) := by
      constructor
      rw [Category.assoc, liftHomMap_comp, reassoc_of% hσ, liftHomMap_comp]
      exact congrArg (t ≫ ·) (liftHomMap_congr w (by rw [pullback.lift_snd, ha]) _)
    have := ((trivialKanFibrations_iff _).1 (hcell n hn x) m).sq_hasLift hsq
    obtain ⟨d, hd, hd'⟩ := hD (pullback.snd _ π) rfl hsq.lift hsq.fac_left
    have hda : pullbackMapLeft π (joinMapRight K (boundary n).ι) (joinMapRight_comp _ rfl) ≫ d =
        Φ _ a sq'.w := by
      refine huniq _ _ (y' := pullback.snd _ π ≫ z)
        (by rw [Category.assoc, reassoc_of% hd, pullback.lift_snd_assoc])
        (by rw [reassoc_of% ha]) (by rw [Category.assoc, hd, pullback.lift_snd, ha]) ?_
      have h₂ := hsq.fac_right
      rwa [← hd', Category.assoc, liftHomMap_comp] at h₂
    obtain ⟨l, hl, rfl⟩ := hΦs x d hd (by
      rw [← ha', ← hda, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [inl_joinMapRight])
    exact CommSq.HasLift.mk' ⟨l, hΦi _ _ _ _ sq'.w ((hΦf x l hl _ _ rfl).trans hda), hl⟩⟩
  obtain ⟨h₁, h₂⟩ := hΦ _ l hl
  have h1 : joinMapRight K (𝟙 B) = 𝟙 _ := simplicialJoinBifunctor.map_id _
  let s : X' ⟶ D :=
    pullback.lift π (𝟙 _) (by rw [h1, Category.comp_id, Category.id_comp]) ≫ Φ _ l hl
  have hs : s ≫ r = 𝟙 _ := by rw [Category.assoc, h₁, pullback.lift_snd]
  have hss : pullback.snd (simplicialJoinInl K B) π ≫ s = s₀ := by
    rw [← h₂, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp [pullback.condition]
  refine CommSq.HasLift.mk' ⟨σ ≫ liftHomMap w s (by rw [← Category.assoc, hs, Category.id_comp]),
    ?_, ?_⟩
  · rw [reassoc_of% hσ, liftHomMap_comp, liftHomMap_congr w hs, liftHomMap_id, Category.comp_id]
  · rw [Category.assoc, liftHomMap_comp, liftHomMap_congr w hss, hb]

/-- Base change along `T ⟶ W' ⟶ W` can be done in two steps. -/
private theorem exists_pullback_iso {W W' T : SSet.{u}} (π : X' ⟶ W) (g : W' ⟶ W) {t : T ⟶ W'}
    {t' : T ⟶ W} (ht : t ≫ g = t') : ∃ f : pullback t (pullback.fst g π) ≅ pullback t' π,
      f.hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        f.hom ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _ := by
  subst ht
  exact ⟨pullbackRightPullbackFstIso _ _ _, pullbackRightPullbackFstIso_hom_fst _ _ _,
    pullbackRightPullbackFstIso_hom_snd _ _ _⟩

private theorem restrictsTrivially_of_cells {Z : SSet.{u}} (g : Z ⟶ B)
    (h : ∀ n, (Z.nonDegenerate n).Nonempty → ∀ x : (Δ[n] : SSet.{u}) ⟶ B,
      RestrictsTrivially w z π (joinMapRight K (boundary n).ι) (joinMapRight_comp _ (g := x) rfl)) :
    RestrictsTrivially w z π (simplicialJoinInl K Z) (inl_joinMapRight g) := by
  obtain ⟨f', hf₁', hf₂'⟩ := exists_pullback_iso π (joinMapRight K g) (inl_joinMapRight g)
  refine (trivialKanFibrations_liftHomMap_iff_of_iso w (Iso.refl _) f' ?_ _ _
    (Category.id_comp _) (by rw [reassoc_of% hf₂'])).1
    (trivialKanFibrations_liftHomMap_of_cells w (pullback.fst (joinMapRight K g) π)
      (pullback.snd _ _ ≫ z) fun n hn x ↦ ?_)
  · rw [Iso.refl_hom, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, reassoc_of% hf₁', pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, hf₂']
  · obtain ⟨a, ha₁, ha₂⟩ := exists_pullback_iso π (joinMapRight K g)
      (joinMapRight_comp x (g := g) rfl)
    obtain ⟨b, hb₁, hb₂⟩ := exists_pullback_iso π (joinMapRight K g)
      (joinMapRight_comp ((boundary n).ι ≫ x) (g := g) (Category.assoc _ _ _))
    refine (trivialKanFibrations_liftHomMap_iff_of_iso w a b ?_ _ _
      (by rw [reassoc_of% ha₂]) (by rw [reassoc_of% hb₂])).2 (h n hn (x ≫ g))
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, ha₁, reassoc_of% hb₁]
    · simp only [Category.assoc, pullback.lift_snd, ha₂, hb₂, pullback.lift_snd_assoc]

/-- Let `X'` lie over `K ⋆ B`. If restriction to the part over `K` is a trivial Kan fibration on
mapping spaces between lifts after base change to every simplex of `B`, then it is one for `X'`. -/
theorem trivialKanFibrations_liftHomMap_of_simplices [O.Quasicategory]
    (hq : categoricalFibrations q)
    (hs : ∀ (n : ℕ) (x : (Δ[n] : SSet.{u}) ⟶ B), trivialKanFibrations (liftHomMap w
      (pullbackMapLeft π (t := joinMapRight K x) (t' := simplicialJoinInl K B)
        (simplicialJoinInl K _) (by rw [simplicialJoinInl_naturality, Category.id_comp]))
      (y := pullback.snd _ π ≫ z) (y' := pullback.snd _ π ≫ z)
      (by rw [pullback.lift_snd_assoc]))) :
    trivialKanFibrations
      (liftHomMap w (pullback.snd (simplicialJoinInl K B) π) (y := z) rfl) := by
  suffices H : ∀ (n : ℕ) (x : (Δ[n] : SSet.{u}) ⟶ B), RestrictsTrivially w z π
      (joinMapRight K (boundary n).ι) (joinMapRight_comp _ (g := x) rfl) from
    trivialKanFibrations_liftHomMap_of_cells w π z fun n _ ↦ H n
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x
    have hj : Mono (joinMapRight K (boundary.{u} n).ι) := simplicialJoin_map_mono _ _
    have : Mono (pullbackMapLeft π (joinMapRight K (boundary n).ι)
        (joinMapRight_comp _ (g := x) rfl)) := by
      refine ⟨fun a b hab ↦ pullback.hom_ext ?_ ?_⟩
      · rw [← cancel_mono (joinMapRight K (boundary.{u} n).ι)]
        simpa using congrArg (· ≫ pullback.fst _ _) hab
      · simpa using congrArg (· ≫ pullback.snd _ _) hab
    refine trivialKanFibrations_liftHomMap_of_comp w hq _ _ _ _ (restrictsTrivially_of_cells w π z
      ((boundary n).ι ≫ x) fun m ⟨y, hy⟩ ↦ ih m (dim_lt_of_nonDegenerate _ ⟨y, hy⟩ n)) ?_
    refine (liftHomMap_congr w ?_ _) ▸ hs n x
    apply pullback.hom_ext <;> simp [inl_joinMapRight]

end

end HigherAlgebra.Quasicategory
