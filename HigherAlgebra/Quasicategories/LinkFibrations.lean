module

public import HigherAlgebra.Quasicategories.RelativeLinks
public import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.FatJoinGeneral
import LeanFormalizations.Quasicategories.CategoricalGluing

/-!
# Fibrations between relative slices

We consider a commutative square from `i : A ⟶ B` to `i' : A' ⟶ B'`. If the maps `B ⟶ B'` and
`A ⟶ A'` are trivial Kan fibrations, then so is the induced map of relative slices. The same holds
for categorical fibrations.

Relative slices also commute with fiber products and with products.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {A A' B B' S T T' : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'} {σ : S ⟶ B}

private theorem id_left (X : SSet.{u}) : ⋆[𝟙 X, 𝟙 S] = 𝟙 _ :=
  simplicialJoinBifunctor.map_id (X, S)

/-- The maps between relative slices are compatible with composition. -/
theorem linkPostcomp_comp {A'' B'' : SSet.{u}} {i'' : A'' ⟶ B''} (f : B ⟶ B') (g : A ⟶ A')
    (w : i ≫ f = g ≫ i') {σ' : S ⟶ B'} (h : σ ≫ f = σ') (f' : B' ⟶ B'') (g' : A' ⟶ A'')
    (w' : i' ≫ f' = g' ≫ i'') {σ'' : S ⟶ B''} (h' : σ' ≫ f' = σ'') :
    linkPostcomp w h ≫ linkPostcomp w' h' =
      linkPostcomp (g := f ≫ f') (g₀ := g ≫ g') (by rw [reassoc_of% w, w', Category.assoc])
        (by rw [reassoc_of% h, h']) := by
  refine link_hom_ext (by simp) ?_
  rw [joinMap_comp_id, Category.assoc, linkPostcomp_evaluation, linkPostcomp_evaluation_assoc,
    linkPostcomp_evaluation]

/-- The map between relative slices depends only on the two maps of the square. -/
theorem linkPostcomp_congr {f f' : B ⟶ B'} {g g' : A ⟶ A'} (hf : f = f') (hg : g = g')
    (w : i ≫ f = g ≫ i') (w' : i ≫ f' = g' ≫ i') {σ' : S ⟶ B'} (h : σ ≫ f = σ')
    (h' : σ ≫ f' = σ') : linkPostcomp w h = linkPostcomp w' h' := by
  subst hf hg
  rfl

/-- The union of `T'` and `T ⋆ S` in `T' ⋆ S`, for a monomorphism `T ⟶ T'`. -/
private theorem exists_joinUnion (j : T ⟶ T') [Mono j] (S : SSet.{u}) :
    ∃ (Q : SSet.{u}) (a : T' ⟶ Q) (b : simplicialJoin T S ⟶ Q) (v : Q ⟶ simplicialJoin T' S),
      IsPushout j (simplicialJoinInl T S) a b ∧ a ≫ v = simplicialJoinInl T' S ∧
        b ≫ v = ⋆[j, 𝟙 S] ∧ Mono v ∧ (categoricalEquivalences j → categoricalEquivalences v) := by
  let z : (⊥_ SSet.{u}) ⟶ S := initial.to S
  have : Mono z := inferInstance
  let α (X : SSet.{u}) : X ≅ simplicialJoin X (⊥_ SSet.{u}) :=
    simplicialJoinRightUnitIso (E := ⊥_ SSet.{u}) initialIsInitial X
  let f : T ⟶ simplicialJoin T S := simplicialJoinInl T S
  let sq : IsPushout j f (pushout.inl j f) (pushout.inr j f) := IsPushout.of_hasPushout j f
  have hf : f = (α T).hom ≫ ⋆[𝟙 T, z] := by
    have h := simplicialJoinInl_naturality (𝟙 T) z
    rw [Category.id_comp] at h
    exact h.symm
  have hj : j ≫ (α T').hom = (α T).hom ≫ ⋆[j, 𝟙 (⊥_ SSet.{u})] :=
    (simplicialJoinInl_naturality j (𝟙 _)).symm
  have sq' : IsPushout ⋆[𝟙 T, z] ⋆[j, 𝟙 (⊥_ SSet.{u})] (pushout.inr j f)
      ((α T').inv ≫ pushout.inl j f) :=
    sq.flip.of_iso (α T) (Iso.refl _) (α T') (Iso.refl _) (by simpa using hf) hj
      (by simp) (by simp)
  let v := pushout.desc (simplicialJoinInl T' S) ⋆[j, 𝟙 S]
    (simplicialJoinInl_naturality j (𝟙 S)).symm
  have h₁ : pushout.inl j f ≫ v = simplicialJoinInl T' S := pushout.inl_desc _ _ _
  have h₂ : pushout.inr j f ≫ v = ⋆[j, 𝟙 S] := pushout.inr_desc _ _ _
  refine ⟨_, _, _, v, sq, h₁, h₂, ?_, fun hj ↦ ?_⟩
  · refine mono_of_isPushout_join j z sq' h₂ ?_
    rw [Category.assoc, h₁, Iso.inv_comp_eq]
    have h := simplicialJoinInl_naturality (𝟙 T') z
    rw [Category.id_comp] at h
    exact h.symm
  · have : Mono ⋆[𝟙 T, z] := simplicialJoin_map_mono _ _
    have : Mono f := hf ▸ mono_comp _ _
    have hb := SSet.categoricalEquivalences_of_isPushout_of_mono sq hj
    refine MorphismProperty.of_precomp (W := categoricalEquivalences) _ v hb ?_
    rw [h₂]
    exact categoricalEquivalences_simplicialJoin_map hj (categoricalEquivalences.id_mem S)

/-- A lifting property of a map of relative slices follows from lifting properties of its two
components. -/
private theorem hasLiftingProperty_linkPostcomp {j : T ⟶ T'} {Q : SSet.{u}} {a : T' ⟶ Q}
    {b : simplicialJoin T S ⟶ Q} {v : Q ⟶ simplicialJoin T' S}
    (sq : IsPushout j (simplicialJoinInl T S) a b) (ha : a ≫ v = simplicialJoinInl T' S)
    (hb : b ≫ v = ⋆[j, 𝟙 S]) (f : B ⟶ B') (g : A ⟶ A') (w : i ≫ f = g ≫ i') {σ' : S ⟶ B'}
    (h : σ ≫ f = σ') [HasLiftingProperty j g] [HasLiftingProperty v f] :
    HasLiftingProperty j (linkPostcomp w h) := by
  constructor
  intro s t c
  have c₁ : CommSq (s ≫ linkProjection i σ) j g (t ≫ linkProjection i' σ') := ⟨by
    rw [Category.assoc, ← linkPostcomp_projection w h, ← Category.assoc, c.w, Category.assoc]⟩
  let e := sq.desc (c₁.lift ≫ i) (⋆[s, 𝟙 S] ≫ linkEvaluation i σ) (by
    rw [c₁.fac_left_assoc, inl_map_linkEvaluation, Category.assoc])
  have he₁ : a ≫ e = c₁.lift ≫ i := sq.inl_desc _ _ _
  have he₂ : b ≫ e = ⋆[s, 𝟙 S] ≫ linkEvaluation i σ := sq.inr_desc _ _ _
  have c₂ : CommSq e v f (⋆[t, 𝟙 S] ≫ linkEvaluation i' σ') := ⟨by
    apply sq.hom_ext
    · rw [reassoc_of% he₁, w, c₁.fac_right_assoc, reassoc_of% ha, inl_map_linkEvaluation,
        Category.assoc]
    · rw [reassoc_of% he₂, reassoc_of% hb, ← linkPostcomp_evaluation w h, ← Category.assoc,
        ← joinMap_comp_id, c.w, joinMap_comp_id, Category.assoc]⟩
  have hl₁ : simplicialJoinInl T' S ≫ c₂.lift = c₁.lift ≫ i := by
    rw [← ha, Category.assoc, c₂.fac_left, he₁]
  have hl₂ : ⋆[j, 𝟙 S] ≫ c₂.lift = ⋆[s, 𝟙 S] ≫ linkEvaluation i σ := by
    rw [← hb, Category.assoc, c₂.fac_left, he₂]
  have hl₃ : simplicialJoinInr T' S ≫ c₂.lift = σ := by
    rw [← Category.id_comp (simplicialJoinInr T' S), ← simplicialJoinInr_naturality j,
      Category.assoc, hl₂, inr_map_linkEvaluation]
  refine ⟨⟨⟨linkLift c₂.lift c₁.lift hl₁ hl₃, link_hom_ext ?_ ?_, link_hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, linkLift_projection, c₁.fac_left]
  · rw [joinMap_comp_id, Category.assoc, linkLift_evaluation, hl₂]
  · rw [Category.assoc, linkPostcomp_projection, linkLift_projection_assoc, c₁.fac_right]
  · rw [joinMap_comp_id, Category.assoc, linkPostcomp_evaluation, linkLift_evaluation_assoc,
      c₂.fac_right]

/-- Trivial Kan fibrations induce trivial Kan fibrations of relative slices. -/
theorem trivialKanFibrations_linkPostcomp {f : B ⟶ B'} {g : A ⟶ A'} (hf : trivialKanFibrations f)
    (hg : trivialKanFibrations g) (w : i ≫ f = g ≫ i') {σ' : S ⟶ B'} (h : σ ≫ f = σ') :
    trivialKanFibrations (linkPostcomp w h) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf hg ⊢
  intro T T' j (hj : Mono j)
  obtain ⟨Q, a, b, v, sq, ha, hb, hv, -⟩ := exists_joinUnion j S
  have := hg j hj
  have := hf v hv
  exact hasLiftingProperty_linkPostcomp sq ha hb f g w h

/-- Categorical fibrations induce categorical fibrations of relative slices. -/
theorem categoricalFibrations_linkPostcomp {f : B ⟶ B'} {g : A ⟶ A'} (hf : categoricalFibrations f)
    (hg : categoricalFibrations g) (w : i ≫ f = g ≫ i') {σ' : S ⟶ B'} (h : σ ≫ f = σ') :
    categoricalFibrations (linkPostcomp w h) := by
  rintro T T' j ⟨hj, hj'⟩
  have : Mono j := hj
  obtain ⟨Q, a, b, v, sq, ha, hb, hv, hv'⟩ := exists_joinUnion j S
  have := hg j ⟨hj, hj'⟩
  have := hf v ⟨hv, hv' hj'⟩
  exact hasLiftingProperty_linkPostcomp sq ha hb f g w h

/-- Relative slices commute with fiber products. -/
theorem isPullback_linkPostcomp {A₁ A₂ A₃ B₁ B₂ B₃ : SSet.{u}} {i₁ : A₁ ⟶ B₁} {i₂ : A₂ ⟶ B₂}
    {i₃ : A₃ ⟶ B₃} {f₁ : B ⟶ B₁} {f₂ : B ⟶ B₂} {f₁' : B₁ ⟶ B₃} {f₂' : B₂ ⟶ B₃}
    {g₁ : A ⟶ A₁} {g₂ : A ⟶ A₂} {g₁' : A₁ ⟶ A₃} {g₂' : A₂ ⟶ A₃} (hB : IsPullback f₁ f₂ f₁' f₂')
    (hA : IsPullback g₁ g₂ g₁' g₂') (w₁ : i ≫ f₁ = g₁ ≫ i₁) (w₂ : i ≫ f₂ = g₂ ≫ i₂)
    (w₁' : i₁ ≫ f₁' = g₁' ≫ i₃) (w₂' : i₂ ≫ f₂' = g₂' ≫ i₃) {σ₁ : S ⟶ B₁} {σ₂ : S ⟶ B₂}
    {σ₃ : S ⟶ B₃} (h₁ : σ ≫ f₁ = σ₁) (h₂ : σ ≫ f₂ = σ₂) (h₁' : σ₁ ≫ f₁' = σ₃)
    (h₂' : σ₂ ≫ f₂' = σ₃) :
    IsPullback (linkPostcomp w₁ h₁) (linkPostcomp w₂ h₂) (linkPostcomp w₁' h₁')
      (linkPostcomp w₂' h₂') := by
  let p₁ := linkPostcomp w₁ h₁
  let p₂ := linkPostcomp w₂ h₂
  have ext {X : SSet.{u}} (l m : X ⟶ relativeLink i σ) (hl₁ : l ≫ p₁ = m ≫ p₁)
      (hl₂ : l ≫ p₂ = m ≫ p₂) : l = m := by
    refine link_hom_ext (hA.hom_ext ?_ ?_) (hB.hom_ext ?_ ?_)
    · simpa only [Category.assoc, p₁, linkPostcomp_projection] using
        congrArg (· ≫ linkProjection i₁ σ₁) hl₁
    · simpa only [Category.assoc, p₂, linkPostcomp_projection] using
        congrArg (· ≫ linkProjection i₂ σ₂) hl₂
    · simpa only [Category.assoc, p₁, joinMap_comp_id, linkPostcomp_evaluation] using
        congrArg (⋆[·, 𝟙 S] ≫ linkEvaluation i₁ σ₁) hl₁
    · simpa only [Category.assoc, p₂, joinMap_comp_id, linkPostcomp_evaluation] using
        congrArg (⋆[·, 𝟙 S] ≫ linkEvaluation i₂ σ₂) hl₂
  have key {X : SSet.{u}} (x₁ : X ⟶ relativeLink i₁ σ₁) (x₂ : X ⟶ relativeLink i₂ σ₂)
      (hx : x₁ ≫ linkPostcomp w₁' h₁' = x₂ ≫ linkPostcomp w₂' h₂') :
      ∃ l, l ≫ p₁ = x₁ ∧ l ≫ p₂ = x₂ := by
    obtain ⟨a, ha₁, ha₂⟩ := hA.exists_lift (x₁ ≫ linkProjection i₁ σ₁)
      (x₂ ≫ linkProjection i₂ σ₂) (by
        simpa only [Category.assoc, linkPostcomp_projection] using
          congrArg (· ≫ linkProjection i₃ σ₃) hx)
    obtain ⟨v, hv₁, hv₂⟩ := hB.exists_lift (⋆[x₁, 𝟙 S] ≫ linkEvaluation i₁ σ₁)
      (⋆[x₂, 𝟙 S] ≫ linkEvaluation i₂ σ₂) (by
        simpa only [joinMap_comp_id, Category.assoc, linkPostcomp_evaluation] using
          congrArg (⋆[·, 𝟙 S] ≫ linkEvaluation i₃ σ₃) hx)
    have hv₃ : simplicialJoinInl X S ≫ v = a ≫ i := by
      apply hB.hom_ext
      · rw [Category.assoc, hv₁, Category.assoc, w₁, reassoc_of% ha₁, inl_map_linkEvaluation]
      · rw [Category.assoc, hv₂, Category.assoc, w₂, reassoc_of% ha₂, inl_map_linkEvaluation]
    have hv₄ : simplicialJoinInr X S ≫ v = σ := by
      apply hB.hom_ext
      · rw [Category.assoc, hv₁, inr_map_linkEvaluation, h₁]
      · rw [Category.assoc, hv₂, inr_map_linkEvaluation, h₂]
    refine ⟨linkLift v a hv₃ hv₄, link_hom_ext ?_ ?_, link_hom_ext ?_ ?_⟩
    · rw [Category.assoc, linkPostcomp_projection, linkLift_projection_assoc, ha₁]
    · rw [joinMap_comp_id, Category.assoc, linkPostcomp_evaluation, linkLift_evaluation_assoc, hv₁]
    · rw [Category.assoc, linkPostcomp_projection, linkLift_projection_assoc, ha₂]
    · rw [joinMap_comp_id, Category.assoc, linkPostcomp_evaluation, linkLift_evaluation_assoc, hv₂]
  refine ⟨⟨link_hom_ext ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (key s.fst s.snd s.condition).choose)
    (fun s ↦ (key s.fst s.snd s.condition).choose_spec.1)
    (fun s ↦ (key s.fst s.snd s.condition).choose_spec.2) (fun s m hm₁ hm₂ ↦ ext _ _
      (hm₁.trans (key s.fst s.snd s.condition).choose_spec.1.symm)
      (hm₂.trans (key s.fst s.snd s.condition).choose_spec.2.symm))⟩⟩
  · simp only [Category.assoc, linkPostcomp_projection, linkPostcomp_projection_assoc, hA.w]
  · simp only [joinMap_comp_id, Category.assoc, linkPostcomp_evaluation,
      linkPostcomp_evaluation_assoc, hB.w]

/-- The relative slice of a product of maps is the product of the relative slices. -/
theorem isIso_lift_linkPostcomp {J : Type*} [Finite J] {A B : J → SSet.{u}} (i : ∀ j, A j ⟶ B j)
    (σ : S ⟶ ∏ᶜ B) :
    IsIso (Pi.lift fun j ↦ linkPostcomp (i := Limits.Pi.map i) (i' := i j) (σ := σ)
        (Limits.Pi.map_π i j) rfl) := by
  let E := ∏ᶜ fun j ↦ relativeLink (i j) (σ ≫ Pi.π B j)
  let π (j : J) : E ⟶ relativeLink (i j) (σ ≫ Pi.π B j) := Pi.π _ j
  let P : relativeLink (Limits.Pi.map i) σ ⟶ E :=
    Pi.lift fun j ↦ linkPostcomp (Limits.Pi.map_π i j) rfl
  have hP (j : J) : P ≫ π j = linkPostcomp (Limits.Pi.map_π i j) rfl :=
    Pi.lift_comp_π _ _
  let v : simplicialJoin E S ⟶ ∏ᶜ B := Pi.lift fun j ↦ ⋆[π j, 𝟙 S] ≫ linkEvaluation (i j) _
  let a : E ⟶ ∏ᶜ A := Pi.lift fun j ↦ π j ≫ linkProjection (i j) _
  have hv (j : J) : v ≫ Pi.π B j = ⋆[π j, 𝟙 S] ≫ linkEvaluation (i j) _ := Pi.lift_comp_π _ _
  have ha (j : J) : a ≫ Pi.π A j = π j ≫ linkProjection (i j) _ := Pi.lift_comp_π _ _
  let l : E ⟶ relativeLink (Limits.Pi.map i) σ := linkLift v a (by
      refine Pi.hom_ext _ _ fun j ↦ ?_
      rw [Category.assoc, hv, Category.assoc, Limits.Pi.map_π, reassoc_of% ha,
        inl_map_linkEvaluation])
    (by
      refine Pi.hom_ext _ _ fun j ↦ ?_
      rw [Category.assoc, hv, inr_map_linkEvaluation])
  refine ⟨l, link_hom_ext (Pi.hom_ext _ _ fun j ↦ ?_) (Pi.hom_ext _ _ fun j ↦ ?_),
    Pi.hom_ext _ _ fun j ↦ link_hom_ext ?_ ?_⟩
  · change ((P ≫ l) ≫ _) ≫ _ = _
    rw [Category.assoc P, linkLift_projection, Category.assoc, ha, reassoc_of% hP,
      linkPostcomp_projection, Category.id_comp]
  · change (⋆[P ≫ l, _] ≫ _) ≫ _ = _
    rw [joinMap_comp_id, Category.assoc ⋆[P, 𝟙 S], linkLift_evaluation, Category.assoc, hv,
      ← reassoc_of% joinMap_comp_id, hP, linkPostcomp_evaluation, id_left, Category.id_comp]
  · change ((l ≫ P) ≫ π j) ≫ _ = (𝟙 _ ≫ π j) ≫ _
    rw [Category.assoc l, hP, Category.assoc, linkPostcomp_projection,
      linkLift_projection_assoc, ha, Category.id_comp]
  · change ⋆[(l ≫ P) ≫ π j, _] ≫ _ = ⋆[𝟙 _ ≫ π j, _] ≫ _
    rw [Category.assoc l, hP, joinMap_comp_id, Category.assoc, linkPostcomp_evaluation,
      linkLift_evaluation_assoc, hv, Category.id_comp]

end

end HigherAlgebra.Quasicategory
