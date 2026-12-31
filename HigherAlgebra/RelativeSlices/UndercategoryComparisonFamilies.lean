module

public import HigherAlgebra.RelativeSlices.UndercategoryAlong
import HigherAlgebra.SimplicialSet.CellLifting
import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct

/-!
# Undercategory comparisons for families of diagrams

Let `q : X ⟶ Y` be an inner fibration, let `g : J ⟶ X` be a map, and let `κ : K ⟶ L` be a
monomorphism. For a diagram `p : L ⟶ X` there is a comparison map of undercategories along `g`,
given by restriction along `κ` and composition with `q`. We consider a family of diagrams
`p : B ⊗ L ⟶ X`. If the comparison map for `κ` is a trivial Kan fibration at every vertex of `B`,
then the comparison map for `B ◁ κ` is a trivial Kan fibration
(`trivialKanFibrations_underAlongComparison_of_vertices`).

The condition that the comparison map for a map `k` of diagram shapes is a trivial Kan fibration
is an extension problem for joins. We read it as a lifting property of `k` with respect to
comparison maps of overcategories. So the condition is stable under composition and pushouts, it
holds for right anodyne maps, and it can be checked on the cells of `B`. We also need a cancellation
rule. It holds because a left fibration `u` is a trivial Kan fibration if `v` and `u ≫ v` are.

By induction on `n`, the condition holds for the pushout-product of `∂Δ[n] ⟶ Δ[n]` with `κ`:

* it holds for `∂Δ[n] ◁ κ`, since the cells of `∂Δ[n]` have smaller dimension;
* it holds for `Δ[n] ◁ κ`, since it holds at the last vertex of `Δ[n]`, and the pushout-product of
  this vertex with `κ` is right anodyne;
* the cancellation rule gives the condition for the pushout-product.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.SimplicialSet (dim_cell_boundary_lt hasLiftingProperty_bot_ι_of_cells)
open HigherToposTheory
open LeanFormalizations.Quasicategories (rightAnodyneExtensions_cartesianPushoutProduct)
open scoped CategoryTheory.Prod Simplicial

universe v u

namespace HigherAlgebra.RelativeSlices

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

/-! ### Lifting problems with a fixed map to an object -/

section Lifts

variable {C : Type u} [Category.{v} C] {U V X K K' L L' M : C}

/-- The map `k : K ⟶ L` lifts against `T : U ⟶ V` in all squares whose bottom map has the
composite `p` with `π : V ⟶ X`. -/
private def LiftsOver (T : U ⟶ V) (π : V ⟶ X) (k : K ⟶ L) (p : L ⟶ X) : Prop :=
  ∀ (a : K ⟶ U) (b : L ⟶ V), a ≫ T = k ≫ b → b ≫ π = p → ∃ l : L ⟶ U, k ≫ l = a ∧ l ≫ T = b

variable {T : U ⟶ V} {π : V ⟶ X}

private theorem LiftsOver.of_hasLiftingProperty {k : K ⟶ L} (h : HasLiftingProperty k T)
    (p : L ⟶ X) : LiftsOver T π k p := by
  intro a b w _
  obtain ⟨⟨l, h₁, h₂⟩⟩ := h.sq_hasLift ⟨w⟩
  exact ⟨l, h₁, h₂⟩

private theorem LiftsOver.comp {k : K ⟶ L} {m : L ⟶ M} {p : M ⟶ X}
    (hk : LiftsOver T π k (m ≫ p)) (hm : LiftsOver T π m p) : LiftsOver T π (k ≫ m) p := by
  intro a b w hb
  obtain ⟨l, h₁, h₂⟩ := hk a (m ≫ b) (by simpa using w) (by rw [Category.assoc, hb])
  obtain ⟨l', h₃, h₄⟩ := hm l b h₂ hb
  exact ⟨l', by rw [Category.assoc, h₃, h₁], h₄⟩

private theorem LiftsOver.of_isPushout {k : K ⟶ L} {f : K ⟶ K'} {f' : L ⟶ L'} {k' : K' ⟶ L'}
    (sq : IsPushout k f f' k') {p : L' ⟶ X} (h : LiftsOver T π k (f' ≫ p)) :
    LiftsOver T π k' p := by
  intro a b w hb
  obtain ⟨l, h₁, h₂⟩ := h (f ≫ a) (f' ≫ b)
    (by rw [Category.assoc, w, ← Category.assoc, ← sq.w, Category.assoc])
    (by rw [Category.assoc, hb])
  refine ⟨sq.desc l a h₁, sq.inr_desc _ _ _, sq.hom_ext ?_ ?_⟩
  · rw [sq.inl_desc_assoc, h₂]
  · rw [sq.inr_desc_assoc, w]

end Lifts

/-! ### Products with a simplicial set, one cell at a time -/

section Cells

variable {A B K L U V X P : SSet.{u}} {T : U ⟶ V} {π : V ⟶ X}

/-- Transposition for the product with `L` on the right. -/
private def curryRight (A L U : SSet.{u}) : (A ⊗ L ⟶ U) ≃ (A ⟶ (ihom L).obj U) :=
  ((β_ L A).homCongr (Iso.refl U)).symm.trans ((ihom.adjunction L).homEquiv A U)

private theorem curryRight_precomp (i : A ⟶ B) (f : B ⊗ L ⟶ U) :
    curryRight A L U (i ▷ L ≫ f) = i ≫ curryRight B L U f := by
  simp only [curryRight, Equiv.trans_apply]
  rw [← Adjunction.homEquiv_naturality_left]
  simp [Iso.homCongr]

private theorem curryRight_postcomp (f : A ⊗ L ⟶ U) (T : U ⟶ V) :
    curryRight A L V (f ≫ T) = curryRight A L U f ≫ (ihom L).map T := by
  simp only [curryRight, Equiv.trans_apply]
  rw [← Adjunction.homEquiv_naturality_right]
  simp [Iso.homCongr]

private theorem curryRight_whisker (κ : K ⟶ L) (f : A ⊗ L ⟶ U) :
    curryRight A K U (A ◁ κ ≫ f) = curryRight A L U f ≫ (MonoidalClosed.pre κ).app U := by
  refine Eq.trans ?_ (MonoidalClosed.curry_pre_app κ ((β_ L A).hom ≫ f)).symm
  change (ihom.adjunction K).homEquiv A U _ = (ihom.adjunction K).homEquiv A U _
  simp [Iso.homCongr]

/-- Suppose that for each simplex `σ` of `B` with the dimension of a cell, the pushout-product of
the boundary inclusion with `κ` has lifts over the restriction of `p` along `σ`. Then the product
of `B` with `κ` has lifts over `p`. -/
private theorem liftsOver_whiskerLeft_of_cells (κ : K ⟶ L) (p : B ⊗ L ⟶ X)
    (h : ∀ (c : (SSet.relativeCellComplex B).Cells) (σ : Δ[c.j] ⟶ B)
      (sq : (curriedTensor SSet.{u}).PushoutObjObj (boundary c.j).ι κ),
      LiftsOver T π sq.ι (σ ▷ L ≫ p)) :
    LiftsOver T π (B ◁ κ) p := by
  intro a b w hb
  let H := (ihom L).obj U
  let M := pullback ((ihom K).map T) ((MonoidalClosed.pre κ).app V)
  let P₀ : H ⟶ M := pullback.lift ((MonoidalClosed.pre κ).app U) ((ihom L).map T)
    ((MonoidalClosed.pre κ).naturality T).symm
  let m : B ⟶ M := pullback.lift (curryRight B K U a) (curryRight B L V b)
    (by rw [← curryRight_postcomp, w, curryRight_whisker])
  have hm : HasLiftingProperty (⊥ : B.Subcomplex).ι (pullback.snd P₀ m) := by
    refine hasLiftingProperty_bot_ι_of_cells _ fun c ↦ ⟨fun {e σ} sq ↦ ?_⟩
    let S := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (boundary c.j).ι κ
    let e' := (curryRight _ L U).symm (e ≫ pullback.fst _ _)
    have he : curryRight _ L U e' = e ≫ pullback.fst _ _ := Equiv.apply_symm_apply _ _
    have hw : e ≫ pullback.fst P₀ m ≫ P₀ = (boundary c.j).ι ≫ σ ≫ m := by
      rw [pullback.condition, ← Category.assoc, sq.w, Category.assoc]
    have h₁ : (boundary c.j).ι ▷ K ≫ σ ▷ K ≫ a = (∂Δ[c.j] : SSet.{u}) ◁ κ ≫ e' := by
      apply (curryRight _ K U).injective
      rw [curryRight_precomp, curryRight_precomp, curryRight_whisker, he]
      simpa [P₀, m] using (congrArg (· ≫ pullback.fst _ _) hw).symm
    have h₂ : (boundary c.j).ι ▷ L ≫ σ ▷ L ≫ b = e' ≫ T := by
      apply (curryRight _ L V).injective
      rw [curryRight_precomp, curryRight_precomp, curryRight_postcomp, he]
      simpa [P₀, m] using (congrArg (· ≫ pullback.snd _ _) hw).symm
    obtain ⟨l, hl, hl'⟩ := h c σ S (S.isPushout.desc (σ ▷ K ≫ a) e' h₁) (σ ▷ L ≫ b) (by
        apply S.isPushout.hom_ext
        · rw [S.isPushout.inl_desc_assoc, S.inl_ι_assoc, Category.assoc, w]
          exact (whisker_exchange_assoc _ _ _).symm
        · rw [S.isPushout.inr_desc_assoc, S.inr_ι_assoc]
          exact h₂.symm)
      (by rw [Category.assoc, hb])
    have hl₁ : _ ◁ κ ≫ l = σ ▷ K ≫ a := by
      have := congrArg (S.inl ≫ ·) hl
      rwa [S.inl_ι_assoc, S.isPushout.inl_desc] at this
    have hl₂ : (boundary c.j).ι ▷ L ≫ l = e' := by
      have := congrArg (S.inr ≫ ·) hl
      rwa [S.inr_ι_assoc, S.isPushout.inr_desc] at this
    have hl₃ : curryRight _ L U l ≫ P₀ = σ ≫ m := by
      apply pullback.hom_ext
      · simp only [P₀, m, Category.assoc, pullback.lift_fst]
        rw [← curryRight_whisker, hl₁, curryRight_precomp]
      · simp only [P₀, m, Category.assoc, pullback.lift_snd]
        rw [← curryRight_postcomp, hl', curryRight_precomp]
    refine CommSq.HasLift.mk'
      ⟨pullback.lift (curryRight _ L U l) σ hl₃, ?_, pullback.lift_snd _ _ _⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← curryRight_precomp, hl₂, he]
    · rw [Category.assoc, pullback.lift_snd, sq.w]
  obtain ⟨⟨l, -, hl⟩⟩ := hm.sq_hasLift (f := Subcomplex.isInitialBot.to _) (g := 𝟙 B)
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hl' : (l ≫ pullback.fst _ _) ≫ P₀ = m := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hl, Category.id_comp]
  let l' := (curryRight B L U).symm (l ≫ pullback.fst _ _)
  have he : curryRight B L U l' = l ≫ pullback.fst _ _ := Equiv.apply_symm_apply _ _
  refine ⟨l', (curryRight _ _ _).injective ?_, (curryRight _ _ _).injective ?_⟩
  · rw [curryRight_whisker, he]
    simpa [P₀, m] using congrArg (· ≫ pullback.fst _ _) hl'
  · rw [curryRight_postcomp, he]
    simpa [P₀, m] using congrArg (· ≫ pullback.snd _ _) hl'

end Cells

/-! ### The extension problem for joins as a lifting problem for overcategories -/

section Overcategories

variable {J X Y A B K K' L L' M : SSet.{u}} {g : J ⟶ X} {q : X ⟶ Y}

/-- Lifts against the comparison map of overcategories of `z` are solutions of the extension
problem for joins, with fixed restriction `z` to the right factor. -/
private theorem liftsOver_relativeComparison_iff (i : A ⟶ B) (z : B ⟶ X) (k : K ⟶ L)
    (p : L ⟶ X) :
    LiftsOver (simplicialOvercategoryRelativeComparison i z q)
        (pullback.fst _ _ ≫ simplicialOvercategoryProjection (i ≫ z)) k p ↔
      ∀ (s : simplicialJoin L A ⟶ X) (t : simplicialJoin K B ⟶ X) (w : simplicialJoin L B ⟶ Y),
        simplicialJoinInl L A ≫ s = p → simplicialJoinInr K B ≫ t = z →
        ⋆[k, 𝟙 A] ≫ s = ⋆[𝟙 K, i] ≫ t → ⋆[𝟙 L, i] ≫ w = s ≫ q → ⋆[k, 𝟙 B] ≫ w = t ≫ q →
        ∃ v : simplicialJoin L B ⟶ X, ⋆[𝟙 L, i] ≫ v = s ∧ ⋆[k, 𝟙 B] ≫ v = t ∧ v ≫ q = w := by
  constructor
  · intro h s t w hs ht hst hw hw'
    have hsr : simplicialJoinInr L A ≫ s = i ≫ z := by
      have := simplicialJoinInr_naturality k (𝟙 A)
      rw [Category.id_comp] at this
      rw [← this, Category.assoc, hst, ← Category.assoc, simplicialJoinInr_naturality,
        Category.assoc, ht]
    have hwr : simplicialJoinInr L B ≫ w = z ≫ q := by
      have := simplicialJoinInr_naturality k (𝟙 B)
      rw [Category.id_comp] at this
      rw [← this, Category.assoc, hw', ← Category.assoc, ht]
    let a := (simplicialOvercategoryHomEquiv z K).symm ⟨t, ht⟩
    have ha : (simplicialOvercategoryHomEquiv z K a).val = t := by
      simp only [a, Equiv.apply_symm_apply]
    let b₁ := (simplicialOvercategoryHomEquiv (i ≫ z) L).symm ⟨s, hsr⟩
    have hb₁ : (simplicialOvercategoryHomEquiv (i ≫ z) L b₁).val = s := by
      simp only [b₁, Equiv.apply_symm_apply]
    let b₂ := (simplicialOvercategoryHomEquiv (z ≫ q) L).symm ⟨w, hwr⟩
    have hb₂ : (simplicialOvercategoryHomEquiv (z ≫ q) L b₂).val = w := by
      simp only [b₂, Equiv.apply_symm_apply]
    let b : L ⟶ relativeSimplicialOvercategory i z q := pullback.lift b₁ b₂ (by
      apply (simplicialOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict, hb₁, hb₂,
        hw, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp])
    obtain ⟨l, hl₁, hl₂⟩ := h a b (by
        apply pullback.hom_ext
        · rw [Category.assoc, simplicialOvercategoryRelativeComparison_fst, Category.assoc,
            pullback.lift_fst]
          apply (simplicialOvercategoryHomEquiv _ _).injective
          apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality,
            ha, hb₁, hst]
        · rw [Category.assoc, simplicialOvercategoryRelativeComparison_snd, Category.assoc,
            pullback.lift_snd]
          apply (simplicialOvercategoryHomEquiv _ _).injective
          apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_naturality,
            ha, hb₂, hw'])
      (by rw [pullback.lift_fst_assoc, simplicialOvercategoryProjection_homEquiv, hb₁, hs])
    refine ⟨(simplicialOvercategoryHomEquiv z L l).val, ?_, ?_, ?_⟩
    · have := congrArg (· ≫ pullback.fst _ _) hl₂
      rw [Category.assoc, simplicialOvercategoryRelativeComparison_fst, pullback.lift_fst] at this
      rw [← simplicialOvercategoryHomEquiv_restrict i rfl, this, hb₁]
    · rw [← simplicialOvercategoryHomEquiv_naturality, hl₁, ha]
    · have := congrArg (· ≫ pullback.snd _ _) hl₂
      rw [Category.assoc, simplicialOvercategoryRelativeComparison_snd, pullback.lift_snd] at this
      rw [← simplicialOvercategoryHomEquiv_postcomp, this, hb₂]
  · intro h a b w hb
    have h₁ : a ≫ simplicialOvercategoryRestrict (p := z) i rfl = k ≫ b ≫ pullback.fst _ _ := by
      rw [← simplicialOvercategoryRelativeComparison_fst (q := q), ← Category.assoc, w,
        Category.assoc]
    have h₂ : a ≫ simplicialOvercategoryPostcomp z q = k ≫ b ≫ pullback.snd _ _ := by
      rw [← simplicialOvercategoryRelativeComparison_snd (k := i), ← Category.assoc, w,
        Category.assoc]
    have h₃ := congrArg (b ≫ ·) (pullback.condition
      (f := simplicialOvercategoryChange (r := i ≫ z ≫ q) (i ≫ z) (𝟙 A) q (by simp))
      (g := simplicialOvercategoryRestrict (p := z ≫ q) i rfl))
    rw [← Category.assoc b, ← Category.assoc b] at h₃
    replace h₁ := congrArg (fun x ↦ (simplicialOvercategoryHomEquiv _ _ x).val) h₁
    replace h₂ := congrArg (fun x ↦ (simplicialOvercategoryHomEquiv _ _ x).val) h₂
    replace h₃ := congrArg (fun x ↦ (simplicialOvercategoryHomEquiv _ _ x).val) h₃
    rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality _ k]
      at h₁
    rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_naturality _ k]
      at h₂
    rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h₃
    rw [← Category.assoc, simplicialOvercategoryProjection_homEquiv] at hb
    have ha := (simplicialOvercategoryHomEquiv z K a).property
    obtain ⟨v, hv₁, hv₂, hv₃⟩ := h _ _ _ hb ha h₁.symm h₃.symm h₂.symm
    have hv : simplicialJoinInr L B ≫ v = z := by
      have := simplicialJoinInr_naturality k (𝟙 B)
      rw [Category.id_comp] at this
      rw [← this, Category.assoc, hv₂, ha]
    let l := (simplicialOvercategoryHomEquiv z L).symm ⟨v, hv⟩
    have hl : (simplicialOvercategoryHomEquiv z L l).val = v := by
      simp only [l, Equiv.apply_symm_apply]
    refine ⟨l, ?_, pullback.hom_ext ?_ ?_⟩
    · apply (simplicialOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_naturality, hl, hv₂]
    · apply (simplicialOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      rw [Category.assoc, simplicialOvercategoryRelativeComparison_fst,
        simplicialOvercategoryHomEquiv_restrict, hl, hv₁]
    · apply (simplicialOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      rw [Category.assoc, simplicialOvercategoryRelativeComparison_snd,
        simplicialOvercategoryHomEquiv_postcomp, hl, hv₃]

/-- The extension problem for joins, read as a lifting problem for the map of diagram shapes. -/
private theorem extendsJoins_iff_liftsOver (i : A ⟶ B) (k : K ⟶ L) (p : L ⟶ X) :
    ExtendsJoins g q i k p ↔ ∀ c : B ⟶ J,
      LiftsOver (simplicialOvercategoryRelativeComparison i (c ≫ g) q)
        (pullback.fst _ _ ≫ simplicialOvercategoryProjection (i ≫ c ≫ g)) k p :=
  forall_congr' fun c ↦ (liftsOver_relativeComparison_iff i (c ≫ g) k p).symm

/-- The extension problems for joins and all boundary inclusions. -/
private abbrev ExtendsBoundaries (g : J ⟶ X) (q : X ⟶ Y) (k : K ⟶ L) (p : L ⟶ X) : Prop :=
  ∀ n : ℕ, ExtendsJoins g q (boundary.{u} n).ι k p

private theorem ExtendsBoundaries.comp {k : K ⟶ L} {m : L ⟶ M} {p : M ⟶ X}
    (hk : ExtendsBoundaries g q k (m ≫ p)) (hm : ExtendsBoundaries g q m p) :
    ExtendsBoundaries g q (k ≫ m) p := fun n ↦
  (extendsJoins_iff_liftsOver _ _ _).2 fun c ↦
    ((extendsJoins_iff_liftsOver _ _ _).1 (hk n) c).comp
      ((extendsJoins_iff_liftsOver _ _ _).1 (hm n) c)

private theorem ExtendsBoundaries.of_isPushout {k : K ⟶ L} {f : K ⟶ K'} {f' : L ⟶ L'}
    {k' : K' ⟶ L'} (sq : IsPushout k f f' k') {p : L' ⟶ X}
    (h : ExtendsBoundaries g q k (f' ≫ p)) : ExtendsBoundaries g q k' p := fun n ↦
  (extendsJoins_iff_liftsOver _ _ _).2 fun c ↦
    ((extendsJoins_iff_liftsOver _ _ _).1 (h n) c).of_isPushout sq

private theorem ExtendsBoundaries.of_isRightAnodyne [InnerFibration q] {k : K ⟶ L}
    (hk : IsRightAnodyne k) (p : L ⟶ X) : ExtendsBoundaries g q k p := fun _ ↦
  (extendsJoins_iff_liftsOver _ _ _).2 fun _ ↦ .of_hasLiftingProperty
    (hk _ (isRightFibration_simplicialOvercategoryRelativeComparison _ _ _)) _

private theorem ExtendsBoundaries.whiskerLeft_of_cells (κ : K ⟶ L) (p : B ⊗ L ⟶ X)
    (h : ∀ (c : (SSet.relativeCellComplex B).Cells) (σ : Δ[c.j] ⟶ B)
      (sq : (curriedTensor SSet.{u}).PushoutObjObj (boundary c.j).ι κ),
      ExtendsBoundaries g q sq.ι (σ ▷ L ≫ p)) :
    ExtendsBoundaries g q (B ◁ κ) p := fun n ↦
  (extendsJoins_iff_liftsOver _ _ _).2 fun c ↦ liftsOver_whiskerLeft_of_cells κ p
    fun e σ sq ↦ (extendsJoins_iff_liftsOver _ _ _).1 (h e σ sq n) c

end Overcategories

/-! ### Cancellation -/

section Cancellation

variable {J J' X Y A B K L M : SSet.{u}} {g : J ⟶ X} {g' : J' ⟶ Y} {qJ : J ⟶ J'} {q : X ⟶ Y}

/-- Over an inner fibration, the extension problem for joins has a solution if `i` is left
anodyne. -/
private theorem extendsJoins_of_isLeftAnodyne [InnerFibration q] {i : A ⟶ B}
    (hi : IsLeftAnodyne i) (k : K ⟶ L) [Mono k] (p : L ⟶ X) : ExtendsJoins g q i k p := by
  intro c s t w _ _ hst hw hw'
  let S := Functor.PushoutObjObj.ofHasPushout
    (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor.{u}) k i
  have hS : HasLiftingProperty S.ι q := innerAnodyneExtensions_of_isPushout_join_leftAnodyne k i hi
    S.isPushout S.inl_ι S.inr_ι q (mem_innerFibrations q)
  obtain ⟨⟨v, hv, hv'⟩⟩ := hS.sq_hasLift (f := S.isPushout.desc s t hst) (g := w) ⟨by
    apply S.isPushout.hom_ext
    · rw [S.isPushout.inl_desc_assoc, S.inl_ι_assoc]
      exact hw.symm
    · rw [S.isPushout.inr_desc_assoc, S.inr_ι_assoc]
      exact hw'.symm⟩
  refine ⟨v, ?_, ?_, hv'⟩
  · have := congrArg (S.inl ≫ ·) hv
    rwa [S.inl_ι_assoc, S.isPushout.inl_desc] at this
  · have := congrArg (S.inr ≫ ·) hv
    rwa [S.inr_ι_assoc, S.isPushout.inr_desc] at this

/-- Restriction of undercategories along `g` is compatible with composition. -/
private theorem underAlongRestrict_comp (k : K ⟶ L) (m : L ⟶ M) {p : M ⟶ X} {p₁ : L ⟶ X}
    (h₁ : m ≫ p = p₁) {p₀ : K ⟶ X} (h₀ : k ≫ p₁ = p₀) :
    underAlongRestrict g p m h₁ ≫ underAlongRestrict g p₁ k h₀ =
      underAlongRestrict g p (k ≫ m) (by rw [Category.assoc, h₁, h₀]) := by
  apply underAlong_hom_ext
  · simp
  · have h := underAlongJoin_restrict (g := g) m h₁ (𝟙 _)
    have h' := underAlongJoin_restrict (g := g) (k ≫ m) (r := p₀)
      (by rw [Category.assoc, h₁, h₀]) (𝟙 _)
    rw [Category.id_comp] at h h'
    rw [underAlongJoin_restrict, h, h', ← Category.assoc, ← Functor.map_comp, prod_comp,
      Category.comp_id]

/-- If a composite `k ≫ m` and its first map `k` solve the extension problems for joins, then so
does the monomorphism `m`. -/
private theorem ExtendsBoundaries.of_comp [InnerFibration q] {k : K ⟶ L} {m : L ⟶ M} [Mono m]
    {p : M ⟶ X} {p₁ : L ⟶ X} (h₁ : m ≫ p = p₁) (hk : ExtendsBoundaries g q k p₁)
    (hkm : ExtendsBoundaries g q (k ≫ m) p) : ExtendsBoundaries g q m p := by
  have hq : (g ≫ q) ≫ 𝟙 Y = g ≫ q := Category.comp_id _
  obtain ⟨p₀, h₀⟩ : ∃ p₀, k ≫ p₁ = p₀ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, p ≫ q = y := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, p₁ ≫ q = r₁ := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, p₀ ≫ q = r₀ := ⟨_, rfl⟩
  have hy₁ : m ≫ y = r₁ := by rw [← hy, ← hr₁, ← h₁, Category.assoc]
  have hy₀ : k ≫ r₁ = r₀ := by rw [← hr₁, ← hr₀, ← h₀, Category.assoc]
  have h₂ : (k ≫ m) ≫ p = p₀ := by rw [Category.assoc, h₁, h₀]
  have hy₂ : (k ≫ m) ≫ y = r₀ := by rw [Category.assoc, hy₁, hy₀]
  let u := underAlongComparison hq m p h₁ hy hr₁ hy₁
  let u' := underAlongComparison hq k p₁ h₀ hr₁ hr₀ hy₀
  let w := underAlongComparison hq (k ≫ m) p h₂ hy hr₀ hy₂
  have hres := underAlongRestrict_comp (g := 𝟙 Y) k m hy₁ hy₀
  let v : pullback (underAlongPostcomp hq p₁ hr₁) (underAlongRestrict (𝟙 Y) y m hy₁) ⟶
      pullback (underAlongPostcomp hq p₀ hr₀) (underAlongRestrict (𝟙 Y) y (k ≫ m) hy₂) :=
    pullback.lift (pullback.fst _ _ ≫ underAlongRestrict g p₁ k h₀) (pullback.snd _ _) (by
      rw [Category.assoc, underAlongRestrict_postcomp hq k p₁ h₀ hr₁ hr₀ hy₀, ← hres,
        ← Category.assoc, ← Category.assoc, pullback.condition])
  have huv : u ≫ v = w := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
        underAlongRestrict_comp k m h₁ h₀]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
  have hv : trivialKanFibrations v := by
    refine (trivialKanFibrations_iff _).2 fun n ↦ ⟨fun {a b} sq ↦ ?_⟩
    have h₃ : a ≫ pullback.fst _ _ ≫ underAlongRestrict g p₁ k h₀ =
        (boundary.{u} n).ι ≫ b ≫ pullback.fst _ _ := by
      simpa only [v, Category.assoc, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) sq.w
    have h₄ : a ≫ pullback.snd _ _ = (boundary.{u} n).ι ≫ b ≫ pullback.snd _ _ := by
      simpa only [v, Category.assoc, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) sq.w
    have hu' : HasLiftingProperty (boundary.{u} n).ι u' :=
      (hasLiftingProperty_underAlongComparison_iff _ _ _ _ _ _ _ _).2 (hk n)
    obtain ⟨⟨l, hl, hl'⟩⟩ := hu'.sq_hasLift (f := a ≫ pullback.fst _ _)
      (g := pullback.lift (b ≫ pullback.fst _ _)
        (b ≫ pullback.snd _ _ ≫ underAlongRestrict (𝟙 Y) y m hy₁)
        (by rw [Category.assoc, pullback.condition, Category.assoc, Category.assoc, hres])) ⟨by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
          h₃]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
          pullback.condition, reassoc_of% h₄]⟩
    have h₅ := congrArg (· ≫ pullback.fst _ _) hl'
    have h₆ := congrArg (· ≫ pullback.snd _ _) hl'
    simp only [u', Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₅ h₆
    refine CommSq.HasLift.mk' ⟨pullback.lift l (b ≫ pullback.snd _ _)
      (by rw [h₆, Category.assoc]), pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, pullback.lift_fst, hl]
    · rw [Category.assoc, pullback.lift_snd, h₄]
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, h₅]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have hu : IsLeftFibration u := fun n j hj ↦
    (hasLiftingProperty_underAlongComparison_iff _ _ _ _ _ _ _ _).2
      (extendsJoins_of_isLeftAnodyne (fun _ _ r hr ↦ hr n j hj) m p)
  have hw : trivialKanFibrations (u ≫ v) :=
    huv ▸ (trivialKanFibrations_underAlongComparison_iff _ _ _ _ _ _ _).2 hkm
  exact (trivialKanFibrations_underAlongComparison_iff _ _ _ _ _ _ _).1
    (trivialKanFibrations_of_isLeftFibration_of_comp_right hu hv hw)

end Cancellation

/-! ### Families of diagrams -/

section Families

variable {J J' X Y B K L : SSet.{u}} {g : J ⟶ X} {g' : J' ⟶ Y} {qJ : J ⟶ J'} {q : X ⟶ Y}

/-- The diagram on `L` at the vertex `v` of a family with parameters in `B`. -/
private abbrev atVertex (p : B ⊗ L ⟶ X) (v : (Δ[0] : SSet.{u}) ⟶ B) : L ⟶ X :=
  lift (stdSimplex.isTerminalObj₀.from L ≫ v) (𝟙 L) ≫ p

private theorem isIso_lift_terminal (L : SSet.{u}) :
    IsIso (lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L)) := by
  refine ⟨CartesianMonoidalCategory.snd _ _, by simp, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp

private theorem extendsBoundaries_point (κ : K ⟶ L) (p : B ⊗ L ⟶ X)
    (v : (Δ[0] : SSet.{u}) ⟶ B) (h : ExtendsBoundaries g q κ (atVertex p v)) :
    ExtendsBoundaries g q ((Δ[0] : SSet.{u}) ◁ κ) (v ▷ L ≫ p) := by
  have := isIso_lift_terminal K
  have := isIso_lift_terminal L
  refine ExtendsBoundaries.of_isPushout (k := κ)
    (f := lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K))
    (f' := lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L)) (.of_vert_isIso ⟨?_⟩) ?_
  · apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  · convert h using 1
    rw [← Category.assoc]
    congr 1

/-- The pushout-product of the last vertex of a simplex with a monomorphism is right anodyne. -/
private theorem isRightAnodyne_lastVertex_pushoutProduct (n : ℕ) (κ : K ⟶ L) [Mono κ]
    (sq : (curriedTensor SSet.{u}).PushoutObjObj
      (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) κ) :
    IsRightAnodyne sq.ι := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions]
  have h := rightAnodyneExtensions_cartesianPushoutProduct
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_stdSimplex_last n))
    sq.flipTensor
  have e : Arrow.mk sq.flipTensor.ι ≅ Arrow.mk sq.ι := Arrow.isoMk (Iso.refl _) (β_ _ _)
  exact fun _ _ r hr ↦ (HasLiftingProperty.iff_of_arrow_iso_left e r).1 (h r hr)

variable [InnerFibration q]

private theorem extendsBoundaries_stdSimplex (κ : K ⟶ L) [Mono κ] (p : B ⊗ L ⟶ X)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ B, ExtendsBoundaries g q κ (atVertex p v)) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ B) :
    ExtendsBoundaries g q ((Δ[n] : SSet.{u}) ◁ κ) (σ ▷ L ≫ p) := by
  let e : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  let S := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) e κ
  have h₁ : ExtendsBoundaries g q S.inl (S.ι ≫ σ ▷ L ≫ p) := by
    refine ExtendsBoundaries.of_isPushout S.isPushout.flip ?_
    rw [S.inr_ι_assoc]
    change ExtendsBoundaries g q ((Δ[0] : SSet.{u}) ◁ κ) (e ▷ L ≫ σ ▷ L ≫ p)
    rw [← MonoidalCategory.comp_whiskerRight_assoc]
    exact extendsBoundaries_point κ p _ (h _)
  have h₂ := h₁.comp (.of_isRightAnodyne (isRightAnodyne_lastVertex_pushoutProduct n κ S) _)
  rw [S.inl_ι] at h₂
  exact h₂

private theorem extendsBoundaries_boundary (κ : K ⟶ L) [Mono κ] (p : B ⊗ L ⟶ X)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ B, ExtendsBoundaries g q κ (atVertex p v)) (n : ℕ) :
    ∀ (σ : (Δ[n] : SSet.{u}) ⟶ B)
      (sq : (curriedTensor SSet.{u}).PushoutObjObj (boundary.{u} n).ι κ),
      ExtendsBoundaries g q sq.ι (σ ▷ L ≫ p) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ sq
    have : Mono sq.ι := SSet.mono_pushoutProduct sq
    have h₁ : ExtendsBoundaries g q sq.inl (sq.ι ≫ σ ▷ L ≫ p) := by
      refine ExtendsBoundaries.of_isPushout sq.isPushout.flip ?_
      rw [sq.inr_ι_assoc]
      change ExtendsBoundaries g q ((∂Δ[n] : SSet.{u}) ◁ κ) ((boundary n).ι ▷ L ≫ σ ▷ L ≫ p)
      refine ExtendsBoundaries.whiskerLeft_of_cells κ _ fun c τ sq' ↦ ?_
      rw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
      exact ih c.j (dim_cell_boundary_lt c) _ sq'
    refine ExtendsBoundaries.of_comp rfl h₁ ?_
    rw [sq.inl_ι]
    exact extendsBoundaries_stdSimplex κ p h σ

/-- Let `q` be an inner fibration, let `κ : K ⟶ L` be a monomorphism, and let `p` be a family of
diagrams of shape `L` with parameters in `B`. Suppose that the comparison map for `κ` is a trivial
Kan fibration at each vertex of `B`. Then the comparison map for `B ◁ κ` is a trivial Kan
fibration. The source of `B ◁ κ` may be replaced by an isomorphic simplicial set `C`. -/
theorem trivialKanFibrations_underAlongComparison_of_vertices (hq : qJ ≫ g' = g ≫ q) (κ : K ⟶ L)
    [Mono κ] (p : B ⊗ L ⟶ X)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ B, trivialKanFibrations
      (underAlongComparison hq κ (lift (stdSimplex.isTerminalObj₀.from L ≫ v) (𝟙 L) ≫ p)
        rfl rfl rfl (Category.assoc _ _ _).symm))
    {C : SSet.{u}} (e : C ≅ B ⊗ K) {k : C ⟶ B ⊗ L} (hk : e.hom ≫ B ◁ κ = k) {p₀ : C ⟶ X}
    (hp₀ : k ≫ p = p₀) {y : B ⊗ L ⟶ Y} (hy : p ≫ q = y) {r : C ⟶ Y} (hr : p₀ ≫ q = r)
    (hr' : k ≫ y = r) :
    trivialKanFibrations (underAlongComparison hq k p hp₀ hy hr hr') := by
  refine (trivialKanFibrations_underAlongComparison_iff _ _ _ _ _ _ _).2 ?_
  have h₁ : ExtendsBoundaries g q (B ◁ κ) p := .whiskerLeft_of_cells κ p fun c σ sq ↦
    extendsBoundaries_boundary κ p (fun v ↦
      (trivialKanFibrations_underAlongComparison_iff _ _ _ _ _ _ _).1 (h v)) c.j σ sq
  refine ExtendsBoundaries.of_isPushout (k := B ◁ κ) (f := e.inv) (f' := 𝟙 _)
    (.of_vert_isIso ⟨?_⟩) (by rwa [Category.id_comp])
  rw [← hk, Iso.inv_hom_id_assoc, Category.comp_id]

end Families

end HigherAlgebra.RelativeSlices
