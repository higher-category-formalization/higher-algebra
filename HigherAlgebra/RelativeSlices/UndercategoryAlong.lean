module

public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration

/-!
# Undercategories along a map

Let `g : J ⟶ X` be a map of simplicial sets and let `p : K ⟶ X` be a diagram. The undercategory
of `p` along `g` is the fiber product of `J` with the undercategory of `p` over `X`. Its simplices
are cones under `p` whose free part comes with a lift to `J`.

Let `g' : J' ⟶ Y` be a second map, and let `q : X ⟶ Y` and `qJ : J ⟶ J'` be compatible with `g` and
`g'`. For a map of diagram shapes `k : K ⟶ L` and a diagram `p : L ⟶ X`, restriction along `k` and
composition with `q` give the comparison map `underAlongComparison`. We show that this map lifts
against `i : A ⟶ B` if and only if an extension problem for joins has a solution
(`hasLiftingProperty_underAlongComparison_iff`). The maps `g'` and `qJ` do not occur in the
extension problem.
-/

@[expose] public section

open CategoryTheory Limits
open HigherToposTheory
open scoped CategoryTheory.Prod

universe u

namespace HigherAlgebra.RelativeSlices

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

noncomputable section

variable {J J' X Y A B K L : SSet.{u}} {g : J ⟶ X} {g' : J' ⟶ Y} {qJ : J ⟶ J'} {q : X ⟶ Y}

/-- The undercategory of a diagram `p` along a map `g : J ⟶ X`. -/
abbrev underAlong (g : J ⟶ X) (p : K ⟶ X) : SSet.{u} :=
  pullback g (simplicialUndercategoryProjection p)

/-- Restriction of undercategories along `g` to a diagram of smaller shape. -/
abbrev underAlongRestrict (g : J ⟶ X) (p : L ⟶ X) (k : K ⟶ L) {r : K ⟶ X} (h : k ≫ p = r) :
    underAlong g p ⟶ underAlong g r :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ simplicialUndercategoryChange p k (𝟙 X) (by simpa using h))
    (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
      pullback.condition])

/-- Composition with `q`, from undercategories along `g` to undercategories along `g'`. -/
abbrev underAlongPostcomp (hq : qJ ≫ g' = g ≫ q) (p : K ⟶ X) {r : K ⟶ Y} (h : p ≫ q = r) :
    underAlong g p ⟶ underAlong g' r :=
  pullback.lift (pullback.fst _ _ ≫ qJ)
    (pullback.snd _ _ ≫ simplicialUndercategoryChange p (𝟙 K) q (by simpa using h))
    (by rw [Category.assoc, Category.assoc, hq, simplicialUndercategoryChange_projection,
      ← Category.assoc, pullback.condition, Category.assoc])

/-! ### Maps into the undercategory along a map -/

/-- The part in `X` of a map into the undercategory along `g`, as a map from a join. -/
def underAlongJoin {p : K ⟶ X} (a : A ⟶ underAlong g p) : simplicialJoin K A ⟶ X :=
  (simplicialUndercategoryHomEquiv p A (a ≫ pullback.snd _ _)).val

theorem simplicialJoinInl_underAlongJoin {p : K ⟶ X} (a : A ⟶ underAlong g p) :
    simplicialJoinInl K A ≫ underAlongJoin a = p :=
  (simplicialUndercategoryHomEquiv p A (a ≫ pullback.snd _ _)).property

theorem simplicialJoinInr_underAlongJoin {p : K ⟶ X} (a : A ⟶ underAlong g p) :
    simplicialJoinInr K A ≫ underAlongJoin a = (a ≫ pullback.fst _ _) ≫ g := by
  rw [underAlongJoin, ← simplicialUndercategoryProjection_homEquiv, Category.assoc, Category.assoc,
    pullback.condition]

/-- A map into the undercategory along `g` is given by a map to `J` and a map from a join. -/
theorem exists_underAlong {p : K ⟶ X} (c : A ⟶ J) (x : simplicialJoin K A ⟶ X)
    (hl : simplicialJoinInl K A ≫ x = p) (hr : simplicialJoinInr K A ≫ x = c ≫ g) :
    ∃ a : A ⟶ underAlong g p, a ≫ pullback.fst _ _ = c ∧ underAlongJoin a = x := by
  let y := (simplicialUndercategoryHomEquiv p A).symm ⟨x, hl⟩
  have hy : (simplicialUndercategoryHomEquiv p A y).val = x := by
    simp only [y, Equiv.apply_symm_apply]
  refine ⟨pullback.lift c y ?_, pullback.lift_fst _ _ _, ?_⟩
  · rw [simplicialUndercategoryProjection_homEquiv, hy, hr]
  · rw [underAlongJoin, pullback.lift_snd, hy]

/-- A map into the undercategory along `g` is determined by its two parts. -/
theorem underAlong_hom_ext {p : K ⟶ X} {a b : A ⟶ underAlong g p}
    (h₁ : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _)
    (h₂ : underAlongJoin a = underAlongJoin b) : a = b :=
  pullback.hom_ext h₁ ((simplicialUndercategoryHomEquiv p A).injective (Subtype.ext h₂))

theorem underAlongJoin_precomp {p : K ⟶ X} (i : A ⟶ B) (a : B ⟶ underAlong g p) :
    underAlongJoin (i ≫ a) = ⋆[𝟙 K, i] ≫ underAlongJoin a := by
  rw [underAlongJoin, Category.assoc, simplicialUndercategoryHomEquiv_naturality]
  rfl

theorem underAlongJoin_restrict {p : L ⟶ X} (k : K ⟶ L) {r : K ⟶ X} (h : k ≫ p = r)
    (a : A ⟶ underAlong g p) :
    underAlongJoin (a ≫ underAlongRestrict g p k h) = ⋆[k, 𝟙 A] ≫ underAlongJoin a := by
  rw [underAlongJoin, Category.assoc, pullback.lift_snd, ← Category.assoc,
    simplicialUndercategoryHomEquiv_change, Category.comp_id]
  rfl

theorem underAlongJoin_postcomp (hq : qJ ≫ g' = g ≫ q) {p : K ⟶ X} {r : K ⟶ Y} (h : p ≫ q = r)
    (a : A ⟶ underAlong g p) :
    underAlongJoin (a ≫ underAlongPostcomp hq p h) = underAlongJoin a ≫ q := by
  rw [underAlongJoin, Category.assoc, pullback.lift_snd, ← Category.assoc,
    simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  rfl

/-! ### The comparison map -/

/-- Restriction along `k` and composition with `q` commute. -/
theorem underAlongRestrict_postcomp (hq : qJ ≫ g' = g ≫ q) (k : K ⟶ L) (p : L ⟶ X)
    {p₀ : K ⟶ X} (hp₀ : k ≫ p = p₀) {y : L ⟶ Y} (hy : p ≫ q = y) {r : K ⟶ Y}
    (hr : p₀ ≫ q = r) (hr' : k ≫ y = r) :
    underAlongRestrict g p k hp₀ ≫ underAlongPostcomp hq p₀ hr =
      underAlongPostcomp hq p hy ≫ underAlongRestrict g' y k hr' := by
  apply underAlong_hom_ext
  · simp
  · rw [underAlongJoin_postcomp, underAlongJoin_restrict]
    have h₁ := underAlongJoin_restrict (g := g) k hp₀ (𝟙 _)
    have h₂ := underAlongJoin_postcomp hq hy (𝟙 _)
    rw [Category.id_comp] at h₁ h₂
    rw [h₁, h₂, Category.assoc]

/-- The comparison map given by restriction along `k` and composition with `q`. The equations
allow every form of the restricted diagrams. -/
abbrev underAlongComparison (hq : qJ ≫ g' = g ≫ q) (k : K ⟶ L) (p : L ⟶ X)
    {p₀ : K ⟶ X} (hp₀ : k ≫ p = p₀) {y : L ⟶ Y} (hy : p ≫ q = y) {r : K ⟶ Y}
    (hr : p₀ ≫ q = r) (hr' : k ≫ y = r) :
    underAlong g p ⟶ pullback (underAlongPostcomp hq p₀ hr) (underAlongRestrict g' y k hr') :=
  pullback.lift (underAlongRestrict g p k hp₀) (underAlongPostcomp hq p hy)
    (underAlongRestrict_postcomp hq k p hp₀ hy hr hr')

/-- The extension problem for joins that belongs to the comparison map. A map from `L ⋆ A` and
a map from `K ⋆ B` to `X` are given, together with a map from `L ⋆ B` to `Y`. The first map
restricts to `p`, and the second one restricts to a map `B ⟶ X` that factors through `g`. -/
def ExtendsJoins (g : J ⟶ X) (q : X ⟶ Y) (i : A ⟶ B) (k : K ⟶ L) (p : L ⟶ X) : Prop :=
  ∀ (c : B ⟶ J) (s : simplicialJoin L A ⟶ X) (t : simplicialJoin K B ⟶ X)
    (w : simplicialJoin L B ⟶ Y), simplicialJoinInl L A ≫ s = p →
    simplicialJoinInr K B ≫ t = c ≫ g → ⋆[k, 𝟙 A] ≫ s = ⋆[𝟙 K, i] ≫ t →
    ⋆[𝟙 L, i] ≫ w = s ≫ q → ⋆[k, 𝟙 B] ≫ w = t ≫ q →
    ∃ v : simplicialJoin L B ⟶ X, ⋆[𝟙 L, i] ≫ v = s ∧ ⋆[k, 𝟙 B] ≫ v = t ∧ v ≫ q = w

/-- Lifts against the comparison map are solutions of the extension problem for joins. -/
theorem hasLiftingProperty_underAlongComparison_iff (hq : qJ ≫ g' = g ≫ q) (i : A ⟶ B)
    (k : K ⟶ L) (p : L ⟶ X) {p₀ : K ⟶ X} (hp₀ : k ≫ p = p₀) {y : L ⟶ Y} (hy : p ≫ q = y)
    {r : K ⟶ Y} (hr : p₀ ≫ q = r) (hr' : k ≫ y = r) :
    HasLiftingProperty i (underAlongComparison hq k p hp₀ hy hr hr') ↔
      ExtendsJoins g q i k p := by
  constructor
  · intro h c s t w hs ht hst hw hw'
    have hsJ : simplicialJoinInr L A ≫ s = (i ≫ c) ≫ g := by
      have := simplicialJoinInr_naturality k (𝟙 A)
      rw [Category.id_comp] at this
      rw [← this, Category.assoc, hst, ← Category.assoc, simplicialJoinInr_naturality,
        Category.assoc, ht, Category.assoc]
    have hwl : simplicialJoinInl L B ≫ w = y := by
      have := simplicialJoinInl_naturality (𝟙 L) i
      rw [Category.id_comp] at this
      rw [← this, Category.assoc, hw, ← Category.assoc, hs, hy]
    have hwr : simplicialJoinInr L B ≫ w = (c ≫ qJ) ≫ g' := by
      have := simplicialJoinInr_naturality k (𝟙 B)
      rw [Category.id_comp] at this
      rw [← this, Category.assoc, hw', ← Category.assoc, ht, Category.assoc, Category.assoc, hq]
    have htl : simplicialJoinInl K B ≫ t = p₀ := by
      have := simplicialJoinInl_naturality (𝟙 K) i
      rw [Category.id_comp] at this
      rw [← this, Category.assoc, ← hst, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc, hs, hp₀]
    obtain ⟨a, ha₁, ha₂⟩ := exists_underAlong (g := g) (i ≫ c) s hs hsJ
    obtain ⟨b, hb₁, hb₂⟩ := exists_underAlong (g := g) c t htl ht
    obtain ⟨d, hd₁, hd₂⟩ := exists_underAlong (g := g') (c ≫ qJ) w hwl hwr
    have hbd : b ≫ underAlongPostcomp hq p₀ hr = d ≫ underAlongRestrict g' y k hr' := by
      apply underAlong_hom_ext
      · rw [Category.assoc, pullback.lift_fst, reassoc_of% hb₁, Category.assoc, pullback.lift_fst,
          hd₁]
      · rw [underAlongJoin_postcomp, underAlongJoin_restrict, hb₂, hd₂, hw']
    have sq : CommSq a i (underAlongComparison hq k p hp₀ hy hr hr') (pullback.lift b d hbd) := by
      refine ⟨pullback.hom_ext ?_ ?_⟩
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]
        apply underAlong_hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.assoc, ha₁, hb₁]
        · rw [underAlongJoin_restrict, underAlongJoin_precomp, ha₂, hb₂, hst]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
        apply underAlong_hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.assoc, reassoc_of% ha₁, hd₁]
        · rw [underAlongJoin_postcomp, underAlongJoin_precomp, ha₂, hd₂, hw]
    obtain ⟨⟨l, hl, hl'⟩⟩ := h.sq_hasLift sq
    have h₁ := congrArg (· ≫ pullback.fst _ _) hl'
    have h₂ := congrArg (· ≫ pullback.snd _ _) hl'
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
    refine ⟨underAlongJoin l, ?_, ?_, ?_⟩
    · rw [← underAlongJoin_precomp, hl, ha₂]
    · rw [← hb₂, ← h₁]
      exact (underAlongJoin_restrict k hp₀ l).symm
    · rw [← hd₂, ← h₂]
      exact (underAlongJoin_postcomp hq hy l).symm
  · refine fun h ↦ ⟨fun {a b} sq ↦ ?_⟩
    have h₁ : a ≫ underAlongRestrict g p k hp₀ = i ≫ b ≫ pullback.fst _ _ := by
      have := congrArg (· ≫ pullback.fst _ _) sq.w
      simpa only [Category.assoc, pullback.lift_fst] using this
    have h₂ : a ≫ underAlongPostcomp hq p hy = i ≫ b ≫ pullback.snd _ _ := by
      have := congrArg (· ≫ pullback.snd _ _) sq.w
      simpa only [Category.assoc, pullback.lift_snd] using this
    have h₃ : (b ≫ pullback.fst _ _) ≫ underAlongPostcomp hq p₀ hr =
        (b ≫ pullback.snd _ _) ≫ underAlongRestrict g' y k hr' := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    obtain ⟨v, hv, hv', hv''⟩ := h ((b ≫ pullback.fst _ _) ≫ pullback.fst _ _)
      (underAlongJoin a) (underAlongJoin (b ≫ pullback.fst _ _))
      (underAlongJoin (b ≫ pullback.snd _ _)) (simplicialJoinInl_underAlongJoin a)
      (simplicialJoinInr_underAlongJoin _)
      (by rw [← underAlongJoin_restrict k hp₀, h₁, underAlongJoin_precomp])
      (by rw [← underAlongJoin_postcomp hq hy, h₂, ← underAlongJoin_precomp])
      (by rw [← underAlongJoin_postcomp hq hr, h₃, underAlongJoin_restrict])
    have hvl : simplicialJoinInl L B ≫ v = p := by
      have := simplicialJoinInl_naturality (𝟙 L) i
      rw [Category.id_comp] at this
      rw [← this, Category.assoc, hv, simplicialJoinInl_underAlongJoin]
    have hvr : simplicialJoinInr L B ≫ v = ((b ≫ pullback.fst _ _) ≫ pullback.fst _ _) ≫ g := by
      have := simplicialJoinInr_naturality k (𝟙 B)
      rw [Category.id_comp] at this
      rw [← this, Category.assoc, hv', simplicialJoinInr_underAlongJoin]
    obtain ⟨l, hl, hl'⟩ := exists_underAlong (g := g) _ v hvl hvr
    refine CommSq.HasLift.mk' ⟨l, ?_, pullback.hom_ext ?_ ?_⟩
    · apply underAlong_hom_ext
      · have := congrArg (· ≫ pullback.fst _ _) h₁
        simp only [Category.assoc, pullback.lift_fst] at this
        rw [Category.assoc, hl, Category.assoc, this]
      · rw [underAlongJoin_precomp, hl', hv]
    · rw [Category.assoc, pullback.lift_fst]
      apply underAlong_hom_ext
      · rw [Category.assoc, pullback.lift_fst, hl]
      · rw [underAlongJoin_restrict, hl', hv']
    · rw [Category.assoc, pullback.lift_snd]
      apply underAlong_hom_ext
      · have := congrArg (· ≫ pullback.fst _ _) h₃
        simp only [Category.assoc, pullback.lift_fst] at this
        rw [Category.assoc, pullback.lift_fst, reassoc_of% hl, Category.assoc, this]
      · rw [underAlongJoin_postcomp, hl', hv'']

/-- The comparison map is a trivial Kan fibration if and only if the extension problem for joins
has a solution for every boundary inclusion. -/
theorem trivialKanFibrations_underAlongComparison_iff (hq : qJ ≫ g' = g ≫ q)
    (k : K ⟶ L) (p : L ⟶ X) {p₀ : K ⟶ X} (hp₀ : k ≫ p = p₀) {y : L ⟶ Y} (hy : p ≫ q = y)
    {r : K ⟶ Y} (hr : p₀ ≫ q = r) (hr' : k ≫ y = r) :
    trivialKanFibrations (underAlongComparison hq k p hp₀ hy hr hr') ↔
      ∀ n : ℕ, ExtendsJoins g q (SSet.boundary.{u} n).ι k p := by
  simp only [trivialKanFibrations_iff, hasLiftingProperty_underAlongComparison_iff]

end

end HigherAlgebra.RelativeSlices
