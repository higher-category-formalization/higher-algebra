module

public import HigherAlgebra.RelativeSlices.ConeLifting
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter6.CartesianConeTransport

/-!
# Colimits over a fixed cone

Let `q : C ⟶ O` be an inner fibration and let `c` be a cone in `C`. The cone `c` is a colimit
relative to `q` if families of cones on its diagram extend to families of cones on `c`. Here we
only consider cones with a fixed image in `O`. We prove that the condition for all images together
describes relative colimits, that it is stable under base change, and that it can be tested on a
smaller diagram if the inclusion of this diagram is right anodyne.
-/

public section

open CategoryTheory Limits SSet
open HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.RelativeSlices

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {K K' L C O T T' : SSet.{u}} {q : C ⟶ O}

/-- The cone `c` is a colimit relative to `q` for the cones on `c` which lie over the cone `e`:
families of cones on the diagram of `c` over `e` extend to families of cones on `c`, with a
prescribed restriction to the boundary. -/
@[expose] def IsColimitOverCone (q : C ⟶ O) (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (e : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ O) : Prop :=
  ∀ (n : ℕ) (a : simplicialJoin (simplicialJoin K Δ[0]) (boundary.{u} n : SSet.{u}) ⟶ C)
    (b : simplicialJoin K (Δ[n] : SSet.{u}) ⟶ C), IsConeFamily q c e _ a →
      IsConeFamily q (simplicialJoinInl K Δ[0] ≫ c)
        (⋆[simplicialJoinInl K Δ[0], 𝟙 (Δ[0] : SSet.{u})] ≫ e) _ b →
      ⋆[simplicialJoinInl K Δ[0], 𝟙 _] ≫ a = ⋆[𝟙 _, (boundary n).ι] ≫ b →
        ∃ f : simplicialJoin (simplicialJoin K Δ[0]) (Δ[n] : SSet.{u}) ⟶ C,
          IsConeFamily q c e _ f ∧ ⋆[𝟙 _, (boundary n).ι] ≫ f = a ∧
            ⋆[simplicialJoinInl K Δ[0], 𝟙 _] ≫ f = b

/-- A cone which is a colimit over each cone on its image is a relative colimit. -/
theorem isRelativeColimitDiagram_of_isColimitOverCone [InnerFibration q]
    {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    (h : ∀ e, simplicialJoinInl _ Δ[0] ≫ e = c ≫ q → IsColimitOverCone q c e) :
    IsRelativeColimitDiagram q c := by
  have : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  refine trivialKanFibrations_of_isLeftFibration_of_contractibleFibers _
    (isLeftFibration_simplicialUndercategoryRelativeComparison _ c q) fun t ↦ ?_
  have ht : trivialKanFibrations (pullback.snd
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) c q) t) := by
    refine (trivialKanFibrations_iff _).2 fun n ↦ ⟨fun {α β} sq ↦ ?_⟩
    have sq' : CommSq (α ≫ pullback.fst _ _) (boundary n).ι
        (simplicialUndercategoryRelativeComparison _ c q) (β ≫ t) := by
      constructor
      rw [Category.assoc, pullback.condition, reassoc_of% sq.w]
    obtain ⟨w₁, w₂, w₃⟩ := comparison_w _ sq'
    let e := simplicialUndercategoryHomEquiv _ _ (t ≫ pullback.snd _ _)
    have he : (simplicialUndercategoryHomEquiv _ _ ((β ≫ t) ≫ pullback.snd _ _)).val =
        ⋆[𝟙 _, stdSimplex.isTerminalObj₀.from _] ≫ e.val := by
      rw [Category.assoc, simplicialUndercategoryHomEquiv_naturality,
        stdSimplex.isTerminalObj₀.hom_ext β (stdSimplex.isTerminalObj₀.from _)]
    rw [he, simplicialJoin_map_comp_map_assoc, Category.comp_id,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from _)] at w₁
    rw [he, simplicialJoin_map_comp_map_assoc, Category.comp_id, Category.id_comp] at w₂
    obtain ⟨f, hf, h₁, h₂⟩ := h e.val e.2 n _ _
      ⟨(simplicialUndercategoryHomEquiv _ _ _).2, w₁⟩
      ⟨(simplicialUndercategoryHomEquiv _ _ _).2, by
        rw [w₂, simplicialJoin_map_comp_map_assoc, Category.comp_id, Category.id_comp]⟩ w₃
    have := hasLift_comparison _ sq' f hf.1 h₁ h₂ (by rw [hf.2, he])
    refine ⟨⟨pullback.lift sq'.lift β sq'.fac_right, ?_, pullback.lift_snd _ _ _⟩⟩
    exact pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, sq'.fac_left])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
      terminal.hom_ext _ _⟩
  rw [terminal.hom_ext (terminal.from (pullback _ t)) (pullback.snd _ t ≫ terminal.from _)]
  exact CartesianConeTransport.hasSimplicialHomotopyInverse_of_trivialKanFibrations
    (trivialKanFibrations.comp_mem _ _ ht (trivialKanFibrations.of_isIso _))

/-- A relative colimit is a colimit over each cone. -/
theorem isColimitOverCone_of_isRelativeColimitDiagram {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    (h : IsRelativeColimitDiagram q c)
    (e : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ O) :
    IsColimitOverCone q c e := by
  intro n a b ha hb hab
  obtain ⟨f, h₀, h₁, h₂, h₃⟩ := exists_extension_of_comparison h
    (o := ⋆[𝟙 _, stdSimplex.isTerminalObj₀.from _] ≫ e) ha.1 hb.1 hab (by
      rw [ha.2, simplicialJoin_map_comp_map_assoc, Category.comp_id,
        stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from _)]) (by
      rw [hb.2, simplicialJoin_map_comp_map_assoc, simplicialJoin_map_comp_map_assoc,
        Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp])
  exact ⟨f, ⟨h₀, h₃⟩, h₁, h₂⟩

/-! ### Right anodyne maps of diagrams -/

private theorem isPushout_join {K₀ K₁ L₀ L₁ : SSet.{u}} {a : K₀ ⟶ K₁} {b : K₀ ⟶ L₀} {c : K₁ ⟶ L₁}
    {d : L₀ ⟶ L₁} (h : IsPushout a b c d) (T : SSet.{u}) :
    IsPushout ⋆[a, 𝟙 T] ⋆[b, 𝟙 T] ⋆[c, 𝟙 T] ⋆[d, 𝟙 T] := by
  have := LeanFormalizations.Quasicategories.simplicialJoinRight_preservesPushouts T
  exact h.map (LeanFormalizations.Quasicategories.simplicialJoinUnderRight T ⋙ Under.forget T)

private theorem IsConeFamily.restrict {p : L ⟶ C} {e : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ O}
    {v : simplicialJoin L T ⟶ C} (h : IsConeFamily q p e T v) (k : K ⟶ L) :
    IsConeFamily q (k ≫ p) (⋆[k, 𝟙 (Δ[0] : SSet.{u})] ≫ e) T (⋆[k, 𝟙 T] ≫ v) := by
  refine ⟨by rw [reassoc_of% simplicialJoinInl_naturality, h.1], ?_⟩
  rw [Category.assoc, h.2, simplicialJoin_map_comp_map_assoc, simplicialJoin_map_comp_map_assoc]
  simp only [Category.comp_id, Category.id_comp]

/-- The inclusion of `K` together with the cone on `K'` in the cone on `K` is right anodyne. -/
private theorem isRightAnodyne_desc {i : K' ⟶ K} (hi : IsRightAnodyne i) [Mono i]
    {Q : SSet.{u}} {s : K ⟶ Q} {t : simplicialJoin K' (Δ[0] : SSet.{u}) ⟶ Q}
    (po : IsPushout i (simplicialJoinInl K' Δ[0]) s t) {v : Q ⟶ simplicialJoin K (Δ[0] : SSet.{u})}
    (hs : s ≫ v = simplicialJoinInl K Δ[0]) (ht : t ≫ v = ⋆[i, 𝟙 (Δ[0] : SSet.{u})]) :
    IsRightAnodyne v := by
  have (A : SSet.{u}) : IsIso (simplicialJoinInl A (⊥_ SSet.{u})) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial A
  have po' : IsPushout ⋆[𝟙 K', initial.to (Δ[0] : SSet.{u})] ⋆[i, 𝟙 (⊥_ SSet.{u})] t
      (inv (simplicialJoinInl K (⊥_ SSet.{u})) ≫ s) := by
    refine po.flip.of_iso (asIso (simplicialJoinInl K' (⊥_ SSet.{u}))) (Iso.refl _)
      (asIso (simplicialJoinInl K (⊥_ SSet.{u}))) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [simplicialJoinInl_naturality]
    · simp [simplicialJoinInl_naturality]
    · simp
    · simp
  have : Mono v := mono_of_isPushout_join i (initial.to (Δ[0] : SSet.{u})) po' ht (by
    rw [Category.assoc, hs, IsIso.inv_comp_eq, simplicialJoinInl_naturality, Category.id_comp])
  refine (isCofinal_iff_isRightAnodyne_of_mono _).1
    ((isCofinal_comp_iff_of_isRightAnodyne (isRightAnodyne_of_isPushout po.flip hi) v).1 ?_)
  rw [ht]
  exact isCofinal_simplicialJoin_map_id_point i

/-- A cone is a colimit over `e` if its restriction along a right anodyne map of diagrams is a
colimit over the restriction of `e`. -/
theorem isColimitOverCone_of_isRightAnodyne [InnerFibration q] {i : K' ⟶ K} (hi : IsRightAnodyne i)
    [Mono i] {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    {e : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ O}
    (h : IsColimitOverCone q (⋆[i, 𝟙 (Δ[0] : SSet.{u})] ≫ c)
      (⋆[⋆[i, 𝟙 (Δ[0] : SSet.{u})], 𝟙 (Δ[0] : SSet.{u})] ≫ e)) :
    IsColimitOverCone q c e := by
  intro n a b ha hb hab
  have hl : i ≫ simplicialJoinInl K Δ[0] =
      simplicialJoinInl K' Δ[0] ≫ ⋆[i, 𝟙 (Δ[0] : SSet.{u})] :=
    (simplicialJoinInl_naturality _ _).symm
  obtain ⟨f', hf', h₁, h₂⟩ := h n (⋆[⋆[i, 𝟙 _], 𝟙 _] ≫ a) (⋆[i, 𝟙 _] ≫ b) (ha.restrict _) (by
      rw [← reassoc_of% hl, simplicialJoin_map_comp_map_assoc, ← hl,
        ← simplicialJoin_map_comp_map_assoc _ _ (𝟙 _)]
      exact hb.restrict i) (by
      rw [simplicialJoin_map_comp_map_assoc, ← hl, ← simplicialJoin_map_comp_map_assoc _ _ (𝟙 _),
        hab, simplicialJoin_map_comp_map_assoc, simplicialJoin_map_comp_map_assoc]
      simp only [Category.comp_id, Category.id_comp])
  have po := IsPushout.of_hasPushout i (simplicialJoinInl K' (Δ[0] : SSet.{u}))
  let v := pushout.desc (simplicialJoinInl K (Δ[0] : SSet.{u})) ⋆[i, 𝟙 (Δ[0] : SSet.{u})] hl
  have hv₁ : pushout.inl _ _ ≫ v = simplicialJoinInl K Δ[0] := pushout.inl_desc _ _ _
  have hv₂ : pushout.inr _ _ ≫ v = ⋆[i, 𝟙 (Δ[0] : SSet.{u})] := pushout.inr_desc _ _ _
  have pj (T : SSet.{u}) := isPushout_join po T
  obtain ⟨g, hg₁, hg₂⟩ : ∃ g, ⋆[pushout.inl _ _, 𝟙 _] ≫ g = b ∧ ⋆[pushout.inr _ _, 𝟙 _] ≫ g = f' :=
    ⟨(pj Δ[n]).desc b f' h₂.symm, (pj _).inl_desc _ _ _, (pj _).inr_desc _ _ _⟩
  obtain ⟨f, h₃, h₄, h₅, h₆⟩ := exists_extension_of_comparison (k := v) (a := a)
    (b := g) (o := ⋆[𝟙 _, stdSimplex.isTerminalObj₀.from _] ≫ e)
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne _
      (isRightAnodyne_desc hi po hv₁ hv₂) c q) ha.1 (by
      apply po.hom_ext
      · rw [← reassoc_of% simplicialJoinInl_naturality, hg₁, hb.1, reassoc_of% hv₁]
      · rw [← reassoc_of% simplicialJoinInl_naturality, hg₂, hf'.1, reassoc_of% hv₂]) (by
      apply (pj _).hom_ext
      · rw [simplicialJoin_map_comp_map_assoc, hv₁, simplicialJoin_map_comp_map_assoc,
          Category.comp_id, Category.id_comp, Category.comp_id, hab, ← hg₁,
          simplicialJoin_map_comp_map_assoc]
        simp only [Category.comp_id, Category.id_comp]
      · rw [simplicialJoin_map_comp_map_assoc, hv₂, simplicialJoin_map_comp_map_assoc,
          Category.comp_id, Category.id_comp, Category.comp_id, ← h₁, ← hg₂,
          simplicialJoin_map_comp_map_assoc]
        simp only [Category.comp_id, Category.id_comp]) (by
      rw [ha.2, simplicialJoin_map_comp_map_assoc, Category.comp_id,
        stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from _)]) (by
      apply (pj _).hom_ext
      · rw [reassoc_of% hg₁, hb.2, simplicialJoin_map_comp_map_assoc,
          simplicialJoin_map_comp_map_assoc, simplicialJoin_map_comp_map_assoc, hv₁]
        simp only [Category.comp_id, Category.id_comp]
      · rw [reassoc_of% hg₂, hf'.2, simplicialJoin_map_comp_map_assoc,
          simplicialJoin_map_comp_map_assoc, simplicialJoin_map_comp_map_assoc, hv₂]
        simp only [Category.comp_id, Category.id_comp])
  refine ⟨f, ⟨h₃, h₆⟩, h₄, ?_⟩
  rw [← hg₁, ← h₅, simplicialJoin_map_comp_map_assoc, hv₁, Category.comp_id]

/-! ### Base change -/

variable {D X : SSet.{u}} {r : D ⟶ C} {p : D ⟶ X} {j : X ⟶ O}

private theorem IsConeFamily.comp (w : r ≫ q = p ≫ j) {d : L ⟶ D}
    {e : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ X} {v : simplicialJoin L T ⟶ D}
    (h : IsConeFamily p d e T v) : IsConeFamily q (d ≫ r) (e ≫ j) T (v ≫ r) :=
  ⟨by rw [← Category.assoc, h.1], by rw [Category.assoc, w, reassoc_of% h.2]⟩

private theorem IsConeFamily.lift (sq : IsPullback r p q j) {d : L ⟶ D}
    {e : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ X} (he : simplicialJoinInl L Δ[0] ≫ e = d ≫ p)
    {v : simplicialJoin L T ⟶ C} (h : IsConeFamily q (d ≫ r) (e ≫ j) T v) :
    ∃ v', IsConeFamily p d e T v' ∧ v' ≫ r = v := by
  refine ⟨sq.lift v (⋆[𝟙 _, stdSimplex.isTerminalObj₀.from _] ≫ e) (by rw [h.2, Category.assoc]),
    ⟨sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩, sq.lift_fst _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, h.1]
  · rw [Category.assoc, sq.lift_snd, reassoc_of% simplicialJoinInl_naturality, Category.id_comp, he]

private theorem IsConeFamily.ext (sq : IsPullback r p q j) {m : K ⟶ L} {t : T ⟶ T'} {d : L ⟶ D}
    {d' : K ⟶ D} {e : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ X}
    {e' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X} (he : ⋆[m, 𝟙 (Δ[0] : SSet.{u})] ≫ e = e')
    {v : simplicialJoin L T' ⟶ D} (hv : IsConeFamily p d e T' v) {v' : simplicialJoin K T ⟶ D}
    (hv' : IsConeFamily p d' e' T v') (h : ⋆[m, t] ≫ v ≫ r = v' ≫ r) : ⋆[m, t] ≫ v = v' := by
  refine sq.hom_ext (by rw [Category.assoc, h]) ?_
  rw [Category.assoc, hv.2, hv'.2, ← he, simplicialJoin_map_comp_map_assoc,
    simplicialJoin_map_comp_map_assoc, Category.comp_id, Category.id_comp, Category.comp_id,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from _)]

/-- Colimits over a fixed cone are stable under base change. -/
theorem isColimitOverCone_of_isPullback (sq : IsPullback r p q j)
    {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D}
    {e : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ X}
    (h : IsColimitOverCone q (c ≫ r) (e ≫ j)) : IsColimitOverCone p c e := by
  intro n a b ha hb hab
  obtain ⟨f, hf, h₁, h₂⟩ := h n (a ≫ r) (b ≫ r)
    (ha.comp sq.w) (by simpa only [Category.assoc] using hb.comp sq.w) (by rw [reassoc_of% hab])
  obtain ⟨f, hf', rfl⟩ := hf.lift sq ha.base_eq
  exact ⟨f, hf', hf'.ext sq (by rw [simplicialJoin_map_id, Category.id_comp]) ha h₁,
    hf'.ext sq rfl hb h₂⟩

/-- A cone which is a colimit after base change along `j` over a cone `e` is a colimit over the
image of `e`. -/
theorem isColimitOverCone_of_isPullback_of_isColimitOverCone (sq : IsPullback r p q j)
    {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D}
    {e : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ X}
    (he : simplicialJoinInl _ Δ[0] ≫ e = c ≫ p) (h : IsColimitOverCone p c e) :
    IsColimitOverCone q (c ≫ r) (e ≫ j) := by
  intro n a b ha hb hab
  obtain ⟨a, ha', rfl⟩ := ha.lift sq he
  obtain ⟨b, hb', rfl⟩ := IsConeFamily.lift sq (d := simplicialJoinInl K Δ[0] ≫ c)
    (e := ⋆[simplicialJoinInl K Δ[0], 𝟙 (Δ[0] : SSet.{u})] ≫ e)
    (by rw [reassoc_of% simplicialJoinInl_naturality, he, Category.assoc])
    (by simpa only [Category.assoc] using hb)
  obtain ⟨f, hf, rfl, rfl⟩ := h n a b ha' hb'
    (hb'.ext sq (by rw [simplicialJoin_map_id, Category.id_comp]) (ha'.restrict _)
      (by simpa only [Category.assoc] using hab.symm)).symm
  exact ⟨f ≫ r, hf.comp sq.w, (Category.assoc _ _ _).symm, (Category.assoc _ _ _).symm⟩

end HigherAlgebra.RelativeSlices
