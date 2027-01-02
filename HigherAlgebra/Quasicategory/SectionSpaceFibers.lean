module

public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# Sections with prescribed values over the endpoints of an interval

Let `B` be a simplicial set over `Δ[1]`, and let `A₀` and `A₁` be simplicial subsets of `B` over
the two endpoints. For a categorical fibration `q : X ⟶ S` and a map `B ⟶ S`, restriction of
sections from `B` to `A₀` and `A₁` is a categorical fibration
(`categoricalFibrations_lift_sectionSpaceRestrictTo`).

We also compare the strict fibers of two categorical fibrations in a homotopy cartesian square
(`categoricalEquivalences_fiber_of_corner`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory Opposite
  SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- Maps from two objects to `B` over the two endpoints of `Δ[1]` have disjoint images. -/
private theorem mono_coprod_desc {A₀ A₁ B : SSet.{u}} (f₀ : A₀ ⟶ B) (f₁ : A₁ ⟶ B) [Mono f₀]
    [Mono f₁] {π : B ⟶ Δ[1]} (h₀ : f₀ ≫ π = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (h₁ : f₁ ≫ π = SSet.const (stdSimplex.obj₀Equiv.symm 1)) : Mono (coprod.desc f₀ f₁) := by
  have := mono_coprod_desc_const_endpoints B (Δ[1] : SSet.{u})
    (stdSimplex.obj₀Equiv.symm.injective.ne (zero_ne_one (α := Fin 2)))
  have w : coprod.desc f₀ f₁ ≫ lift (𝟙 B) π = coprod.map f₀ f₁ ≫
      coprod.desc (lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
        (lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) := by
    ext1 <;> simp [comp_lift, h₀, h₁]
  have : Mono (coprod.map f₀ f₁) := by
    refine MorphismProperty.colimMap (W := MorphismProperty.monomorphisms SSet.{u}) _ ?_
    rintro ⟨_ | _⟩
    exacts [‹Mono f₀›, ‹Mono f₁›]
  have : Mono (coprod.desc f₀ f₁ ≫ lift (𝟙 B) π) := w ▸ mono_comp _ _
  exact mono_of_mono _ (lift (𝟙 B) π)

/-- Restriction of sections to subsets over the endpoints of `Δ[1]` is a categorical fibration. -/
theorem categoricalFibrations_lift_sectionSpaceRestrictTo {A₀ A₁ B S X : SSet.{u}} (f₀ : A₀ ⟶ B)
    (f₁ : A₁ ⟶ B) [Mono f₀] [Mono f₁] {π : B ⟶ Δ[1]}
    (h₀ : f₀ ≫ π = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (h₁ : f₁ ≫ π = SSet.const (stdSimplex.obj₀Equiv.symm 1)) {q : X ⟶ S}
    (hq : categoricalFibrations q) {b : B ⟶ S} {b₀ : A₀ ⟶ S} {b₁ : A₁ ⟶ S} (w₀ : f₀ ≫ b = b₀)
    (w₁ : f₁ ≫ b = b₁) :
    categoricalFibrations
      (lift (sectionSpaceRestrictTo q f₀ w₀) (sectionSpaceRestrictTo q f₁ w₁)) := by
  have := mono_coprod_desc f₀ f₁ h₀ h₁
  let d := coprod.desc b₀ b₁
  have hd : coprod.desc f₀ f₁ ≫ b = d := by ext1 <;> simp [d, w₀, w₁]
  let L := lift (sectionSpaceRestrictTo q (coprod.inl : A₀ ⟶ A₀ ⨿ A₁) (coprod.inl_desc b₀ b₁))
    (sectionSpaceRestrictTo q coprod.inr (coprod.inr_desc b₀ b₁))
  have sq := isPullback_sectionSpaceRestrictTo_of_isPushout
    (IsPushout.of_hasBinaryCoproduct' A₀ A₁) q (coprod.inl_desc b₀ b₁) (coprod.inr_desc b₀ b₁) rfl
    (initial.hom_ext _ _)
  have empty {T : SSet.{u}} (f g : T ⟶ sectionSpace q (initial.to A₀ ≫ b₀)) : f = g :=
    sectionSpace_hom_ext ((IsInitial.isInitialObj (tensorRight T) _ initialIsInitial).hom_ext _ _)
  have : IsIso L := ⟨sq.lift (fst _ _) (snd _ _) (empty _ _),
    sq.hom_ext (by simp [L]) (by simp [L]), by ext1 <;> simp [L]⟩
  have hL : lift (sectionSpaceRestrictTo q f₀ w₀) (sectionSpaceRestrictTo q f₁ w₁) =
      sectionSpaceRestrictTo q _ hd ≫ L := by
    ext1 <;> simp only [L, lift_fst, lift_snd, Category.assoc, sectionSpaceRestrictTo_comp] <;>
      exact sectionSpaceRestrictTo_congr q (by simp) _ _
  rw [hL]
  exact categoricalFibrations.comp_mem _ _ (categoricalFibrations_sectionSpaceRestrictTo hq _ hd)
    (MorphismProperty.of_isIso _ _)

/-- Let `u : F ⟶ B` and `u' : F' ⟶ B'` be categorical fibrations between quasicategories in a
commutative square whose gap map `θ` is a categorical equivalence. Then the map between the strict
fibers of `u'` and `u` is a categorical equivalence. -/
private theorem categoricalEquivalences_fiber_of_gap {F B F' B' G T T' : SSet.{u}}
    [B.Quasicategory] [B'.Quasicategory] {u : F ⟶ B} {u' : F' ⟶ B'} (hu : categoricalFibrations u)
    (hu' : categoricalFibrations u') {β : B' ⟶ B} {g : G ⟶ F} {g' : G ⟶ B'}
    (sqG : IsPullback g g' u β) {θ : F' ⟶ G} (hθ : categoricalEquivalences θ) (w : θ ≫ g' = u')
    {b' : Δ[0] ⟶ B'} {b : Δ[0] ⟶ B} (hb : b' ≫ β = b) {i : T ⟶ F} {t : T ⟶ Δ[0]} {i' : T' ⟶ F'}
    {t' : T' ⟶ Δ[0]} (sq : IsPullback i t u b) (sq' : IsPullback i' t' u' b') {m : T' ⟶ T}
    (hm : m ≫ i = i' ≫ θ ≫ g) : categoricalEquivalences m := by
  have ht (Y : SSet.{u}) (f g : Y ⟶ Δ[0]) : f = g := stdSimplex.isTerminalObj₀.hom_ext _ _
  have pb : IsPullback (sqG.lift i (t ≫ b') (by rw [Category.assoc, hb, sq.w])) t g' b' :=
    IsPullback.of_right (by rw [sqG.lift_fst, hb]; exact sq) (sqG.lift_snd _ _ _) sqG
  refine categoricalEquivalences_of_pullbackMap sq'.flip pb.flip
    (categoricalFibrations_le_quasicategoryIsofibrations _ hu')
    (categoricalFibrations_le_quasicategoryIsofibrations _ (categoricalFibrations.of_isPullback
      sqG hu)) (r := 𝟙 _) (p := 𝟙 _) (q := θ) (by simp) (by rw [Category.comp_id, w])
    (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _) hθ (ht _ _ _)
    (sqG.hom_ext (by simpa using hm) ?_)
  simp only [Category.assoc, sqG.lift_snd, w, sq'.w]
  rw [← Category.assoc, ht _ (m ≫ t) t']

private theorem quasicategory_tensor (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory] :
    (A ⊗ B).Quasicategory :=
  quasicategory_of_innerFibration (snd A B)

private theorem trivialKanFibrations_iff_categorical {X Y : SSet.{u}} (f : X ⟶ Y) :
    trivialKanFibrations f ↔ categoricalFibrations f ∧ categoricalEquivalences f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  rfl

section Corner

variable {F B₀ B₁ A₀ A T : SSet.{u}} {s : F ⟶ B₀} {s' : F ⟶ B₁} {r : A₀ ⟶ B₀} {l : A ⟶ F}
  {l₀ : A ⟶ A₀}

private theorem isPullback_corner (s : F ⟶ B₀) (s' : F ⟶ B₁) (r : A₀ ⟶ B₀) :
    IsPullback (pullback.fst s r) (lift (pullback.snd s r) (pullback.fst s r ≫ s')) (lift s s')
      (r ▷ B₁) := by
  refine ⟨⟨by ext1 <;> simp [pullback.condition]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ pullback.lift c.fst (c.snd ≫ fst _ _) ?_) (fun c ↦ pullback.lift_fst _ _ _)
    (fun c ↦ ?_) fun c m h₁ h₂ ↦ pullback.hom_ext ?_ ?_⟩⟩
  · simpa using c.condition =≫ fst _ _
  · have := c.condition =≫ snd _ _
    ext1 <;> simp_all
  · simpa using h₁
  · simpa using h₂ =≫ fst _ _

private theorem categoricalFibrations_corner (hs : categoricalFibrations (lift s s'))
    {w : l ≫ s = l₀ ≫ r} (hl : trivialKanFibrations (pullback.lift l l₀ w)) :
    categoricalFibrations (lift l₀ (l ≫ s')) := by
  have h : lift l₀ (l ≫ s') = pullback.lift l l₀ w ≫
      lift (pullback.snd s r) (pullback.fst s r ≫ s') := by ext1 <;> simp
  rw [h]
  exact categoricalFibrations.comp_mem _ _ ((trivialKanFibrations_iff_categorical _).1 hl).1
    (categoricalFibrations.of_isPullback (isPullback_corner s s' r) hs)

/-- Consider categorical fibrations `F ⟶ B₀ ⊗ B₁` and `F' ⟶ B₀' ⊗ B₁'`, and trivial Kan fibrations
`A ⟶ F ×_{B₀} A₀` and `A' ⟶ F' ×_{B₀'} A₀'`. Suppose that compatible maps between these data are
categorical equivalences on `A`, `A₀` and `B₁`. Then the map between the fibers of `F` and `F'`
over a vertex that comes from `A₀ ⊗ B₁` is a categorical equivalence. -/
theorem categoricalEquivalences_fiber_of_corner [B₀.Quasicategory] [B₁.Quasicategory]
    [A₀.Quasicategory] {F' B₀' B₁' A₀' A' T' : SSet.{u}} [B₀'.Quasicategory] [B₁'.Quasicategory]
    [A₀'.Quasicategory] (hs : categoricalFibrations (lift s s')) {w : l ≫ s = l₀ ≫ r}
    (hl : trivialKanFibrations (pullback.lift l l₀ w)) {σ : F' ⟶ B₀'} {σ' : F' ⟶ B₁'}
    {ρ : A₀' ⟶ B₀'} {k : A' ⟶ F'} {k₀ : A' ⟶ A₀'} (hσ : categoricalFibrations (lift σ σ'))
    {w' : k ≫ σ = k₀ ≫ ρ} (hk : trivialKanFibrations (pullback.lift k k₀ w')) {c : F ⟶ F'}
    {c₁ : B₁ ⟶ B₁'} {a₀ : A₀ ⟶ A₀'} {a : A ⟶ A'} (h₁ : c ≫ σ' = s' ≫ c₁) (ha : a ≫ k = l ≫ c)
    (ha₀ : a ≫ k₀ = l₀ ≫ a₀) (ea : categoricalEquivalences a) (ea₀ : categoricalEquivalences a₀)
    (ec₁ : categoricalEquivalences c₁) (x : Δ[0] ⟶ A₀) (y : Δ[0] ⟶ B₁) {i : T ⟶ F} {t : T ⟶ Δ[0]}
    (sq : IsPullback i t (lift s s') (lift (x ≫ r) y)) {i' : T' ⟶ F'} {t' : T' ⟶ Δ[0]}
    (sq' : IsPullback i' t' (lift σ σ') (lift (x ≫ a₀ ≫ ρ) (y ≫ c₁))) {m : T ⟶ T'}
    (hm : m ≫ i' = i ≫ c) : categoricalEquivalences m := by
  have ht (Y : SSet.{u}) (f g : Y ⟶ Δ[0]) : f = g := stdSimplex.isTerminalObj₀.hom_ext _ _
  have := quasicategory_tensor B₀ B₁
  have := quasicategory_tensor A₀ B₁
  have := quasicategory_tensor B₀' B₁'
  have := quasicategory_tensor A₀' B₁'
  have hA := categoricalFibrations_corner hs hl
  have hA' := categoricalFibrations_corner hσ hk
  let R := IsPullback.of_hasPullback (lift l₀ (l ≫ s')) (lift x y)
  let R' := IsPullback.of_hasPullback (lift k₀ (k ≫ σ')) (lift (x ≫ a₀) (y ≫ c₁))
  let n := sq.lift (pullback.fst (lift l₀ (l ≫ s')) (lift x y) ≫ l) (pullback.snd _ _) (by
    simpa [w] using pullback.condition (f := lift l₀ (l ≫ s')) (g := lift x y) =≫ (r ▷ B₁))
  let n' := sq'.lift (pullback.fst (lift k₀ (k ≫ σ')) (lift (x ≫ a₀) (y ≫ c₁)) ≫ k)
    (pullback.snd _ _) (by
      simpa [w'] using pullback.condition (f := lift k₀ (k ≫ σ')) (g := lift (x ≫ a₀) (y ≫ c₁))
        =≫ (ρ ▷ B₁'))
  have hn : categoricalEquivalences n := categoricalEquivalences_fiber_of_gap hs hA
    (isPullback_corner s s' r) ((trivialKanFibrations_iff_categorical _).1 hl).2 (by ext1 <;> simp)
    (by ext1 <;> simp) sq R (by simp [n])
  have hn' : categoricalEquivalences n' := categoricalEquivalences_fiber_of_gap hσ hA'
    (isPullback_corner σ σ' ρ) ((trivialKanFibrations_iff_categorical _).1 hk).2 (by ext1 <;> simp)
    (by ext1 <;> simp) sq' R' (by simp [n'])
  let mR := R'.lift (pullback.fst _ _ ≫ a) (pullback.snd (lift l₀ (l ≫ s')) (lift x y)) (by
    simpa [ha₀, reassoc_of% ha, h₁] using
      pullback.condition (f := lift l₀ (l ≫ s')) (g := lift x y) =≫ (a₀ ⊗ₘ c₁))
  have hmR : categoricalEquivalences mR := categoricalEquivalences_of_pullbackMap R.flip R'.flip
    (categoricalFibrations_le_quasicategoryIsofibrations _ hA)
    (categoricalFibrations_le_quasicategoryIsofibrations _ hA') (r := 𝟙 _) (p := a₀ ⊗ₘ c₁)
    (q := a) (by ext1 <;> simp) (by ext1 <;> simp [ha₀, reassoc_of% ha, h₁])
    (categoricalEquivalences.id_mem _) (categoricalEquivalences.tensorHom ea₀ ec₁) ea
    (ht _ _ _) (R'.lift_fst _ _ _)
  refine categoricalEquivalences.of_precomp n m hn ?_
  have : n ≫ m = mR ≫ n' := sq'.hom_ext (by simp [n, n', mR, hm, ha]) (ht _ _ _)
  rw [this]
  exact categoricalEquivalences.comp_mem _ _ hmR hn'

end Corner

end HigherAlgebra.Quasicategory
