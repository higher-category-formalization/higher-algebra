module

public import HigherAlgebra.Operad.OperadMap
import all HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter3.RelativeNerveCocartesian
public import HigherToposTheory.Chapter4.PushoutPasting
import HigherAlgebra.Quasicategory.RelativeNerveCylinder
import HigherToposTheory.Chapter3.RelativeNerveFibrations
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter1.MappingSpaces

/-!
# Operators for free resolutions

Orders on fibers of composites, transport of operad maps and coCartesian edges,
and the order maps and products of nerves used in the augmented bar construction.
-/

@[expose] public section
open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

/-- Order relation induced by position in a list. -/
def listRel {α : Type u} [DecidableEq α] (l : List α) (a b : α) : Prop :=
  letI : BEq α := instBEqOfDecidableEq
  a ∈ l ∧ b ∈ l ∧ l.idxOf a ≤ l.idxOf b

private theorem idxOf_map_injective {α β : Type u} [DecidableEq α] [DecidableEq β]
    [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = a
    · subst h; simp
    · have h' : f x ≠ f a := fun he ↦ h (hf he)
      rw [List.map_cons, List.idxOf_cons_ne _ h', List.idxOf_cons_ne _ h, ih]

private theorem listRel_append_iff {α : Type u} [DecidableEq α] {l₁ l₂ : List α}
    (hd : l₁.Disjoint l₂) {a b : α} :
    listRel (l₁ ++ l₂) a b ↔
      listRel l₁ a b ∨ listRel l₂ a b ∨ (a ∈ l₁ ∧ b ∈ l₂) := by
  let : BEq α := instBEqOfDecidableEq
  have h1 {x : α} (hx : x ∈ l₁) : (l₁ ++ l₂).idxOf x = l₁.idxOf x :=
    List.idxOf_append_of_mem hx
  have h2 {x : α} (hx : x ∈ l₂) : (l₁ ++ l₂).idxOf x = l₁.length + l₂.idxOf x :=
    List.idxOf_append_of_notMem (fun h ↦ hd h hx)
  have hlt {x : α} (hx : x ∈ l₁) : l₁.idxOf x < l₁.length := List.idxOf_lt_length_of_mem hx
  constructor
  · rintro ⟨ha, hb, hle⟩
    rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
    · rw [h1 ha, h1 hb] at hle; exact .inl ⟨ha, hb, hle⟩
    · exact .inr (.inr ⟨ha, hb⟩)
    · rw [h2 ha, h1 hb] at hle
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hle) (hlt hb))
        (Nat.lt_irrefl _)
    · rw [h2 ha, h2 hb] at hle; exact .inr (.inl ⟨ha, hb, Nat.le_of_add_le_add_left hle⟩)
  · rintro (⟨ha, hb, hle⟩ | ⟨ha, hb, hle⟩ | ⟨ha, hb⟩)
    · exact ⟨List.mem_append_left _ ha, List.mem_append_left _ hb, by rwa [h1 ha, h1 hb]⟩
    · exact ⟨List.mem_append_right _ ha, List.mem_append_right _ hb, by
        rw [h2 ha, h2 hb]; exact Nat.add_le_add_left hle _⟩
    · exact ⟨List.mem_append_left _ ha, List.mem_append_right _ hb, by
        rw [h1 ha, h2 hb]; exact Nat.le_trans (Nat.le_of_lt (hlt ha)) (Nat.le_add_right _ _)⟩

private theorem listRel_flatMap_iff {α β : Type u} [DecidableEq α] [DecidableEq β]
    {bs : List β} (hbs : bs.Nodup) {g : β → List α}
    (hdisj : ∀ b₁ b₂, b₁ ≠ b₂ → (g b₁).Disjoint (g b₂)) {a b : α} :
    listRel (bs.flatMap g) a b ↔
      ∃ i j, a ∈ g i ∧ b ∈ g j ∧ listRel bs i j ∧ (i = j → listRel (g i) a b) := by
  let : BEq α := instBEqOfDecidableEq
  let : BEq β := instBEqOfDecidableEq
  induction bs with
  | nil =>
    simp [listRel]
  | cons x xs ih =>
    rw [List.nodup_cons] at hbs
    have hdisjHead : (g x).Disjoint (xs.flatMap g) := by
      intro z hz1 hz2
      rw [List.mem_flatMap] at hz2
      obtain ⟨y, hy, hz2⟩ := hz2
      exact hdisj x y (fun h ↦ hbs.1 (h ▸ hy)) hz1 hz2
    have hih := ih hbs.2
    rw [List.flatMap_cons, listRel_append_iff hdisjHead]
    constructor
    · rintro (h | h | ⟨ha, hb⟩)
      · exact ⟨x, x, h.1, h.2.1, ⟨List.mem_cons_self, List.mem_cons_self, le_rfl⟩, fun _ ↦ h⟩
      · obtain ⟨i, j, hi, hj, hij, hEq⟩ := hih.1 h
        refine ⟨i, j, hi, hj, ⟨List.mem_cons_of_mem _ hij.1, List.mem_cons_of_mem _ hij.2.1, ?_⟩, hEq⟩
        have hix : i ≠ x := fun h ↦ hbs.1 (h ▸ hij.1)
        have hjx : j ≠ x := fun h ↦ hbs.1 (h ▸ hij.2.1)
        change (x :: xs).idxOf i ≤ (x :: xs).idxOf j
        rw [List.idxOf_cons_ne _ hix.symm, List.idxOf_cons_ne _ hjx.symm]
        exact Nat.succ_le_succ hij.2.2
      · rw [List.mem_flatMap] at hb
        obtain ⟨j, hj, hbj⟩ := hb
        have hjx : j ≠ x := fun h ↦ hbs.1 (h ▸ hj)
        refine ⟨x, j, ha, hbj, ⟨List.mem_cons_self, List.mem_cons_of_mem _ hj, ?_⟩,
          fun h ↦ absurd h.symm hjx⟩
        change (x :: xs).idxOf x ≤ (x :: xs).idxOf j
        rw [List.idxOf_cons_self]; exact Nat.zero_le _
    · rintro ⟨i, j, hi, hj, ⟨him, hjm, hle⟩, hEq⟩
      rcases List.mem_cons.1 him with hix | him' <;> rcases List.mem_cons.1 hjm with hjx | hjm'
      · subst hix; subst hjx; exact .inl (hEq rfl)
      · subst hix; exact .inr (.inr ⟨hi, List.mem_flatMap.2 ⟨j, hjm', hj⟩⟩)
      · have hne : i ≠ x := fun h ↦ hbs.1 (h ▸ him')
        rw [hjx] at hle
        change (x :: xs).idxOf i ≤ (x :: xs).idxOf x at hle
        rw [List.idxOf_cons_ne _ hne.symm, List.idxOf_cons_self] at hle
        exact absurd hle (Nat.not_succ_le_zero _)
      · have hne1 : i ≠ x := fun h ↦ hbs.1 (h ▸ him')
        have hne2 : j ≠ x := fun h ↦ hbs.1 (h ▸ hjm')
        change (x :: xs).idxOf i ≤ (x :: xs).idxOf j at hle
        rw [List.idxOf_cons_ne _ hne1.symm, List.idxOf_cons_ne _ hne2.symm] at hle
        exact .inr (.inl (hih.2 ⟨i, j, hi, hj, ⟨him', hjm', Nat.le_of_succ_le_succ hle⟩, hEq⟩))

theorem isOperadMap_iff_precomp_iso {X Y Z : SSet.{u}}
    (pX : X ⟶ FinitePointed.nerve.{u}) (pY : Y ⟶ FinitePointed.nerve.{u})
    (pZ : Z ⟶ FinitePointed.nerve.{u}) (e : X ≅ Y) (he : e.hom ≫ pY = pX) (f : Y ⟶ Z) :
    IsOperadMap pX pZ (e.hom ≫ f) ↔ IsOperadMap pY pZ f := by
  have hpb : IsPullback e.hom pX pY (𝟙 FinitePointed.nerve.{u}) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, he]⟩
  have heInv : e.inv ≫ pX = pY := by rw [← he, Iso.inv_hom_id_assoc]
  have hpbInv : IsPullback e.inv pY pX (𝟙 FinitePointed.nerve.{u}) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, heInv]⟩
  constructor
  · rintro ⟨hw, hin⟩
    refine ⟨by rw [← heInv, ← hw, Category.assoc, Iso.inv_hom_id_assoc], fun a ha ↦ ?_⟩
    have ha' : IsInertEdge pX (a ≫ e.inv) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨M, N, g, hg, hgi⟩ := ha.1
        exact ⟨M, N, g, by rw [Category.assoc, heInv, hg], hgi⟩
      · have h1 := isCocartesianEdge_of_isPullback hpb (a ≫ e.inv)
          (by simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using ha.2)
        exact h1
    have h := hin (a ≫ e.inv) ha'
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h
  · rintro ⟨hw, hin⟩
    refine ⟨by rw [Category.assoc, hw, he], fun a ha ↦ ?_⟩
    have ha' : IsInertEdge pY (a ≫ e.hom) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨M, N, g, hg, hgi⟩ := ha.1
        exact ⟨M, N, g, by rw [Category.assoc, he, hg], hgi⟩
      · exact isCocartesianEdge_of_isPullback hpbInv (a ≫ e.hom)
          (by simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using ha.2)
    simpa only [Category.assoc] using hin (a ≫ e.hom) ha'

/-- Natural transformations between quasicategory-valued functors preserve coCartesian edges
of the relative nerve projection. -/
theorem isCocartesianEdge_relativeNerveMap {A : Type u} [SmallCategory A]
    {F G : A ⥤ SSet.{u}} (hF : ∀ a, (F.obj a).Quasicategory) (hG : ∀ a, (G.obj a).Quasicategory)
    (η : F ⟶ G) (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F)
    (he : IsCocartesianEdge (relativeNerveProjection F) e) :
    IsCocartesianEdge (relativeNerveProjection G) (e ≫ relativeNerveMap η) := by
  have heq := (RelativeNerve.isCocartesianEdge_iff_isEquivalenceInTarget hF e).1 he
  apply RelativeNerve.isCocartesianEdge_of_isEquivalenceInTarget hG
  let a := (SSet.yonedaEquiv e).base.obj 1
  have : (F.obj a).Quasicategory := hF a
  have : (G.obj a).Quasicategory := hG a
  have hIso : IsIso (SSet.HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (RelativeNerve.edgeTargetValue e)))) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 heq
  have hMap : IsIso (SSet.HomotopyCategory.homMk
      ((Edge.mk' (SSet.yonedaEquiv (RelativeNerve.edgeTargetValue e))).map (η.app a))) :=
    Functor.map_isIso (SSet.mapHomotopyCategory (η.app a))
      (SSet.HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (RelativeNerve.edgeTargetValue e))))
  have hInv : Nonempty (Edge.InvStruct
      ((Edge.mk' (SSet.yonedaEquiv (RelativeNerve.edgeTargetValue e))).map (η.app a))) :=
    (isIso_homMk_iff_nonempty_invStruct _).1 hMap
  obtain ⟨inv⟩ := hInv
  refine ⟨inv.ofEq ?_⟩
  change SSet.yonedaEquiv (RelativeNerve.edgeTargetValue e ≫ η.app a) = _
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- Reindexing a relative nerve preserves and reflects coCartesian edges. -/
theorem isCocartesianEdge_relativeNerveReindex {A B : Type u} [SmallCategory A] [SmallCategory B]
    (Q : A ⥤ B) {F : B ⥤ SSet.{u}} (hF : ∀ b, (F.obj b).Quasicategory)
    (e : (Δ[1] : SSet.{u}) ⟶ relativeNerve (Q ⋙ F)) :
    IsCocartesianEdge (relativeNerveProjection (Q ⋙ F)) e ↔
      IsCocartesianEdge (relativeNerveProjection F) (e ≫ relativeNerveReindex Q F) := by
  rw [RelativeNerve.isCocartesianEdge_iff_isEquivalenceInTarget (fun a ↦ hF (Q.obj a)),
    RelativeNerve.isCocartesianEdge_iff_isEquivalenceInTarget hF]
  exact (RelativeNerve.isEquivalenceInTarget_reindex_iff Q e).symm

/-- The right-adjoint cut pullback `f^*(c) = max { x | f(x) ≤ c }` for a morphism in `Δ_{-∞}`. -/
private def cutPullback {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (hf : f 0 = 0)
    (c : Fin (m + 1)) : Fin (n + 1) :=
  (Finset.univ.filter fun x : Fin (n + 1) ↦ f x ≤ c).max'
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ 0, by rw [hf]; exact Fin.zero_le c⟩⟩

private theorem le_cutPullback_iff {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (hf : f 0 = 0)
    (x : Fin (n + 1)) (c : Fin (m + 1)) :
    x ≤ cutPullback f hf c ↔ f x ≤ c := by
  constructor
  · intro h
    have hmem : cutPullback f hf c ∈ Finset.univ.filter (fun y : Fin (n + 1) ↦ f y ≤ c) :=
      Finset.max'_mem _ _
    exact le_trans (f.monotone h) (Finset.mem_filter.1 hmem).2
  · intro h
    exact Finset.le_max' _ x (Finset.mem_filter.2 ⟨Finset.mem_univ x, h⟩)

private theorem cutPullback_monotone {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (hf : f 0 = 0) :
    Monotone (cutPullback f hf) := fun c₁ c₂ h ↦
  (le_cutPullback_iff f hf _ c₂).2 (le_trans ((le_cutPullback_iff f hf _ c₁).1 le_rfl) h)

private theorem cutPullback_id {n : ℕ} (c : Fin (n + 1)) :
    cutPullback (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) rfl c = c :=
  le_antisymm ((le_cutPullback_iff OrderHom.id rfl _ c).1 le_rfl)
    ((le_cutPullback_iff OrderHom.id rfl c c).2 le_rfl)

private theorem cutPullback_comp {n m k : ℕ}
    (f : Fin (n + 1) →o Fin (m + 1)) (hf : f 0 = 0)
    (g : Fin (m + 1) →o Fin (k + 1)) (hg : g 0 = 0) (c : Fin (k + 1)) :
    cutPullback (g.comp f) (by change g (f 0) = 0; rw [hf, hg]) c =
      cutPullback f hf (cutPullback g hg c) := by
  apply le_antisymm
  · rw [le_cutPullback_iff, le_cutPullback_iff]
    exact (le_cutPullback_iff (g.comp f) _ _ c).1 le_rfl
  · rw [le_cutPullback_iff]
    exact (le_cutPullback_iff g hg _ c).1 ((le_cutPullback_iff f hf _ _).1 le_rfl)

private theorem cutPullback_last {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (hf : f 0 = 0) :
    cutPullback f hf (Fin.last m) = Fin.last n :=
  le_antisymm (Fin.le_last _) ((le_cutPullback_iff f hf (Fin.last n) (Fin.last m)).2 (Fin.le_last _))

private theorem cutPullback_zero_of_pos {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (hf : f 0 = 0)
    (hpos : ∀ i : Fin n, f i.succ ≠ 0) :
    cutPullback f hf 0 = 0 := by
  have hle : f (cutPullback f hf 0) ≤ 0 := (le_cutPullback_iff f hf _ 0).1 le_rfl
  have h0 : f (cutPullback f hf 0) = 0 := le_antisymm hle (Fin.zero_le _)
  by_contra hne
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 hne
  exact hpos i (hi.symm ▸ h0)

/-- Filtering `List.finRange` along a composite with a monotone inner map flattens cleanly. -/
theorem filter_finRange_flatMap_monotone {n m k : ℕ}
    (u : Fin (k + 1) → Fin (m + 1)) (v : Fin (m + 1) → Fin (n + 1))
    (hu : Monotone u) (e : Fin (n + 1)) :
    ((List.finRange (m + 1)).filter (fun d ↦ decide (v d = e))).flatMap
      (fun d ↦ (List.finRange (k + 1)).filter (fun c ↦ decide (u c = d))) =
    (List.finRange (k + 1)).filter (fun c ↦ decide (v (u c) = e)) := by
  have hnodupL : (((List.finRange (m + 1)).filter (fun d ↦ decide (v d = e))).flatMap
      (fun d ↦ (List.finRange (k + 1)).filter (fun c ↦ decide (u c = d)))).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun d _ ↦ (List.nodup_finRange _).filter _, ?_⟩
    exact ((List.nodup_finRange _).filter _).imp fun {d₁ d₂} hne c hc₁ hc₂ ↦ by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc₁ hc₂
      exact hne (hc₁.symm.trans hc₂)
  have hnodupR : ((List.finRange (k + 1)).filter (fun c ↦ decide (v (u c) = e))).Nodup :=
    (List.nodup_finRange _).filter _
  have hperm :
      (((List.finRange (m + 1)).filter (fun d ↦ decide (v d = e))).flatMap
        (fun d ↦ (List.finRange (k + 1)).filter (fun c ↦ decide (u c = d)))).Perm
      ((List.finRange (k + 1)).filter (fun c ↦ decide (v (u c) = e))) := by
    rw [List.perm_ext_iff_of_nodup hnodupL hnodupR]
    intro c
    simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨d, hd, hcd⟩ ↦ hcd ▸ hd, fun h ↦ ⟨u c, h, rfl⟩⟩
  have hpwR : ((List.finRange (k + 1)).filter (fun c ↦ decide (v (u c) = e))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hpwL : (((List.finRange (m + 1)).filter (fun d ↦ decide (v d = e))).flatMap
      (fun d ↦ (List.finRange (k + 1)).filter (fun c ↦ decide (u c = d)))).Pairwise (· < ·) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun d _ ↦ (List.pairwise_lt_finRange _).filter _, ?_⟩
    exact ((List.pairwise_lt_finRange _).filter _).imp fun {d₁ d₂} hlt c₁ hc₁ c₂ hc₂ ↦ by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc₁ hc₂
      by_contra hge
      have hle : c₂ ≤ c₁ := not_lt.1 hge
      have hu_le : u c₂ ≤ u c₁ := hu hle
      rw [hc₁, hc₂] at hu_le
      exact not_lt.2 hu_le hlt
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd (lt_trans h1 h2) (lt_irrefl _)) hpwL hpwR

/-- Product comparison in the direction used by the bar action. -/
abbrev barNerveProdIso (A B : Type u) [SmallCategory A] [SmallCategory B] :
    nerve A ⊗ nerve B ≅ nerve (A × B) :=
  (HigherToposTheory.nerveProdIso A B).symm

theorem barNerveProdIso_inv_comp_fst {A B : Type u} [SmallCategory A] [SmallCategory B] :
    (barNerveProdIso A B).inv ≫ fst (nerve A) (nerve B) =
      nerveMap (CategoryTheory.Prod.fst A B) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

theorem barNerveProdIso_inv_comp_snd {A B : Type u} [SmallCategory A] [SmallCategory B] :
    (barNerveProdIso A B).inv ≫ snd (nerve A) (nerve B) =
      nerveMap (CategoryTheory.Prod.snd A B) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

theorem barNerveProdIso_hom_comp_snd {A B : Type u} [SmallCategory A] [SmallCategory B] :
    (barNerveProdIso A B).hom ≫ nerveMap (CategoryTheory.Prod.snd A B) =
      snd (nerve A) (nerve B) := by
  rw [← barNerveProdIso_inv_comp_snd, Iso.hom_inv_id_assoc]

theorem barNerveProdIso_hom_comp_fst {A B : Type u} [SmallCategory A] [SmallCategory B] :
    (barNerveProdIso A B).hom ≫ nerveMap (CategoryTheory.Prod.fst A B) =
      fst (nerve A) (nerve B) := by
  rw [← barNerveProdIso_inv_comp_fst, Iso.hom_inv_id_assoc]

theorem barNerveProdIso_naturality {A₁ A₂ B₁ B₂ : Type u}
    [SmallCategory A₁] [SmallCategory A₂] [SmallCategory B₁] [SmallCategory B₂]
    (F : A₁ ⥤ A₂) (G : B₁ ⥤ B₂) :
    (nerveMap F ⊗ₘ nerveMap G) ≫ (barNerveProdIso A₂ B₂).hom =
      (barNerveProdIso A₁ B₁).hom ≫ nerveMap (Functor.prod F G) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
  change (nerveProdComparison A₂ B₂).app d (p.1 ⋙ F, p.2 ⋙ G) =
    ((nerveProdComparison A₁ B₁).app d p) ⋙ Functor.prod F G
  erw [HigherToposTheory.nerveProdComparison_app, HigherToposTheory.nerveProdComparison_app]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    apply Prod.ext <;> (simp; rfl)

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint
