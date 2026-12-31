module

public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Preorder.Chain

/-!
# Ordered spans with a surjective left leg

A span of linear orders `S ← A → T` gives a chain in the product order on `S × T`.
A map of spans gives an inclusion of chains, even when several elements of `A` have the
same image. The map to the image gives the first natural transformation in the contraction.

Fix the least element of `T`. Starting at the first row of `S`, adjoin the least element to
the row and then discard the other entries in that row. At each step all the earlier rows
already have only the least element, so both modifications still give chains.
-/

@[expose] public section

open CategoryTheory HigherToposTheory

universe u

namespace HigherAlgebra

/-- Spans of monotone maps whose left leg is surjective. The predicate `P` specifies which
apex types are admitted, for example all finite types or all types. -/
structure OrderedSpan (S T : Type u) [LinearOrder S] [LinearOrder T] (P : Type u → Prop) where
  /-- The common source of the two maps. -/
  apex : Type u
  /-- The order on the source. -/
  [order : LinearOrder apex]
  /-- The restriction on the size of the source. -/
  allowed : P apex
  /-- The map to the first order. -/
  left : apex →o S
  /-- The map to the second order. -/
  right : apex →o T
  /-- Every element of the first order occurs. -/
  onto : Function.Surjective left

attribute [instance] OrderedSpan.order

namespace OrderedSpan

variable {S T : Type u} [LinearOrder S] [LinearOrder T] {P : Type u → Prop}

/-- A monotone map of sources commuting with both maps. -/
@[ext]
structure Hom (X Y : OrderedSpan S T P) : Type (u + 1) where
  /-- The map of sources. -/
  map : X.apex →o Y.apex
  /-- The first triangle. -/
  left : ∀ a, Y.left (map a) = X.left a
  /-- The second triangle. -/
  right : ∀ a, Y.right (map a) = X.right a

instance : SmallCategory (OrderedSpan S T P) where
  Hom := Hom
  id _ := ⟨OrderHom.id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f g := ⟨g.map.comp f.map, fun a ↦ (g.left _).trans (f.left a),
    fun a ↦ (g.right _).trans (f.right a)⟩

private def image (X : OrderedSpan S T P) : Set (S × T) := Set.range (X.left.prod X.right)

private theorem image_mono {X Y : OrderedSpan S T P} (f : X ⟶ Y) : image X ⊆ image Y := by
  rintro _ ⟨i, rfl⟩
  exact ⟨f.map i, Prod.ext (f.left i) (f.right i)⟩

/-- A functorial choice of a chain meeting every row. -/
private structure Chains (S T : Type u) [LinearOrder S] [LinearOrder T] (P : Type u → Prop) where
  points : OrderedSpan S T P → Set (S × T)
  total : ∀ X, IsChain (· < ·) (points X)
  covers : ∀ X s, ∃ t, (s, t) ∈ points X
  mono : ∀ {X Y}, (X ⟶ Y) → points X ⊆ points Y

variable [Finite S] [Finite T] (hP : ∀ A : Type u, Finite A → P A)

private noncomputable def realize (C : Chains S T P) (X : OrderedSpan S T P) :
    OrderedSpan S T P where
  apex := C.points X
  order := (C.total X).linearOrder
  allowed := hP _ inferInstance
  left := ⟨fun a ↦ a.val.1, fun _ _ h ↦ h.1⟩
  right := ⟨fun a ↦ a.val.2, fun _ _ h ↦ h.2⟩
  onto s := by
    obtain ⟨t, ht⟩ := C.covers X s
    exact ⟨⟨(s, t), ht⟩, rfl⟩

private noncomputable def realizeFunctor (C : Chains S T P) :
    OrderedSpan S T P ⥤ OrderedSpan S T P where
  obj := realize hP C
  map f := ⟨⟨fun a ↦ ⟨a.val, C.mono f a.property⟩, fun _ _ h ↦ h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem step {C D : Chains S T P} (h : ∀ X, C.points X ⊆ D.points X) :
    Zigzag (realizeFunctor hP C) (realizeFunctor hP D) :=
  Zigzag.of_hom (show realizeFunctor hP C ⟶ realizeFunctor hP D from
    { app := fun X ↦
        ⟨⟨fun a ↦ ⟨a.val, h X a.property⟩, fun _ _ h ↦ h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      naturality := fun _ _ _ ↦ rfl })

private def images (S T : Type u) [LinearOrder S] [LinearOrder T] (P : Type u → Prop) :
    Chains S T P where
  points := image
  total X := by
    intro a ha b hb hab
    exact ((X.left.prod X.right).monotone.isChain_range ha hb hab).imp
      (fun h ↦ lt_of_le_of_ne h hab) (fun h ↦ lt_of_le_of_ne h hab.symm)
  covers X s := by
    obtain ⟨i, rfl⟩ := X.onto s
    exact ⟨X.right i, i, rfl⟩
  mono f := image_mono f

private theorem toImage :
    Zigzag (𝟭 (OrderedSpan S T P)) (realizeFunctor hP (images S T P)) :=
  Zigzag.of_hom (show 𝟭 (OrderedSpan S T P) ⟶ realizeFunctor hP (images S T P) from
    { app := fun X ↦
        ⟨⟨fun i ↦ ⟨(X.left i, X.right i), i, rfl⟩,
          fun _ _ h ↦ ⟨X.left.monotone h, X.right.monotone h⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      naturality := by
        intro X Y f
        apply Hom.ext
        apply OrderHom.ext
        apply funext
        intro i
        exact Subtype.ext (Prod.ext (f.left i) (f.right i)) })

variable (t : T) (ht : ∀ y, t ≤ y)

/-- Rows in `A` contain the least element, and rows in `B` retain their original entries.
At a transition the two regions can meet in a single row. -/
private def rows (A B : Finset S) (cover : ∀ s, s ∈ A ∨ s ∈ B)
    (sep : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) : Chains S T P where
  points X := {p | (p.1 ∈ A ∧ p.2 = t) ∨ (p.1 ∈ B ∧ p ∈ image X)}
  total X := by
    intro a ha b hb hab
    have cmp {p q : S × T} (hp : p.1 ∈ A ∧ p.2 = t) (hq : q.1 ∈ B) : p ≤ q :=
      ⟨sep _ hp.1 _ hq, hp.2.symm ▸ ht q.2⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rcases le_total a.1 b.1 with h | h
      · exact Or.inl (lt_of_le_of_ne ⟨h, (ha.2.trans hb.2.symm).le⟩ hab)
      · exact Or.inr (lt_of_le_of_ne ⟨h, (hb.2.trans ha.2.symm).le⟩ hab.symm)
    · exact Or.inl (lt_of_le_of_ne (cmp ha hb.1) hab)
    · exact Or.inr (lt_of_le_of_ne (cmp hb ha.1) hab.symm)
    · exact (images S T P).total X ha.2 hb.2 hab
  covers X s := by
    rcases cover s with hs | hs
    · exact ⟨t, Or.inl ⟨hs, rfl⟩⟩
    · obtain ⟨y, hy⟩ := (images S T P).covers X s
      exact ⟨y, Or.inr ⟨hs, hy⟩⟩
  mono f _ hx := hx.imp id (fun h ↦ ⟨h.1, image_mono f h.2⟩)

section

variable [Fintype S]

/-- Move an initial segment of the rows to the least column. Removing the greatest row
of this segment gives the preceding step of the zigzag. -/
private theorem contract (A : Finset S) (hl : ∀ a ∈ A, ∀ b, b ≤ a → b ∈ A) :
    Zigzag (realizeFunctor hP (images S T P))
      (realizeFunctor hP (rows (P := P) t ht A Aᶜ
        (fun s ↦ (em (s ∈ A)).imp id Finset.mem_compl.mpr)
        (fun a ha b hb ↦ le_of_not_gt fun h ↦ Finset.mem_compl.mp hb (hl a ha b h.le)))) := by
  induction A using Finset.strongInductionOn
  case _ A ih =>
    by_cases hn : A.Nonempty
    · let m := A.max' hn
      have hm : m ∈ A := A.max'_mem hn
      have hl' : ∀ a ∈ A.erase m, ∀ b, b ≤ a → b ∈ A.erase m := by
        intro a ha b hba
        obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
        have ham : a < m := lt_of_le_of_ne (A.le_max' a ha) hne
        exact Finset.mem_erase.mpr ⟨(hba.trans_lt ham).ne, hl a ha b hba⟩
      have hc : ∀ s, s ∈ A ∨ s ∈ (A.erase m)ᶜ := by
        intro s
        exact or_iff_not_imp_left.mpr fun h ↦ Finset.mem_compl.mpr
          (fun he ↦ h (Finset.mem_of_mem_erase he))
      have hs : ∀ a ∈ A, ∀ b ∈ (A.erase m)ᶜ, a ≤ b := by
        intro a ha b hb
        apply le_of_not_gt
        intro hba
        exact Finset.mem_compl.mp hb (Finset.mem_erase.mpr
          ⟨(hba.trans_le (A.le_max' a ha)).ne, hl a ha b hba.le⟩)
      let C := rows (P := P) t ht A (A.erase m)ᶜ hc hs
      refine (ih _ (Finset.erase_ssubset hm) hl').trans ((step hP (D := C) ?_).trans
        (step hP (D := C) ?_).symm)
      · exact fun _ _ h ↦ h.imp (fun h ↦ ⟨Finset.mem_of_mem_erase h.1, h.2⟩) id
      · exact fun _ _ h ↦ h.imp id fun h ↦
          ⟨Finset.mem_compl.mpr (fun h' ↦
            Finset.mem_compl.mp h.1 (Finset.mem_of_mem_erase h')), h.2⟩
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hn
      exact step hP fun _ _ h ↦ Or.inr ⟨by simp, h⟩

end

include hP in
/-- The category of ordered spans with a surjective left leg has weakly contractible nerve
whenever the allowed apex types include all finite types. -/
theorem isWeaklyContractible_nerve [Nonempty T] :
    IsWeaklyContractible (nerve (OrderedSpan S T P)) := by
  classical
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite T
  let t : T := Finset.univ.min' Finset.univ_nonempty
  have ht : ∀ y, t ≤ y := fun y ↦ Finset.univ.min'_le y (Finset.mem_univ y)
  let c : OrderedSpan S T P := ⟨S, hP _ inferInstance, OrderHom.id, OrderHom.const _ t,
    Function.surjective_id⟩
  refine isWeaklyContractible_nerve_of_zigzag_const c ((toImage hP).trans
    ((contract hP t ht Finset.univ (by simp)).trans ?_))
  apply Zigzag.of_hom
  refine { app := fun X ↦ ⟨(realize hP _ X).left, fun _ ↦ rfl, ?_⟩, naturality := ?_ }
  · intro i
    rcases i.property with hi | hi
    · exact hi.2.symm
    · exact absurd (Finset.mem_univ _) (Finset.mem_compl.mp hi.1)
  · intro X Y f
    rfl

/-- The nerve of the category of finite linearly ordered spans with a surjective left leg
is weakly contractible. -/
theorem isWeaklyContractible_nerve_finite [Nonempty T] :
    IsWeaklyContractible (nerve (OrderedSpan S T Finite)) :=
  isWeaklyContractible_nerve (fun _ h ↦ h)

/-- The weak contractibility statement also holds without a size restriction on the apex
within the chosen universe. -/
theorem isWeaklyContractible_nerve_all [Nonempty T] :
    IsWeaklyContractible (nerve (OrderedSpan S T (fun _ ↦ True))) :=
  isWeaklyContractible_nerve (fun _ _ ↦ trivial)

end OrderedSpan

end HigherAlgebra
