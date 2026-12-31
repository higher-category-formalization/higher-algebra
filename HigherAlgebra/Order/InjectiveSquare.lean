module

public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import Mathlib.Order.Hom.Basic
import Mathlib.Order.Hom.WithTopBot
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Commutative squares of finite linear orders

Fix an embedding `μ : S ↪o T` and a monotone map `ν : S →o R`. A completion of the square consists
of a monotone map `T → A` and an embedding `R → A` agreeing on `S`. Its target may have points
outside both images.

We contract the category by moving the images of elements of `T` down through the levels of
`R`. Each image must stay above the levels forced by the square. For consecutive cuts there
is a common refinement given by the joint image of the two pairs of maps.
-/

@[expose] public section

open CategoryTheory HigherToposTheory

universe u

namespace HigherAlgebra

variable {S T R : Type u} [LinearOrder S] [LinearOrder T] [LinearOrder R]

/-- A commutative square of linear orders with left map `ν` and injective horizontal maps.
The upper edge is `μ` and the lower edge is `base`. -/
structure OrderedSquare (μ : S ↪o T) (ν : S →o R) where
  /-- The lower right corner. -/
  target : Type u
  /-- The order of the target. -/
  [order : LinearOrder target]
  /-- The target is finite. -/
  [finite : Finite target]
  /-- The right edge of the square. -/
  side : T →o target
  /-- The lower edge of the square. -/
  base : R ↪o target
  /-- The two composites agree. -/
  comm : ∀ s, side (μ s) = base (ν s)

attribute [instance] OrderedSquare.order OrderedSquare.finite

namespace OrderedSquare

variable {μ : S ↪o T} {ν : S →o R}

/-- A map of squares fixes the two sources and commutes with both maps into the target. -/
@[ext]
structure Hom (X Y : OrderedSquare μ ν) : Type (u + 1) where
  /-- The monotone map of targets. -/
  map : X.target →o Y.target
  /-- The triangle over `T`. -/
  side : ∀ t, map (X.side t) = Y.side t
  /-- The triangle over `R`. -/
  base : ∀ r, map (X.base r) = Y.base r

instance : SmallCategory (OrderedSquare μ ν) where
  Hom := Hom
  id _ := ⟨OrderHom.id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f g := ⟨g.map.comp f.map, fun t ↦ (congrArg g.map (f.side t)).trans (g.side t),
    fun r ↦ (congrArg g.map (f.base r)).trans (g.base r)⟩

noncomputable section

/-! ### Comparing two deformations by their joint image -/

variable (F G : OrderedSquare μ ν ⥤ OrderedSquare μ ν)

/-- Both deformations put every pair of labels in compatible orders. -/
private def Compatible : Prop :=
  ∀ (X : OrderedSquare μ ν) t r,
    ((F.obj X).side t ≤ (F.obj X).base r ∧ (G.obj X).side t ≤ (G.obj X).base r) ∨
    ((F.obj X).base r ≤ (F.obj X).side t ∧ (G.obj X).base r ≤ (G.obj X).side t)

private def pairs (X : OrderedSquare μ ν) : Set ((F.obj X).target × (G.obj X).target) :=
  Set.range (fun t ↦ ((F.obj X).side t, (G.obj X).side t)) ∪
  Set.range (fun r ↦ ((F.obj X).base r, (G.obj X).base r))

private theorem pairs_chain (hc : Compatible F G) (X : OrderedSquare μ ν) :
    IsChain (· < ·) (pairs F G X) := by
  intro a ha b hb hab
  suffices a ≤ b ∨ b ≤ a from this.imp (fun h ↦ lt_of_le_of_ne h hab)
    (fun h ↦ lt_of_le_of_ne h hab.symm)
  rcases ha with ⟨t, rfl⟩ | ⟨r, rfl⟩ <;> rcases hb with ⟨t', rfl⟩ | ⟨r', rfl⟩
  · exact (le_total t t').imp (fun h ↦ ⟨(F.obj X).side.monotone h, (G.obj X).side.monotone h⟩)
      (fun h ↦ ⟨(F.obj X).side.monotone h, (G.obj X).side.monotone h⟩)
  · exact hc X t r'
  · exact (hc X t' r).symm
  · exact (le_total r r').imp (fun h ↦ ⟨(F.obj X).base.monotone h, (G.obj X).base.monotone h⟩)
      (fun h ↦ ⟨(F.obj X).base.monotone h, (G.obj X).base.monotone h⟩)

private def joint (hc : Compatible F G) (X : OrderedSquare μ ν) : OrderedSquare μ ν where
  target := pairs F G X
  order := (pairs_chain F G hc X).linearOrder
  side := ⟨fun t ↦ ⟨(_, _), Or.inl ⟨t, rfl⟩⟩,
    fun _ _ h ↦ ⟨(F.obj X).side.monotone h, (G.obj X).side.monotone h⟩⟩
  base := OrderEmbedding.ofStrictMono (fun r ↦ ⟨(_, _), Or.inr ⟨r, rfl⟩⟩) (by
    intro r s hrs
    exact lt_of_le_of_ne ⟨(F.obj X).base.monotone hrs.le, (G.obj X).base.monotone hrs.le⟩
      (fun h ↦ hrs.ne ((F.obj X).base.injective (congrArg (fun a ↦ a.val.1) h))))
  comm s := Subtype.ext (Prod.ext ((F.obj X).comm s) ((G.obj X).comm s))

private def jointFunctor (hc : Compatible F G) : OrderedSquare μ ν ⥤ OrderedSquare μ ν where
  obj := joint F G hc
  map {X Y} f := by
    have mem : ∀ a : pairs F G X, ((F.map f).map a.val.1, (G.map f).map a.val.2) ∈ pairs F G Y := by
      rintro ⟨_, ⟨t, rfl⟩ | ⟨r, rfl⟩⟩
      · exact Or.inl ⟨t, Prod.ext ((F.map f).side t).symm ((G.map f).side t).symm⟩
      · exact Or.inr ⟨r, Prod.ext ((F.map f).base r).symm ((G.map f).base r).symm⟩
    exact ⟨⟨fun a ↦ ⟨_, mem a⟩,
      fun _ _ h ↦ ⟨(F.map f).map.monotone h.1, (G.map f).map.monotone h.2⟩⟩,
      fun t ↦ Subtype.ext (Prod.ext ((F.map f).side t) ((G.map f).side t)),
      fun r ↦ Subtype.ext (Prod.ext ((F.map f).base r) ((G.map f).base r))⟩
  map_id X := by
    rw [F.map_id X, G.map_id X]
    rfl
  map_comp f g := by
    rw [F.map_comp, G.map_comp]
    rfl

private theorem compare (hc : Compatible F G) : Zigzag F G := by
  have fst : jointFunctor F G hc ⟶ F :=
    { app := fun _ ↦ ⟨⟨fun a ↦ a.val.1, fun _ _ h ↦ h.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      naturality := fun _ _ _ ↦ rfl }
  have snd : jointFunctor F G hc ⟶ G :=
    { app := fun _ ↦ ⟨⟨fun a ↦ a.val.2, fun _ _ h ↦ h.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      naturality := fun _ _ _ ↦ rfl }
  exact (Zigzag.of_hom fst).symm.trans (Zigzag.of_hom snd)

/-! ### Bounds from the prescribed part of the square -/

private abbrev Endpoints (A : Type u) := WithTop (WithBot A)

private def incl (A : Type u) [LinearOrder A] : A ↪o Endpoints A :=
  OrderEmbedding.ofStrictMono (fun a ↦ ((a : WithBot A) : WithTop (WithBot A)))
    (fun _ _ h ↦ WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr h))

private def extend {A B : Type u} [LinearOrder A] [LinearOrder B] (f : A →o B) :
    Endpoints A →o Endpoints B :=
  ⟨WithTop.map (WithBot.map f), f.monotone.withBot_map.withTop_map⟩

variable (μ ν) [Fintype S]

/-- The least possible image of each element of `T`. It is the new bottom element if there
is no prescribed value to its left. -/
private def floorMap : T →o Endpoints R where
  toFun t := (Finset.univ.filter fun s ↦ μ s ≤ t).sup (fun s ↦ incl R (ν s))
  monotone' _ _ h := Finset.sup_mono (fun _ hs ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.trans h⟩)

private theorem floor_comm (s : S) : floorMap μ ν (μ s) = incl R (ν s) := by
  apply le_antisymm
  · refine Finset.sup_le fun i hi ↦ ?_
    exact (incl R).monotone (ν.monotone (μ.le_iff_le.mp (Finset.mem_filter.mp hi).2))
  · exact Finset.le_sup (f := fun i ↦ incl R (ν i))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_rfl⟩)

variable {μ ν}

private theorem floor_le (X : OrderedSquare μ ν) (t : T) :
    extend X.base.toOrderHom (floorMap μ ν t) ≤ incl X.target (X.side t) := by
  have hl : floorMap μ ν t = ⊥ ∨ ∃ s, μ s ≤ t ∧ floorMap μ ν t = incl R (ν s) := by
    let A := Finset.univ.filter fun s ↦ μ s ≤ t
    by_cases ha : A.Nonempty
    · obtain ⟨s, hs, hmax⟩ := A.exists_max_image (fun s ↦ incl R (ν s)) ha
      exact Or.inr ⟨s, (Finset.mem_filter.mp hs).2,
        le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun i ↦ incl R (ν i)) hs)⟩
    · left
      change A.sup _ = _
      rw [Finset.not_nonempty_iff_eq_empty.mp ha, Finset.sup_empty]
  rcases hl with he | ⟨s, hs, he⟩
  · rw [he]
    exact bot_le
  · rw [he]
    change incl X.target (X.base (ν s)) ≤ _
    rw [← X.comm]
    exact (incl X.target).monotone (X.side.monotone hs)

private def first [Finite R] (μ : S ↪o T) (ν : S →o R) : OrderedSquare μ ν where
  target := Endpoints R
  side := floorMap μ ν
  base := incl R
  comm := floor_comm μ ν

/-- The new height of `t` is bounded by the cut, except when a value forced by `μ` and `ν`
is already higher. -/
private def clipped (d : Endpoints R) (X : OrderedSquare μ ν) (t : T) : Endpoints X.target :=
  min (incl X.target (X.side t)) (extend X.base.toOrderHom (max (floorMap μ ν t) d))

private def clipObj (d : Endpoints R) (X : OrderedSquare μ ν) : OrderedSquare μ ν where
  target := Endpoints X.target
  side := ⟨clipped d X, fun _ _ h ↦ min_le_min ((incl _).monotone (X.side.monotone h))
    ((extend X.base.toOrderHom).monotone (max_le_max ((floorMap μ ν).monotone h) le_rfl))⟩
  base := X.base.trans (incl X.target)
  comm s := by
    change clipped d X (μ s) = incl X.target (X.base (ν s))
    rw [clipped, X.comm, floor_comm]
    exact min_eq_left ((extend X.base.toOrderHom).monotone (le_max_left (incl R (ν s)) d))

omit [Fintype S] in
private theorem extend_base {X Y : OrderedSquare μ ν} (f : X ⟶ Y) (r : Endpoints R) :
    extend f.map (extend X.base.toOrderHom r) = extend Y.base.toOrderHom r := by
  induction r using WithTop.recTopCoe with
  | top => rfl
  | coe r =>
    induction r using WithBot.recBotCoe with
    | bot => rfl
    | coe a => exact congrArg (incl Y.target) (f.base a)

private def clip (d : Endpoints R) : OrderedSquare μ ν ⥤ OrderedSquare μ ν where
  obj := clipObj d
  map {X Y} f := by
    refine ⟨extend f.map, fun t ↦ ?_, fun r ↦ congrArg (incl Y.target) (f.base r)⟩
    change extend f.map (clipped d X t) = clipped d Y t
    rw [clipped, clipped, (extend f.map).monotone.map_min, extend_base f]
    exact congrArg (fun a ↦ min (incl Y.target a) _) (f.side t)
  map_id X := by
    apply Hom.ext
    apply OrderHom.ext
    funext a
    induction a using WithTop.recTopCoe with
    | top => rfl
    | coe a =>
      induction a using WithBot.recBotCoe with
      | bot => rfl
      | coe => rfl
  map_comp f g := by
    apply Hom.ext
    apply OrderHom.ext
    funext a
    induction a using WithTop.recTopCoe with
    | top => rfl
    | coe a =>
      induction a using WithBot.recBotCoe with
      | bot => rfl
      | coe => rfl

/-! ### A zigzag from the least extension to the original square -/

/-- At consecutive cuts no fixed label can lie strictly between the old and new position
of a moving label. Thus the joint image is linearly ordered. -/
private theorem adjacent {a b : Endpoints R} (hab : a ≤ b) (gap : ∀ d < b, d ≤ a) :
    Zigzag (clip a : OrderedSquare μ ν ⥤ _) (clip b) := by
  apply compare
  intro X t r
  let E := extend X.base.toOrderHom
  have hm : Monotone E := E.monotone
  change (clipped a X t ≤ E (incl R r) ∧ clipped b X t ≤ E (incl R r)) ∨
    (E (incl R r) ≤ clipped a X t ∧ E (incl R r) ≤ clipped b X t)
  have move : clipped a X t ≤ clipped b X t := min_le_min le_rfl (hm (max_le_max le_rfl hab))
  rcases le_or_gt (clipped b X t) (E (incl R r)) with h | h
  · exact Or.inl ⟨move.trans h, h⟩
  refine Or.inr ⟨?_, h.le⟩
  obtain ⟨ht, hc⟩ := lt_min_iff.mp h
  refine le_min ht.le (hm ?_)
  have hr : incl R r < max (floorMap μ ν t) b := lt_of_not_ge fun h' ↦ hc.not_ge (hm h')
  rcases lt_max_iff.mp hr with he | he
  · exact he.le.trans (le_max_left _ _)
  · exact (gap _ he).trans (le_max_right _ _)

private theorem fromBottom [Finite R] (d : Endpoints R) :
    Zigzag (clip ⊥ : OrderedSquare μ ν ⥤ _) (clip d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    by_cases h : d = ⊥
    · subst d
      exact Zigzag.refl _
    · have hlt : ⊥ < d := lt_of_le_of_ne bot_le (Ne.symm h)
      obtain ⟨a, ha, hamax⟩ := (Set.toFinite (Set.Iio d)).exists_maximal ⟨⊥, hlt⟩
      exact (ih a ha).trans (adjacent ha.le (fun b hb ↦
        le_of_not_gt (fun hba ↦ hba.not_ge (hamax hb hba.le))))

private theorem top_eq (X : OrderedSquare μ ν) (t : T) :
    clipped ⊤ X t = incl X.target (X.side t) := by
  rw [clipped, max_eq_right le_top]
  exact min_eq_left le_top

private theorem bot_eq (X : OrderedSquare μ ν) (t : T) :
    clipped ⊥ X t = extend X.base.toOrderHom (floorMap μ ν t) := by
  rw [clipped, max_eq_left bot_le]
  exact min_eq_right (floor_le X t)

private def toTop :
    𝟭 (OrderedSquare μ ν) ⟶ clip ⊤ where
  app X := ⟨(incl X.target).toOrderHom, fun t ↦ (top_eq X t).symm, fun _ ↦ rfl⟩
  naturality _ _ _ := rfl

private def fromFirst [Finite R] :
    (Functor.const (OrderedSquare μ ν)).obj (first μ ν) ⟶ clip ⊥ where
  app X := ⟨extend X.base.toOrderHom, fun t ↦ (bot_eq X t).symm, fun _ ↦ rfl⟩
  naturality X Y f := by
    apply Hom.ext
    apply OrderHom.ext
    exact funext fun r ↦ (extend_base f r).symm

end

/-- For any monotone map `ν` and order embedding `μ` of finite linear orders, the category of
commutative squares with top edge `μ`, left edge `ν` and injective bottom edge has weakly
contractible nerve. -/
theorem isWeaklyContractible_nerve [Finite S] [Finite T] [Finite R] (μ : S ↪o T) (ν : S →o R) :
    IsWeaklyContractible (nerve (OrderedSquare μ ν)) := by
  let _ := Fintype.ofFinite S
  apply isWeaklyContractible_nerve_of_zigzag_const (first μ ν)
  exact (Zigzag.of_hom toTop).trans ((fromBottom ⊤).symm.trans (Zigzag.of_hom fromFirst).symm)

end OrderedSquare

end HigherAlgebra
