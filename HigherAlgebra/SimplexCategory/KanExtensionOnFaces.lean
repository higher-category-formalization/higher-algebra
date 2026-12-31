module

public import HigherAlgebra.Limits.ColimitConeAt
public import HigherAlgebra.SimplexCategory.Faces
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherAlgebra.Limits.KanExtensionAtObject
import HigherAlgebra.Nerve.Cones
import HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Kan extensions on the truncated augmented simplex category

Let `D` be the opposite of the category of the finite ordinals `[k]` with `-1 ≤ k ≤ n`. The faces of
the `n`-simplex, with the empty face, give a functor from the opposite of `Face n` to `D`. For a
functor `F` from the nerve of `D` to a quasicategory we prove two criteria on the restriction of `F`
to the faces.

* `F` is a left Kan extension from the objects `[k]` with `0 ≤ k` if and only if the restriction is
  a colimit cone at the empty face (`isPointwiseLeftKan_iff_isColimitConeAt_faces`).
* `F` is a right Kan extension from the objects `[k]` with `k ≤ n - 1` if and only if the
  restriction is a limit cone at the whole simplex
  (`isPointwiseRightKan_iff_isLimitDiagram_faces`).

For the first criterion, `[-1]` is the cone point of `D`, and the source functor from the injective
maps to `[n]` is cofinal. For the second criterion, the only condition is at `[n]`, and every map
from `[k]` to `[n]` factors through its image.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.SimplicialSet
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.SimplexCategory

noncomputable section

/-- The property of a finite ordinal `[k]` with `-1 ≤ k` to satisfy `k ≤ n`. -/
abbrev augmentedTruncated (n : ℕ) : ObjectProperty AugmentedSimplexCategory :=
  fun a ↦ augmentedSimplexDegree a ≤ n

/-- The opposite of the category of the finite ordinals `[k]` with `-1 ≤ k ≤ n`. -/
abbrev AugmentedTruncatedOp (n : ℕ) : Type u :=
  (AsSmall.{u} (augmentedTruncated n).FullSubcategory)ᵒᵖ

/-- The number `k` of an object `[k]`. -/
abbrev truncatedDegree {n : ℕ} (x : (nerve (AugmentedTruncatedOp.{u} n)).HomotopyCategory) : ℤ :=
  augmentedSimplexDegree (AsSmall.down.obj ((HomotopyCategory.objEquiv x).obj 0).unop).obj

variable {n : ℕ}

/-- The source of a face of the `n`-simplex has degree at most `n`. -/
theorem degree_source_le (x : Face n) :
    augmentedSimplexDegree ((Face.source n).obj x) ≤ n := by
  cases x with
  | star => exact (Int.negSucc_lt_zero 0).le.trans (Int.natCast_nonneg n)
  | of f => exact Int.ofNat_le.2 f.obj.left.property

/-- The functor that sends a face `[k] → [n]` to `[k]`, and the empty face to `[-1]`. -/
@[expose] def faceSource (n : ℕ) : (AsSmall.{u} (Face n))ᵒᵖ ⥤ AugmentedTruncatedOp.{u} n :=
  (AsSmall.down ⋙ (augmentedTruncated n).lift (Face.source n) degree_source_le ⋙ AsSmall.up).op

private theorem nerveVertex_eq_iff {D : Type u} [SmallCategory D] {d d' : D} :
    nerveVertex d = nerveVertex d' ↔ d = d' :=
  ⟨fun h ↦ congrArg (fun q : ComposableArrows D 0 ↦ q.obj 0) h, congrArg _⟩

private theorem op_eq_iff {E : Type} [Category.{0} E] {d d' : (AsSmall.{u} E)ᵒᵖ} :
    d = d' ↔ ULift.down d.unop = ULift.down d'.unop :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ Opposite.unop_injective (ULift.ext h)⟩

/-! ### Left Kan extensions -/

private instance {A B : Type} [Category.{0} A] [Category.{0} B] (F : A ⥤ B) [F.Full] :
    (AsSmall.down.{0, 0, u} ⋙ F ⋙ AsSmall.up).op.Full :=
  ⟨fun g ↦ ⟨Quiver.Hom.op ⟨F.preimage g.unop.down⟩,
    Quiver.Hom.unop_inj (ULift.ext (F.map_preimage _))⟩⟩

private instance {A B : Type} [Category.{0} A] [Category.{0} B] (F : A ⥤ B) [F.Faithful] :
    (AsSmall.down.{0, 0, u} ⋙ F ⋙ AsSmall.up).op.Faithful :=
  ⟨fun h ↦ Quiver.Hom.unop_inj (ULift.ext (F.map_injective
    (congrArg (fun q ↦ ULift.down (Quiver.Hom.unop q)) h)))⟩

/-- The nerve of a category with an initial object `s` and other objects `A` is a cone in the
opposite direction. -/
private theorem exists_coneIso {A E : Type} [Category.{0} A] [Category.{0} E] (j : A ⥤ E) [j.Full]
    [j.Faithful] (hj : Function.Injective j.obj) {s : E} (hs : ∀ d, d ≠ s ↔ ∃ a, j.obj a = d)
    (hi : IsInitial s) (he : ∀ d, (d ⟶ s) → d = s) :
    ∃ e : simplicialJoin (nerve (AsSmall.{u} A)ᵒᵖ) Δ[0] ≅ nerve (AsSmall.{u} E)ᵒᵖ,
      simplicialJoinInl _ _ ≫ e.hom = nerveMap (AsSmall.down ⋙ j ⋙ AsSmall.up).op ∧
        simplicialJoinInr _ _ ≫ e.hom = SSet.const (nerveVertex (op ⟨s⟩)) := by
  refine exists_rightConeIso_nerve (AsSmall.down.{0, 0, u} ⋙ j ⋙ AsSmall.up).op (fun a b h ↦ ?_)
    (op ⟨s⟩) (fun d ↦ ?_) (fun d ↦ ?_) fun d h ↦ op_eq_iff.2 (he _ h.unop.down)
  · exact Opposite.unop_injective (ULift.ext (hj (op_eq_iff.1 h)))
  · refine (not_congr op_eq_iff).trans ((hs _).trans ⟨?_, ?_⟩)
    · rintro ⟨a, ha⟩
      exact ⟨op ⟨a⟩, op_eq_iff.2 ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨ULift.down a.unop, op_eq_iff.1 ha⟩
  · let f : d ⟶ op ⟨s⟩ := Quiver.Hom.op ⟨hi.to (ULift.down d.unop)⟩
    exact ⟨⟨⟨f⟩, fun f ↦ Quiver.Hom.unop_inj (ULift.ext (hi.hom_ext _ _))⟩⟩

/-- The inclusion of the objects `[k]` with `0 ≤ k`. -/
private def inclusion (n : ℕ) :
    SimplexCategory.Truncated n ⥤ (augmentedTruncated n).FullSubcategory :=
  (augmentedTruncated n).lift (ObjectProperty.ι _ ⋙ AugmentedSimplexCategory.inclusion) fun a ↦
    Int.ofNat_le.2 a.property

private instance : (inclusion n).Full :=
  ⟨fun g ↦ ⟨ObjectProperty.homMk (WithInitial.down g.hom), rfl⟩⟩

private instance : (inclusion n).Faithful :=
  ⟨fun h ↦ ObjectProperty.hom_ext _ (congrArg (fun q ↦ q.hom) h)⟩

/-- The object `[-1]`. -/
private abbrev star (n : ℕ) : (augmentedTruncated n).FullSubcategory :=
  ⟨WithInitial.star, degree_source_le (Face.empty n)⟩

private theorem exists_iso_objects (n : ℕ) :
    ∃ e : simplicialJoin (nerve (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ) Δ[0] ≅
        nerve (AugmentedTruncatedOp.{u} n),
      simplicialJoinInl _ _ ≫ e.hom = nerveMap (AsSmall.down ⋙ inclusion n ⋙ AsSmall.up).op ∧
        simplicialJoinInr _ _ ≫ e.hom = SSet.const (nerveVertex (op ⟨star n⟩)) := by
  refine exists_coneIso (inclusion n) (fun a b h ↦ ?_) (fun d ↦ ?_)
    (IsInitial.ofUniqueHom (fun d ↦ ObjectProperty.homMk (WithInitial.starInitial.to d.obj))
      fun d f ↦ ObjectProperty.hom_ext _ (WithInitial.starInitial.hom_ext _ _)) fun d f ↦ ?_
  · obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    cases WithInitial.of.inj (congrArg ObjectProperty.FullSubcategory.obj h)
    rfl
  · obtain ⟨d, hd⟩ := d
    cases d with
    | star => exact iff_of_false (fun h ↦ h rfl) fun ⟨a, ha⟩ ↦ nomatch ha
    | of a => exact iff_of_true (fun h ↦ nomatch h) ⟨⟨a, Int.ofNat_le.1 hd⟩, rfl⟩
  · obtain ⟨d, hd⟩ := d
    cases d with
    | star => rfl
    | of a => exact f.hom.elim

private theorem exists_iso_faces (n : ℕ) :
    ∃ e : simplicialJoin (nerve (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ) Δ[0] ≅
        nerve (AsSmall.{u} (Face n))ᵒᵖ,
      simplicialJoinInl _ _ ≫ e.hom = nerveMap (AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up).op ∧
        simplicialJoinInr _ _ ≫ e.hom = SSet.const (nerveVertex (op ⟨Face.empty n⟩)) := by
  refine exists_coneIso WithInitial.incl (fun a b h ↦ WithInitial.of.inj h) (fun d ↦ ?_)
    WithInitial.starInitial fun d f ↦ ?_
  · cases d with
    | star => exact iff_of_false (fun h ↦ h rfl) fun ⟨a, ha⟩ ↦ nomatch ha
    | of a => exact iff_of_true (fun h ↦ nomatch h) ⟨a, rfl⟩
  · cases d with
    | star => rfl
    | of a => exact f.elim

variable {C : SSet.{u}} [C.Quasicategory]

/-- A functor on the category of the ordinals `[k]` with `-1 ≤ k ≤ n` is a left Kan extension of its
restriction to the objects with `0 ≤ k` if and only if its restriction to the faces of the
`n`-simplex is a colimit cone at the empty face. -/
theorem isPointwiseLeftKan_iff_isColimitConeAt_faces (F : nerve (AugmentedTruncatedOp.{u} n) ⟶ C) :
    IsPointwiseLeftKan (fun x ↦ 0 ≤ truncatedDegree x) F ↔
      IsColimitConeAt (SSet.const (nerveVertex (op ⟨Face.empty n⟩)))
        (nerveMap (faceSource n) ≫ F) := by
  obtain ⟨e, h₁, h₂⟩ := exists_iso_objects.{u} n
  obtain ⟨g, h₃, h₄⟩ := exists_iso_faces.{u} n
  have hv : IsRightConePoint (SSet.const (nerveVertex (op ⟨star n⟩)) :
    (Δ[0] : SSet.{u}) ⟶ nerve (AugmentedTruncatedOp.{u} n)) := ⟨_, e, h₂⟩
  have h : g.hom ≫ nerveMap (faceSource n) = simplicialJoinBifunctor.map
      (nerveMap (injectiveSource n).op ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ e.hom := by
    apply hv.hom_ext
    · rw [← Category.assoc, h₃, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, h₁]
      rfl
    · rw [← Category.assoc, h₄, SSet.const_comp]
      exact congrArg _ (ComposableArrows.ext₀ rfl)
    · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, h₂]
  refine (isPointwiseLeftKan_iff_isColimitConeAt hv (fun x ↦ ?_) F).trans ?_
  · obtain ⟨⟨⟨⟨d, hd⟩⟩⟩, rfl⟩ := nerveVertex_surjective x
    rw [Ne, ← yonedaEquiv_symm_zero, Equiv.apply_symm_apply, nerveVertex_eq_iff, op_eq_iff]
    refine Iff.trans ?_ (not_congr ⟨fun h ↦ ObjectProperty.FullSubcategory.ext h,
      congrArg ObjectProperty.FullSubcategory.obj⟩)
    cases d with
    | star => exact iff_of_false (show ¬ (0 : ℤ) ≤ -1 by decide) fun h ↦ h rfl
    | of a => exact iff_of_true (Int.natCast_nonneg _) fun h ↦ nomatch h
  · rw [isColimitConeAt_iff h₂, isColimitConeAt_iff h₄, ← Category.assoc, h, Category.assoc]
    exact (isColimitDiagram_restrict_iff (C := C)
      (isCofinal_nerveMap_op_injectiveSource n) _)

/-! ### Right Kan extensions -/

private instance : Quiver.IsThin (AsSmall.{u} (Face n))ᵒᵖ := fun _ _ ↦ ⟨fun _ _ ↦
  Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim _ _))⟩

/-- The property of a face to be different from the whole simplex. -/
private abbrev isProper (n : ℕ) : ObjectProperty (AsSmall.{u} (Face n))ᵒᵖ :=
  fun x ↦ x ≠ op ⟨Face.whole n⟩

private instance : Quiver.IsThin (isProper.{u} n).FullSubcategory := fun _ _ ↦ ⟨fun _ _ ↦
  ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

private theorem isLimitDiagram_cone_of_degree_le (F : nerve (AugmentedTruncatedOp.{u} n) ⟶ C)
    (x : (nerve (AugmentedTruncatedOp.{u} n)) _⦋0⦌)
    (hx : truncatedDegree (HomotopyCategory.mk x) ≤ n - 1) :
    IsLimitDiagram (inducedRightCommaCone (fun x ↦ truncatedDegree x ≤ n - 1) F x) := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  exact (isRelativeLimitDiagram_terminal_iff _).1
    (isRelativeLimitDiagram_inducedRightCommaCone_of_included _ _ F x hx)

/-- A functor on the category of the ordinals `[k]` with `-1 ≤ k ≤ n` is a right Kan extension of
its restriction to the objects with `k ≤ n - 1` if and only if its restriction to the faces of the
`n`-simplex is a limit cone at the whole simplex. -/
theorem isPointwiseRightKan_iff_isLimitDiagram_faces {L : SSet.{u}}
    {e : simplicialJoin Δ[0] L ≅ nerve (AsSmall.{u} (Face n))ᵒᵖ}
    (he : simplicialJoinInl _ _ ≫ e.hom = SSet.const (nerveVertex (op ⟨Face.whole n⟩)))
    (F : nerve (AugmentedTruncatedOp.{u} n) ⟶ C) :
    IsPointwiseRightKan (fun x ↦ truncatedDegree x ≤ n - 1) F ↔
      IsLimitDiagram (e.hom ≫ nerveMap (faceSource n) ≫ F) := by
  let w : (AsSmall.{u} (Face n))ᵒᵖ := op ⟨Face.whole n⟩
  have η (x : (AsSmall.{u} (Face n))ᵒᵖ) : w ⟶ x :=
    Quiver.Hom.op ⟨(Face.nonempty_hom_whole (ULift.down x.unop)).some⟩
  obtain ⟨g, h₁, h₂⟩ := exists_leftConeIso_nerve (isProper.{u} n).ι
    (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h) w
    (fun d ↦ ⟨fun h ↦ ⟨⟨d, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.property⟩)
    (fun d ↦ ⟨⟨⟨η d⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩)
    fun d h ↦ Opposite.unop_injective (ULift.ext (Face.eq_whole_of_hom h.unop.down))
  have key : IsLimitDiagram (inducedRightCommaCone (fun x ↦ truncatedDegree x ≤ n - 1) F
      (nerveVertex ((faceSource n).obj w))) ↔
        IsLimitDiagram (g.hom ≫ nerveMap (faceSource n) ≫ F) := by
    refine isLimitDiagram_inducedRightCommaCone_iff (faceSource n) (fun a ↦ η _) (fun a ↦ ?_)
      (fun d f hd ↦ ?_) h₂ h₁ F
    · by_contra h
      refine a.property (op_eq_iff.2 (Face.eq_whole_of_le_degree ?_))
      change ¬ augmentedSimplexDegree ((Face.source n).obj (ULift.down a.obj.unop)) ≤ _ at h
      omega
    · obtain ⟨x, g, hx, hg, hmin⟩ := Face.exists_image f.unop.down.hom
      refine ⟨⟨op ⟨x⟩, fun h ↦ ?_⟩, Quiver.Hom.op ⟨ObjectProperty.homMk g⟩, ?_, fun b g' hg' ↦ ?_⟩
      · have hd : augmentedSimplexDegree (ULift.down d.unop).obj ≤ n - 1 := hd
        rw [show x = Face.whole n from op_eq_iff.1 h] at hx
        change (n : ℤ) ≤ _ at hx
        omega
      · exact Quiver.Hom.unop_inj (ULift.ext (ObjectProperty.hom_ext _ (hg _)))
      · have hb : g'.unop.down.hom ≫ (Face.source n).map (η b.obj).unop.down = f.unop.down.hom :=
          congrArg (fun q ↦ q.unop.down.hom) hg'
        obtain ⟨m⟩ := hmin _ _ _ hb
        refine ⟨ObjectProperty.homMk (Quiver.Hom.op ⟨m⟩), Quiver.Hom.unop_inj
          (ULift.ext (ObjectProperty.hom_ext _ ((cancel_mono
            ((Face.source n).map (η b.obj).unop.down)).1 ?_)))⟩
        refine Eq.trans ?_ hb.symm
        refine (Category.assoc _ _ _).trans
          ((congrArg (g ≫ ·) ?_).trans (hg (m ≫ (η b.obj).unop.down)))
        exact ((Face.source n).map_comp _ _).symm
  rw [isLimitDiagram_iff_isColimitConeAt_opposite he,
    ← isLimitDiagram_iff_isColimitConeAt_opposite h₂, ← key]
  refine ⟨fun h ↦ h _, fun h x ↦ ?_⟩
  by_cases hx : truncatedDegree (HomotopyCategory.mk x) ≤ n - 1
  · exact isLimitDiagram_cone_of_degree_le F x hx
  · obtain ⟨⟨⟨⟨d, hd⟩⟩⟩, rfl⟩ := nerveVertex_surjective x
    have hd' : (⟨d, hd⟩ : (augmentedTruncated n).FullSubcategory) =
        ⟨(Face.source n).obj (Face.whole n), degree_source_le _⟩ := by
      cases d with
      | star => exact absurd (show (-1 : ℤ) ≤ n - 1 by omega) hx
      | of a =>
        have h₁ : (a.len : ℤ) ≤ n := hd
        have h₂ : ¬ (a.len : ℤ) ≤ n - 1 := hx
        obtain rfl : a = ⦋n⦌ := SimplexCategory.ext (show a.len = n by omega)
        rfl
    rw [hd']
    exact h

end

end HigherAlgebra.SimplexCategory
