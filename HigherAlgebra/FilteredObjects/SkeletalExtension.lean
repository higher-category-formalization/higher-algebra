module

public import HigherAlgebra.FilteredObjects.SkeletalStages
public import HigherToposTheory.Chapter4.FiniteColimits
import HigherAlgebra.Pointed.TruncatedColimit

/-!
# Extension of functors to skeletal functors

A functor on the pairs `(n, [m])` with `0 ≤ m ≤ n` is constant in the first direction if the maps
`F(m, [k]) ⟶ F(n, [k])` go to isomorphisms in the homotopy category. The skeletal functors on the
pairs with `-1 ≤ m ≤ n` are the left Kan extensions of these functors (`isSkeletal_iff`), because
the value at `(n, [-1])` may be computed from the pairs `(n, [m])` with the same `n`. If the
quasicategory admits finite colimits, then restriction from the skeletal functors to the functors
which are constant in the first direction is a trivial Kan fibration
(`trivialKanFibrations_restrictNonempty`).
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategory
open HigherAlgebra.SimplexCategory
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

/-- The pairs `(n, [m])` with `0 ≤ m ≤ n`. -/
abbrev nonemptyPairs : ObjectProperty (ℕ × SimplexCategoryᵒᵖ) := fun a ↦ a.2.unop.len ≤ a.1

/-- The inclusion of the pairs `(n, [m])` with `0 ≤ m` into the pairs with `-1 ≤ m`. -/
@[expose] def nonemptyInclusion : nonemptyPairs.FullSubcategory ⥤ skeletalPairs.FullSubcategory :=
  skeletalPairs.lift
    (nonemptyPairs.ι ⋙ (𝟭 ℕ).prod AugmentedSimplexCategory.inclusion.op)
    fun a ↦ Int.ofNat_le.2 a.property

variable {C : SSet.{u}} [C.Quasicategory]

/-- A functor `F` on the pairs `(n, [k])` with `0 ≤ k ≤ n` is constant in the first direction if all
maps from `F(m, [k])` to `F(n, [k])` are isomorphisms in the homotopy category. -/
@[expose] def IsConstant (F : smallNerve.{u} nonemptyPairs.FullSubcategory ⟶ C) : Prop :=
  ∀ (k m n : ℕ) (hkm : k ≤ m) (hmn : m ≤ n),
    IsIso (smallHom F (ObjectProperty.homMk (homOfLE hmn, 𝟙 (op ⦋k⦌)) :
      (⟨(m, op ⦋k⦌), hkm⟩ : nonemptyPairs.FullSubcategory) ⟶ ⟨(n, op ⦋k⦌), hkm.trans hmn⟩))

/-- The inclusion of the pairs `(n, [k])` with `0 ≤ k ≤ n` into those with `-1 ≤ k ≤ n` is full. -/
theorem isFullInclusion_nonemptyInclusion :
    IsFullInclusion (smallFunctor.{u} nonemptyInclusion)
      (smallProperty fun a : skeletalPairs.FullSubcategory ↦ 0 ≤ a.obj.degree) := by
  have : nonemptyInclusion.Full := ⟨fun f ↦
    ⟨ObjectProperty.homMk (f.hom.1, Quiver.Hom.op (WithInitial.down f.hom.2.unop)), rfl⟩⟩
  have : nonemptyInclusion.Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _
    (Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj
      (AugmentedSimplexCategory.inclusion.map_injective (congrArg (fun z ↦ z.hom.2.unop) h))))⟩
  refine isFullInclusion_smallFunctor (fun x y e ↦ ?_) fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨⟨n, ⟨a⟩⟩, h⟩ := x
    obtain ⟨⟨m, ⟨b⟩⟩, h'⟩ := y
    obtain rfl : n = m := congrArg (fun z ↦ z.obj.1) e
    obtain rfl : a = b := WithInitial.of.inj (congrArg (fun z ↦ z.obj.2.unop) e)
    rfl
  · obtain ⟨⟨n, ⟨a⟩⟩, h⟩ := x
    cases a with
    | star => exact absurd (show (0 : ℤ) ≤ -1 from hx) (by lia)
    | of a => exact ⟨⟨(n, op a), Int.ofNat_le.1 h⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact Int.natCast_nonneg _

/-! ### The slice over the empty ordinal -/

private theorem star_hom_ext {a : AugmentedSimplexCategory} (f g : WithInitial.star ⟶ a) : f = g :=
  Limits.IsInitial.hom_ext WithInitial.starInitial f g

/-- The object `(n, [-1])`. -/
private abbrev emptyPair (n : ℕ) : AsSmall.{u} skeletalPairs.FullSubcategory :=
  ⟨⟨(n, op WithInitial.star), by change (-1 : ℤ) ≤ n; lia⟩⟩

private theorem eq_emptyPair (x : AsSmall.{u} skeletalPairs.FullSubcategory)
    (hx : ¬ objectsOf (smallProperty fun a : skeletalPairs.FullSubcategory ↦ 0 ≤ a.obj.degree) x) :
    ∃ n, x = emptyPair n := by
  obtain ⟨⟨⟨n, ⟨a⟩⟩, h⟩⟩ := x
  obtain rfl := eq_star_of_degree_neg hx
  exact ⟨n, rfl⟩

/-- The empty ordinal in the slice `n`. -/
private abbrev emptySlice (n : ℕ) : AugmentedTruncatedOp.{u} n :=
  op ⟨⟨WithInitial.star, by change (-1 : ℤ) ≤ n; lia⟩⟩

private abbrev truncatedInclusion (n : ℕ) :
    (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ ⥤ AugmentedTruncatedOp.{u} n where
  obj t := op ⟨⟨WithInitial.of (ULift.down t.unop).obj,
    Int.ofNat_le.2 (ULift.down t.unop).property⟩⟩
  map f := Quiver.Hom.op ⟨ObjectProperty.homMk (WithInitial.incl.map (ULift.down f.unop).hom)⟩

/-- The arrows from `[m]` to `[-1]` in the slice `n`. -/
private abbrev sliceArrows (n : ℕ) : (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ ⥤
    CostructuredArrow (truncatedInclusion.{u} n) (emptySlice n) where
  obj t := .mk (Y := t) (Quiver.Hom.op ⟨ObjectProperty.homMk (WithInitial.starInitial.to _)⟩)
  map f := CostructuredArrow.homMk f (Quiver.Hom.unop_inj (ULift.ext
    (ObjectProperty.hom_ext _ (star_hom_ext _ _))))

private theorem hasInitialFactorizations_sliceArrows (n : ℕ) :
    HasInitialFactorizations (fun x ↦ 0 ≤ truncatedDegree x) (sliceArrows.{u} n) := by
  rintro ⟨⟨⟨a, h⟩⟩⟩ hx f
  cases a with
  | star => exact absurd (show (0 : ℤ) ≤ -1 from hx) (by lia)
  | of a =>
    refine ⟨op ⟨⟨a, Int.ofNat_le.1 h⟩⟩, 𝟙 _, Quiver.Hom.unop_inj (ULift.ext
      (ObjectProperty.hom_ext _ (star_hom_ext _ _))), fun t g _ ↦
        ⟨Quiver.Hom.op ⟨ObjectProperty.homMk (WithInitial.down (ULift.down g.unop).hom)⟩,
          Category.id_comp _, fun k hk ↦ ?_⟩⟩
    have hk := (Category.id_comp _).symm.trans hk
    exact Quiver.Hom.unop_inj (ULift.ext (ObjectProperty.hom_ext _
      (congrArg (fun z : (op ⟨⟨WithInitial.of a, h⟩⟩ : AugmentedTruncatedOp.{u} n) ⟶
        (truncatedInclusion n).obj t ↦ WithInitial.down (ULift.down z.unop).hom) hk)))

/-- The arrows from the pairs `(n, [m])` to `(n, [-1])`. -/
private abbrev pairArrows (n : ℕ) : (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ ⥤
    CostructuredArrow (smallFunctor.{u} nonemptyInclusion) (emptyPair n) where
  obj t := .mk (Y := AsSmall.up.obj (⟨(n, op (ULift.down t.unop).obj),
      (ULift.down t.unop).property⟩ : nonemptyPairs.FullSubcategory))
    ⟨ObjectProperty.homMk (𝟙 n, Quiver.Hom.op (WithInitial.starInitial.to _))⟩
  map f := CostructuredArrow.homMk ⟨ObjectProperty.homMk (𝟙 n, (ULift.down f.unop).hom.op)⟩
    (ULift.ext (pairs_hom_ext (Quiver.Hom.unop_inj (star_hom_ext _ _))))
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem hasInitialFactorizations_pairArrows (n : ℕ) : HasInitialFactorizations
    (smallProperty fun a : skeletalPairs.FullSubcategory ↦ 0 ≤ a.obj.degree)
    (pairArrows.{u} n) := by
  rintro ⟨⟨⟨m, ⟨a⟩⟩, h⟩⟩ hx f
  cases a with
  | star => exact absurd (show (0 : ℤ) ≤ -1 from hx) (by lia)
  | of a =>
    have hm : m ≤ n := leOfHom f.down.hom.1
    refine ⟨op ⟨⟨a, (Int.ofNat_le.1 h).trans hm⟩⟩, ⟨ObjectProperty.homMk (homOfLE hm, 𝟙 _)⟩,
      ULift.ext (pairs_hom_ext (Quiver.Hom.unop_inj (star_hom_ext _ _))), fun t g _ ↦
        ⟨Quiver.Hom.op ⟨ObjectProperty.homMk (WithInitial.down g.down.hom.2.unop)⟩,
          ULift.ext (pairs_hom_ext (Category.id_comp _)), fun k hk ↦ ?_⟩⟩
    have hk := (Category.id_comp _).symm.trans (congrArg (fun z ↦ (ULift.down z).hom.2) hk)
    exact Quiver.Hom.unop_inj (ULift.ext (ObjectProperty.hom_ext _
      (congrArg (fun z ↦ WithInitial.down (Quiver.Hom.unop z)) hk)))

/-- The left Kan extension condition at `(n, [-1])` is a condition on the slice `n`. -/
private theorem isColimitDiagram_iff_slice {n : ℕ} (h : HasSlice skeletalPairs n)
    (F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C) :
    IsColimitDiagram (inducedCommaCone
      (smallProperty fun a : skeletalPairs.FullSubcategory ↦ 0 ≤ a.obj.degree) F
        (nerveVertex (emptyPair n))) ↔
      IsPointwiseLeftKan (fun x ↦ 0 ≤ truncatedDegree x) (nerveMap (slice h) ≫ F) := by
  have h₁ := isColimitDiagram_inducedCommaCone_iff
    (P := smallProperty fun a : skeletalPairs.FullSubcategory ↦ 0 ≤ a.obj.degree)
    (L := sliceArrows.{u} n ⋙ CostructuredArrow.post _ (slice h) _)
    (fun _ ↦ Int.natCast_nonneg _) (hasInitialFactorizations_pairArrows n) F
  have h₂ := isColimitDiagram_inducedCommaCone_iff (P := fun x ↦ 0 ≤ truncatedDegree x)
    (fun _ ↦ Int.natCast_nonneg _) (hasInitialFactorizations_sliceArrows.{u} n)
    (nerveMap (slice h) ≫ F)
  rw [← Category.assoc, costructuredCone_comp_nerveMap] at h₂
  refine h₁.trans (h₂.symm.trans ?_)
  rw [isPointwiseLeftKan_iff_forall]
  refine ⟨fun h ↦ ?_, fun h ↦ h _ fun h ↦ absurd (show (0 : ℤ) ≤ -1 from h) (by lia)⟩
  rintro ⟨⟨⟨a, _⟩⟩⟩ ha
  obtain rfl := eq_star_of_degree_neg ha
  exact h

/-- A functor on the pairs `(n, [m])` with `-1 ≤ m ≤ n` is skeletal if and only if it is a left Kan
extension of its restriction to the pairs with `0 ≤ m`, and this restriction is constant in the
first direction. -/
theorem isSkeletal_iff (F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C) :
    IsSkeletal F ↔ IsPointwiseLeftKan
      (smallProperty fun a : skeletalPairs.FullSubcategory ↦ 0 ≤ a.obj.degree) F ∧
        IsConstant (smallNerveMap nonemptyInclusion ≫ F) := by
  refine ⟨fun h ↦ ⟨(isPointwiseLeftKan_iff_forall F).2 fun d hd ↦ ?_, fun k m n hkm hmn ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun n a h h' h₀ ↦ ?_, fun n h ↦ (isColimitDiagram_iff_slice h F).1 (h₁ _)⟩⟩
  · obtain ⟨n, rfl⟩ := eq_emptyPair d hd
    exact (isColimitDiagram_iff_slice (fun _ h ↦ h) F).2 (h.isPointwiseLeftKan n _)
  · refine (isIso_smallHom_smallNerveMap_comp_iff _ F _).2 ?_
    induction n, hmn using Nat.le_induction with
    | base => exact (smallHom_id F (nonemptyInclusion.obj ⟨(m, op ⦋k⦌), hkm⟩)) ▸ inferInstance
    | succ n hmn ih =>
      have h₁ := h.isIso_succ n (op (WithInitial.of ⦋k⦌)) (Int.ofNat_le.2 (hkm.trans hmn))
        (Int.ofNat_le.2 ((hkm.trans hmn).trans n.le_succ)) (Int.natCast_nonneg k)
      have e : nonemptyInclusion.map (ObjectProperty.homMk (homOfLE (hmn.trans n.le_succ), 𝟙 _) :
          (⟨(m, op ⦋k⦌), hkm⟩ : nonemptyPairs.FullSubcategory) ⟶
            ⟨(n + 1, op ⦋k⦌), (hkm.trans hmn).trans n.le_succ⟩) =
          nonemptyInclusion.map (ObjectProperty.homMk (homOfLE hmn, 𝟙 _) :
            (⟨(m, op ⦋k⦌), hkm⟩ : nonemptyPairs.FullSubcategory) ⟶ ⟨(n, op ⦋k⦌), hkm.trans hmn⟩) ≫
              succArrow _ _ := pairs_hom_ext (Category.comp_id _).symm
      exact (congrArg (fun z ↦ IsIso (smallHom F z)) e).mpr
        ((congrArg (fun z ↦ IsIso z) (smallHom_comp F _ _)).mpr (IsIso.comp_isIso' ih h₁))
  · obtain ⟨a⟩ := a
    cases a with
    | star => exact absurd (show (0 : ℤ) ≤ -1 from h₀) (by lia)
    | of a =>
      exact (isIso_smallHom_smallNerveMap_comp_iff nonemptyInclusion F (ObjectProperty.homMk
        (homOfLE n.le_succ, 𝟙 _) : (⟨(n, op a), Int.ofNat_le.1 h⟩ : nonemptyPairs.FullSubcategory) ⟶
          ⟨(n + 1, op a), Int.ofNat_le.1 h'⟩)).1 (h₂ a.len n (n + 1) (Int.ofNat_le.1 h) n.le_succ)

variable (C) in
/-- The functors on the pairs `(n, [m])` with `0 ≤ m ≤ n` which are constant in the first
direction. -/
abbrev constantFunctors :
    ((ihom (smallNerve.{u} nonemptyPairs.FullSubcategory)).obj C).Subcomplex :=
  functorSubcategory _ C IsConstant

variable (C) in
/-- Restriction of skeletal functors to the pairs `(n, [m])` with `0 ≤ m`. -/
noncomputable abbrev restrictNonempty :
    (skeletalFunctors skeletalPairs C : SSet.{u}) ⟶ (constantFunctors C : SSet.{u}) :=
  restrictFunctors (smallNerveMap nonemptyInclusion) fun F hF ↦ ((isSkeletal_iff F).1 hF).2

/-- Let `C` be a quasicategory with finite colimits. Restriction from the skeletal functors to the
functors on the pairs `(n, [m])` with `0 ≤ m ≤ n` which are constant in the first direction is a
trivial Kan fibration. -/
theorem trivialKanFibrations_restrictNonempty (hC : AdmitsFiniteColimits C) :
    trivialKanFibrations (restrictNonempty C) :=
  isFullInclusion_nonemptyInclusion.trivialKanFibrations_restrictFunctors isSkeletal_iff
    fun F _ d hd ↦ by
      obtain ⟨n, rfl⟩ := eq_emptyPair d hd
      exact ⟨_, _, pairArrows n, hasInitialFactorizations_pairArrows n,
        Pointed.exists_isColimitDiagram_truncated hC _⟩

end HigherAlgebra.FilteredObjects
