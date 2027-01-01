module

public import HigherAlgebra.Quasicategory.OvercategoryBaseChange

/-!
# Slicing a pullback

For compatible diagrams in a pullback square, the induced square
of overcategories is a pullback. This works for any diagram shape.
We keep the diagram at each corner explicit, so the result applies
to a chosen vertex and its images without changing the slice objects.
-/

public section

open CategoryTheory Limits SSet HigherToposTheory

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y S T : SSet.{u}}

/-- Postcomposition on slices postcomposes the corresponding join extension. -/
theorem overcategoryMap_extension {K : SSet.{u}} {p : X ⟶ Y} {x : K ⟶ X} {y : K ⟶ Y}
    (w : x ≫ p = y) (s : T ⟶ simplicialOvercategory x) :
    (simplicialOvercategoryHomEquiv y T (s ≫ overcategoryMap w)).val =
      (simplicialOvercategoryHomEquiv x T s).val ≫ p := by
  subst y
  rw [overcategoryMap_eq_postcomp, simplicialOvercategoryHomEquiv_postcomp]

/-- Slicing a pullback at compatible diagrams gives a pullback. -/
theorem isPullback_overcategoryMap {P K : SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y} {p : X ⟶ S} {q : Y ⟶ S}
    (sq : IsPullback a b p q) {u : K ⟶ P} {x : K ⟶ X} {y : K ⟶ Y} {z : K ⟶ S}
    (wa : u ≫ a = x) (wb : u ≫ b = y) (wp : x ≫ p = z) (wq : y ≫ q = z) :
    IsPullback (overcategoryMap wa) (overcategoryMap wb)
      (overcategoryMap wp) (overcategoryMap wq) := by
  have h : overcategoryMap wa ≫ overcategoryMap wp =
      overcategoryMap wb ≫ overcategoryMap wq := by
    rw [overcategoryMap_comp, overcategoryMap_comp]
    congr 1
    exact sq.w
  refine IsPullback.of_isLimit' ⟨h⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  let r := simplicialOvercategoryHomEquiv x s.pt s.fst
  let t := simplicialOvercategoryHomEquiv y s.pt s.snd
  have w : r.val ≫ p = t.val ≫ q := by
    have hw := congrArg (fun l ↦ (simplicialOvercategoryHomEquiv z s.pt l).val) s.condition
    rw [overcategoryMap_extension, overcategoryMap_extension] at hw
    exact hw
  let l := sq.lift r.val t.val w
  have hl : simplicialJoinInr _ _ ≫ l = u := by
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, wa, r.property]
    · rw [Category.assoc, sq.lift_snd, wb, t.property]
  let m := (simplicialOvercategoryHomEquiv u s.pt).symm ⟨l, hl⟩
  have hm : (simplicialOvercategoryHomEquiv u s.pt m).val = l :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  refine ⟨m, ?_, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv x s.pt).injective
    apply Subtype.ext
    erw [overcategoryMap_extension wa m, hm, sq.lift_fst]
  · apply (simplicialOvercategoryHomEquiv y s.pt).injective
    apply Subtype.ext
    erw [overcategoryMap_extension wb m, hm, sq.lift_snd]
  · intro m' hr ht
    change m' ≫ overcategoryMap wa = s.fst at hr
    change m' ≫ overcategoryMap wb = s.snd at ht
    apply (simplicialOvercategoryHomEquiv u s.pt).injective
    apply Subtype.ext
    rw [hm]
    apply sq.hom_ext
    · rw [sq.lift_fst, ← overcategoryMap_extension wa, hr]
    · rw [sq.lift_snd, ← overcategoryMap_extension wb, ht]

end HigherAlgebra.Quasicategory
