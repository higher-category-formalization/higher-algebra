module

public import HigherToposTheory.Chapter4.FiberwiseKanExtensionMaps
import HigherToposTheory.Chapter2.CartesianOvercategories
-- The lemmas on the projection from a relative slice are private.
import all HigherToposTheory.Chapter4.FiberwiseKanExtensionMaps

/-!
# CoCartesian edges in a relative slice

Let `δ : X ⟶ Y` be a map over `S`, and let `y` be an object of `Y`. Consider an edge of `X` which is
coCartesian over `S` and whose image in `Y` is coCartesian over `S`. We lift this edge to the slice
of `X` over `y`, and the lift is coCartesian over the slice of `S`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension HigherToposTheory.FiberwiseKanMap
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {δ : X ⟶ Y}

private theorem isCocartesianEdge_commaToBase (w : δ ≫ q = p) [InnerFibration q]
    (y : (Δ[0] : SSet.{u}) ⟶ Y) {e : (Δ[1] : SSet.{u}) ⟶ relativeLink δ y}
    (he : IsCocartesianEdge p (e ≫ linkProjection δ y))
    (he' : IsCocartesianEdge q ((e ≫ linkProjection δ y) ≫ δ)) :
    IsCocartesianEdge (commaToBase δ q y) e := by
  have hr := relativeProjection_cocartesian y (e ≫ pullback.fst _ _) (by
    rwa [Category.assoc, pullback.condition, ← Category.assoc])
  rw [isCocartesianEdge_iff_shared,
    LeanFormalizations.Quasicategories.isCocartesianEdge_iff_hasLift_firstOuterHorn] at he hr ⊢
  intro n d b sq hedge
  let sr : CommSq (d ≫ linkProjection δ y) (horn (0 + n + 2) 0).ι p
      (b ≫ simplicialOvercategoryProjection (y ≫ q)) := ⟨by
    rw [Category.assoc, ← commaToBase_projection w y, ← Category.assoc, sq.w, Category.assoc]⟩
  refine lift_comma_square w y 0 sq ?_ sr (he n sr (by rw [← Category.assoc, hedge]))
  intro l t hl st
  exact hr n st (by rw [hl, ← Category.assoc, hedge])

/-- An edge `a` of `X` which is coCartesian in `X` and in `Y` has a coCartesian lift to the slice of
`X` over `y`, over each edge `b` of the slice of `S` above the image of `a`. -/
theorem exists_cocartesian_lift_commaToBase (w : δ ≫ q = p) [InnerFibration q]
    (y : (Δ[0] : SSet.{u}) ⟶ Y) (x : (Δ[0] : SSet.{u}) ⟶ relativeLink δ y)
    (b : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (y ≫ q))
    (hx : x ≫ commaToBase δ q y = stdSimplex.δ 1 ≫ b) (a : (Δ[1] : SSet.{u}) ⟶ X)
    (ha₀ : stdSimplex.δ 1 ≫ a = x ≫ linkProjection δ y)
    (hab : a ≫ p = b ≫ simplicialOvercategoryProjection (y ≫ q)) (ha : IsCocartesianEdge p a)
    (ha' : IsCocartesianEdge q (a ≫ δ)) :
    ∃ g : (Δ[1] : SSet.{u}) ⟶ relativeLink δ y, stdSimplex.δ 1 ≫ g = x ∧
      g ≫ commaToBase δ q y = b ∧ IsCocartesianEdge (commaToBase δ q y) g := by
  obtain ⟨f, hf₀, hfb, hfa⟩ := exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge
    y q (x ≫ pullback.fst _ _) b ((isCocartesianEdge_iff_shared _ _).1 ha')
    (by rw [← Category.assoc, ha₀, Category.assoc, Category.assoc, pullback.condition])
    (by rw [Category.assoc, w, hab]) (by simpa only [Category.assoc] using hx)
  let g : (Δ[1] : SSet.{u}) ⟶ relativeLink δ y := pullback.lift f a hfa
  have hg : g ≫ linkProjection δ y = a := pullback.lift_snd _ _ _
  refine ⟨g, ?_, ?_, isCocartesianEdge_commaToBase w y (hg.symm ▸ ha) (hg.symm ▸ ha')⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hf₀]
    · rw [Category.assoc, pullback.lift_snd, ha₀]
  · rw [commaToBase, pullback.lift_fst_assoc, hfb]

/-- The object of the slice of `S` below an object of the slice of `X`, written as a map from the
join of two points. -/
theorem vertexEquiv_commaToBase (q : Y ⟶ S) (y : (Δ[0] : SSet.{u}) ⟶ Y)
    (v : (relativeLink δ y) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv (y ≫ q) ((commaToBase δ q y).app _ v)).val =
      simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        linkEvaluation δ y ≫ q := by
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp, commaToBase,
    ← Category.assoc, simplicialOvercategoryHomEquiv_postcomp, ← linkEvaluation_on_probe,
    Category.assoc]

end HigherAlgebra.Quasicategory
