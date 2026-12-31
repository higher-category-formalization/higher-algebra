module

public import HigherAlgebra.BrownRepresentability.Detection
-- The product of a limit cone on two points, `nonempty_isLimit_binaryFan`, is not public.
import all HigherToposTheory.Chapter6.PullbackSquareProducts
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.UniversalColimitsClassification

/-!
# Products and slices

Let `C` be a quasicategory with finite limits. We use pullback squares and products of `C` to find
objects of its slices.

* `hasSliceSquares_of_admitsFiniteColimits_op`: each object of a slice has a product with itself in
  the homotopy category of the slice.
* `exists_bijective_map_sliceProj_comp`: for objects `y` and `z` there is an object `R` of the slice
  `C_{/y}`, such that morphisms `t ⟶ R` of the slice correspond to morphisms of `C` from the image
  of `t` to `z`. The image of `R` is the product of `y` and `z`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.SliceClassification (sliceOver sliceProj structEdge)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe w

namespace HigherAlgebra.BrownRepresentability

variable {C : SSet.{w}} [C.Quasicategory]

/-- If `C` has finite limits, then each object of a slice of `C` has a product with itself in the
homotopy category of the slice. -/
theorem hasSliceSquares_of_admitsFiniteColimits_op (hC : AdmitsFiniteColimits C.op) :
    HasSliceSquares C := by
  intro y x
  have : (sliceOver y).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨P, p, q, s, hs, h⟩ := exists_isPullbackSquare_isSquareWithSides
    (isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op hC) (structEdge y x)
    (structEdge y x)
  obtain ⟨q, ev₁, ev₂, hlim, hq, h₁, h₂, -, -⟩ := hs.exists_isLimitDiagram_pair h
  have hx := overcategoryVertex_overVertexEdgeStruct y x
  generalize overcategoryVertex (structEdge y x) = v at hx ev₁ ev₂ hq h₁ h₂
  subst hx
  exact ⟨_, _, _, nonempty_isLimit_binaryFan hlim hq h₁ h₂⟩

/-- Let `C` have finite limits, and let `y` and `z` be objects of `C`. There is an object `R` of the
slice `C_{/y}` with a morphism from its image in `C` to `z`, such that composition with this
morphism gives a bijection from the morphisms `t ⟶ R` in the homotopy category of the slice to the
morphisms from the image of `t` to `z`, for every object `t` of the slice. -/
theorem exists_bijective_map_sliceProj_comp (hC : AdmitsFiniteColimits C.op) (y z : C _⦋0⦌) :
    ∃ (R : (sliceOver y) _⦋0⦌) (ε : mk ((sliceProj y).app (op ⦋0⦌) R) ⟶ mk z),
      ∀ t : (sliceOver y) _⦋0⦌, Function.Bijective fun g : mk t ⟶ mk R ↦
        ((mapHomotopyCategory (sliceProj y)).map g ≫ ε :
          mk ((sliceProj y).app (op ⦋0⦌) t) ⟶ mk z) := by
  have : (sliceOver y).Quasicategory := quasicategory_simplicialOvercategory _
  let p : (twoPoints : SSet.{w}) ⟶ C := coprod.desc (SSet.const y) (SSet.const z)
  have : (twoPoints : SSet.{w}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC twoPoints p
  obtain ⟨q, hq, hlim⟩ : ∃ q : simplicialJoin (Δ[0] : SSet.{w}) twoPoints ⟶ C,
      simplicialJoinInr _ _ ≫ q = p ∧ IsLimitDiagram q :=
    ⟨_, (simplicialOvercategoryVertexEquiv p c).property,
      (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩
  have hev (i : (Δ[0] : SSet.{w}) ⟶ twoPoints) {v : C _⦋0⦌} (hi : i ≫ p = SSet.const v) :
      ∃ ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{w}) twoPoints ≫ q)) v,
        SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{w}) ×ₘ i) ≫ q := by
    obtain ⟨k, rfl⟩ : ∃ k, SSet.const k = i := ⟨SSet.yonedaEquiv i, by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
    have hk : (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) k = v := by
      rw [hq]
      simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hi
    exact ⟨(limitConeLeg q k).ofEq rfl hk,
      (congrArg SSet.yonedaEquiv.symm (limitConeLeg_edge q k)).trans (Equiv.symm_apply_apply _ _)⟩
  obtain ⟨ev₁, h₁⟩ := hev coprod.inl (coprod.inl_desc _ _)
  obtain ⟨ev₂, h₂⟩ := hev coprod.inr (coprod.inr_desc _ _)
  have hπ := simplicialOvercategoryProjection_overcategoryVertex ev₁
  refine ⟨overcategoryVertex ev₁, homMk (ev₂.ofEq hπ.symm rfl), fun t ↦ ?_⟩
  rw [← overcategoryVertex_overVertexEdgeStruct y t]
  generalize overVertexEdgeStruct y t = f
  have key {a a' b b' : C _⦋0⦌} (ha : a' = a) (hb : b' = b) {e : Edge a b} {e' : Edge a' b'}
      (he : e'.edge = e.edge) (v : Edge b z) :
      homMk e' ≫ homMk (v.ofEq hb.symm rfl) =
        eqToHom (congrArg mk ha) ≫ homMk e ≫ homMk v := by
    subst ha hb
    rw [Edge.ext he, eqToHom_refl, Category.id_comp]
    rfl
  have hg (g : mk (overcategoryVertex f) ⟶ mk (overcategoryVertex ev₁)) :
      (mapHomotopyCategory (sliceProj y)).map g ≫ homMk (ev₂.ofEq hπ.symm rfl) =
        eqToHom (congrArg mk (simplicialOvercategoryProjection_overcategoryVertex f)) ≫
          sliceSourceHom g ≫ homMk ev₂ := by
    obtain ⟨e, rfl⟩ : ∃ e : Edge (overcategoryVertex f) (overcategoryVertex ev₁), homMk e = g :=
      exists_edge_of_homotopyCategory_hom g
    let e' := (e.map (sliceProj y)).ofEq (simplicialOvercategoryProjection_overcategoryVertex f) hπ
    rw [sliceSourceHom_homMk (e' := e') rfl]
    exact key (simplicialOvercategoryProjection_overcategoryVertex f) hπ rfl ev₂
  constructor
  · intro g g' h
    have h' := (hg g).symm.trans (h.trans (hg g'))
    exact hlim.eq_of_sliceSourceHom_comp_eq hq h₁ h₂ ((cancel_epi _).1 h')
  · intro g
    obtain ⟨k, hk⟩ := hlim.exists_sliceSourceHom_comp_eq hq h₁ h₂ f
      (eqToHom (congrArg mk (simplicialOvercategoryProjection_overcategoryVertex f)).symm ≫ g)
    refine ⟨k, (hg k).trans ?_⟩
    rw [hk, eqToHom_trans_assoc, eqToHom_refl]
    exact Category.id_comp g

end HigherAlgebra.BrownRepresentability
