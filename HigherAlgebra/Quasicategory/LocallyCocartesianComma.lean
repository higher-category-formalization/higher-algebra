module

public import HigherAlgebra.Quasicategory.CocartesianCommaObject
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
-- Reuse the component description and its initial vertex lemma on the pullback.
import all HigherAlgebra.Quasicategory.CocartesianCommaObject

/-!
# Locally coCartesian families in comma categories

A component lying over a fixed base edge only uses the pullback to that
edge. This allows locally coCartesian lifts in the initial-object argument
of [HA 2.4.2.11(a)](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=296).
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (fullSubcategory IsCocartesianEdge IsLocallyCocartesianEdge
  locallyCartesianEdgeLift simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConeFunctor
  simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsInitial boundaryFirstVertex isInitial_iff_boundary
  simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {B S Z : SSet.{u}} {T : ObjectProperty B.HomotopyCategory} {x : B _⦋0⦌} {r : B ⟶ S}

/-- A cone over the constant cone on `d` gives a map into its comma component. -/
private theorem exists_component_cone {d : (Δ[1] : SSet.{u}) ⟶ S}
    (hd : stdSimplex.δ 1 ≫ d = SSet.const (r.app (op ⦋0⦌) x))
    (hT : ∀ b : B _⦋0⦌, SSet.const (r.app (op ⦋0⦌) b) = stdSimplex.δ 0 ≫ d →
      T (HomotopyCategory.mk b))
    (c : simplicialLeftCone Z ⟶ B) (hp : simplicialLeftConePoint.app _ ≫ c = SSet.const x)
    (hr : c ≫ r = edgeCone d _) :
    ∃ t : Z ⟶ (commaComponent T x r d : SSet.{u}),
      simplicialLeftConeFunctor.map (t ≫ (commaComponent T x r d).ι) ≫ rightCommaCone T x = c := by
  have ht (z : Z _⦋0⦌) : T (HomotopyCategory.mk
      ((simplicialLeftConeDiagram.app Z ≫ c).app (op ⦋0⦌) z)) := by
    apply hT
    rw [← SSet.const_comp, ← SSet.const_comp, Category.assoc, Category.assoc, hr,
      diagram_comp_edgeCone, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (SSet.const z ≫ _) (𝟙 _), Category.id_comp]
  obtain ⟨g, hg⟩ := exists_lift_fullSubcategory _ ht
  obtain ⟨f, hf, -⟩ := exists_map_comp_rightCommaCone c g hp hg.symm
  have hf' := (range_le_commaComponent_iff hd f).2 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ r) hf).trans hr))
  exact ⟨Subcomplex.lift f hf', by rw [Subcomplex.lift_ι, hf]⟩

/-- Over the identity of the interval the two projections determine the canonical lift. -/
private theorem isCocartesianEdge_pullback_over_id {d : (Δ[1] : SSet.{u}) ⟶ S}
    {e : (Δ[1] : SSet.{u}) ⟶ B} (hc : IsLocallyCocartesianEdge r e)
    (l : (Δ[1] : SSet.{u}) ⟶ pullback r d) (hl : l ≫ pullback.fst r d = e)
    (hl' : l ≫ pullback.snd r d = 𝟙 _) : IsCocartesianEdge (pullback.snd r d) l := by
  have he : e ≫ r = d := by
    rw [← hl, Category.assoc, pullback.condition, reassoc_of% hl']
  subst d
  have h : l = locallyCartesianEdgeLift r e := pullback.hom_ext
    (hl.trans (pullback.lift_fst _ _ _).symm) (hl'.trans (pullback.lift_snd _ _ _).symm)
  rw [h]
  exact hc

private theorem isInitial_commaComponent_of_local {d : (Δ[1] : SSet.{u}) ⟶ S}
    (hd : stdSimplex.δ 1 ≫ d = SSet.const (r.app (op ⦋0⦌) x))
    (hT : ∀ b : B _⦋0⦌, SSet.const (r.app (op ⦋0⦌) b) = stdSimplex.δ 0 ≫ d →
      T (HomotopyCategory.mk b))
    (s : (commaComponent T x r d : SSet.{u}) _⦋0⦌)
    (hc : IsLocallyCocartesianEdge r ((simplicialJoinStdIso 0 0).inv ≫
      simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm s.1) ≫ rightCommaCone T x)) :
    IsInitial (commaComponent T x r d : SSet.{u}) s := by
  rw [isInitial_iff_boundary]
  intro n f hf
  let C := commaComponent T x r d
  let c := simplicialLeftConeFunctor.map (f ≫ C.ι) ≫ rightCommaCone T x
  have hr : c ≫ r = edgeCone d _ := (Category.assoc _ _ _).trans
    ((range_le_commaComponent_iff hd (f ≫ C.ι)).1 (by
      rintro k _ ⟨y, rfl⟩
      exact (f.app _ y).2))
  -- Lift the boundary cone along d.
  let p := pullback.fst r d
  let q := pullback.snd r d
  let l := pullback.lift c (edgeCone (𝟙 Δ[1]) _) (by rw [edgeCone_comp, Category.id_comp, hr])
  let x' := SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ l)
  have hx : SSet.const x' = simplicialLeftConePoint.app _ ≫ l :=
    (SSet.yonedaEquiv_symm_zero x').symm.trans (Equiv.symm_apply_apply _ _)
  have hp : (SSet.const x' : Δ[0] ⟶ _) ≫ p = SSet.const x := by
    rw [hx, Category.assoc, show l ≫ p = c from pullback.lift_fst _ _ _]
    exact point_comp_map_rightCommaCone _
  have hd' : stdSimplex.δ 1 ≫ 𝟙 Δ[1] = SSet.const (q.app (op ⦋0⦌) x') := by
    rw [← SSet.const_comp, hx, Category.assoc, show l ≫ q = _ from pullback.lift_snd _ _ _,
      point_comp_edgeCone]
  let T' : ObjectProperty (pullback r d).HomotopyCategory := fun _ ↦ True
  have hT' (b) (_ : SSet.const (q.app (op ⦋0⦌) b) = stdSimplex.δ 0 ≫ 𝟙 Δ[1]) :
      T' (HomotopyCategory.mk b) := trivial
  let C' := commaComponent T' x' q (𝟙 Δ[1])
  obtain ⟨f', hf'⟩ := exists_component_cone hd' hT' l hx.symm (pullback.lift_snd _ _ _)
  let s' := f'.app (op ⦋0⦌) (boundaryFirstVertex n)
  have hi : IsInitial (C' : SSet.{u}) s' := by
    apply isInitial_commaComponent hd' hT'
    apply isCocartesianEdge_pullback_over_id hc
    · let v := SSet.yonedaEquiv.symm (boundaryFirstVertex n)
      have hv : v ≫ f' ≫ C'.ι = SSet.yonedaEquiv.symm s'.1 := by
        unfold v
        rw [SSet.yonedaEquiv_symm_comp]
        rfl
      have hw : v ≫ f ≫ C.ι = SSet.yonedaEquiv.symm s.1 := by
        subst s
        unfold v
        rw [SSet.yonedaEquiv_symm_comp]
        rfl
      erw [← hv, ← hw, Functor.map_comp_assoc, Functor.map_comp_assoc _ v (f ≫ C.ι),
        hf', Category.assoc, Category.assoc, show l ≫ p = c from pullback.lift_fst _ _ _]
      rfl
    · erw [Category.assoc, Category.assoc,
        show simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm s'.1) ≫
          rightCommaCone T' x' ≫ q = edgeCone (𝟙 Δ[1]) _ from s'.2, joinStdIso_inv_comp_edgeCone]
  -- Fill in the pullback and project the extension to B.
  obtain ⟨g, hg⟩ := isInitial_iff_boundary.mp hi n f' rfl
  let a := simplicialLeftConeFunctor.map (g ≫ C'.ι) ≫ rightCommaCone T' x'
  have ha : a ≫ q = edgeCone (𝟙 Δ[1]) _ := (Category.assoc _ _ _).trans
    ((range_le_commaComponent_iff hd' (g ≫ C'.ι)).1 (by
      rintro k _ ⟨y, rfl⟩
      exact (g.app _ y).2))
  obtain ⟨t, ht⟩ := exists_component_cone hd hT (a ≫ p) (by
    rw [← Category.assoc, show simplicialLeftConePoint.app _ ≫ a = _ from
      point_comp_map_rightCommaCone _, hp]) (by
    rw [Category.assoc, show p ≫ r = q ≫ d from pullback.condition, reassoc_of% ha,
      edgeCone_comp, Category.id_comp])
  refine ⟨t, ?_⟩
  rw [← cancel_mono C.ι, Category.assoc]
  apply rightCommaLink_hom_ext
  rw [Functor.map_comp, Category.assoc, ht]
  unfold a
  rw [← Category.assoc, ← Functor.map_comp_assoc, reassoc_of% hg, hf', pullback.lift_fst]

/-- If the parts over the base edges partition the comma category, one
locally coCartesian lift in each part gives a left anodyne discrete family. -/
public theorem isLeftAnodyneFamily_of_isLocallyCocartesianEdge {I : Type u}
    {e : I → ((Δ[1] : SSet.{u}) ⟶ B)}
    (hx : ∀ i, stdSimplex.δ 1 ≫ e i = SSet.const x) (hc : ∀ i, IsLocallyCocartesianEdge r (e i))
    (hT : ∀ (i) (b : B _⦋0⦌), SSet.const (r.app (op ⦋0⦌) b) = stdSimplex.δ 0 ≫ e i ≫ r →
      T (HomotopyCategory.mk b))
    (h : ∀ (n : ℕ) (f : simplicialLeftCone Δ[n] ⟶ B) (g : Δ[n] ⟶ (fullSubcategory B T : SSet.{u})),
      simplicialLeftConePoint.app _ ≫ f = SSet.const x →
      simplicialLeftConeDiagram.app _ ≫ f = g ≫ (fullSubcategory B T).ι →
        ∃! i, f ≫ r = edgeCone (e i ≫ r) _) : IsLeftAnodyneFamily T x e := by
  let A (i : I) := commaComponent T x r (e i ≫ r)
  have part (n : ℕ) (y : (rightCommaLink T x) _⦋n⦌) : ∃! i, y ∈ (A i).obj (op ⦋n⦌) := by
    let b := SSet.yonedaEquiv.symm y
    have cover := h n _ (b ≫ rightCommaTarget T x) (point_comp_map_rightCommaCone b) (by
      rw [← simplicialLeftConeDiagram.naturality_assoc, diagram_rightCommaCone, Category.assoc]
      rfl)
    simp only [Category.assoc] at cover
    exact cover
  have hd (i) : stdSimplex.δ 1 ≫ e i ≫ r = SSet.const (r.app (op ⦋0⦌) x) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ r) (hx i)).trans (SSet.const_comp x r))
  choose t ht using fun i ↦ exists_component_cone (hd i) (hT i) (edgeCone (e i) Δ[0])
    ((point_comp_edgeCone _ _).trans (hx i)) (edgeCone_comp _ _ _)
  let a (i : I) : (A i : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (t i)
  let v (i : I) := t i ≫ (A i).ι
  have hv (i : I) : SSet.const (a i) ≫ (A i).ι = v i := by
    have eq : SSet.const (a i) = t i :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
    rw [eq]
  have leg (i : I) : (simplicialJoinStdIso 0 0).inv ≫ simplicialLeftConeFunctor.map (v i) ≫
      rightCommaCone T x = e i :=
    (congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) (ht i)).trans
      (joinStdIso_inv_comp_edgeCone (e i))
  have ha (i : I) : IsInitial (A i : SSet.{u}) (a i) := by
    apply isInitial_commaComponent_of_local (hd i) (hT i)
    have h : SSet.yonedaEquiv.symm (a i).val = v i := by
      rw [SSet.yonedaEquiv_symm_zero, ← hv, SSet.const_comp]
      rfl
    rw [h, leg]
    exact hc i
  let col := (nonempty_isColimit_discreteVertex I).some
  refine ⟨Cofan.IsColimit.desc col v, leftAnodyneExtensions_of_isInitial A part a ha
    (fun i ↦ (Cofan.IsColimit.fac col v i).trans (hv i).symm), fun i ↦ ?_⟩
  have hi : discreteVertex i ≫ Cofan.IsColimit.desc col v = v i := Cofan.IsColimit.fac col v i
  refine Eq.trans ?_ (leg i)
  have eq := (simplicialLeftConeFunctor.map_comp (discreteVertex i)
    (Cofan.IsColimit.desc col v)).symm.trans (congrArg simplicialLeftConeFunctor.map hi)
  exact (Category.assoc _ _ _).trans (congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ rightCommaCone T x) eq)))

end HigherAlgebra.Quasicategory
