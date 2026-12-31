module

public import HigherAlgebra.Quasicategory.PointConeLimits
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.RelativeOvercategories
public import LeanFormalizations.Quasicategories.FinalObjects
import HigherAlgebra.Quasicategory.RelativeLimitExtension
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

/-!
# Relative limits over a final parameter

Let `p : X ⟶ S` and `d : D ⟶ X` be simplicial maps. Pull the map on
overcategories back along a family of cones on `d ≫ p` parametrized by `A`.
A vertex of the pullback is final if its parameter is final in `A` and
its cone on `d` is a limit relative to `p`. No fibration hypothesis on
`p` is needed.

When `D` is a point, the relative limit condition says exactly that the
edge is Cartesian. In Higher Algebra 2.3.3.10 the parameter space consists
of factorizations of a fixed arrow whose first leg is inert.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategory

variable {X S D A : SSet.{u}}

/-- A simplex outside the boundary covers the last vertex and, being monotone,
takes its own last vertex there. -/
private theorem lastVertex (n k : ℕ) (σ : (Δ[k + 1] : SSet.{u}) ⟶ Δ[n + 1])
    (hs : SSet.yonedaEquiv σ ∉ Set.range ((boundary (n + 1)).ι.app _)) :
    (boundary (n + 1)).ι.app (op ⦋0⦌) (boundaryLastVertex n) =
      σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))) := by
  let a := SSet.yonedaEquiv σ
  have h : Function.Surjective (stdSimplex.asOrderHom a) :=
    by_contra fun h ↦ hs ⟨⟨a, h⟩, rfl⟩
  obtain ⟨i, hi⟩ := h (Fin.last (n + 1))
  have ht : Fin.last (n + 1) = a (Fin.last (k + 1)) :=
    le_antisymm (hi ▸ (stdSimplex.asOrderHom a).monotone (Fin.le_last i)) (Fin.le_last _)
  rw [show σ = SSet.yonedaEquiv.symm a from (SSet.yonedaEquiv.symm_apply_apply σ).symm,
    show stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)) =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))) from rfl,
    SSet.yonedaEquiv_symm_app_objEquiv_symm]
  apply SSet.stdSimplex.ext
  intro j
  fin_cases j
  exact ht

/-- Solve a relative boundary problem on overcategories if the cone at the
last vertex of the boundary is a relative limit. -/
theorem exists_boundary_lift_of_relativeLimit (p : X ⟶ S) (d : D ⟶ X)
    (n : ℕ) (a : (∂Δ[n + 1] : SSet.{u}) ⟶ simplicialOvercategory d)
    (b : (Δ[n + 1] : SSet.{u}) ⟶ simplicialOvercategory (d ≫ p))
    (h : a ≫ simplicialOvercategoryPostcomp d p = (boundary (n + 1)).ι ≫ b)
    (hl : IsRelativeLimitDiagram p
      (simplicialOvercategoryVertexEquiv d (a.app (op ⦋0⦌) (boundaryLastVertex n))).val) :
    ∃ l, (boundary (n + 1)).ι ≫ l = a ∧ l ≫ simplicialOvercategoryPostcomp d p = b := by
  let i := (boundary.{u} (n + 1)).ι
  let f := simplicialOvercategoryHomEquiv d _ a
  let g := simplicialOvercategoryHomEquiv (d ≫ p) _ b
  have w : f.val ≫ p = simplicialJoinBifunctor.map (i ×ₘ 𝟙 D) ≫ g.val := by
    rw [← simplicialOvercategoryHomEquiv_postcomp d p a, h,
      simplicialOvercategoryHomEquiv_naturality]
  have hv : IsRelativeLimitDiagram p (simplicialJoinBifunctor.map
      ((SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 D) ≫ f.val) := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_zero, simplicialOvercategoryHomEquiv_naturality] at hl
    exact hl
  obtain ⟨l, ha, hb⟩ := exists_extension_join_of_relativeLimit_at_lastVertex i p g.val f.val w
    (fun x ↦ ⟨⟨x, by rw [boundary_obj_eq_univ 0 _ (Nat.succ_pos n)]; trivial⟩, rfl⟩)
    (boundaryLastVertex n) (lastVertex n) hv
  have hd : simplicialJoinInr (Δ[n + 1] : SSet.{u}) D ≫ l = d := by
    have H := f.property
    erw [← ha, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp] at H
    exact H
  refine ⟨(simplicialOvercategoryHomEquiv d _).symm ⟨l, hd⟩, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv d _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact ha
  · apply (simplicialOvercategoryHomEquiv (d ≫ p) _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_postcomp, Equiv.apply_symm_apply]
    exact hb

/-- A relative limit over a final cone parameter is final in the pullback.
Fill the boundary first in the parameter, then lift the resulting simplex
while fixing the original boundary in the overcategory. -/
theorem isFinal_overcategoryPullback_of_relativeLimit (p : X ⟶ S) (d : D ⟶ X)
    (t : A ⟶ simplicialOvercategory (d ≫ p))
    (z : (pullback (simplicialOvercategoryPostcomp d p) t) _⦋0⦌)
    (hz : IsFinal A ((pullback.snd (simplicialOvercategoryPostcomp d p) t).app (op ⦋0⦌) z))
    (hl : IsRelativeLimitDiagram p
      (simplicialOvercategoryVertexEquiv d
        ((pullback.fst (simplicialOvercategoryPostcomp d p) t).app (op ⦋0⦌) z)).val) :
    IsFinal (pullback (simplicialOvercategoryPostcomp d p) t) z := by
  let q := simplicialOvercategoryPostcomp d p
  intro n a ha
  obtain ⟨b, hb⟩ := hz n (a ≫ pullback.snd q t) (by rw [NatTrans.comp_app_apply, ha])
  obtain ⟨l, h₁, h₂⟩ := exists_boundary_lift_of_relativeLimit p d n
    (a ≫ pullback.fst q t) (b ≫ t)
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, ← hb, Category.assoc])
    (by rw [NatTrans.comp_app_apply, ha]; exact hl)
  refine ⟨pullback.lift l b h₂, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, h₁]
  · rw [Category.assoc, pullback.lift_snd, hb]

/-- A Cartesian edge over a final parameter gives a final vertex of the
pullback of the map on target slices. -/
theorem isFinal_overcategoryPullback_of_cartesianEdge (p : X ⟶ S) (d : (Δ[0] : SSet.{u}) ⟶ X)
    (t : A ⟶ simplicialOvercategory (d ≫ p))
    (z : (pullback (simplicialOvercategoryPostcomp d p) t) _⦋0⦌)
    (hz : IsFinal A ((pullback.snd (simplicialOvercategoryPostcomp d p) t).app (op ⦋0⦌) z))
    (he : IsCartesianEdge p ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv d
        ((pullback.fst (simplicialOvercategoryPostcomp d p) t).app (op ⦋0⦌) z)).val)) :
    IsFinal (pullback (simplicialOvercategoryPostcomp d p) t) z := by
  apply isFinal_overcategoryPullback_of_relativeLimit p d t z hz
  have h := (isRelativeLimitDiagram_iff_isCartesianEdge p _).2 he
  erw [Iso.hom_inv_id_assoc] at h
  exact h

private theorem rightEndpoint :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr]
  congr 1
  ext i
  fin_cases i
  rfl

/-- Given a Cartesian lift of the arrow at a final parameter, construct
a final point with exactly the specified parameter and lifted edge. -/
theorem exists_final_overcategoryPullback_of_cartesianEdge (p : X ⟶ S)
    (d : (Δ[0] : SSet.{u}) ⟶ X) (t : A ⟶ simplicialOvercategory (d ≫ p))
    (a : A _⦋0⦌) (ha : IsFinal A a) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (hd : stdSimplex.δ 0 ≫ e = d) (he : IsCartesianEdge p e)
    (h : e ≫ p = (simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv (d ≫ p) (t.app (op ⦋0⦌) a)).val) :
    ∃ z : (pullback (simplicialOvercategoryPostcomp d p) t) _⦋0⦌,
      (pullback.snd (simplicialOvercategoryPostcomp d p) t).app (op ⦋0⦌) z = a ∧
      (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv d
        ((pullback.fst (simplicialOvercategoryPostcomp d p) t).app (op ⦋0⦌) z)).val = e ∧
      IsFinal (pullback (simplicialOvercategoryPostcomp d p) t) z := by
  let q := simplicialOvercategoryPostcomp d p
  let u := (simplicialOvercategoryHomEquiv d Δ[0]).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ e, by rw [← Category.assoc, rightEndpoint, hd]⟩
  have hu : (simplicialOvercategoryHomEquiv d Δ[0] u).val = (simplicialJoinStdIso 0 0).hom ≫ e := by
    simp only [u, Equiv.apply_symm_apply]
  have w : u ≫ q = SSet.const a ≫ t := by
    apply (simplicialOvercategoryHomEquiv (d ≫ p) _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_postcomp, hu, Category.assoc, h, Iso.hom_inv_id_assoc,
      SSet.const_comp, simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero]
  let z := SSet.yonedaEquiv (pullback.lift u (SSet.const a) w)
  have hz : (pullback.snd q t).app (op ⦋0⦌) z = a := by
    dsimp only [z]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
  have hz' : (simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv d ((pullback.fst q t).app (op ⦋0⦌) z)).val = e := by
    dsimp only [z]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst,
      simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply, hu, Iso.inv_hom_id_assoc]
  exact ⟨z, hz, hz', isFinal_overcategoryPullback_of_cartesianEdge p d t z
    (by rw [hz]; exact ha) (by rw [hz']; exact he)⟩

/-- The pullback is weakly contractible as soon as the arrow at one final
parameter admits a Cartesian lift with target d. -/
theorem isWeaklyContractible_overcategoryPullback_of_cartesianEdge (p : X ⟶ S)
    (d : (Δ[0] : SSet.{u}) ⟶ X) (t : A ⟶ simplicialOvercategory (d ≫ p))
    (a : A _⦋0⦌) (ha : IsFinal A a) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (hd : stdSimplex.δ 0 ≫ e = d) (he : IsCartesianEdge p e)
    (h : e ≫ p = (simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv (d ≫ p) (t.app (op ⦋0⦌) a)).val) :
    IsWeaklyContractible (pullback (simplicialOvercategoryPostcomp d p) t) := by
  obtain ⟨z, _, _, hz⟩ := exists_final_overcategoryPullback_of_cartesianEdge p d t a ha e hd he h
  have hc : HigherToposTheory.IsCofinal (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) :=
    isCofinal_of_isRightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 hz.rightAnodyneExtensions_point)
  apply (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_isCofinal hc)).mp
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map,
    show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
  infer_instance

end HigherAlgebra.Quasicategory
