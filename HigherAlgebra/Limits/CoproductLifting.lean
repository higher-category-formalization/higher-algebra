module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherToposTheory.Chapter4.FiniteColimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import HigherAlgebra.Limits.PointUndercategory
import HigherAlgebra.Limits.WeakInitial
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter5.FactorizationHelpers
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Lifting coproducts from the homotopy category

For a quasicategory with finite limits, the existence of ordinary coproducts
in its homotopy category suffices for the existence of coproducts of the
same shape. The ordinary universal property gives a weakly initial cocone.
All of its endomorphisms project to the identity in the homotopy category.
Finite limits in the undercategory upgrade this to initiality.
-/

open CategoryTheory CategoryTheory.Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

variable {J : Type u} {C : SSet.{u}}

private abbrev point (x : C _⦋0⦌) := (SSet.const x : Δ[0] ⟶ C)

private abbrev family (X : J → C _⦋0⦌) := fun i ↦ point (X i)

private noncomputable abbrev cones (X : J → C _⦋0⦌) := simplicialUndercategory (Sigma.desc (family X))

private abbrev legs (X : J → C _⦋0⦌) :=
  ∀ i, (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (point (X i))

variable {X : J → C _⦋0⦌} {y z : C _⦋0⦌}

private noncomputable def assemble (v : legs X)
    (h : ∀ i, v i ≫ simplicialUndercategoryProjection (point (X i)) = point y) :
    Δ[0] ⟶ cones X :=
  (simplicialUndercategoryCoproductHomEquiv (family X) Δ[0]).symm ⟨(point y, v), h⟩

private theorem projection_assemble (v : legs X)
    (h : ∀ i, v i ≫ simplicialUndercategoryProjection (point (X i)) = point y) :
    assemble v h ≫ simplicialUndercategoryProjection (Sigma.desc (family X)) = point y := by
  rw [← simplicialUndercategoryCoproductHomEquiv_apply_fst, assemble, Equiv.apply_symm_apply]

private theorem assembled (a : Δ[0] ⟶ cones X) :
    ∃ (t : C _⦋0⦌) (v : legs X)
      (h : ∀ i, v i ≫ simplicialUndercategoryProjection (point (X i)) = point t),
      a = assemble v h := by
  obtain ⟨⟨⟨b, v⟩, h⟩, rfl⟩ :=
    (simplicialUndercategoryCoproductHomEquiv (family X) Δ[0]).symm.surjective a
  obtain ⟨t, he⟩ := SSet.yonedaEquiv.symm.surjective b
  rw [SSet.yonedaEquiv_symm_zero] at he
  subst b
  exact ⟨t, v, h, rfl⟩

/-- A map of cocones over a given edge is equivalent to the existence of
one triangle over that edge for each summand. We keep the edge itself as
part of the data, so this also works for the empty family. -/
private theorem lift_iff {v w : legs X}
    (hv : ∀ i, v i ≫ simplicialUndercategoryProjection (point (X i)) = point y)
    (hw : ∀ i, w i ≫ simplicialUndercategoryProjection (point (X i)) = point z)
    (e : Edge y z) :
    (∃ l : Δ[1] ⟶ cones X, stdSimplex.δ 1 ≫ l = assemble v hv ∧
      stdSimplex.δ 0 ≫ l = assemble w hw ∧
      l ≫ simplicialUndercategoryProjection (Sigma.desc (family X)) = SSet.yonedaEquiv.symm e.edge) ↔
    ∀ i, ∃ l : Δ[1] ⟶ simplicialUndercategory (point (X i)),
      stdSimplex.δ 1 ≫ l = v i ∧ stdSimplex.δ 0 ≫ l = w i ∧
      l ≫ simplicialUndercategoryProjection (point (X i)) = SSet.yonedaEquiv.symm e.edge := by
  let E := simplicialUndercategoryCoproductHomEquiv (family X) Δ[1]
  let V := simplicialUndercategoryCoproductHomEquiv (family X) Δ[0]
  constructor
  · rintro ⟨l, h₁, h₀, hl⟩ i
    refine ⟨(E l).val.2 i, ?_, ?_, (E l).property i |>.trans ?_⟩
    · have h := simplicialUndercategoryCoproductHomEquiv_naturality (family X) (stdSimplex.δ 1) l
      rw [h₁, assemble, Equiv.apply_symm_apply] at h
      exact congrFun (congrArg Prod.snd h.symm) i
    · have h := simplicialUndercategoryCoproductHomEquiv_naturality (family X) (stdSimplex.δ 0) l
      rw [h₀, assemble, Equiv.apply_symm_apply] at h
      exact congrFun (congrArg Prod.snd h.symm) i
    · exact (simplicialUndercategoryCoproductHomEquiv_apply_fst _ l).trans hl
  · intro h
    choose l h₁ h₀ hl using h
    let t := E.symm ⟨(SSet.yonedaEquiv.symm e.edge, l), hl⟩
    refine ⟨t, V.injective (Subtype.ext ?_), V.injective (Subtype.ext ?_), ?_⟩
    · dsimp only [V, t, E]
      rw [simplicialUndercategoryCoproductHomEquiv_naturality, Equiv.apply_symm_apply,
        assemble, Equiv.apply_symm_apply]
      refine Prod.ext ?_ (funext h₁)
      exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
        ((congrArg SSet.yonedaEquiv.symm e.src_eq).trans (SSet.yonedaEquiv_symm_zero _))
    · dsimp only [V, t, E]
      rw [simplicialUndercategoryCoproductHomEquiv_naturality, Equiv.apply_symm_apply,
        assemble, Equiv.apply_symm_apply]
      refine Prod.ext ?_ (funext h₀)
      exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
        ((congrArg SSet.yonedaEquiv.symm e.tgt_eq).trans (SSet.yonedaEquiv_symm_zero _))
    · dsimp only [t, E]
      rw [← simplicialUndercategoryCoproductHomEquiv_apply_fst, Equiv.apply_symm_apply]

variable [C.Quasicategory]

/-- The ordinary universal property gives a map to every other cocone. -/
private theorem weakCone {v : legs X}
    (hv : ∀ i, v i ≫ simplicialUndercategoryProjection (point (X i)) = point y)
    (h : IsColimit (Cofan.mk (mk y) (fun i ↦ pointLeg (hv i)) :
      Cofan (fun i ↦ mk (X i)))) (b : (cones X) _⦋0⦌) :
    Nonempty (Edge (SSet.yonedaEquiv (assemble v hv)) b) := by
  obtain ⟨b, rfl⟩ := SSet.yonedaEquiv.surjective b
  obtain ⟨z, w, hw, rfl⟩ := assembled b
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    (Cofan.IsColimit.desc h (fun i ↦ pointLeg (hw i)))
  change Edge y z at e
  have tri (i : J) : pointLeg (hv i) ≫ homMk e = pointLeg (hw i) := by
    erw [he]
    exact Cofan.IsColimit.fac h (fun j ↦ pointLeg (hw j)) i
  obtain ⟨l, hl, hr, _⟩ := (lift_iff hv hw e).2 fun i ↦
    (exists_pointEdge_iff (hv i) (hw i) e).2 (tri i)
  exact ⟨Edge.mk (SSet.yonedaEquiv l)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hl])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hr])⟩

/-- Uniqueness is only needed in the homotopy category of the base.
The left fibration of cocones reflects equivalences. -/
private theorem invertibleEndo {v : legs X}
    (hv : ∀ i, v i ≫ simplicialUndercategoryProjection (point (X i)) = point y)
    (h : IsColimit (Cofan.mk (mk y) (fun i ↦ pointLeg (hv i)) :
      Cofan (fun i ↦ mk (X i))))
    (a : Edge (SSet.yonedaEquiv (assemble v hv)) (SSet.yonedaEquiv (assemble v hv))) :
    IsIso (homMk a) := by
  let p := Sigma.desc (family X)
  let π := simplicialUndercategoryProjection p
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have hy : π.app (op ⦋0⦌) (SSet.yonedaEquiv (assemble v hv)) = y := by
    rw [← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (assemble v hv ≫ simplicialUndercategoryProjection
      (Sigma.desc (family X))) = _
    rw [projection_assemble, point, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  let e : Edge y y := (a.map π).ofEq hy hy
  have over : SSet.yonedaEquiv.symm a.edge ≫ π = SSet.yonedaEquiv.symm e.edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hs := (lift_iff hv hv e).1 ⟨SSet.yonedaEquiv.symm a.edge,
    by rw [stdSimplex.δ_comp_yonedaEquiv_symm, a.src_eq, Equiv.symm_apply_apply],
    by rw [stdSimplex.δ_comp_yonedaEquiv_symm, a.tgt_eq, Equiv.symm_apply_apply], over⟩
  have he : homMk e = 𝟙 (mk y) := by
    apply Cofan.IsColimit.hom_ext h
    intro i
    change pointLeg (hv i) ≫ homMk e = pointLeg (hv i) ≫ 𝟙 (mk y)
    rw [Category.comp_id]
    exact (exists_pointEdge_iff (hv i) (hv i) e).1 (hs i)
  exact isIso_homMk_of_isLeftFibration π (isLeftFibration_simplicialUndercategoryProjection p) a
    (isIso_homMk_of_edge_eq e (a.map π) rfl (by rw [he]; infer_instance))

private theorem existsColimit (hC : AdmitsFiniteColimits C.op) (X : J → C _⦋0⦌)
    [HasCoproduct (fun i ↦ mk (X i))] :
    ∃ a, IsInfinityColimit (Sigma.desc (family X)) a := by
  let Y := fun i ↦ mk (X i)
  let t := HomotopyCategory.objEquiv (∐ Y)
  choose v hv hleg using fun i ↦ exists_pointLeg (x := X i) (y := t) (Sigma.ι Y i)
  have h : IsColimit (Cofan.mk (mk t) (fun i ↦ pointLeg (hv i)) : Cofan Y) := by
    rw [funext hleg]
    exact coproductIsCoproduct Y
  let : (cones X).Quasicategory := quasicategory_simplicialUndercategory _
  exact ⟨_, isInitial_of_weaklyInitial (admitsFiniteLimits_simplicialUndercategory hC _)
    _ (weakCone hv h) (invertibleEndo hv h)⟩

/-- In a quasicategory with finite limits, coproducts of any fixed size
exist if they exist in the homotopy category. This includes the empty family. -/
public theorem hasColimitsOfShape_discrete_of_homotopyCategory
    (hC : AdmitsFiniteColimits C.op) [HasCoproductsOfShape J C.HomotopyCategory] :
    HigherAlgebra.Limits.HasColimitsOfShape (nerve (Discrete J)) C := by
  intro p
  let e := discreteNerveIsoCoproduct J
  let X : J → C _⦋0⦌ := fun i ↦
    SSet.yonedaEquiv (Sigma.ι (fun _ : J ↦ (Δ[0] : SSet.{u})) i ≫ e.inv ≫ p)
  have hX : Sigma.desc (family X) = e.inv ≫ p := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc]
    exact (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
  obtain ⟨a, ha⟩ := existsColimit hC X
  let q := simplicialUndercategoryVertexEquiv (Sigma.desc (family X)) a
  refine ⟨simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ q.val, ?_,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) q.val).1
      ((isInfinityColimit_iff_isColimitDiagram _ _).1 ha)⟩
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, q.property, hX]
  exact e.hom_inv_id_assoc p

end HigherAlgebra.Limits
