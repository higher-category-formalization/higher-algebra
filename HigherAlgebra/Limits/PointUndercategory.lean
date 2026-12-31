module

public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Legs and triangles of point undercategories

A point of the undercategory over a vertex determines a map in the
homotopy category. Commutativity in the homotopy category suffices to
construct an edge of the undercategory above a prescribed edge.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (mk homMk homMk_comp_homMk)
open scoped Simplicial CategoryTheory.Prod

universe u
namespace HigherAlgebra.Limits

variable {C : SSet.{u}} {x y z : C _⦋0⦌}

local notation "pt" t:max => (SSet.const (X := Δ[0]) t)
local notation "pr" t:max => simplicialUndercategoryProjection (pt t)

private noncomputable def probe {n : ℕ} (v : Δ[n] ⟶ simplicialUndercategory (pt x)) :
    Δ[0 + n + 1] ⟶ C :=
  (simplicialJoinStdIso 0 n).inv ≫ (simplicialUndercategoryHomEquiv (pt x) _ v).val

private theorem probe_injective {n : ℕ} :
    Function.Injective (probe (n := n) (x := x)) := by
  intro v w h
  exact (simplicialUndercategoryHomEquiv (pt x) _).injective
    (Subtype.ext ((cancel_epi (simplicialJoinStdIso 0 n).inv).1 h))

private theorem probe_succ_face (l : Δ[1] ⟶ simplicialUndercategory (pt x)) (j : Fin 2) :
    stdSimplex.δ j.succ ≫ probe l = probe (stdSimplex.δ j ≫ l) := by
  have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ j)
  have hd : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ j) =
      SimplexCategory.δ j.succ := by fin_cases j <;> decide
  rw [hd, CategoryTheory.Functor.map_id] at h
  unfold probe
  rw [simplicialUndercategoryHomEquiv_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  erw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  rfl

private theorem probe_proj {n : ℕ} (v : Δ[n] ⟶ simplicialUndercategory (pt x)) :
    v ≫ pr x = stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌) ≫ probe v := by
  rw [simplicialUndercategoryProjection_homEquiv, ← simplicialJoinStdIso_inr, probe,
    Category.assoc, Iso.hom_inv_id_assoc]

private theorem probe_at_point (v : Δ[0] ⟶ simplicialUndercategory (pt x)) :
    stdSimplex.δ 1 ≫ probe v = pt x := by
  have h : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by decide
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ _ = _
  rw [← h, ← simplicialJoinStdIso_inl, probe, Category.assoc, Iso.hom_inv_id_assoc]
  exact (simplicialUndercategoryHomEquiv (pt x) _ v).property

private theorem probe_target (v : Δ[0] ⟶ simplicialUndercategory (pt x)) :
    stdSimplex.δ 0 ≫ probe v = v ≫ pr x := by
  rw [probe_proj, show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ =
    SimplexCategory.δ (0 : Fin 2) by decide]
  rfl

private theorem probe_base (l : Δ[1] ⟶ simplicialUndercategory (pt x)) :
    stdSimplex.δ 0 ≫ probe l = l ≫ pr x := by
  rw [probe_proj, show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ =
    SimplexCategory.δ (0 : Fin 3) by decide]
  rfl

variable {v w : Δ[0] ⟶ simplicialUndercategory (pt x)}

private noncomputable def legEdge (hv : v ≫ pr x = pt y) : Edge x y :=
  Edge.mk (SSet.yonedaEquiv (probe v))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, probe_at_point,
          ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, probe_target, hv,
          ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply])

/-- A point of the undercategory with prescribed projection gives a map in the
homotopy category to that vertex. -/
public noncomputable def pointLeg (hv : v ≫ pr x = pt y) : mk x ⟶ mk y :=
  homMk (legEdge hv)

private theorem exists_probe {n : ℕ} (f : (Δ[0 + n + 1] : SSet.{u}) ⟶ C)
    (h : simplicialJoinInl Δ[0] Δ[n] ≫ (simplicialJoinStdIso 0 n).hom ≫ f = pt x) :
    ∃ v : Δ[n] ⟶ simplicialUndercategory (pt x), probe v = f := by
  refine ⟨(simplicialUndercategoryHomEquiv (pt x) _).symm ⟨_, h⟩, ?_⟩
  rw [probe, Equiv.apply_symm_apply]
  exact Iso.inv_hom_id_assoc _ _

variable [C.Quasicategory]

/-- Every morphism can be realized by a point with the given projection. -/
public theorem exists_pointLeg (f : mk x ⟶ mk y) :
    ∃ (a : Δ[0] ⟶ simplicialUndercategory (pt x)) (ha : a ≫ pr x = pt y), pointLeg ha = f := by
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  change Edge x y at e
  have hs : simplicialJoinInl Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom ≫
      SSet.yonedaEquiv.symm e.edge = pt x := by
    rw [← Category.assoc, simplicialJoinStdIso_inl, show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ =
      SimplexCategory.δ (1 : Fin 2) by decide]
    exact e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  obtain ⟨a, ha⟩ := exists_probe (n := 0) _ hs
  have hp : a ≫ pr x = pt y := by
    rw [← probe_target, ha, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  refine ⟨a, hp, ?_⟩
  have h : legEdge hp = e := Edge.ext (show SSet.yonedaEquiv (probe a) = _ by
    rw [ha, Equiv.apply_symm_apply])
  rw [pointLeg, h]
  exact he

/-- An edge above a specified map exists exactly when the triangle of legs
commutes in the homotopy category. -/
public theorem exists_pointEdge_iff (hv : v ≫ pr x = pt y) (hw : w ≫ pr x = pt z)
    (e : Edge y z) :
    (∃ l : Δ[1] ⟶ simplicialUndercategory (pt x), stdSimplex.δ 1 ≫ l = v ∧
      stdSimplex.δ 0 ≫ l = w ∧ l ≫ pr x = SSet.yonedaEquiv.symm e.edge) ↔
      pointLeg hv ≫ homMk e = pointLeg hw := by
  constructor
  · rintro ⟨l, h₁, h₀, h⟩
    refine homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv (probe l)) ?_ ?_ ?_)
    · erw [← stdSimplex.yonedaEquiv_δ_comp, probe_succ_face l (1 : Fin 2), h₁]
      rfl
    · rw [← stdSimplex.yonedaEquiv_δ_comp, probe_base, h, Equiv.apply_symm_apply]
    · erw [← stdSimplex.yonedaEquiv_δ_comp, probe_succ_face l (0 : Fin 2), h₀]
      rfl
  · intro h
    unfold pointLeg at h
    obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
    have hs : simplicialJoinInl Δ[0] Δ[1] ≫ (simplicialJoinStdIso 0 1).hom ≫
        SSet.yonedaEquiv.symm t.simplex = pt x := by
      rw [← Category.assoc, simplicialJoinStdIso_inl, show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) by decide,
        CategoryTheory.Functor.map_comp, Category.assoc]
      exact (congrArg (stdSimplex.δ 1 ≫ ·) t.δ_two_yonedaEquiv_symm).trans
        ((legEdge hv).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    obtain ⟨l, hl⟩ := exists_probe (n := 1) _ hs
    refine ⟨l, probe_injective ?_, probe_injective ?_, ?_⟩
    · rw [← probe_succ_face, hl]
      exact t.δ_two_yonedaEquiv_symm.trans (Equiv.symm_apply_apply _ _)
    · rw [← probe_succ_face, hl]
      exact t.δ_one_yonedaEquiv_symm.trans (Equiv.symm_apply_apply _ _)
    · rw [← probe_base, hl]
      exact t.δ_zero_yonedaEquiv_symm

end HigherAlgebra.Limits
