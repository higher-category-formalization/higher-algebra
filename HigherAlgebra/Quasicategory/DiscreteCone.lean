module

public import HigherToposTheory.Chapter1.SimplicialCones
public import LeanFormalizations.Quasicategories.SimplicialJoin
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import HigherToposTheory.Chapter4.CoproductColimits

/-!
# Cones over discrete diagrams

The nerve of the discrete category on a type `J` is the coproduct of its vertices. The left cone
over this nerve has an edge `discreteConeLeg j` from the cone point to each vertex `j`. A map from
the left cone to a simplicial set `X` is the same as a family of edges of `X` with a common source:
the images of the edges `discreteConeLeg j`.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConeFunctor
  simplicialLeftConePoint)
open LeanFormalizations.Quasicategories (simplicialJoinInl simplicialJoinInl_naturality
  simplicialJoinInr simplicialJoinInr_naturality simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- The inclusion of a simplicial set into its left cone is a monomorphism. -/
theorem mono_simplicialLeftConeDiagram (K : SSet.{u}) : Mono (simplicialLeftConeDiagram.app K) := by
  let i := initial.to (Δ[0] : SSet.{u})
  have : Mono i := inferInstanceAs (Mono (initial.to _))
  have : IsIso (simplicialJoinInr (⊥_ SSet.{u}) K) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial K
  have := LeanFormalizations.Quasicategories.simplicialJoin_map_mono i (𝟙 K)
  have h := simplicialJoinInr_naturality i (𝟙 K)
  rw [Category.id_comp] at h
  change Mono (simplicialJoinInr (Δ[0] : SSet.{u}) K)
  rw [← h]
  infer_instance

variable {J : Type u}

/-- The vertex `j` of the nerve of the discrete category on `J`, as a map from the point. -/
noncomputable abbrev discreteVertex (j : J) : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete J) :=
  SSet.const (ComposableArrows.mk₀ (Discrete.mk j))

/-- The nerve of the discrete category on `J` is the coproduct of its vertices. -/
theorem nonempty_isColimit_discreteVertex (J : Type u) :
    Nonempty (IsColimit (Cofan.mk (nerve (Discrete J)) (discreteVertex (J := J)))) := by
  have h (j : J) : HigherToposTheory.discreteNerveVertex J j = discreteVertex j := by
    apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
    exact (Equiv.apply_symm_apply _ _).trans (ComposableArrows.ext₀ rfl)
  exact ⟨(coproductIsCoproduct fun _ : J ↦ (Δ[0] : SSet.{u})).ofIsoColimit
    (Cofan.ext (HigherToposTheory.discreteNerveIsoCoproduct J).symm fun j ↦
      (HigherToposTheory.discreteNerveIsoCoproduct_inv_comp_ι J j).trans (h j))⟩

/-- The edge from the cone point to the vertex `j` in the left cone over the nerve of the discrete
category on `J`. -/
noncomputable abbrev discreteConeLeg (j : J) :
    (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (nerve (Discrete J)) :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialLeftConeFunctor.map (discreteVertex j)

private theorem δ_one_joinStdIso_inv : stdSimplex.δ (1 : Fin 2) ≫
    (simplicialJoinStdIso.{u} 0 0).inv = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  exact congrArg SSet.stdSimplex.map (by decide)

private theorem δ_zero_joinStdIso_inv : stdSimplex.δ (0 : Fin 2) ≫
    (simplicialJoinStdIso.{u} 0 0).inv = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  exact congrArg SSet.stdSimplex.map (by decide)

/-- The source of `discreteConeLeg j` is the cone point. -/
theorem δ_one_discreteConeLeg (j : J) : stdSimplex.δ 1 ≫ discreteConeLeg j =
    simplicialLeftConePoint.app (nerve (Discrete J)) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) δ_one_joinStdIso_inv).trans
    ((simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) _).trans (Category.id_comp _)))

/-- The target of `discreteConeLeg j` is the vertex `j`. -/
theorem δ_zero_discreteConeLeg (j : J) : stdSimplex.δ 0 ≫ discreteConeLeg j =
    discreteVertex j ≫ simplicialLeftConeDiagram.app (nerve (Discrete J)) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) δ_zero_joinStdIso_inv).trans
    (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) _))

/-- A family of edges with common source `x` comes from exactly one cone with cone point `x` over a
discrete diagram. -/
theorem existsUnique_discreteCone {X : SSet.{u}} (x : X _⦋0⦌) (f : J → ((Δ[1] : SSet.{u}) ⟶ X))
    (hf : ∀ j, stdSimplex.δ 1 ≫ f j = SSet.const x) :
    ∃! c : simplicialLeftCone (nerve (Discrete J)) ⟶ X,
      simplicialLeftConePoint.app (nerve (Discrete J)) ≫ c = SSet.const x ∧
        ∀ j, discreteConeLeg j ≫ c = f j := by
  let F := HigherToposTheory.simplicialJoinUnderLeft (Δ[0] : SSet.{u})
  have := HigherToposTheory.simplicialJoinUnderLeft_preservesColimitsOfShape (Discrete J)
    (Δ[0] : SSet.{u})
  obtain ⟨H⟩ := nonempty_isColimit_discreteVertex J
  let H' := isColimitCofanMkObjOfIsColimit F _ _ H
  let x' : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  let v (j : J) : F.obj (Δ[0] : SSet.{u}) ⟶ x' :=
    Under.homMk ((simplicialJoinStdIso 0 0).hom ≫ f j)
      ((congrArg (· ≫ _) δ_one_joinStdIso_inv.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (stdSimplex.δ 1 ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans (hf j))))
  let l := Cofan.IsColimit.desc H' v
  have hl (j : J) : simplicialLeftConeFunctor.map (discreteVertex j) ≫ l.right =
      (simplicialJoinStdIso 0 0).hom ≫ f j :=
    congrArg (fun f ↦ f.right) (Cofan.IsColimit.fac H' v j)
  refine ⟨l.right, ⟨Under.w l, fun j ↦ ?_⟩, fun c ⟨h₁, h₂⟩ ↦ ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (hl j)).trans (Iso.inv_hom_id_assoc _ _))
  · let c' : F.obj (nerve (Discrete J)) ⟶ x' := Under.homMk c h₁
    have : c' = l := by
      refine Cofan.IsColimit.hom_ext H' _ _ fun j ↦ Under.UnderMorphism.ext ?_
      exact ((hl j).trans ((congrArg (_ ≫ ·) ((h₂ j).symm.trans (Category.assoc _ _ _))).trans
        (Iso.hom_inv_id_assoc _ _))).symm
    exact congrArg (fun f ↦ f.right) this

end HigherAlgebra.Quasicategory
