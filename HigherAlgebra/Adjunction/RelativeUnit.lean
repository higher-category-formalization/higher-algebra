module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherAlgebra.Quasicategory.CocartesianHomotopies
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter6.CartesianSectionDescent
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import all HigherToposTheory.Chapter7.PullbackSquareFibres

/-!
# Strict units for adjunctions over a base

[Higher Algebra, Proposition 7.3.2.1](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1287)
compares two conditions on a right adjoint over a base. An inverse of the projected unit
lifts to an equivalence starting at the old left adjoint. The inverse triangle then
lifts to a triangle whose long edge projects strictly to the identity. The componentwise
comparison in the homotopy category shows that this new edge is still a unit.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open CartesianMonoidalCategory (fst)
open HigherToposTheory.SliceClassification
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Adjunction

/-- Fill a composable pair over a specified triangle, keeping its long base edge. -/
private theorem lift_composite_over {X S : SSet.{u}} {p : X ⟶ S} [InnerFibration p]
    {x y z : X _⦋0⦌} (e : Edge x y) (f : Edge y z)
    {a b c : S _⦋0⦌} {i : Edge a b} {j : Edge b c} {k : Edge a c}
    (t : Edge.CompStruct i j k)
    (he : p.app (op ⦋1⦌) e.edge = i.edge) (hf : p.app (op ⦋1⦌) f.edge = j.edge) :
    ∃ g : Edge x z, p.app (op ⦋1⦌) g.edge = k.edge ∧ Nonempty (Edge.CompStruct e f g) := by
  obtain ⟨l, h₂, h₀, hl⟩ := exists_triangle_of_innerFibration p
    (f := SSet.yonedaEquiv.symm e.edge) (g := SSet.yonedaEquiv.symm f.edge)
    (by rw [e.δ_zero_yonedaEquiv_symm, f.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, SSet.yonedaEquiv_symm_comp, he])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, SSet.yonedaEquiv_symm_comp, hf])
  let s := SSet.yonedaEquiv l
  have d₂ : X.δ (2 : Fin 3) s = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  have d₀ : X.δ (0 : Fin 3) s = f.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (X.δ (1 : Fin 3) s)
    ((SSet.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) s).symm.trans
      ((congrArg _ d₂).trans e.src_eq))
    ((SSet.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) s).trans
      ((congrArg _ d₀).trans f.tgt_eq)), ?_, ⟨Edge.CompStruct.mk s d₂ d₀ rfl⟩⟩
  change p.app (op ⦋1⦌) (X.δ (1 : Fin 3) s) = _
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hl,
    stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
  exact t.d₁

variable {K C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {q : C ⟶ E} {p : D ⟶ E} {G : D ⟶ C}

omit [C.Quasicategory] in
private theorem verticalize (hp : categoricalFibrations p) (hq : categoricalFibrations q)
    (over : G ≫ q = p) {U : K ⟶ C} {F : K ⟶ D} (η : SSet.Homotopy U (F ≫ G))
    (hη : ∀ x, IsIso (homMk ((homEdge η x).map q))) :
    ∃ (F' : K ⟶ D) (β : SSet.Homotopy F F') (μ : SSet.Homotopy U (F' ≫ G)),
      (∀ x, IsIso (homMk (homEdge β x))) ∧ μ.h ≫ q = fst _ _ ≫ U ≫ q ∧
        ∀ x, homMk (homEdge η x) ≫ homMk ((homEdge β x).map G) = homMk (homEdge μ x) := by
  have := functorSimplicialSet_quasicategory K E
  have := functorSimplicialSet_quasicategory K D
  let Q := (ihom K).map q
  let P := (ihom K).map p
  have : InnerFibration Q :=
    (categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges Q).1
      (CartesianSectionDescent.rlp_ihomMap hq) |>.1
  -- The projected transformation is invertible in the functor category.
  let γ := homotopyPostcomp q η
  let i := (functorSimplicialSetEdgeEquiv _ _).symm γ
  have hi : IsIso (homMk i) := isIso_homMk_of_homEdge γ fun x => by
    rw [show γ = homotopyPostcomp q η from rfl, homEdge_homotopyPostcomp]
    exact hη x
  obtain ⟨t⟩ := (isIso_homMk_iff_nonempty_invStruct i).mp hi
  have hsrc : (functorSimplicialSetVertexEquiv K E).symm ((F ≫ G) ≫ q) =
      P.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv K D).symm F) := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Category.assoc, over, functionSpaceVertexEquiv_post]
  -- Lift the inverse starting at F, keeping its exact image.
  let j := t.inv.ofEq hsrc rfl
  have hj : IsEquivalenceEdge (SSet.yonedaEquiv.symm j.edge) :=
    (isEquivalenceEdge_edge_iff t.inv).mpr
      ((isIso_homMk_iff_nonempty_invStruct t.inv).mpr ⟨t.invStructInv⟩)
  obtain ⟨z, l, hl, hlp⟩ := ((isCategoricalFibration_iff_exists_edge P).mp
    (SimplicialMap.IsCategoricalFibration.of_categoricalFibrations
      (CartesianSectionDescent.rlp_ihomMap hp))).2 _ _ j hj
  obtain ⟨F', rfl⟩ := (functorSimplicialSetVertexEquiv K D).symm.surjective z
  obtain ⟨β, rfl⟩ := (functorSimplicialSetEdgeEquiv F F').symm.surjective l
  let e := (functorSimplicialSetEdgeEquiv _ _).symm η
  let f := (functorSimplicialSetEdgeEquiv _ _).symm (homotopyPostcomp G β)
  have he : Q.app (op ⦋1⦌) e.edge = i.edge := by
    apply (functorSimplicialSetSimplexEquiv K E ⦋1⦌).injective
    refine (simplexEquiv_map q _ _).trans ?_
    have h : functorSimplicialSetSimplexEquiv K C ⦋1⦌ e.edge = η.h := Equiv.apply_symm_apply _ _
    rw [h]
    exact (Equiv.apply_symm_apply (functorSimplicialSetSimplexEquiv K E ⦋1⦌) γ.h).symm
  have hf : Q.app (op ⦋1⦌) f.edge = t.inv.edge := by
    refine Eq.trans ?_ hlp
    apply (functorSimplicialSetSimplexEquiv K E ⦋1⦌).injective
    have ht : functorSimplicialSetSimplexEquiv K C ⦋1⦌ f.edge = β.h ≫ G :=
      Equiv.apply_symm_apply (functorSimplicialSetSimplexEquiv K C ⦋1⦌) _
    have hb : functorSimplicialSetSimplexEquiv K D ⦋1⦌
        ((functorSimplicialSetEdgeEquiv F F').symm β).edge = β.h := Equiv.apply_symm_apply _ _
    refine (simplexEquiv_map q ⦋1⦌ f.edge).trans (Eq.trans ?_
      (simplexEquiv_map p ⦋1⦌ ((functorSimplicialSetEdgeEquiv F F').symm β).edge).symm)
    rw [ht, hb, Category.assoc, over]
  -- Use the specified inverse triangle so that the composite is vertical on all simplices.
  obtain ⟨m, hm, ⟨τ⟩⟩ := lift_composite_over (p := Q) e f t.homInvId he hf
  obtain ⟨μ, rfl⟩ := (functorSimplicialSetEdgeEquiv U (F' ≫ G)).symm.surjective m
  refine ⟨F', β, μ, ?_, ?_, ?_⟩
  · intro x
    have h := (isEquivalenceEdge_iff_pointwise _).mp hl x
    apply (isEquivalenceEdge_edge_iff _).mp
    rw [homEdge_yoneda]
    have hd : functorSimplicialSetSimplexEquiv K D ⦋1⦌
        ((functorSimplicialSetEdgeEquiv F F').symm β).edge = β.h := Equiv.apply_symm_apply _ _
    rw [← hd]
    exact h
  · have h : functorSimplicialSetSimplexEquiv K C ⦋1⦌
        ((functorSimplicialSetEdgeEquiv U (F' ≫ G)).symm μ).edge = μ.h := Equiv.apply_symm_apply _ _
    rw [← h, ← simplexEquiv_map]
    refine (congrArg _ hm).trans ((simplexEquiv_σ _).trans ?_)
    congr 1
  · intro x
    have h := homMk_homEdge_comp τ x
    rwa [homEdge_homotopyPostcomp] at h

/-- If the unit of an adjunction over `E` projects to an equivalence at every
vertex, it can be made strictly vertical by replacing the left adjoint by an
equivalent functor. The right adjoint and both projections stay fixed. -/
public theorem exists_strict_unit_over (hp : categoricalFibrations p)
    (hq : categoricalFibrations q) (over : G ≫ q = p) {F : C ⟶ D}
    (η : AdjunctionUnitTransformation F G) (hη : η.IsUnit)
    (h : ∀ x, IsIso (homMk ((η.component x).map q))) :
    ∃ F' : C ⟶ D, AreHomotopic F F' ∧ F' ≫ p = q ∧
      ∃ μ : AdjunctionUnitTransformation F' G, μ.IsUnit ∧ μ.h ≫ q = fst _ _ ≫ q := by
  obtain ⟨F', β, μ, hβ, hm, hc⟩ := verticalize hp hq over (U := 𝟙 C) (F := F) η h
  change AdjunctionUnitTransformation F' G at μ
  rw [Category.id_comp] at hm
  have hFF' := areHomotopic_of_homotopy β hβ
  have hF' : F' ≫ p = q := by
    have ht := congrArg (SSet.ι₁ ≫ ·) hm
    rw [← Category.assoc, μ.h₁, Category.assoc, over, ← Category.assoc,
      SSet.ι₁_fst, Category.id_comp] at ht
    exact ht
  refine ⟨F', hFF', hF', μ, ?_, hm⟩
  have hFG := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).mpr ⟨η, hη⟩
  apply (hFG.of_areHomotopic_left hFF').isUnit_of_bijective_component_comp μ
  intro x y
  -- Precomposition with the lifted equivalence transports component universality.
  let b := homMk (homEdge β x)
  have : IsIso b := hβ x
  let T : (HomotopyCategory.mk (F'.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk y) ≃
      (HomotopyCategory.mk (F.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk y) :=
    { toFun := fun φ => b ≫ φ
      invFun := fun ψ => inv b ≫ ψ
      left_inv := by intro φ; simp
      right_inv := by intro ψ; simp }
  have eq : homMk (μ.component x) = homMk (η.component x) ≫ (mapHomotopyCategory G).map b :=
    (hc x).symm
  have H := (η.bijective_component_comp hη x y).comp T.bijective
  unfold Function.comp at H
  change Function.Bijective (fun φ => homMk (η.component x) ≫
    (mapHomotopyCategory G).map (b ≫ φ)) at H
  refine (congrArg Function.Bijective ?_).mp H
  funext φ
  rw [Functor.map_comp, eq]
  exact (Category.assoc (homMk (η.component x)) ((mapHomotopyCategory G).map b)
    ((mapHomotopyCategory G).map φ)).symm

/-- Relative left adjoint criterion of Higher Algebra 7.3.2.1. The unit on
the right lies over the identity transformation of the entire functor `q`. -/
public theorem exists_leftAdjoint_over_iff (hp : categoricalFibrations p)
    (hq : categoricalFibrations q) (over : G ≫ q = p) :
    (∃ (F : C ⟶ D) (η : AdjunctionUnitTransformation F G), η.IsUnit ∧
      ∀ x, IsIso (homMk ((η.component x).map q))) ↔
    ∃ F : C ⟶ D, F ≫ p = q ∧
      ∃ μ : AdjunctionUnitTransformation F G, μ.IsUnit ∧ μ.h ≫ q = fst _ _ ≫ q := by
  constructor
  · rintro ⟨F, η, hη, h⟩
    obtain ⟨F', _, hF', w⟩ := exists_strict_unit_over hp hq over η hη h
    exact ⟨F', hF', w⟩
  · rintro ⟨F, hF, μ, hμ, hm⟩
    refine ⟨F, μ, hμ, fun x => ?_⟩
    have hv : μ.h ≫ q = fst _ _ ≫ (F ≫ G) ≫ q := by rw [Category.assoc F, over, hF, hm]
    have h := app_homEdge_edge_of_comp_eq μ hv x
    exact isIso_homMk_of_edge_eq (Edge.id _) _ h.symm
      (by rw [HomotopyCategory.homMk_id]; infer_instance)

end HigherAlgebra.Adjunction
