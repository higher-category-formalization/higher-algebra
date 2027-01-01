module

public import HASpec.Ch01.S04.S01.I010
import HigherAlgebra.BrownRepresentability.CohomologyRepresentability

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.BrownRepresentability HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u v

namespace HABook

private theorem exactOnCofiber_of_edges {C : SSet.{max v u}} [C.Quasicategory]
    (F : C.HomotopyCategoryᵒᵖ ⥤ Type u)
    (eTop : Edge (squareShapeVertex.{max v u} 0 0) (squareShapeVertex 1 0))
    (eRight : Edge (squareShapeVertex.{max v u} 1 0) (squareShapeVertex 1 1))
    (hTop : eTop.edge = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))))
    (hRight : eRight.edge = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)))
    (h : ∀ σ : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C,
      LeanFormalizations.Quasicategories.IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) →
      IsPushoutSquare σ →
      ∀ η : F.obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))),
        IsZeroElement F (F.map (homMk (eTop.map σ)).op η) →
          ∃ ξ : F.obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))),
            F.map (homMk (eRight.map σ)).op ξ = η) :
    ExactOnCofiber.{max v u, u} F := by
  intro σ x y z f g hσ η hη
  have hTop_σ : SSet.yonedaEquiv.symm (eTop.map σ).edge =
      StronglySaturatedClasses.squareTopEdge σ := by
    change SSet.yonedaEquiv.symm (σ.app (op ⦋1⦌) eTop.edge) = _
    rw [hTop, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    rfl
  have hRight_σ : SSet.yonedaEquiv.symm (eRight.map σ).edge =
      StronglySaturatedClasses.squareRightEdge σ := by
    change SSet.yonedaEquiv.symm (σ.app (op ⦋1⦌) eRight.edge) = _
    rw [hRight, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    rfl
  have hx : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = x :=
    (edge_app_zero (eTop.map σ)).symm.trans
      ((congrArg (fun a : (Δ[1] : SSet.{max v u}) ⟶ C ↦
        a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hTop_σ).trans hσ.top.app_zero)
  have hy : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = y :=
    (edge_app_one (eTop.map σ)).symm.trans
      ((congrArg (fun a : (Δ[1] : SSet.{max v u}) ⟶ C ↦
        a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hTop_σ).trans hσ.top.app_one)
  have hz : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = z :=
    (edge_app_one (eRight.map σ)).symm.trans
      ((congrArg (fun a : (Δ[1] : SSet.{max v u}) ⟶ C ↦
        a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hRight_σ).trans hσ.right.app_one)
  subst hx hy hz
  have hf : f = homMk (eTop.map σ) :=
    hσ.top.unique ⟨eTop.map σ, hTop_σ, rfl⟩
  have hg : g = homMk (eRight.map σ) :=
    hσ.right.unique ⟨eRight.map σ, hRight_σ, rfl⟩
  subst hf hg
  exact h σ hσ.isCofiberSequence.1 hσ.isCofiberSequence.2 η hη

/-- Higher Algebra, Corollary 1.4.1.10. Every functor `H n` of a cohomology theory on a
presentable pointed quasicategory generated under small colimits by compact cogroup objects is
representable. -/
theorem cohomologyTheoryRepresentable : HASpec.cohomologyTheoryRepresentable.{u, v} := by
  unfold HASpec.cohomologyTheoryRepresentable
  intro K coneLeg mkEdge1 squareEdge eTop eRight Squares square SuspensionSection suspension
    C _ hPres hPt IsCogroupObject hGen PreservesCoproducts IsZeroElement' ExactOnCofiber'
    s hs H δ hH n
  have hGen' : GeneratesUnderSmallColimits.{u, max v u}
      {x : C _⦋0⦌ | IsCompactObject.{max v u, u} x ∧
        ∃ _ : ∀ Z : C.HomotopyCategory, Group (mk x ⟶ Z),
          ∀ ⦃Z Z' : C.HomotopyCategory⦄ (f g : mk x ⟶ Z) (h : Z ⟶ Z'),
            (f * g) ≫ h = (f ≫ h) * (g ≫ h)} := by
    intro Q hQ hStable
    refine hGen Q (fun x hx ↦ hQ x ⟨hx.1, ?_⟩) hStable
    obtain ⟨P, inl, inr, μ, hP, hμ⟩ := hx.2
    choose G hG using hμ
    refine ⟨G, fun Z Z' f g h ↦ ?_⟩
    obtain ⟨k, hk⟩ := (hP Z).2 (f, g)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hk
    rw [← hG Z _ _ k rfl rfl, Category.assoc]
    exact hG Z' _ _ (k ≫ h) (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
  have hCoprod (m : ℤ) (I : Type u)
      (q : simplicialJoin (nerve (Discrete (ULift.{v} I))) (Δ[0] : SSet.{max v u}) ⟶ C)
      (hq : IsColimitDiagram q) :
      Function.Bijective (fun x : (H m).obj (op (mk (colimitConeApex q))) ↦
        fun i : I ↦ (H m).map (homMk (colimitConeLeg q (discreteVertex (ULift.up i)))).op x) := by
    have h : (fun x : (H m).obj (op (mk (colimitConeApex q))) ↦
        fun i : I ↦ (H m).map (homMk (colimitConeLeg q (discreteVertex (ULift.up i)))).op x) =
        (fun x : (H m).obj (op (mk (q.app (op ⦋0⦌) (simplicialRightConeVertex (K I))))) ↦
          fun β : I ↦ (H m).map (homMk ((coneLeg I β).map q)).op x) := by
      funext x i
      refine congrArg (fun e ↦ (H m).map (homMk e).op x) (Edge.ext ?_)
      exact (colimitConeLeg_edge q _).trans (SSet.yonedaEquiv_comp _ _)
    exact h.symm ▸ (hH m).1 I q hq
  have hExact (m : ℤ) : ExactOnCofiber.{max v u, u} (H m) := by
    refine exactOnCofiber_of_edges (H m) eTop eRight ?_ ?_ (hH m).2
    all_goals
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> ext k <;> fin_cases k <;> rfl
  exact exists_bijective_cohomologyTheory hPres hPt hGen' (isSuspensionSection_iff.2 hs)
    H δ hCoprod hExact n

end HABook
