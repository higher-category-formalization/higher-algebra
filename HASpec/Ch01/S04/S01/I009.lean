module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u v w

/-- Higher Algebra, Remark 1.4.1.9 (pp. 136–137). Let `C` be a pointed quasicategory which admits
small colimits, and let `{Hⁿ, δⁿ}` be a cohomology theory on `C` (Definition 1.4.1.6). Then each
of the functors `Hⁿ : hCᵒᵖ ⥤ Type w` satisfies conditions (a) and (b) of Theorem 1.4.1.2:
(a) for every small collection of objects in `C`, the canonical map from `Hⁿ` of their coproduct
to the product of their values under `Hⁿ` is a bijection;
(b) for every pushout square in `C` with vertices `C, C', D, D'`, the induced map
`Hⁿ(D') → Hⁿ(C') ×_{Hⁿ(C)} Hⁿ(D)` is surjective.

The suspension functor `Σ` is given by any `SuspensionSection s` (as in 1.1.2.8–1.1.2.9), and
`CohomologyTheory` is the predicate of Definition 1.4.1.6. -/
@[expose] public def HASpec.cohomologyTheorySatisfiesBrownConditions : Prop :=
  let K (I : Type u) : SSet.{max v u} := nerve (Discrete (ULift.{v} I))
  let coneLeg (I : Type u) (β : I) :
      SSet.Edge
        (SSet.yonedaEquiv
          (discreteNerveVertex (ULift.{v} I) (ULift.up β) ≫ simplicialRightConeDiagram.app (K I)))
        (simplicialRightConeVertex (K I)) :=
    { edge := SSet.yonedaEquiv ((simplicialJoinStdIso.{max v u} 0 0).inv ≫
        simplicialRightConeFunctor.{max v u}.map (discreteNerveVertex (ULift.{v} I) (ULift.up β)))
      src_eq := by
        have h : SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
            (simplicialJoinStdIso.{max v u} 0 0).inv ≫
              simplicialRightConeFunctor.{max v u}.map
                (discreteNerveVertex (ULift.{v} I) (ULift.up β)) =
            discreteNerveVertex (ULift.{v} I) (ULift.up β) ≫
              simplicialRightConeDiagram.app (K I) := by
          have hδ : SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) =
              SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
            congr 1; ext i; fin_cases i; rfl
          rw [hδ, ← simplicialJoinStdIso_inl, Category.assoc]
          erw [(simplicialJoinStdIso.{max v u} 0 0).hom_inv_id_assoc]
          exact (simplicialRightConeDiagram.naturality
            (discreteNerveVertex (ULift.{v} I) (ULift.up β))).symm
        exact (SSet.yonedaEquiv_naturality _ _).trans (congrArg SSet.yonedaEquiv h)
      tgt_eq := by
        have h : SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
            (simplicialJoinStdIso.{max v u} 0 0).inv ≫
              simplicialRightConeFunctor.{max v u}.map
                (discreteNerveVertex (ULift.{v} I) (ULift.up β)) =
            simplicialRightConePoint.app (K I) := by
          have hδ : SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) =
              SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
            congr 1; ext i; fin_cases i; rfl
          rw [hδ, ← simplicialJoinStdIso_inr, Category.assoc]
          erw [(simplicialJoinStdIso.{max v u} 0 0).hom_inv_id_assoc]
          have hnat := (simplicialRightConePoint.naturality
            (discreteNerveVertex (ULift.{v} I) (ULift.up β))).symm
          exact hnat.trans (Category.id_comp _)
        exact (SSet.yonedaEquiv_naturality _ _).trans (congrArg SSet.yonedaEquiv h) }
  let mkEdge1 {a b : Fin 2} (h : a ≤ b) : (Δ[1] : SSet.{max v u}) _⦋1⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun k : Fin 2 ↦ if k = 0 then a else b, by
        intro x y hxy
        fin_cases x <;> fin_cases y
        · exact le_rfl
        · exact h
        · exact absurd hxy (by decide)
        · exact le_rfl⟩)
  let squareEdge {i₀ j₀ i₁ j₁ : Fin 2} (hi : i₀ ≤ i₁) (hj : j₀ ≤ j₁) :
      SSet.Edge (squareShapeVertex.{max v u} i₀ j₀) (squareShapeVertex.{max v u} i₁ j₁) :=
    ⟨(mkEdge1 hi, mkEdge1 hj),
      by
        apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> ext k <;> fin_cases k <;> rfl,
      by
        apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> ext k <;> fin_cases k <;> rfl⟩
  let eTop := squareEdge (show (0 : Fin 2) ≤ 1 by decide) le_rfl
  let eLeft := squareEdge le_rfl (show (0 : Fin 2) ≤ 1 by decide)
  let eRight := squareEdge (i₀ := 1) (i₁ := 1) le_rfl (show (0 : Fin 2) ≤ 1 by decide)
  let eBottom := squareEdge (j₀ := 1) (j₁ := 1) (show (0 : Fin 2) ≤ 1 by decide) le_rfl
  let Squares (C : SSet.{max v u}) : SSet.{max v u} :=
    (ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C
  let square {C : SSet.{max v u}} (S : (Squares C) _⦋0⦌) :
      (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C :=
    (SSet.functionSpaceVertexEquiv _ C).symm S
  let SuspensionSection {C : SSet.{max v u}} (s : C ⟶ Squares C) : Prop :=
    s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌,
        IsZero C ((square (s.app (op ⦋0⦌) x)).app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        IsZero C ((square (s.app (op ⦋0⦌) x)).app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
        IsPushoutSquare (square (s.app (op ⦋0⦌) x))
  let suspension {C : SSet.{max v u}} (s : C ⟶ Squares C) : C ⟶ C :=
    s ≫ evalAtVertex (squareShapeVertex 1 1) C
  ∀ (C : SSet.{max v u}) [C.Quasicategory],
    IsPointed C → PresheafAmbient.AdmitsSmallColimits.{u, max v u} C →
    let PreservesCoproducts (F : C.HomotopyCategoryᵒᵖ ⥤ Type w) : Prop :=
      ∀ (I : Type u) (c : simplicialRightCone (K I) ⟶ C), IsColimitDiagram c →
        Function.Bijective
          (fun x : F.obj (op (mk (c.app (op ⦋0⦌) (simplicialRightConeVertex (K I))))) ↦
            fun β : I ↦ F.map (homMk ((coneLeg I β).map c)).op x)
    let IsZeroElement (F : C.HomotopyCategoryᵒᵖ ⥤ Type w) {x : C _⦋0⦌}
        (a : F.obj (op (mk x))) : Prop :=
      ∃ (z : C _⦋0⦌), IsZero C z ∧
        ∃ (t : mk x ⟶ mk z) (u : F.obj (op (mk z))), F.map t.op u = a
    let ExactOnCofiber (F : C.HomotopyCategoryᵒᵖ ⥤ Type w) : Prop :=
      ∀ σ : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C,
        IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) → IsPushoutSquare σ →
        ∀ η : F.obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))),
          IsZeroElement F (F.map (homMk (eTop.map σ)).op η) →
            ∃ ξ : F.obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))),
              F.map (homMk (eRight.map σ)).op ξ = η
    ∀ s : C ⟶ Squares C, SuspensionSection s →
      ∀ (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type w)
        (_δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1)),
        (∀ n : ℤ, PreservesCoproducts (H n) ∧ ExactOnCofiber (H n)) →
        ∀ n : ℤ,
          PreservesCoproducts (H n) ∧
          ∀ σ : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ →
            ∀ (x : (H n).obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))))
              (y : (H n).obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))))),
              (H n).map (homMk (eTop.map σ)).op x = (H n).map (homMk (eLeft.map σ)).op y →
                ∃ z : (H n).obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))),
                  (H n).map (homMk (eRight.map σ)).op z = x ∧
                  (H n).map (homMk (eBottom.map σ)).op z = y
