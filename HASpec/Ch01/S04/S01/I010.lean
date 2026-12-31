module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Group.Defs

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u v

/-- Higher Algebra, Corollary 1.4.1.10 (p. 137). Let `C` be a presentable pointed quasicategory.
Assume that `C` is generated under small colimits by compact objects which are cogroup objects of
the homotopy category `hC`, and let `{Hⁿ, δⁿ}` be a cohomology theory on `C` (Definition 1.4.1.6).
Then for every integer `n`, the functor `Hⁿ : hCᵒᵖ ⥤ Type u` is representable by an object
`E(n) ∈ C`.

Here `u` is the smallness universe and `max v u` is the ambient simplicial universe of `C`.
Presentability, compactness, cogroup objects, generation under small colimits, and representability
are formulated identically to Theorem 1.4.1.2, and cohomology theories identically to
Definition 1.4.1.6. -/
@[expose] public def HASpec.cohomologyTheoryRepresentable : Prop :=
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
  let eRight := squareEdge (i₀ := 1) (i₁ := 1) le_rfl (show (0 : Fin 2) ≤ 1 by decide)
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
    IsPresentableQuasicategory.{u, max v u} C → IsPointed C →
    let IsCogroupObject (X : C.HomotopyCategory) : Prop :=
      ∃ (P : C.HomotopyCategory) (inl inr : X ⟶ P) (μ : X ⟶ P),
        (∀ Y : C.HomotopyCategory,
          Function.Bijective (fun h : P ⟶ Y ↦ (inl ≫ h, inr ≫ h))) ∧
        ∀ Y : C.HomotopyCategory,
          ∃ _ : Group (X ⟶ Y),
            ∀ (f g : X ⟶ Y) (h : P ⟶ Y), inl ≫ h = f → inr ≫ h = g → μ ≫ h = f * g
    GeneratesUnderSmallColimits.{u, max v u}
      {x : C _⦋0⦌ | IsCompactObject.{max v u, u} x ∧ IsCogroupObject (mk x)} →
    let PreservesCoproducts (F : C.HomotopyCategoryᵒᵖ ⥤ Type u) : Prop :=
      ∀ (I : Type u) (c : simplicialRightCone (K I) ⟶ C), IsColimitDiagram c →
        Function.Bijective
          (fun x : F.obj (op (mk (c.app (op ⦋0⦌) (simplicialRightConeVertex (K I))))) ↦
            fun β : I ↦ F.map (homMk ((coneLeg I β).map c)).op x)
    let IsZeroElement (F : C.HomotopyCategoryᵒᵖ ⥤ Type u) {x : C _⦋0⦌}
        (a : F.obj (op (mk x))) : Prop :=
      ∃ (z : C _⦋0⦌), IsZero C z ∧
        ∃ (t : mk x ⟶ mk z) (u : F.obj (op (mk z))), F.map t.op u = a
    let ExactOnCofiber (F : C.HomotopyCategoryᵒᵖ ⥤ Type u) : Prop :=
      ∀ σ : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C,
        IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) → IsPushoutSquare σ →
        ∀ η : F.obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))),
          IsZeroElement F (F.map (homMk (eTop.map σ)).op η) →
            ∃ ξ : F.obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))),
              F.map (homMk (eRight.map σ)).op ξ = η
    ∀ s : C ⟶ Squares C, SuspensionSection s →
      ∀ (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type u)
        (_δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1)),
        (∀ n : ℤ, PreservesCoproducts (H n) ∧ ExactOnCofiber (H n)) →
        ∀ n : ℤ,
          ∃ (E : C _⦋0⦌) (η : (H n).obj (op (mk E))),
            ∀ Y : C.HomotopyCategory,
              Function.Bijective (fun f : Y ⟶ mk E ↦ (H n).map f.op η)
