module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import Mathlib.Algebra.Group.Defs

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u v

/-- Higher Algebra, Theorem 1.4.1.2 (Brown Representability, pp. 134–135). Let `C` be a presentable
quasicategory containing a small family of objects `{S_α}_{α ∈ A}` such that each `S_α` is a
cogroup object of the homotopy category `hC`, each `S_α` is compact in `C`, and `C` is generated
by the objects `S_α` under small colimits. Then a functor `F : hCᵒᵖ ⥤ Type u` is representable if
and only if:
(a) for every small collection of objects in `C`, the canonical map from `F` of their coproduct to
the product of their values under `F` is a bijection;
(b) for every pushout square in `C` with vertices `C, C', D, D'`, the induced map
`F(D') → F(C') ×_{F(C)} F(D)` is surjective.

Here `u` is the smallness universe and `max v u` is the ambient simplicial universe of `C`.
Presentability is `IsPresentableQuasicategory.{u, max v u}` (HTT Definition 5.5.0.1), compactness
is `IsCompactObject.{max v u, u}` (HTT Definition 5.3.4.5 for `κ = ℵ₀`), and generation under
small colimits is `GeneratesUnderSmallColimits.{u, max v u}` (HTT Definition 5.1.5.7). A cogroup
object of `hC` is an object `X` with a binary coproduct `P` and a comultiplication `μ : X ⟶ P`
whose induced multiplication determines a group structure on `Hom_{hC}(X, Y)` for every `Y`.
Representability is the printed definition on p. 134: an object `X` of `hC` and an element
`η ∈ F(X)` inducing bijections `Hom_{hC}(Y, X) → F(Y)` for every `Y`. -/
@[expose] public def HASpec.brownRepresentability : Prop :=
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
  ∀ (C : SSet.{max v u}) [C.Quasicategory],
    IsPresentableQuasicategory.{u, max v u} C →
    let IsCogroupObject (X : C.HomotopyCategory) : Prop :=
      ∃ (P : C.HomotopyCategory) (inl inr : X ⟶ P) (μ : X ⟶ P),
        (∀ Y : C.HomotopyCategory,
          Function.Bijective (fun h : P ⟶ Y ↦ (inl ≫ h, inr ≫ h))) ∧
        ∀ Y : C.HomotopyCategory,
          ∃ _ : Group (X ⟶ Y),
            ∀ (f g : X ⟶ Y) (h : P ⟶ Y), inl ≫ h = f → inr ≫ h = g → μ ≫ h = f * g
    ∀ (A : Type u) (S : A → C _⦋0⦌),
      (∀ α : A, IsCogroupObject (mk (S α))) →
      (∀ α : A, IsCompactObject.{max v u, u} (S α)) →
      GeneratesUnderSmallColimits.{u, max v u} (Set.range S) →
      ∀ (F : C.HomotopyCategoryᵒᵖ ⥤ Type u),
        (∃ (X : C.HomotopyCategory) (η : F.obj (op X)),
          ∀ Y : C.HomotopyCategory, Function.Bijective (fun f : Y ⟶ X ↦ F.map f.op η)) ↔
        (∀ (I : Type u) (c : simplicialRightCone (K I) ⟶ C), IsColimitDiagram c →
          Function.Bijective
            (fun x : F.obj (op (mk (c.app (op ⦋0⦌) (simplicialRightConeVertex (K I))))) ↦
              fun β : I ↦ F.map (homMk ((coneLeg I β).map c)).op x)) ∧
        (∀ σ : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ →
          ∀ (x : F.obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))))
            (y : F.obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))))),
            F.map (homMk (eTop.map σ)).op x = F.map (homMk (eLeft.map σ)).op y →
              ∃ z : F.obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))),
                F.map (homMk (eRight.map σ)).op z = x ∧
                F.map (homMk (eBottom.map σ)).op z = y)
