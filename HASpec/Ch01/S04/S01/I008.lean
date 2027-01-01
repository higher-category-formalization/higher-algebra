module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Exact.Basic

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u v w

/-- Higher Algebra, Remark 1.4.1.8 (p. 136). Let `C` be a pointed quasicategory admitting small
colimits and let `(H, δ)` be a cohomology theory as in Definition 1.4.1.6. For a cofiber sequence
`X ⟶ Y ⟶ Z`, the canonical boundary `b : Z ⟶ ΣX` in the homotopy category is induced by the
map from its cofiber square to the chosen suspension square over the identity of `X`. The
connecting homomorphism `∂ₙ : Hⁿ(X) → Hⁿ⁺¹(Z)` is `δₙ` at `X` followed by pullback along `b`.

The values form abelian groups with the canonical zero of Definition 1.4.1.6, and restriction
maps are homomorphisms. The sequence
`⋯ → Hⁿ⁻¹(X) → Hⁿ(Z) → Hⁿ(Y) → Hⁿ(X) → Hⁿ⁺¹(Z) → ⋯` of abelian groups is exact.
The clause at `Hⁿ(Z)` is indexed at `Hⁿ⁺¹(Z)` to use the connecting map `∂ₙ` directly. -/
@[expose] public def HASpec.cohomologyTheoryLongExactSequence : Prop :=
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
    let Represents {X Y : C _⦋0⦌} (a : (Δ[1] : SSet.{max v u}) ⟶ C)
        (f : mk X ⟶ mk Y) : Prop :=
      ∃ e : SSet.Edge X Y, SSet.yonedaEquiv.symm e.edge = a ∧ homMk e = f
    let RepresentsCofiberSequence {X Y Z : C _⦋0⦌}
        (A : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C) (f : mk X ⟶ mk Y) (g : mk Y ⟶ mk Z) : Prop :=
      (IsZero C (A.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare A) ∧
        Represents (squareTopEdge A) f ∧ Represents (squareRightEdge A) g
    let IsBoundaryMap {X Z S : C _⦋0⦌}
        (A : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C)
        (q : (Squares C) _⦋0⦌) (b : mk Z ⟶ mk S) : Prop :=
      ∃ (e : SSet.Edge (SSet.functionSpaceVertexEquiv _ C A) q)
        (a : SSet.Edge X X) (d : SSet.Edge Z S),
        (e.map (evalAtVertex (squareShapeVertex 0 0) C)).edge = a.edge ∧
          (e.map (evalAtVertex (squareShapeVertex 1 1) C)).edge = d.edge ∧
          homMk a = 𝟙 (mk X) ∧ homMk d = b
    ∀ (s : C ⟶ Squares C), SuspensionSection s →
      ∀ (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type w)
        (δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1)),
        (∀ n : ℤ, PreservesCoproducts (H n) ∧ ExactOnCofiber (H n)) →
        let Value (n : ℤ) (X : C _⦋0⦌) := (H n).obj (op (mk X))
        let IsAdditive {A B : Type w} (GA : AddCommGroup A) (GB : AddCommGroup B)
            (f : A → B) : Prop :=
          letI := GA
          letI := GB
          ∀ x y, f (x + y) = f x + f y
        let Exact {A B D : Type w} (GD : AddCommGroup D) (f : A → B) (g : B → D) : Prop :=
          letI := GD
          Function.Exact f g
        ∃ G : ∀ n X, AddCommGroup (Value n X),
          (∀ (n : ℤ) (X : C _⦋0⦌) (x : Value n X),
            letI := G n X
            IsZeroElement (H n) x ↔ x = 0) ∧
          (∀ (n : ℤ) {X Y : C _⦋0⦌} (f : mk X ⟶ mk Y),
            IsAdditive (G n Y) (G n X) ((H n).map f.op)) ∧
          ∀ {X Y Z : C _⦋0⦌} {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z}
            (A : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C), RepresentsCofiberSequence A f g →
            let IsConnectingMap (b : mk Z ⟶ mk ((suspension s).app (op ⦋0⦌) X)) :=
              IsBoundaryMap (X := X) A (s.app (op ⦋0⦌) X) b
            (∃! b, IsConnectingMap b) ∧
            ∀ b, IsConnectingMap b → ∀ n : ℤ,
              let boundary : Value n X → Value (n + 1) Z :=
                fun x ↦ (H (n + 1)).map b.op ((δ n).hom.app (op (mk X)) x)
              IsAdditive (G n X) (G (n + 1) Z) boundary ∧
              Exact (G n X) ((H n).map g.op) ((H n).map f.op) ∧
              Exact (G (n + 1) Z) ((H n).map f.op) boundary ∧
              Exact (G (n + 1) Y) boundary ((H (n + 1)).map g.op)
