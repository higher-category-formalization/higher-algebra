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

/-- Higher Algebra, Definition 1.4.1.6 (pp. 135–136). Let `C` be a pointed quasicategory which
admits small colimits, and let `Σ : C ⟶ C` be the suspension functor (realized by a
`SuspensionSection`, as in 1.1.2.8–1.1.2.9). A cohomology theory on `C` consists of a sequence of
functors `{Hⁿ : hCᵒᵖ ⥤ Type w}_{n ∈ ℤ}` together with natural isomorphisms `δⁿ : Hⁿ ≅ Hⁿ⁺¹ ∘ Σ`
satisfying:
(1) for every small collection of objects in `C`, the canonical map from `Hⁿ` of their coproduct to
the product of their values under `Hⁿ` is a bijection;
(2) for every cofiber sequence `C' → C → C''` in `C`, every element `η ∈ Hⁿ(C)` whose image in
`Hⁿ(C')` is the canonical zero element `0 ∈ Hⁿ(C')` lies in the image of `Hⁿ(C'') → Hⁿ(C)`.

The proposition checks the claims and well-definedness built into this definition:
1. A suspension section `s` exists, and any two suspension sections induce naturally isomorphic
   suspension functors on `hC`.
2. For any functor `F : hCᵒᵖ ⥤ Type w`, preserving small coproduct cones in `C` is equivalent to
   carrying small coproducts in `hC` to products.
3. Whenever `F` satisfies (1), `F(*)` has a unique element for every zero object `*` of `C`, and
   for every object `x` of `C` there is a unique element `0 ∈ F(x)` arising as the image of
   `F(*) → F(x)` along the canonical map `x → *`, independently of the choice of zero object `*`.
4. For a family `{Hⁿ, δⁿ}`, satisfying (1) and (2) is equivalent to satisfying (1) together with
   the form of (2) that tests vanishing in `Hⁿ(C')` directly against the zero-object corner `01`
   and left edge of the cofiber square. -/
@[expose] public def HASpec.cohomologyTheory : Prop :=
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
    (∃ s : C ⟶ Squares C, SuspensionSection s) ∧
    (∀ s s' : C ⟶ Squares C, SuspensionSection s → SuspensionSection s' →
      Nonempty (SSet.mapHomotopyCategory (suspension s) ≅
        SSet.mapHomotopyCategory (suspension s'))) ∧
    (∀ F : C.HomotopyCategoryᵒᵖ ⥤ Type w,
      (PreservesCoproducts F ↔
        ∀ (I : Type u) (X : I → C.HomotopyCategory) (P : C.HomotopyCategory)
          (ι : ∀ β : I, X β ⟶ P),
          (∀ Y : C.HomotopyCategory,
            Function.Bijective (fun f : P ⟶ Y ↦ fun β : I ↦ ι β ≫ f)) →
          Function.Bijective (fun x : F.obj (op P) ↦ fun β : I ↦ F.map (ι β).op x)) ∧
      (PreservesCoproducts F →
        (∀ z : C _⦋0⦌, IsZero C z → ∃! _ : F.obj (op (mk z)), True) ∧
        (∀ x : C _⦋0⦌, ∃! a : F.obj (op (mk x)), IsZeroElement F a) ∧
        ∀ (x : C _⦋0⦌) (a : F.obj (op (mk x))),
          IsZeroElement F a ↔
            ∀ (z : C _⦋0⦌), IsZero C z →
              ∀ (t : mk x ⟶ mk z) (u : F.obj (op (mk z))), F.map t.op u = a)) ∧
    (∀ s : C ⟶ Squares C, SuspensionSection s →
      ∀ (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type w)
        (_δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1)),
        (∀ n : ℤ, PreservesCoproducts (H n) ∧ ExactOnCofiber (H n)) ↔
          ∀ n : ℤ, PreservesCoproducts (H n) ∧
            ∀ σ : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C,
              IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) → IsPushoutSquare σ →
              ∀ η : (H n).obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))),
                (∃ u : (H n).obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)))),
                  (H n).map (homMk (eLeft.map σ)).op u =
                    (H n).map (homMk (eTop.map σ)).op η) →
                ∃ ξ : (H n).obj (op (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))),
                  (H n).map (homMk (eRight.map σ)).op ξ = η)
