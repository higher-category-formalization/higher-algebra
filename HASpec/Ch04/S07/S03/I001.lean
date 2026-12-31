module

public import HigherToposTheory.Chapter5.LocalizationColimits
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (isTerminalTensorUnit)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse rightMappingSpace rightMappingSpacePostcompose)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 4.7.3.1 (p. 684). Let `G : D ⟶ C` and `F : C ⟶ D` be functors between
∞-categories, and let `v : F ∘ G ⟶ id_D` be the counit of an adjunction `F ⊣ G`. Then `v`
induces a natural transformation `(G ∘ F) ∘ G = G ∘ (F ∘ G) ⟶ G` (in Lean composition order,
`G ≫ (F ≫ G) = (G ≫ F) ≫ G ⟶ G`) which exhibits `G ∘ F ∈ Fun(C, C)` as a classifying object
for endomorphisms of `G ∈ Fun(D, C)`: for every endofunctor `U : C ⟶ C`, composition with `v`
induces a homotopy equivalence `Map_{Fun(C, C)}(U, G ∘ F) ⟶ Map_{Fun(D, C)}(U ∘ G, G)`.

The counit `v` is presented as `ε.opCounit : SSet.Homotopy (G ≫ F) (𝟙 D)` for a unit
transformation `ε : AdjunctionUnitTransformation (opFunctor.map G) (opFunctor.map F)` of the
opposite adjunction `Gᵒᵖ ⊣ Fᵒᵖ` (`ε.IsUnit`, HTT Proposition 5.2.2.8). Whiskering `v` with `G`
gives an edge `e_v` in `Fun(D, C)` from `G ≫ (F ≫ G)` to `G`. The comparison map on right
mapping spaces is precomposition with `G` (`(pre G).app C`) followed by postcomposition with
`e_v`. -/
def adjunctionEndomorphismClassifying : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (G : D ⟶ C) (F : C ⟶ D)
    (ε : AdjunctionUnitTransformation (opFunctor.map G) (opFunctor.map F)),
    letI : D.op.Quasicategory := quasicategory_op
    ε.IsUnit →
      let h : D ⊗ (Δ[1] : SSet.{u}) ⟶ C := ε.opCounit.h ≫ G
      let e0 := isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
      let e_v : Edge (((pre G).app C).app (op ⦋0⦌) (functionSpaceVertexEquiv C C (F ≫ G)))
          (functionSpaceVertexEquiv D C G) :=
        Edge.mk (SSet.yonedaEquiv (curry h))
          (by
            rw [functionSpaceVertexEquiv_pre]
            apply SSet.yonedaEquiv.symm.injective
            rw [show SSet.yonedaEquiv.symm (((ihom D).obj C).δ (1 : Fin 2)
                  (SSet.yonedaEquiv (curry h))) = stdSimplex.δ (1 : Fin 2) ≫ curry h by
                apply SSet.yonedaEquiv.injective
                rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
                exact (ConcreteCategory.congr_hom
                  ((curry h).naturality (SimplexCategory.δ (1 : Fin 2)).op)
                  (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm,
              functionSpaceVertexEquiv, Equiv.trans_apply, Equiv.trans_apply,
              Equiv.symm_apply_apply, curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom,
              Category.comp_id, curry']
            apply uncurry_injective
            rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
            change (D ◁ stdSimplex.δ (1 : Fin 2)) ≫ ε.opCounit.h ≫ G =
              (D ◁ e0.inv) ≫ (ρ_ D).hom ≫ G ≫ F ≫ G
            have hι₀ : D ◁ stdSimplex.δ (1 : Fin 2) = (D ◁ e0.inv) ≫ (ρ_ D).hom ≫ SSet.ι₀ := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc, Category.assoc,
                  SSet.ι₀_fst, Category.comp_id,
                  show e0.inv = CartesianMonoidalCategory.toUnit _ from
                    isTerminalTensorUnit.hom_ext _ _,
                  CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom]
              · simp [SSet.ι₀, stdSimplex.δ_one_eq_const]
            rw [hι₀, Category.assoc, Category.assoc, ← Category.assoc SSet.ι₀, ε.opCounit.h₀,
              Category.assoc])
          (by
            apply SSet.yonedaEquiv.symm.injective
            rw [show SSet.yonedaEquiv.symm (((ihom D).obj C).δ (0 : Fin 2)
                  (SSet.yonedaEquiv (curry h))) = stdSimplex.δ (0 : Fin 2) ≫ curry h by
                apply SSet.yonedaEquiv.injective
                rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
                exact (ConcreteCategory.congr_hom
                  ((curry h).naturality (SimplexCategory.δ (0 : Fin 2)).op)
                  (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm,
              functionSpaceVertexEquiv, Equiv.trans_apply, Equiv.trans_apply,
              Equiv.symm_apply_apply, curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom,
              Category.comp_id, curry']
            apply uncurry_injective
            rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
            change (D ◁ stdSimplex.δ (0 : Fin 2)) ≫ ε.opCounit.h ≫ G =
              (D ◁ e0.inv) ≫ (ρ_ D).hom ≫ G
            have hι₁ : D ◁ stdSimplex.δ (0 : Fin 2) = (D ◁ e0.inv) ≫ (ρ_ D).hom ≫ SSet.ι₁ := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc, Category.assoc,
                  SSet.ι₁_fst, Category.comp_id,
                  show e0.inv = CartesianMonoidalCategory.toUnit _ from
                    isTerminalTensorUnit.hom_ext _ _,
                  CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom]
              · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const]
            rw [hι₁, Category.assoc, Category.assoc, ← Category.assoc SSet.ι₁, ε.opCounit.h₁,
              Category.id_comp])
      ∀ U : C ⟶ C,
        HasSimplicialHomotopyInverse
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap ((pre G).app C)
              (functionSpaceVertexEquiv C C U) (functionSpaceVertexEquiv C C (F ≫ G)) ≫
            rightMappingSpacePostcompose
              (((pre G).app C).app (op ⦋0⦌) (functionSpaceVertexEquiv C C U)) e_v)

end HASpec
