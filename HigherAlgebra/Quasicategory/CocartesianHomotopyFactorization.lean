module

public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter5.AdjointFunctorCategories.InitialRowPrism
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents

/-!
# Factoring natural transformations through coCartesian ones

Let `p : X ⟶ N(C)` be a coCartesian fibration over the nerve of an ordinary category. Let
`B : F ⟶ F'` be a natural transformation between maps `K ⟶ X` that has coCartesian components over
the morphism `f` of `C`. We prove that every natural transformation `A : F ⟶ G` over a composite
`f ≫ g` factors through `B` by a natural transformation `F' ⟶ G` over `g`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration functorSimplicialSet
  functorSimplicialSetEdgeEquiv functorSimplicialSetSimplexEquiv
  functorSimplicialSetSimplexEquiv_naturality nerveEdge)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {K X : SSet.{u}} {p : X ⟶ nerve C}

/-- Let `B : F ⟶ F'` be a natural transformation with coCartesian components over `f`. Then every
natural transformation `A : F ⟶ G` over `f ≫ g` factors through `B` by a natural transformation
over `g`. -/
theorem exists_homotopy_of_comp (hp : IsCocartesianFibration p) {F G F' : K ⟶ X}
    {M N L : C} {f : M ⟶ N} {g : N ⟶ L} (B : SSet.Homotopy F F') (A : SSet.Homotopy F G)
    (hB : B.h ≫ p = snd _ _ ≫ nerveEdge f) (hA : A.h ≫ p = snd _ _ ≫ nerveEdge (f ≫ g))
    (hB' : ∀ k, IsCocartesianEdge p (SSet.yonedaEquiv.symm (homEdge B k).edge)) :
    ∃ D : SSet.Homotopy F' G, D.h ≫ p = snd _ _ ≫ nerveEdge g ∧
      ∀ k, homMk (homEdge B k) ≫ homMk (homEdge D k) = homMk (homEdge A k) := by
  let b := (functorSimplicialSetEdgeEquiv F F').symm B
  let a := (functorSimplicialSetEdgeEquiv F G).symm A
  have hb : functorSimplicialSetSimplexEquiv K X ⦋1⦌ b.edge = B.h := Equiv.apply_symm_apply _ _
  have ha : functorSimplicialSetSimplexEquiv K X ⦋1⦌ a.edge = A.h := Equiv.apply_symm_apply _ _
  let c : nerve C ⟶ (ihom K).obj (nerve C) := curry (snd _ _)
  have hc {P Q : C} (h : P ⟶ Q) (x : ((ihom K).obj X) _⦋1⦌) (H : K ⊗ Δ[1] ⟶ X)
      (hx : functorSimplicialSetSimplexEquiv K X ⦋1⦌ x = H) :
      ((ihom K).map p).app (op ⦋1⦌) x = c.app (op ⦋1⦌) (ComposableArrows.mk₁ h) ↔
        H ≫ p = snd _ _ ≫ nerveEdge h := by
    subst hx
    have h₁ : functorSimplicialSetSimplexEquiv K (nerve C) ⦋1⦌
        (((ihom K).map p).app (op ⦋1⦌) x) = functorSimplicialSetSimplexEquiv K X ⦋1⦌ x ≫ p :=
      (congrArg uncurry (SSet.yonedaEquiv_symm_comp (X := (ihom K).obj X) x
        ((ihom K).map p)).symm).trans (uncurry_natural_right _ _)
    have h₂ : functorSimplicialSetSimplexEquiv K (nerve C) ⦋1⦌
        (c.app (op ⦋1⦌) (ComposableArrows.mk₁ h)) = snd _ _ ≫ nerveEdge h := by
      refine (congrArg uncurry (SSet.yonedaEquiv_symm_comp (X := nerve C) _ c).symm).trans ?_
      refine (uncurry_natural_left _ _).trans ?_
      rw [uncurry_curry]
      exact CartesianMonoidalCategory.whiskerLeft_snd _ _
    rw [← h₁, ← h₂]
    exact (functorSimplicialSetSimplexEquiv K (nerve C) ⦋1⦌).injective.eq_iff.symm
  have hbc : IsCocartesianEdge ((ihom K).map p) (SSet.yonedaEquiv.symm b.edge) := by
    refine HigherToposTheory.AdjointFunctorCategories.isCocartesianEdge_ihom_of_pointwise hp _
      fun k ↦ ?_
    refine (congrArg (IsCocartesianEdge p) ?_).mpr (hB' k)
    exact (HigherToposTheory.comp_evalAtVertex k _).trans
      ((congrArg (lift (SSet.const k) (𝟙 _) ≫ ·) hb).trans (homEdge_yoneda B k).symm)
  obtain ⟨d, hd, ⟨τ⟩⟩ := exists_edge_of_compStruct hbc a
    ((show Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk (f ≫ g)) from
      (nerve.nonempty_compStruct_iff _ _ _).2 rfl |>.some).map c)
    ((hc f _ _ hb).2 hB) ((hc _ _ _ ha).2 hA)
  obtain ⟨D, rfl⟩ := (functorSimplicialSetEdgeEquiv F' G).symm.surjective d
  have hD : functorSimplicialSetSimplexEquiv K X ⦋1⦌
      ((functorSimplicialSetEdgeEquiv F' G).symm D).edge = D.h := Equiv.apply_symm_apply _ _
  refine ⟨D, (hc g _ _ hD).1 hd, fun k ↦ ?_⟩
  -- The triangle in the simplicial set of maps gives a triangle at the object `k`.
  let T := functorSimplicialSetSimplexEquiv K X ⦋2⦌ τ.simplex
  have hT (i : Fin 3) {s : (functorSimplicialSet K X) _⦋1⦌}
      (h : (functorSimplicialSet K X).δ i τ.simplex = s) :
      (K ◁ stdSimplex.δ i) ≫ T = functorSimplicialSetSimplexEquiv K X ⦋1⦌ s :=
    (functorSimplicialSetSimplexEquiv_naturality K X (SimplexCategory.δ i) τ.simplex).symm.trans
      (congrArg (functorSimplicialSetSimplexEquiv K X ⦋1⦌) h)
  exact homMk_comp_homMk (HigherToposTheory.simplicialHomotopy_components_compStruct k T B D A
    ((hT 2 τ.d₂).trans hb) ((hT 0 τ.d₀).trans hD) ((hT 1 τ.d₁).trans ha))

end HigherAlgebra.Quasicategory
