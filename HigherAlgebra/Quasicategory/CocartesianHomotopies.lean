module

public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter5.AdjointFunctorCategories.InitialRowPrism
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents

/-!
# Natural transformations with coCartesian components

Let `p : X ⟶ S` be a coCartesian fibration and `K` a simplicial set. Two lifting properties of
coCartesian edges are stated for natural transformations between maps `K ⟶ X`.

A natural transformation in `S` that starts at `F ≫ p` lifts to a natural transformation that starts
at `F` and has coCartesian components (`exists_homotopy_isCocartesianEdge`).

Let `A : F ⟶ G` and `B : F ⟶ F'` be natural transformations with the same image in `S`, and suppose
that the components of `B` are coCartesian. Then `A` factors through `B` by a natural transformation
`F' ⟶ G` that lies over the identity of `G ≫ p` (`exists_homotopy_over_of_isCocartesianEdge`). For
this, `A` and `B` are regarded as edges of the simplicial set of maps `K ⟶ X`. There `B` is a
coCartesian edge, because its components are coCartesian.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration functorSimplicialSet
  functorSimplicialSetEdgeEquiv functorSimplicialSetSimplexEquiv
  functorSimplicialSetSimplexEquiv_naturality functorSimplicialSetVertexEquiv)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K X S : SSet.{u}} {p : X ⟶ S}

/-- In a coCartesian fibration, a natural transformation in the base lifts to a natural
transformation with a given source and with coCartesian components. -/
theorem exists_homotopy_isCocartesianEdge (hp : IsCocartesianFibration p) (F : K ⟶ X)
    (b : K ⊗ Δ[1] ⟶ S) (h : F ≫ p = ι₀ ≫ b) :
    ∃ (G : K ⟶ X) (H : SSet.Homotopy F G), H.h ≫ p = b ∧
      ∀ k, IsCocartesianEdge p (SSet.yonedaEquiv.symm (homEdge H k).edge) := by
  let σ : K ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ K := lift (snd _ _) (fst _ _)
  let τ : (Δ[1] : SSet.{u}) ⊗ K ⟶ K ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  have hστ : σ ≫ τ = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [σ, τ]
  have hι₀ : ι₀ ≫ σ = lift (stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (1 : Fin 2))
      (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
        ι₀_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
        ι₀_fst]
  obtain ⟨c, hc₀, hc₁, hc₂⟩ := HigherToposTheory.MarkedSSet.exists_cocartesian_lift_leftCylinder hp
    F (τ ≫ b) (by rw [← hι₀, Category.assoc, reassoc_of% hστ, h])
  obtain ⟨H, hH⟩ : ∃ H : SSet.Homotopy F (ι₁ ≫ σ ≫ c), H.h = σ ≫ c :=
    ⟨{  h := σ ≫ c
        h₀ := by rw [← Category.assoc, hι₀, hc₀]; rfl
        h₁ := rfl
        rel := by ext _ ⟨x, _⟩; exact x.property.elim }, rfl⟩
  refine ⟨_, H, ?_, fun k ↦ ?_⟩
  · rw [hH, Category.assoc, hc₁, reassoc_of% hστ]
  · have hσ : lift (SSet.const k) (𝟙 _) ≫ σ = lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const k) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [σ]
    rw [homEdge_yoneda, hH, ← Category.assoc, hσ]
    exact hc₂ k

private theorem simplexEquiv_map (p : X ⟶ S) (n : SimplexCategory)
    (x : (functorSimplicialSet K X).obj (op n)) :
    functorSimplicialSetSimplexEquiv K S n (((ihom K).map p).app (op n) x) =
      functorSimplicialSetSimplexEquiv K X n x ≫ p := by
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (((ihom K).map p).app (op n) x)) =
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x) ≫ p
  exact (congrArg MonoidalClosed.uncurry (SSet.yonedaEquiv_symm_comp (X := (ihom K).obj X) x
    ((ihom K).map p)).symm).trans (MonoidalClosed.uncurry_natural_right _ _)

private theorem simplexEquiv_σ (v : (functorSimplicialSet K S) _⦋0⦌) :
    functorSimplicialSetSimplexEquiv K S ⦋1⦌ ((functorSimplicialSet K S).σ 0 v) =
      fst _ _ ≫ functorSimplicialSetVertexEquiv K S v := by
  refine (functorSimplicialSetSimplexEquiv_naturality K S (SimplexCategory.σ 0) v).trans ?_
  rw [HigherToposTheory.functorSimplicialSetVertexEquiv_apply, ← Category.assoc]
  congr 1
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A triangle in the simplicial set of maps gives a triangle at each vertex. -/
private theorem homMk_homEdge_comp {F G H : K ⟶ X} {A : SSet.Homotopy F G}
    {B : SSet.Homotopy G H} {C : SSet.Homotopy F H}
    (τ : Edge.CompStruct ((functorSimplicialSetEdgeEquiv F G).symm A)
      ((functorSimplicialSetEdgeEquiv G H).symm B) ((functorSimplicialSetEdgeEquiv F H).symm C))
    (k : K _⦋0⦌) : homMk (homEdge A k) ≫ homMk (homEdge B k) = homMk (homEdge C k) := by
  let T := functorSimplicialSetSimplexEquiv K X ⦋2⦌ τ.simplex
  have hT (i : Fin 3) (s : (functorSimplicialSet K X) _⦋1⦌) (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ X)
      (h : (functorSimplicialSet K X).δ i τ.simplex = s)
      (hs : s = (functorSimplicialSetSimplexEquiv K X ⦋1⦌).symm H) :
      (K ◁ stdSimplex.δ i) ≫ T = H := by
    refine (functorSimplicialSetSimplexEquiv_naturality K X (SimplexCategory.δ i)
      τ.simplex).symm.trans ?_
    change functorSimplicialSetSimplexEquiv K X ⦋1⦌ ((functorSimplicialSet K X).δ i τ.simplex) = H
    rw [h, hs, Equiv.apply_symm_apply]
  exact HomotopyCategory.homMk_comp_homMk
    (HigherToposTheory.simplicialHomotopy_components_compStruct k T A B C
      (hT 2 _ _ τ.d₂ rfl) (hT 0 _ _ τ.d₀ rfl) (hT 1 _ _ τ.d₁ rfl))

/-- Let `A : F ⟶ G` and `B : F ⟶ F'` be natural transformations with the same image in the base of a
coCartesian fibration. If the components of `B` are coCartesian, then `A` factors through `B` by a
natural transformation over the identity of `G ≫ p`. -/
theorem exists_homotopy_over_of_isCocartesianEdge (hp : IsCocartesianFibration p) {F G F' : K ⟶ X}
    (A : SSet.Homotopy F G) (B : SSet.Homotopy F F') (hAB : A.h ≫ p = B.h ≫ p)
    (hB : ∀ k, IsCocartesianEdge p (SSet.yonedaEquiv.symm (homEdge B k).edge)) :
    ∃ C : SSet.Homotopy F' G, C.h ≫ p = fst _ _ ≫ G ≫ p ∧
      ∀ k, homMk (homEdge B k) ≫ homMk (homEdge C k) = homMk (homEdge A k) := by
  let e := (functorSimplicialSetEdgeEquiv F F').symm B
  let d := (functorSimplicialSetEdgeEquiv F G).symm A
  have he : functorSimplicialSetSimplexEquiv K X ⦋1⦌ e.edge = B.h := Equiv.apply_symm_apply _ _
  have hd : functorSimplicialSetSimplexEquiv K X ⦋1⦌ d.edge = A.h := Equiv.apply_symm_apply _ _
  have hed : ((ihom K).map p).app (op ⦋1⦌) e.edge = ((ihom K).map p).app (op ⦋1⦌) d.edge := by
    apply (functorSimplicialSetSimplexEquiv K S ⦋1⦌).injective
    rw [simplexEquiv_map, simplexEquiv_map, he, hd, hAB]
  have hec : IsCocartesianEdge ((ihom K).map p) (SSet.yonedaEquiv.symm e.edge) := by
    refine HigherToposTheory.AdjointFunctorCategories.isCocartesianEdge_ihom_of_pointwise hp _
      fun k ↦ ?_
    refine (congrArg (IsCocartesianEdge p) ?_).mpr (hB k)
    exact (HigherToposTheory.comp_evalAtVertex k _).trans
      ((congrArg (lift (SSet.const k) (𝟙 _) ≫ ·) he).trans (homEdge_yoneda B k).symm)
  -- Lift the triangle in the base whose last edge is degenerate.
  obtain ⟨c, hc, ⟨τ⟩⟩ := exists_edge_of_compStruct hec d
    (Edge.CompStruct.compId (d.map ((ihom K).map p))) hed rfl
  obtain ⟨C, rfl⟩ := (functorSimplicialSetEdgeEquiv F' G).symm.surjective c
  refine ⟨C, ?_, homMk_homEdge_comp τ⟩
  have hC : functorSimplicialSetSimplexEquiv K X ⦋1⦌
      ((functorSimplicialSetEdgeEquiv F' G).symm C).edge = C.h := Equiv.apply_symm_apply _ _
  rw [← hC, ← simplexEquiv_map]
  refine (congrArg _ hc).trans ((simplexEquiv_σ _).trans ?_)
  congr 1

/-- The components of a natural transformation over the identity of `G ≫ p` lie over degenerate
edges. -/
theorem app_homEdge_edge_of_comp_eq {F G : K ⟶ X} (A : SSet.Homotopy F G)
    (h : A.h ≫ p = fst _ _ ≫ G ≫ p) (k : K _⦋0⦌) :
    p.app (op ⦋1⦌) (homEdge A k).edge = S.σ 0 (p.app (op ⦋0⦌) (G.app (op ⦋0⦌) k)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc, h,
    CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, ← stdSimplex.σ_comp_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rfl

end HigherAlgebra.Quasicategory
