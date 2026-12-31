module

public import HigherAlgebra.Operad.SmashBaseChange
public import HigherAlgebra.Quasicategory.DiscreteCone
import HigherAlgebra.Quasicategory.CocartesianCone
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter3.LeftConeCartesianRestriction
import HigherToposTheory.Chapter4.NerveProductComparison
-- The product edge, the compatibility with composition in the homotopy
-- category and the Yoneda formula for this edge are private in HTT.
import all HigherToposTheory.Chapter6.SlicePullbackProducts

/-!
# Product markings for discrete cones

Consider a map from the product of a marked simplicial set and a specified
cone to a test object for the product pattern. Suppose the legs are marked
at each parameter vertex and the marked parameter edges are marked at each
leaf. Then the map preserves all product markings, in either order.

For each leg and parameter edge we use the two triangles of the resulting
square. The first gives a coCartesian diagonal. The second exhibits this
diagonal as the composite of the edge at the apex and the final leg.
The relative limit criterion at the apex then applies, including when
the cone has no legs. This is the marking step for the cone generator in
the product argument of Higher Algebra, Proposition B.1.9.
-/

open CategoryTheory HigherAlgebra.Quasicategory HigherAlgebra.MarkedOver
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory (IsCocartesianEdge MarkedSSet nerveProdComparison
  simplicialLeftConePoint simplicialLeftConeDiagram pairEdge homMk_pairEdge_comp
  yonedaEquiv_symm_prodEdge)
open MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift lift_map lift_fst lift_snd lift_braiding_hom)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.SmashPattern

section

variable {W : ProdOp.{u}} {J : Type u}

private theorem base_quasi :
    (FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}).Quasicategory := by
  have : InnerFibration (nerveProdComparison FinitePointed.{u} FinitePointed.{u}) :=
    ⟨SSet.innerFibrations.of_isIso _⟩
  exact quasicategory_of_innerFibration (nerveProdComparison _ _)

/-- Projecting to the legs detects marked arrows over a marked base edge for
the product pattern. The indexing family may be empty. -/
private theorem marked_tip (hW : TestObject W) {x y : W.obj.left.obj _⦋0⦌}
    {z : J → W.obj.left.obj _⦋0⦌} {c : shape J ⟶ W.obj.left.obj}
    {e : ∀ j, Edge y (z j)} (hy : simplicialLeftConePoint.app _ ≫ c = SSet.const y)
    (he : ∀ j, discreteConeLeg j ≫ c = SSet.yonedaEquiv.symm (e j).edge)
    (hm : ∀ j, discreteConeLeg j ≫ c ∈ W.obj.left.marked)
    (hC : ProductCone (c ≫ W.obj.hom.hom))
    (g : Edge x y) (hg : SSet.yonedaEquiv.symm g.edge ≫ W.obj.hom.hom ∈ productEdges)
    (h : ∀ j, ∃ d : Edge x (z j), Nonempty (Edge.CompStruct g (e j) d) ∧
      IsCocartesianEdge W.obj.hom.hom (SSet.yonedaEquiv.symm d.edge)) :
    SSet.yonedaEquiv.symm g.edge ∈ W.obj.left.marked := by
  obtain ⟨hq, mk, up⟩ := (leftMarkedAnodyneOver_rlp_base_iff productEdges_const _).1 hW.1
  have HL := (hW.2 _ hC).1
  unfold HasMarkedLimits at HL
  rw [hom_base] at HL
  have cl (c' : shape J ⟶ W.obj.left.obj) (eq : c' ≫ W.obj.hom.hom = c ≫ W.obj.hom.hom)
      (hc : ∀ j, IsCocartesianEdge W.obj.hom.hom (discreteConeLeg j ≫ c')) :
      IsRelativeLimitDiagram W.obj.hom.hom c' := by
    refine HL c' ⟨eq, fun j ↦ ?_⟩
    rw [mk]
    refine ⟨?_, hc j⟩
    rw [Category.assoc, eq, ← Category.assoc]
    exact W.property _ (hm j)
  obtain ⟨a, ha, ha', ha''⟩ := up (SSet.const x) _ hg (by
    rw [← Category.assoc, Edge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
  let b : Edge x _ := Edge.mk (SSet.yonedaEquiv a) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ha', SSet.yonedaEquiv_const]) rfl
  have hb : SSet.yonedaEquiv.symm b.edge = a := Equiv.symm_apply_apply _ _
  have hb' : W.obj.hom.hom.app _ b.edge = W.obj.hom.hom.app _ g.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, hb, ha'', SSet.yonedaEquiv_symm_comp]
  rw [mk] at ha ⊢
  exact ⟨hg, isCocartesianEdge_of_discreteCone (nerveProdComparison _ _) hy he
    (HL _ ⟨rfl, hm⟩) cl g b (by rw [hb]; exact ha.2) hb' h⟩

noncomputable section

private abbrev apex (J : Type u) : (shape J) _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialLeftConePoint.app (nerve (Discrete J)))

private abbrev leaf (j : J) : (shape J) _⦋0⦌ :=
  SSet.yonedaEquiv (discreteVertex j ≫ simplicialLeftConeDiagram.app _)

private theorem vertex (v : shape J _⦋0⦌) : v = apex J ∨ ∃ j, v = leaf j := by
  rcases MarkedSSet.leftCone_vertex_cases (nerve (Discrete J)) (SSet.yonedaEquiv.symm v) with
    h | ⟨s, hs⟩
  · exact Or.inl (SSet.yonedaEquiv.symm.injective (h.trans (Equiv.symm_apply_apply _ _).symm))
  · obtain ⟨⟨j⟩, hj⟩ := nerveEquiv.symm.surjective (SSet.yonedaEquiv s)
    have h : discreteVertex j = s := SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv_const _).trans hj)
    refine Or.inr ⟨j, ?_⟩
    erw [leaf, h, hs, Equiv.apply_symm_apply]

private def leg (j : J) : Edge (apex J) (leaf j) :=
  Edge.mk (SSet.yonedaEquiv (discreteConeLeg j))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, δ_one_discreteConeLeg])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, δ_zero_discreteConeLeg]; rfl)

/-- A family of marked cones with marked leaf edges has a marked edge over each
marked parameter edge, including at the apex and on the diagonals. -/
private theorem marked_ray {K : SSet.{u}} (hW : TestObject W)
    (F : K ⊗ shape J ⟶ W.obj.left.obj) (u : (Δ[1] : SSet.{u}) ⟶ K)
    (hC : ∀ x : K _⦋0⦌, ProductCone (lift (SSet.const x) (𝟙 (shape J)) ≫ F ≫ W.obj.hom.hom))
    (hb : ∀ k ∈ (MarkedSSet.ofEdges (shape J) (Set.range discreteConeLeg)).marked,
      (lift u k ≫ F) ≫ W.obj.hom.hom ∈ productEdges)
    (legs : ∀ (x : K _⦋0⦌) (j : J), lift (SSet.const x) (discreteConeLeg j) ≫ F ∈ W.obj.left.marked)
    (leaves : ∀ j : J,
      lift u (SSet.const (SSet.yonedaEquiv (discreteVertex j ≫ simplicialLeftConeDiagram.app _))) ≫
        F ∈ W.obj.left.marked) :
    ∀ k ∈ (MarkedSSet.ofEdges (shape J) (Set.range discreteConeLeg)).marked,
      lift u k ≫ F ∈ W.obj.left.marked := by
  have := base_quasi.{u}
  obtain ⟨hq, mk, -⟩ := (leftMarkedAnodyneOver_rlp_base_iff productEdges_const _).1 hW.1
  have := quasicategory_of_innerFibration W.obj.hom.hom
  let x := K.δ (1 : Fin 2) (SSet.yonedaEquiv u)
  let y := K.δ (0 : Fin 2) (SSet.yonedaEquiv u)
  let e : Edge x y := Edge.mk' (SSet.yonedaEquiv u)
  have he : SSet.yonedaEquiv.symm e.edge = u := Equiv.symm_apply_apply _ _
  have hl (j : J) : SSet.yonedaEquiv.symm (leg j).edge = discreteConeLeg j :=
    Equiv.symm_apply_apply _ _
  have diag (j : J) : IsCocartesianEdge W.obj.hom.hom (lift u (discreteConeLeg j) ≫ F) := by
    have ha := legs x j
    have he' := leaves j
    rw [mk] at ha he'
    obtain ⟨tr⟩ := nonempty_compStruct_iff.mpr
      (homMk_pairEdge_comp F (Edge.CompStruct.idComp e) (Edge.CompStruct.compId (leg j)))
    have H := isCocartesianEdge_iff_of_compStruct (p := W.obj.hom.hom) tr (by
      rw [yonedaEquiv_symm_prodEdge, HigherToposTheory.yonedaEquiv_symm_id_edge, hl]
      exact ha.2)
    rw [yonedaEquiv_symm_prodEdge, yonedaEquiv_symm_prodEdge, he,
      HigherToposTheory.yonedaEquiv_symm_id_edge, hl] at H
    exact H.mp he'.2
  rintro k (⟨j, rfl⟩ | ⟨v, rfl⟩)
  · rw [mk]
    exact ⟨hb _ (Or.inl ⟨j, rfl⟩), diag j⟩
  rcases vertex v with rfl | ⟨j, rfl⟩
  · let c := lift (SSet.const y) (𝟙 (shape J)) ≫ F
    have hc : ProductCone (c ≫ W.obj.hom.hom) := by
      dsimp only [c]
      rw [Category.assoc]
      exact hC y
    have hleg (j : J) : discreteConeLeg j ≫ c =
        lift (SSet.const y) (discreteConeLeg j) ≫ F := by
      dsimp only [c]
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
    let g := pairEdge F e (Edge.id (apex J))
    have hg : SSet.yonedaEquiv.symm g.edge = lift u (SSet.const (apex J)) ≫ F := by
      dsimp only [g]
      rw [yonedaEquiv_symm_prodEdge, he, HigherToposTheory.yonedaEquiv_symm_id_edge]
    rw [← hg]
    refine marked_tip hW (c := c) (e := fun j ↦ pairEdge F (Edge.id y) (leg j))
      ?_ ?_ (fun j ↦ by rw [hleg]; exact legs y j) hc g ?_ ?_
    · dsimp only [c]
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
      have tip : simplicialLeftConePoint.app (nerve (Discrete J)) = SSet.const (apex J) :=
        (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
      rw [tip, ← SSet.const_comp (X := (Δ[0] : SSet.{u}))
        (Y := K ⊗ shape J) (y, apex J) F]
      rfl
    · intro j
      rw [hleg, yonedaEquiv_symm_prodEdge, HigherToposTheory.yonedaEquiv_symm_id_edge, hl]
    · rw [hg]
      exact hb _ (Or.inr ⟨_, rfl⟩)
    · intro j
      refine ⟨_, nonempty_compStruct_iff.mpr
        (homMk_pairEdge_comp F (Edge.CompStruct.compId e) (Edge.CompStruct.idComp (leg j))), ?_⟩
      rw [yonedaEquiv_symm_prodEdge, he, hl]
      exact diag j
  · exact leaves j

end
end

variable {J : Type u} {W : ProdOp.{u}} (hW : TestObject W) {X : POp.{u}}
  {c : shape J ⟶ FinitePointed.nerve.{u}} (hc : SpecifiedCone c)

include hc in
private theorem markedImage (k : (Δ[1] : SSet.{u}) ⟶ shape J)
    (hk : k ∈ (MarkedSSet.ofEdges (shape J) (Set.range discreteConeLeg)).marked) :
    k ≫ c ∈ inertEdges := by
  obtain ⟨M, N, f, hf, _, hleg⟩ := hc
  rcases hk with ⟨j, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨_, _, _, hleg j, hf.1 j⟩
  · rw [SSet.const_comp]
    exact const_mem_inertEdges _

include hW hc in
/-- When the cone is the right factor, its marked legs and the marked parameter
edges at its leaves suffice to show that the product map preserves markings. -/
public theorem marked_cone_right (F : X.obj.left.obj ⊗ shape J ⟶ W.obj.left.obj)
    (hF : F ≫ W.obj.hom.hom = X.obj.hom.hom ⊗ₘ c)
    (legs : ∀ (x : X.obj.left.obj _⦋0⦌) (j : J),
      lift (SSet.const x) (discreteConeLeg j) ≫ F ∈ W.obj.left.marked)
    (leaves : ∀ e ∈ X.obj.left.marked, ∀ j : J,
      lift e (SSet.const (SSet.yonedaEquiv (discreteVertex j ≫ simplicialLeftConeDiagram.app _))) ≫
        F ∈ W.obj.left.marked) :
    ∀ e ∈ X.obj.left.marked,
      ∀ k ∈ (MarkedSSet.ofEdges (shape J) (Set.range discreteConeLeg)).marked,
      lift e k ≫ F ∈ W.obj.left.marked := by
  intro e he
  refine marked_ray hW F e ?_ ?_ legs (leaves e he)
  · intro x
    rw [hF, lift_map, SSet.const_comp, Category.id_comp]
    exact ⟨c, _, hc, Or.inr rfl⟩
  · intro k hk
    rw [Category.assoc, hF, lift_map]
    refine ⟨?_, ?_⟩
    · rw [lift_fst]
      exact X.property _ he
    · rw [lift_snd]
      exact markedImage hc k hk

include hW hc in
/-- When the cone is the left factor the same test applies, by the symmetry of
the underlying product of simplicial sets. -/
public theorem marked_cone_left (F : shape J ⊗ X.obj.left.obj ⟶ W.obj.left.obj)
    (hF : F ≫ W.obj.hom.hom = c ⊗ₘ X.obj.hom.hom)
    (legs : ∀ (x : X.obj.left.obj _⦋0⦌) (j : J),
      lift (discreteConeLeg j) (SSet.const x) ≫ F ∈ W.obj.left.marked)
    (leaves : ∀ e ∈ X.obj.left.marked, ∀ j : J,
      lift (SSet.const (SSet.yonedaEquiv (discreteVertex j ≫ simplicialLeftConeDiagram.app _))) e ≫
        F ∈ W.obj.left.marked) :
    ∀ e ∈ X.obj.left.marked,
      ∀ k ∈ (MarkedSSet.ofEdges (shape J) (Set.range discreteConeLeg)).marked,
      lift k e ≫ F ∈ W.obj.left.marked := by
  intro e he k hk
  let G := (β_ X.obj.left.obj (shape J)).hom ≫ F
  have symm {Z : SSet.{u}} (f : Z ⟶ X.obj.left.obj) (g : Z ⟶ shape J) :
      lift f g ≫ G = lift g f ≫ F := by
    dsimp only [G]
    rw [← Category.assoc, lift_braiding_hom]
  rw [← symm e k]
  refine marked_ray hW G e ?_ ?_ ?_ ?_ k hk
  · intro x
    rw [← Category.assoc, symm, Category.assoc, hF, lift_map, SSet.const_comp, Category.id_comp]
    exact ⟨c, _, hc, Or.inl rfl⟩
  · intro l hl
    rw [symm, Category.assoc, hF, lift_map]
    refine ⟨?_, ?_⟩
    · rw [lift_fst]
      exact markedImage hc l hl
    · rw [lift_snd]
      exact X.property _ he
  · intro x j
    rw [symm]
    exact legs x j
  · intro j
    erw [symm]
    exact leaves e he j

end HigherAlgebra.Operad.SmashPattern
