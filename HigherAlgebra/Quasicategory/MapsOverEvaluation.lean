module

public import HigherAlgebra.Quasicategory.MapsOverHomotopy
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.SectionsOverFinitePosets
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Values of maps over a base

Let `a : A ⟶ S` and `p : X ⟶ S` be maps of simplicial sets. This file is about the values at the
vertices of `A` of the maps `A ⟶ X` over `S` and of the edges between such maps. We describe the
values of a restriction, and we show that an edge is an equivalence if its values are equivalences.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift lift_whiskerLeft)
open HigherToposTheory (evalAtVertex overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.SliceClassification (homEdge homEdge_naturality homEdge_yoneda)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B S X : SSet.{u}}

/-- The value at a vertex `v` of `A` of the maps `A ⟶ X` over `S`. -/
noncomputable abbrev overEvaluation (a : A ⟶ S) (p : X ⟶ S) (v : A _⦋0⦌) :
    overMappingSpace (Over.mk a) (Over.mk p) ⟶ X :=
  pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) ≫ evalAtVertex v X

variable {a : A ⟶ S} {b : B ⟶ S} {p : X ⟶ S}

/-- The value of a restricted map. -/
theorem comp_overEvaluation {k : A ⟶ B}
    {c : overMappingSpace (Over.mk b) (Over.mk p) ⟶ overMappingSpace (Over.mk a) (Over.mk p)}
    (hc : c ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) =
      pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (pre k).app X) (v : A _⦋0⦌) :
    c ≫ overEvaluation a p v = overEvaluation b p (k.app (op ⦋0⦌) v) := by
  rw [← Category.assoc, hc, Category.assoc, HigherToposTheory.pre_app_comp_evalAtVertex]

/-- A map over `S` is a member of the universal family. -/
theorem overMappingSpaceVertexEquiv_left_eq
    (F : (overMappingSpace (Over.mk a) (Over.mk p)) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left = lift (𝟙 A) (SSet.const F) ≫
      uncurry (pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a)) :=
  (overMappingSpaceVertexEquiv_left F).trans
    (HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app _ F)

/-- The restriction of a map as a map of simplicial sets. -/
theorem overMappingSpaceVertexEquiv_left_app {k : A ⟶ B}
    {c : overMappingSpace (Over.mk b) (Over.mk p) ⟶ overMappingSpace (Over.mk a) (Over.mk p)}
    (hc : c ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) =
      pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (pre k).app X)
    (F : (overMappingSpace (Over.mk b) (Over.mk p)) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) (c.app (op ⦋0⦌) F)).left =
      k ≫ (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk p) F).left := by
  have h := congrArg uncurry hc
  rw [uncurry_natural_left, uncurry_pre_app] at h
  have h₁ : lift (𝟙 A) (SSet.const (c.app (op ⦋0⦌) F)) = lift (𝟙 A) (SSet.const F) ≫ A ◁ c := by
    rw [lift_whiskerLeft, SSet.const_comp]
  rw [overMappingSpaceVertexEquiv_left_eq, overMappingSpaceVertexEquiv_left_eq, h₁]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp [SSet.comp_const]

private theorem const_app_zero {T Y : SSet.{u}} (y : Y _⦋0⦌) (t : T _⦋0⦌) :
    (SSet.const y : T ⟶ Y).app (op ⦋0⦌) t = y := by simp [SSet.const]

/-- The value of a map at a vertex. -/
theorem overEvaluation_app (v : A _⦋0⦌) (F : (overMappingSpace (Over.mk a) (Over.mk p)) _⦋0⦌) :
    (overEvaluation a p v).app (op ⦋0⦌) F =
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left.app (op ⦋0⦌) v := by
  rw [overMappingSpaceVertexEquiv_left_eq, overEvaluation, HigherToposTheory.comp_evalAtVertex]
  let G : A ⊗ overMappingSpace (Over.mk a) (Over.mk p) ⟶ X :=
    uncurry (pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a))
  exact congrArg (G.app (op ⦋0⦌)) (Prod.ext (const_app_zero v F) (const_app_zero F v).symm)

/-- An edge between maps over `S` is an equivalence if its values are equivalences. For the full
subcategory of the maps with a given property this is `isIso_homMk_mapsOverSubcomplex`. -/
theorem isIso_homMk_of_overEvaluation [X.Quasicategory] [S.Quasicategory] [InnerFibration p]
    [(overMappingSpace (Over.mk a) (Over.mk p)).Quasicategory]
    {F G : (overMappingSpace (Over.mk a) (Over.mk p)) _⦋0⦌} (e : Edge F G)
    (h : ∀ v, IsIso (homMk (e.map (overEvaluation a p v)))) : IsIso (homMk e) := by
  have : ((ihom A).obj X).Quasicategory := HigherToposTheory.functorSimplicialSet_quasicategory A X
  refine (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff e).1
    (isEquivalenceEdge_overMappingSpace _ ?_)
  rw [SSet.yonedaEquiv_symm_comp]
  exact (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff
    (e.map (pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a)))).2
      ((LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 h)

private theorem square_congr {Y : SSet.{u}} [Y.Quasicategory] {x y z w x' y' z' w' : Y _⦋0⦌}
    {e : Edge x y} {f : Edge y w} {g : Edge x z} {h : Edge z w} {e' : Edge x' y'}
    {f' : Edge y' w'} {g' : Edge x' z'} {h' : Edge z' w'} (he : e.edge = e'.edge)
    (hf : f.edge = f'.edge) (hg : g.edge = g'.edge) (hh : h.edge = h'.edge)
    (H : homMk e ≫ homMk f = homMk g ≫ homMk h) : homMk e' ≫ homMk f' = homMk g' ≫ homMk h' := by
  obtain rfl : x = x' := by rw [← e.src_eq, ← e'.src_eq, he]
  obtain rfl : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, he]
  obtain rfl : z = z' := by rw [← g.tgt_eq, ← g'.tgt_eq, hg]
  obtain rfl : w = w' := by rw [← h.tgt_eq, ← h'.tgt_eq, hh]
  obtain rfl := Edge.ext he
  obtain rfl := Edge.ext hf
  obtain rfl := Edge.ext hg
  obtain rfl := Edge.ext hh
  exact H

/-- The values at `v` lie over the image of `v`. -/
theorem overEvaluation_comp (v : A _⦋0⦌) :
    overEvaluation a p v ≫ p = SSet.const (a.app (op ⦋0⦌) v) := by
  rw [Category.assoc, ← HigherToposTheory.ihom_map_comp_evalAtVertex, ← Category.assoc,
    pullback.condition, Category.assoc,
    HigherToposTheory.functionSpaceDiagramPoint_comp_evalAtVertex, SSet.const_comp,
    SSet.comp_const]

/-- The value of an edge between two maps over `S` is an equivalence if it is coCartesian. -/
theorem isIso_homMk_overEvaluation_of_isCocartesianEdge [X.Quasicategory] [S.Quasicategory]
    [InnerFibration p] {F G : (overMappingSpace (Over.mk a) (Over.mk p)) _⦋0⦌} (e : Edge F G)
    (v : A _⦋0⦌) (h : HigherToposTheory.IsCocartesianEdge p
      (SSet.yonedaEquiv.symm (e.map (overEvaluation a p v)).edge)) :
    IsIso (homMk (e.map (overEvaluation a p v))) := by
  refine (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
    (nonempty_invStruct_of_isCocartesianEdge _ h
      ⟨(Edge.InvStruct.invStructId (a.app (op ⦋0⦌) v)).ofEq ?_⟩)
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
    Category.assoc, overEvaluation_comp, SSet.comp_const]
  exact HigherToposTheory.yonedaEquiv_symm_id_edge _

/-- The values of an edge between two maps over `S` are natural. -/
theorem homMk_overEvaluation_naturality [X.Quasicategory]
    {F G : (overMappingSpace (Over.mk a) (Over.mk p)) _⦋0⦌} (e : Edge F G) {v w : A _⦋0⦌}
    (k : Edge v w)
    {k₀ : Edge ((overEvaluation a p v).app (op ⦋0⦌) F) ((overEvaluation a p w).app (op ⦋0⦌) F)}
    {k₁ : Edge ((overEvaluation a p v).app (op ⦋0⦌) G) ((overEvaluation a p w).app (op ⦋0⦌) G)}
    (h₀ : SSet.yonedaEquiv.symm k₀.edge = SSet.yonedaEquiv.symm k.edge ≫
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left)
    (h₁ : SSet.yonedaEquiv.symm k₁.edge = SSet.yonedaEquiv.symm k.edge ≫
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) G).left) :
    homMk k₀ ≫ homMk (e.map (overEvaluation a p w)) =
      homMk (e.map (overEvaluation a p v)) ≫ homMk k₁ := by
  let g := SSet.yonedaEquiv.symm e.edge ≫
    pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a)
  have hend (x : (Δ[1] : SSet.{u}) _⦋0⦌) (E : (overMappingSpace (Over.mk a) (Over.mk p)) _⦋0⦌)
      (hx : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) x = E) :
      lift (𝟙 A) (SSet.const x) ≫ uncurry g =
        (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) E).left := by
    rw [overMappingSpaceVertexEquiv_left_eq, uncurry_natural_left, ← Category.assoc,
      lift_whiskerLeft, SSet.const_comp, hx]
  let H : SSet.Homotopy (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) G).left :=
    .mk (uncurry g) (hend _ F ?_) (hend _ G ?_) (by
      ext _ ⟨⟨_, h⟩, _⟩
      exact h.elim)
  · have hv (v : A _⦋0⦌) : (homEdge H v).edge = (e.map (overEvaluation a p v)).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [homEdge_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, overEvaluation,
        ← Category.assoc]
      exact (HigherToposTheory.comp_evalAtVertex v g).symm
    refine square_congr ?_ (hv w) (hv v) ?_ (homEdge_naturality H k)
    · apply SSet.yonedaEquiv.symm.injective
      rw [h₀, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    · apply SSet.yonedaEquiv.symm.injective
      rw [h₁, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  · have h := e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  · have h := e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

end HigherAlgebra.Quasicategory
