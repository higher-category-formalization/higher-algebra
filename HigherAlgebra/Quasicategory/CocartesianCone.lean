module

public import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.RelativeLimit
-- The factorization through a given coCartesian lift is private.
import all HigherAlgebra.Quasicategory.CocartesianLifts

/-!
# Detecting coCartesian edges at the apex of a discrete cone

Suppose the base is isomorphic to the nerve of a category. Fix a relative
limit cone on a discrete diagram and suppose all cones over the same base
cone with coCartesian legs are relative limits. To test an edge into its
apex, choose a coCartesian lift with the same source and base edge.

The given edge factors through the lift by a vertical edge. If the
composites of the given edge with the legs are coCartesian, cancellation
produces another relative limit cone. The mapping space product criterion
then makes the vertical comparison invertible in the homotopy category.
This argument includes empty families.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory (IsCocartesianEdge simplicialLeftCone simplicialLeftConePoint)
open HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- A vertical comparison between two product cones is invertible. -/
private theorem isIso_of_mappingSpaceProducts {C : Type u} [SmallCategory C]
    {Y : SSet.{u}} [Y.Quasicategory] {p : Y ⟶ nerve C}
    {y y' : Y _⦋0⦌} {J : Type u} {z : J → Y _⦋0⦌}
    {e : ∀ j, Edge y (z j)} {e' : ∀ j, Edge y' (z j)}
    {M : C} {N : J → C} {r : ∀ j, M ⟶ N j} {w : Edge y' y}
    (hw : EdgeOver p w (𝟙 M))
    (ht : ∀ j, Edge.CompStruct w (e j) (e' j))
    (he : ∀ j, EdgeOver p (e j) (r j))
    (h : ∀ a : Y _⦋0⦌, p.app _ a = ComposableArrows.mk₀ M →
      IsMappingSpaceProduct p r (𝟙 M) a y z e)
    (h' : ∀ a : Y _⦋0⦌, p.app _ a = ComposableArrows.mk₀ M →
      IsMappingSpaceProduct p r (𝟙 M) a y' z e') :
    IsIso (homMk w) := by
  obtain ⟨v, hv, s⟩ := (h' y hw.target).exists_edge e (fun j ↦ by simpa using he j)
  refine ⟨homMk v, ?_, ?_⟩
  · obtain ⟨f, ⟨hf⟩⟩ := exists_compStruct w v
    rw [homMk_comp_homMk hf, ← homMk_id]
    refine (h' y' hw.source).homMk_eq (by simpa using hw.comp hf hv) (EdgeOver.id hw.source)
      fun j ↦ ?_
    rw [← homMk_comp_homMk hf, Category.assoc, homMk_comp_homMk (s j).some,
      homMk_comp_homMk (ht j), homMk_id, Category.id_comp]
  · obtain ⟨f, ⟨hf⟩⟩ := exists_compStruct v w
    rw [homMk_comp_homMk hf, ← homMk_id]
    refine (h y hw.target).homMk_eq (by simpa using hv.comp hf hw) (EdgeOver.id hw.target)
      fun j ↦ ?_
    rw [← homMk_comp_homMk hf, Category.assoc, homMk_comp_homMk (ht j),
      homMk_comp_homMk (s j).some, homMk_id, Category.id_comp]

variable {X S : SSet.{u}} {p : X ⟶ S}
  [InnerFibration p] {C : Type u} [SmallCategory C] (b : S ⟶ nerve C) [IsIso b]
  {J : Type u} {x y y' : X _⦋0⦌} {z : J → X _⦋0⦌}

private theorem isRelativeLimitDiagram_comp_baseIso
    {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X} (hc : IsRelativeLimitDiagram p c) :
    IsRelativeLimitDiagram (p ≫ b) c := by
  let sq : IsPullback (𝟙 X) (p ≫ b) p (inv b) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  apply isRelativeLimitDiagram_of_isPullback sq
  rwa [Category.comp_id]

include b in
private theorem vertical_isIso [X.Quasicategory]
    {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X} {e : ∀ j, Edge y (z j)}
    (hy : simplicialLeftConePoint.app _ ≫ c = SSet.const y)
    (he : ∀ j, discreteConeLeg j ≫ c = SSet.yonedaEquiv.symm (e j).edge)
    (H : IsRelativeLimitDiagram p c)
    (HL : ∀ c' : simplicialLeftCone (nerve (Discrete J)) ⟶ X, c' ≫ p = c ≫ p →
      (∀ j, IsCocartesianEdge p (discreteConeLeg j ≫ c')) → IsRelativeLimitDiagram p c')
    {w : Edge y' y} (hw : p.app _ w.edge = S.σ 0 (p.app _ y'))
    {d : ∀ j, Edge y' (z j)} (hd : ∀ j, IsCocartesianEdge p (SSet.yonedaEquiv.symm (d j).edge))
    (ht : ∀ j, Edge.CompStruct w (e j) (d j)) :
    IsIso (homMk w) := by
  let q := p ≫ b
  obtain ⟨M, hM⟩ := nerveEquiv.symm.surjective (q.app _ y')
  have hy' : q.app _ y' = ComposableArrows.mk₀ M := hM.symm
  have hw' : EdgeOver q w (𝟙 M) := by
    have eq : q.app _ w.edge = q.app _ (Edge.id y').edge := by
      change b.app _ (p.app _ w.edge) = b.app _ (p.app _ (X.σ 0 y'))
      rw [hw, ← SSet.σ_naturality_apply]
    exact eq.trans (EdgeOver.id hy')
  choose N hN using fun j ↦ nerveEquiv.symm.surjective (q.app _ (z j))
  choose r hr using fun j ↦ exists_edgeOver (p := q) (e j) hw'.target (hN j).symm
  have hr' (j) : EdgeOver q (d j) (r j) := by simpa using hw'.comp (ht j) (hr j)
  -- Reconstruct the second cone with the same base point, even when J is empty.
  obtain ⟨c', hy'', he'⟩ := (existsUnique_discreteCone y'
    (fun j ↦ SSet.yonedaEquiv.symm (d j).edge)
    (fun j ↦ ((d j).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)))).exists
  have hcp : c' ≫ p = c ≫ p := by
    apply (cancel_mono b).mp
    rw [Category.assoc, Category.assoc]
    let W := existsUnique_discreteCone (X := nerve C) (ComposableArrows.mk₀ M)
      (fun j ↦ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (r j))) (fun j ↦ by
        erw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
        exact congrArg _ (ComposableArrows.ext₀ rfl))
    refine W.unique ?_ ?_
    · refine ⟨?_, fun j ↦ ?_⟩
      · rw [← Category.assoc, hy'', SSet.const_comp]
        exact congrArg SSet.const hw'.source
      · rw [← Category.assoc, he', SSet.yonedaEquiv_symm_comp]
        exact congrArg _ (hr' j)
    · refine ⟨?_, fun j ↦ ?_⟩
      · rw [← Category.assoc, hy, SSet.const_comp]
        exact congrArg SSet.const hw'.target
      · rw [← Category.assoc, he, SSet.yonedaEquiv_symm_comp]
        exact congrArg _ (hr j)
  have H' := HL c' hcp (fun j ↦ by rw [he']; exact hd j)
  have h := (isRelativeLimitDiagram_iff_isMappingSpaceProduct hy he hr hw'.target).1
    (isRelativeLimitDiagram_comp_baseIso b H)
  have h' := (isRelativeLimitDiagram_iff_isMappingSpaceProduct hy'' he' hr' hw'.source).1
    (isRelativeLimitDiagram_comp_baseIso b H')
  exact isIso_of_mappingSpaceProducts hw' ht hr (fun a ha ↦ h a M (𝟙 M) ha)
    (fun a ha ↦ h' a M (𝟙 M) ha)

include b in
/-- Detect a coCartesian arrow by postcomposition with the legs of a relative
limit cone. All coCartesian cones over the same diagram of the base must be
relative limits. Only a lift of the particular base edge is required. -/
public theorem isCocartesianEdge_of_discreteCone
    {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X} {e : ∀ j, Edge y (z j)}
    (hy : simplicialLeftConePoint.app _ ≫ c = SSet.const y)
    (he : ∀ j, discreteConeLeg j ≫ c = SSet.yonedaEquiv.symm (e j).edge)
    (H : IsRelativeLimitDiagram p c)
    (HL : ∀ c' : simplicialLeftCone (nerve (Discrete J)) ⟶ X, c' ≫ p = c ≫ p →
      (∀ j, IsCocartesianEdge p (discreteConeLeg j ≫ c')) → IsRelativeLimitDiagram p c')
    (g : Edge x y) (a : Edge x y')
    (ha : IsCocartesianEdge p (SSet.yonedaEquiv.symm a.edge))
    (hg : p.app _ a.edge = p.app _ g.edge)
    (h : ∀ j, ∃ d : Edge x (z j), Nonempty (Edge.CompStruct g (e j) d) ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge)) :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm g.edge) := by
  have : InnerFibration b := ⟨SSet.innerFibrations.of_isIso _⟩
  have : S.Quasicategory := quasicategory_of_innerFibration b
  have : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨w, ⟨t⟩, hw⟩ := exists_edge_of_isCocartesianEdge (p := p) a g ha hg
  choose d ht using fun j ↦ exists_compStruct w (e j)
  have hd (j) : IsCocartesianEdge p (SSet.yonedaEquiv.symm (d j).edge) := by
    obtain ⟨u, ⟨s⟩, hu⟩ := h j
    obtain ⟨r⟩ : Nonempty (Edge.CompStruct a (d j) u) := nonempty_compStruct_iff.2 (by
      rw [← homMk_comp_homMk (ht j).some, ← Category.assoc, homMk_comp_homMk t,
        homMk_comp_homMk s])
    exact (isCocartesianEdge_iff_of_compStruct r ha).2 hu
  have := vertical_isIso b hy he H HL hw hd (fun j ↦ (ht j).some)
  exact (isCocartesianEdge_iff_of_compStruct t ha).1 (isCocartesianEdge_of_isIso_homMk p w)

end HigherAlgebra.Quasicategory
