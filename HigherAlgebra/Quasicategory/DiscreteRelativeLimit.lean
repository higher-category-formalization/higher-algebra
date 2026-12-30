module

public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherAlgebra.Quasicategory.MappingSpaceProduct
public import HigherToposTheory.Chapter2.CartesianMappingFibers
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import LeanFormalizations.Quasicategories.LeftRightFibrations
import HigherAlgebra.Quasicategory.OvercategoryEvaluation
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions

/-!
# Relative limits of discrete diagrams and mapping spaces

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of an ordinary category, and let
`e j : x ⟶ y j` be a family of edges. Suppose that the mapping spaces of `X` with target `x`
decompose along these edges in the sense of `IsMappingSpaceProduct`. We show that the edges form a
limit diagram relative to `p`, and that the converse holds as well.

The result is stated for a diagram `d : K ⟶ X` that contains the edges `e j`, such that the
inclusion of the vertex over `x` is left anodyne. This includes the left cone over the set of
indices. The comparison map for relative limits is a right fibration, so it is enough to consider
maps of fibers. Evaluation at the vertices of `K` identifies these maps, up to homotopy, with the
maps from mapping spaces to `x` to products of mapping spaces to the `y j`.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialSet Limits Opposite SSet
open HigherToposTheory (restrictionFiberSquareBottom restrictionFiberSquareLeft
  restrictionFiberSquareRight restrictionFiberSquareTop restrictionFiberSquare_commSq
  simplicialOvercategoryFiber
  simplicialOvercategoryFiberRelativeComparison_comp_restrictionFiberPullbackComparison
  simplicialLeftCone simplicialLeftConePoint simplicialOvercategoryRelativeComparison
  trivialKanFibrations)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (leftAnodyneExtensions
  rightMappingSpace rightMappingSpaceMap rightMappingSpacePostcompose rightMappingSpaceVertexEquiv
  rightFibrations simplicialJoinInr vertexFiberMap)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X K I V U : SSet.{u}} {p : X ⟶ nerve C}

/-- A map to a mapping space of a nerve is determined by the common value of its vertices. -/
private theorem hom_ext_nerve {a b : (nerve C) _⦋0⦌} {M N : C} {f : M ⟶ N}
    {s t : V ⟶ rightMappingSpace a b}
    (hs : ∀ v, EdgeOver (𝟙 (nerve C)) (rightMappingSpaceVertexEquiv a b (s.app _ v)) f)
    (ht : ∀ v, EdgeOver (𝟙 (nerve C)) (rightMappingSpaceVertexEquiv a b (t.app _ v)) f) :
    s = t := by
  have h₀ (v : V _⦋0⦌) : s.app _ v = t.app _ v :=
    (rightMappingSpaceVertexEquiv a b).injective (Edge.ext ((hs v).trans (ht v).symm))
  ext n v
  have key (r : V ⟶ rightMappingSpace a b) : (rightMappingSpace a b).map
      (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (r.app _ (V.map (SimplexCategory.const ⦋0⦌ n.unop 0).op v)) = r.app n v := by
    rw [show r.app _ (V.map _ v) = _ from ConcreteCategory.congr_hom (r.naturality _) v]
    change (rightMappingSpace a b).map _ ((rightMappingSpace a b).map _ (r.app n v)) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact (rightMappingSpace_nerve_map_eq _ (𝟙 _) _).trans (by simp)
  exact (key s).symm.trans ((congrArg _ (h₀ _)).trans (key t))

private theorem edgeOver_map_iff {z x : X _⦋0⦌} {M N : C} {f : M ⟶ N}
    (s : (rightMappingSpace z x) _⦋0⦌) :
    EdgeOver (𝟙 (nerve C)) (rightMappingSpaceVertexEquiv _ _
        ((rightMappingSpaceMap p z x).app _ s)) f ↔
      EdgeOver p (rightMappingSpaceVertexEquiv z x s) f := by
  rw [HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map]
  rfl

private theorem exists_lift_mappingSpaceOver {z x : X _⦋0⦌} {M N : C} {f : M ⟶ N}
    (s : V ⟶ rightMappingSpace z x) (h : ∀ v, EdgeOver (𝟙 (nerve C)) (rightMappingSpaceVertexEquiv
      _ _ ((s ≫ rightMappingSpaceMap p z x).app _ v)) f) :
    ∃ t : V ⟶ (mappingSpaceOver p z x f : SSet.{u}), t ≫ (mappingSpaceOver p z x f).ι = s :=
  ⟨Subcomplex.lift s (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun v ↦
    (edgeOver_map_iff _).1 (h v)), Subcomplex.lift_ι _ _⟩

private theorem edgeOver_ι_comp {z x : X _⦋0⦌} {M N : C} {f : M ⟶ N}
    (s : V ⟶ (mappingSpaceOver p z x f : SSet.{u})) (v : V _⦋0⦌) :
    EdgeOver (𝟙 (nerve C)) (rightMappingSpaceVertexEquiv _ _
      ((s ≫ (mappingSpaceOver p z x f).ι ≫ rightMappingSpaceMap p z x).app _ v)) f :=
  (edgeOver_map_iff _).2 (mem_mappingSpaceOver_zero.1 (s.app _ v).property)

private theorem edgeOver_comp {a b : (nerve C) _⦋0⦌} {M N : C} {f : M ⟶ N}
    {u : U ⟶ rightMappingSpace a b}
    (hu : ∀ v, EdgeOver (𝟙 (nerve C)) (rightMappingSpaceVertexEquiv a b (u.app _ v)) f)
    (τ : V ⟶ U) (v : V _⦋0⦌) :
    EdgeOver (𝟙 (nerve C)) (rightMappingSpaceVertexEquiv a b ((τ ≫ u).app _ v)) f :=
  hu (τ.app _ v)

section Fibers

variable {d : K ⟶ X} {ζ : (Δ[0] : SSet.{u}) ⟶ X} {z x : X _⦋0⦌} (hζ : ζ = SSet.const z)

/-- A family of points of the mapping spaces to a vertex of the diagram extends to a family of
cones with prescribed image under `p`, if the inclusion of the vertex is left anodyne. -/
private theorem exists_lift_overcategoryEvaluation [InnerFibration p]
    {l : (Δ[0] : SSet.{u}) ⟶ K} (hl : leftAnodyneExtensions l) (hx : l ≫ d = SSet.const x)
    (hx' : l ≫ d ≫ p = SSet.const (p.app _ x)) (hζ' : ζ ≫ p = SSet.const (p.app _ z))
    (j : U ⟶ V) [Mono j] (s : U ⟶ simplicialOvercategoryFiber d ζ) (t : V ⟶ rightMappingSpace z x)
    (σ : V ⟶ simplicialOvercategoryFiber (d ≫ p) (ζ ≫ p))
    (h₁ : s ≫ overcategoryEvaluation l hx hζ = j ≫ t)
    (h₂ : s ≫ restrictionFiberSquareLeft p d ζ = j ≫ σ)
    (h₃ : t ≫ rightMappingSpaceMap p z x = σ ≫ overcategoryEvaluation l hx' hζ') :
    ∃ m : V ⟶ simplicialOvercategoryFiber d ζ, j ≫ m = s ∧
      m ≫ overcategoryEvaluation l hx hζ = t ∧ m ≫ restrictionFiberSquareLeft p d ζ = σ := by
  let i := overcategoryEvaluation (d := l ≫ d) (𝟙 _) (by rw [Category.id_comp, hx]) hζ
  let i' := overcategoryEvaluation (d := l ≫ d ≫ p) (𝟙 _) (by rw [Category.id_comp, hx']) hζ'
  have : IsIso i := isIso_overcategoryEvaluation_id _ _
  have : IsIso i' := isIso_overcategoryEvaluation_id _ _
  have hi : restrictionFiberSquareTop l d ζ ≫ i = overcategoryEvaluation l hx hζ := by
    simp only [i, restrict_overcategoryEvaluation, Category.id_comp]
  have hi' : restrictionFiberSquareBottom l p d ζ ≫ i' = overcategoryEvaluation l hx' hζ' := by
    simp only [i', restrict_overcategoryEvaluation, Category.id_comp]
  have hR : restrictionFiberSquareRight l p d ζ ≫ i' = i ≫ rightMappingSpaceMap p z x :=
    change_overcategoryEvaluation p _ _ _ hζ _ hζ'
  let v : V ⟶ pullback (restrictionFiberSquareRight l p d ζ)
      (restrictionFiberSquareBottom l p d ζ) :=
    pullback.lift (t ≫ inv i) σ (by
      rw [← cancel_mono i', Category.assoc, Category.assoc, Category.assoc, hR, hi',
        IsIso.inv_hom_id_assoc, h₃])
  have h := HigherToposTheory.trivialKanFibrations_restrictionFiberSquare_gap
    (HigherToposTheory.trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne
      l ((HigherToposTheory.isLeftAnodyne_iff_leftAnodyneExtensions l).2 hl) d p) ζ
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at h
  have := h j ‹_›
  have sq : CommSq s j (pullback.lift _ _ (restrictionFiberSquare_commSq l p d ζ).w) v := ⟨by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, ← cancel_mono i,
        Category.assoc, hi, h₁, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, h₂]⟩
  have h₄ := sq.fac_right
  refine ⟨sq.lift, sq.fac_left, ?_, ?_⟩
  · have h₅ := h₄ =≫ pullback.fst _ _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst] at h₅
    rw [← hi, reassoc_of% h₅, IsIso.inv_hom_id, Category.comp_id]
  · simpa only [Category.assoc, pullback.lift_snd, v] using h₄ =≫ pullback.snd _ _

/-- Let `w` be a cone under `p` whose value at a vertex `l` with left anodyne inclusion is an edge
over `f`. Evaluation at `l` is a trivial fibration from the space of cones over `w` to the part of
the mapping space over `f`. -/
private theorem rlp_evaluation_fiber [InnerFibration p] {l : (Δ[0] : SSet.{u}) ⟶ K}
    (hl : leftAnodyneExtensions l) (hx : l ≫ d = SSet.const x)
    (hx' : l ≫ d ≫ p = SSet.const (p.app _ x)) (hζ' : ζ ≫ p = SSet.const (p.app _ z)) {M N : C}
    {f : M ⟶ N} {w : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategoryFiber (d ≫ p) (ζ ≫ p)}
    (hw : ∀ v, EdgeOver (𝟙 (nerve C)) (rightMappingSpaceVertexEquiv _ _
      ((w ≫ overcategoryEvaluation l hx' hζ').app _ v)) f)
    (ε : pullback (restrictionFiberSquareLeft p d ζ) w ⟶ (mappingSpaceOver p z x f : SSet.{u}))
    (hε : ε ≫ (mappingSpaceOver p z x f).ι =
      pullback.fst _ _ ≫ overcategoryEvaluation l hx hζ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ε := by
  intro U V j hj
  have : Mono j := hj
  refine ⟨fun {s t} sq ↦ ?_⟩
  let τ : V ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from V
  obtain ⟨m, h₁, h₂, h₃⟩ := exists_lift_overcategoryEvaluation hζ hl hx hx' hζ' j
    (s ≫ pullback.fst _ _) (t ≫ (mappingSpaceOver p z x f).ι) (τ ≫ w)
    (by rw [Category.assoc, ← hε, sq.w_assoc])
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ w) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (hom_ext_nerve (edgeOver_ι_comp t) (edgeOver_comp hw τ))
  refine CommSq.HasLift.mk' ⟨pullback.lift m τ h₃, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, h₁]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [← cancel_mono (mappingSpaceOver p z x f).ι, Category.assoc, hε, pullback.lift_fst_assoc, h₂]

section Coproduct

variable {k : I ⟶ K} {J : Type u} {a : J → ((Δ[0] : SSet.{u}) ⟶ I)}
  (ha : IsColimit (Cofan.mk I a)) {y : J → X _⦋0⦌} (hy : ∀ j, a j ≫ k ≫ d = SSet.const (y j))
  (hy' : ∀ j, (a j ≫ k) ≫ d ≫ p = SSet.const (p.app _ (y j)))
  (hζ' : ζ ≫ p = SSet.const (p.app _ z)) {M : C} {R : J → C} {f : ∀ j, M ⟶ R j}
  {w : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategoryFiber (d ≫ p) (ζ ≫ p)}

include ha in
/-- Let `w` be a cone under `p` over a diagram that contains a coproduct of points. A family of
points of the mapping spaces over the values of `w` comes from a cone over the coproduct of points
whose image is the restriction of `w`. -/
private theorem exists_evaluation_eq
    (hw : ∀ j (v : (Δ[0] : SSet.{u}) _⦋0⦌), EdgeOver (𝟙 (nerve C))
      (rightMappingSpaceVertexEquiv (p.app _ z) (p.app _ (y j))
        ((w ≫ overcategoryEvaluation (a j ≫ k) (hy' j) hζ').app _ v)) (f j))
    (t : ∀ j, V ⟶ (mappingSpaceOver p z (y j) (f j) : SSet.{u})) :
    ∃ m : V ⟶ pullback (pullback.snd (restrictionFiberSquareRight k p d ζ)
        (restrictionFiberSquareBottom k p d ζ)) w,
      ∀ j, m ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ overcategoryEvaluation (a j) (hy j) hζ =
        t j ≫ (mappingSpaceOver p z (y j) (f j)).ι := by
  have hy'' (j) : a j ≫ k ≫ d ≫ p = SSet.const (p.app _ (y j)) := by rw [← hy' j, Category.assoc]
  have hR (j) : restrictionFiberSquareRight k p d ζ ≫ overcategoryEvaluation (a j) (hy'' j) hζ' =
      overcategoryEvaluation (a j) (hy j) hζ ≫ rightMappingSpaceMap p z (y j) :=
    change_overcategoryEvaluation p _ _ _ hζ _ hζ'
  have hB (j) : restrictionFiberSquareBottom k p d ζ ≫ overcategoryEvaluation (a j) (hy'' j) hζ' =
      overcategoryEvaluation (a j ≫ k) (hy' j) hζ' := restrict_overcategoryEvaluation _ _ _ _ _
  let τ : V ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from V
  obtain ⟨m, hm⟩ := exists_overcategoryEvaluation_eq ha hy hζ
    fun j ↦ t j ≫ (mappingSpaceOver p z (y j) (f j)).ι
  have hmw : m ≫ restrictionFiberSquareRight k p d ζ =
      (τ ≫ w) ≫ restrictionFiberSquareBottom k p d ζ := by
    refine overcategoryEvaluation_hom_ext ha hy'' hζ' fun j ↦ ?_
    rw [Category.assoc, hR, reassoc_of% hm, Category.assoc, hB, Category.assoc]
    exact hom_ext_nerve (edgeOver_ι_comp (t j)) (edgeOver_comp (hw j) τ)
  refine ⟨pullback.lift (pullback.lift m (τ ≫ w) hmw) τ (pullback.lift_snd _ _ _), fun j ↦ ?_⟩
  rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, hm]

include ha in
/-- The cones over a coproduct of points whose image is the restriction of `w` are the families of
points of the mapping spaces over the values of `w`. -/
private theorem isIso_evaluation_fiber
    (hw : ∀ j (v : (Δ[0] : SSet.{u}) _⦋0⦌), EdgeOver (𝟙 (nerve C))
      (rightMappingSpaceVertexEquiv (p.app _ z) (p.app _ (y j))
        ((w ≫ overcategoryEvaluation (a j ≫ k) (hy' j) hζ').app _ v)) (f j))
    (ε : pullback (pullback.snd (restrictionFiberSquareRight k p d ζ)
        (restrictionFiberSquareBottom k p d ζ)) w ⟶
      ∏ᶜ fun j ↦ (mappingSpaceOver p z (y j) (f j) : SSet.{u}))
    (hε : ∀ j, ε ≫ Pi.π _ j ≫ (mappingSpaceOver p z (y j) (f j)).ι =
      pullback.fst _ _ ≫ pullback.fst _ _ ≫ overcategoryEvaluation (a j) (hy j) hζ) :
    IsIso ε := by
  obtain ⟨m, hm⟩ := exists_evaluation_eq hζ ha hy hy' hζ' hw fun j ↦ Pi.π _ j
  refine ⟨m, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · refine overcategoryEvaluation_hom_ext ha hy hζ fun j ↦ ?_
        simp only [Category.assoc, hm, hε, Category.id_comp]
      · simp only [Category.assoc, Category.id_comp, pullback.condition]
        simp only [← Category.assoc]
        exact congrArg (· ≫ w) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [← cancel_mono (mappingSpaceOver p z (y j) (f j)).ι, Category.assoc, Category.assoc, hε, hm,
      Category.id_comp]

end Coproduct

end Fibers

/-- The gap map of the square of fibers for the restriction of cones along `k`. -/
private noncomputable abbrev gap (k : I ⟶ K) [Mono k] (p : X ⟶ nerve C) (d : K ⟶ X)
    (ζ : (Δ[0] : SSet.{u}) ⟶ X) : simplicialOvercategoryFiber d ζ ⟶
      pullback (restrictionFiberSquareRight k p d ζ) (restrictionFiberSquareBottom k p d ζ) :=
  pullback.lift _ _ (restrictionFiberSquare_commSq k p d ζ).w

private theorem rightFibrations_gap [InnerFibration p] (k : I ⟶ K) [Mono k] (d : K ⟶ X)
    (ζ : (Δ[0] : SSet.{u}) ⟶ X) : rightFibrations (gap k p d ζ) := by
  have := HigherToposTheory.isIso_restrictionFiberPullbackComparison k p d ζ
  have h := rightFibrations.of_isPullback
    (HigherToposTheory.isPullback_simplicialOvercategoryFiberRelativeComparison k d p ζ)
    ((HigherToposTheory.isRightFibration_iff_rightFibrations _).1
      (HigherToposTheory.isRightFibration_simplicialOvercategoryRelativeComparison k d p))
  rw [gap, ← simplicialOvercategoryFiberRelativeComparison_comp_restrictionFiberPullbackComparison]
  exact MorphismProperty.comp_mem _ _ _ h (MorphismProperty.of_isIso _ _)

/-- The comparison map for relative limits is a trivial fibration if and only if it induces trivial
fibrations on the fibers over all cones under `p`. -/
private theorem trivialKanFibrations_relativeComparison_iff_vertexFiberMap [InnerFibration p]
    (k : I ⟶ K) [Mono k] (d : K ⟶ X) :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison k d p) ↔
      ∀ (ζ : (Δ[0] : SSet.{u}) ⟶ X)
        (w : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategoryFiber (d ≫ p) (ζ ≫ p)),
        (MorphismProperty.monomorphisms SSet.{u}).rlp (vertexFiberMap
          (restrictionFiberSquareLeft p d ζ) (pullback.snd _ _) (gap k p d ζ)
          (pullback.lift_snd _ _ _) w) := by
  refine ⟨fun h ζ w ↦ ?_, fun h ↦ ?_⟩
  · have h' := HigherToposTheory.trivialKanFibrations_restrictionFiberSquare_gap h ζ
    rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at h'
    exact MorphismProperty.of_isPullback
      (HigherToposTheory.isPullback_vertexFiberMap _ _ _ (pullback.lift_snd _ _ _) w) h'
  · rw [HigherToposTheory.trivialKanFibrations_simplicialOvercategoryRelativeComparison_iff]
    intro ζ
    apply LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    have := HigherToposTheory.isIso_restrictionFiberPullbackComparison k p d ζ
    refine (MorphismProperty.cancel_right_of_respectsIso _ _
      (HigherToposTheory.restrictionFiberPullbackComparison k p d ζ)).1 ?_
    rw [simplicialOvercategoryFiberRelativeComparison_comp_restrictionFiberPullbackComparison]
    exact HigherToposTheory.rlp_monomorphisms_of_rightFibrations_of_rlp_vertexFiberMap
      (restrictionFiberSquareLeft p d ζ) (pullback.snd _ _) (gap k p d ζ) (pullback.lift_snd _ _ _)
      (rightFibrations_gap k d ζ) (h ζ)

/-- The restriction of cones over `d` to cones over a coproduct of points, on the fiber over a cone
`w` under `p`, is a trivial fibration if and only if the mapping spaces of `X` over the value `f` of
`w` decompose along the edges `e j`. -/
private theorem rlp_vertexFiberMap_iff [X.Quasicategory]
    {d : K ⟶ X} {k : I ⟶ K} [Mono k] {l : (Δ[0] : SSet.{u}) ⟶ K} (hl : leftAnodyneExtensions l)
    {J : Type u} {a : J → ((Δ[0] : SSet.{u}) ⟶ I)} (ha : IsColimit (Cofan.mk I a))
    {x : X _⦋0⦌} {y : J → X _⦋0⦌} (e : ∀ j, Edge x (y j)) (leg : J → ((Δ[1] : SSet.{u}) ⟶ K))
    (hs : ∀ j, stdSimplex.δ 1 ≫ leg j = l) (ht : ∀ j, stdSimplex.δ 0 ≫ leg j = a j ≫ k)
    (hx : l ≫ d = SSet.const x) (he : ∀ j, leg j ≫ d = SSet.yonedaEquiv.symm (e j).edge)
    {N : C} {R : J → C} {r : ∀ j, N ⟶ R j} (hr : ∀ j, EdgeOver p (e j) (r j))
    {ζ : (Δ[0] : SSet.{u}) ⟶ X} {z : X _⦋0⦌} (hζ : ζ = SSet.const z)
    (hx' : l ≫ d ≫ p = SSet.const (p.app _ x)) (hζ' : ζ ≫ p = SSet.const (p.app _ z)) {M : C}
    {f : M ⟶ N} (w : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategoryFiber (d ≫ p) (ζ ≫ p))
    (hw : ∀ v, EdgeOver (𝟙 (nerve C)) (rightMappingSpaceVertexEquiv _ _
      ((w ≫ overcategoryEvaluation l hx' hζ').app _ v)) f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (vertexFiberMap (restrictionFiberSquareLeft p d ζ) (pullback.snd _ _)
        (gap k p d ζ) (pullback.lift_snd _ _ _) w) ↔ IsMappingSpaceProduct p r f z x y e := by
  have ip : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  let ψ := vertexFiberMap (restrictionFiberSquareLeft p d ζ) (pullback.snd _ _)
    (gap k p d ζ) (pullback.lift_snd _ _ _) w
  have hψ : rightFibrations ψ := rightFibrations.of_isPullback
    (HigherToposTheory.isPullback_vertexFiberMap _ _ _ _ w) (rightFibrations_gap k d ζ)
  -- the values of `d` and `d ≫ p` at the vertices
  have hy (j) : a j ≫ k ≫ d = SSet.const (y j) := by
    rw [← Category.assoc, ← ht, Category.assoc, he]
    exact (e j).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hy₁ (j) : (a j ≫ k) ≫ d = SSet.const (y j) := (Category.assoc _ _ _).trans (hy j)
  have hy' (j) : (a j ≫ k) ≫ d ≫ p = SSet.const (p.app _ (y j)) := by
    rw [← Category.assoc, hy₁, SSet.const_comp]
  have he' (j) : leg j ≫ d ≫ p = SSet.yonedaEquiv.symm ((e j).map p).edge := by
    rw [← Category.assoc, he, SSet.yonedaEquiv_symm_comp]
    rfl
  have hw' (j v) : EdgeOver (𝟙 (nerve C)) (rightMappingSpaceVertexEquiv _ _
      ((w ≫ overcategoryEvaluation (a j ≫ k) (hy' j) hζ').app _ v)) (f ≫ r j) :=
    (hw v).comp (nonempty_compStruct_overcategoryEvaluation ((e j).map p) (leg j) (he' j) hζ'
      (hs j) (ht j) hx' (hy' j) (w.app _ v)).some (hr j)
  -- evaluation at `l` and at the points, on the fibers over `w`
  obtain ⟨ε₀, hε₀⟩ := exists_lift_mappingSpaceOver (p := p) (f := f)
    (pullback.fst (restrictionFiberSquareLeft p d ζ) w ≫ overcategoryEvaluation l hx hζ) (by
      have h : (pullback.fst (restrictionFiberSquareLeft p d ζ) w ≫
          overcategoryEvaluation l hx hζ) ≫ rightMappingSpaceMap p z x =
            pullback.snd _ _ ≫ w ≫ overcategoryEvaluation l hx' hζ' := by
        rw [Category.assoc, ← change_overcategoryEvaluation p (Category.id_comp _) l hx hζ hx' hζ',
          pullback.condition_assoc]
      rw [h]
      exact edgeOver_comp hw _)
  have r₀ := rlp_evaluation_fiber hζ hl hx hx' hζ' hw ε₀ hε₀
  have ε₁ (j) := exists_lift_mappingSpaceOver (p := p) (f := f ≫ r j)
    (pullback.fst (pullback.snd (restrictionFiberSquareRight k p d ζ)
      (restrictionFiberSquareBottom k p d ζ)) w ≫ pullback.fst _ _ ≫
        overcategoryEvaluation (a j) (hy j) hζ) (by
      have hy'' : a j ≫ k ≫ d ≫ p = SSet.const (p.app _ (y j)) := by rw [← hy' j, Category.assoc]
      have h : (pullback.fst (pullback.snd (restrictionFiberSquareRight k p d ζ)
          (restrictionFiberSquareBottom k p d ζ)) w ≫ pullback.fst _ _ ≫
            overcategoryEvaluation (a j) (hy j) hζ) ≫ rightMappingSpaceMap p z (y j) =
              pullback.snd _ _ ≫ w ≫ overcategoryEvaluation (a j ≫ k) (hy' j) hζ' := by
        rw [Category.assoc, Category.assoc, ← change_overcategoryEvaluation p
          (by rw [Category.id_comp, Category.assoc]) (a j) (hy j) hζ hy'' hζ',
          pullback.condition_assoc, restrict_overcategoryEvaluation, pullback.condition_assoc]
      rw [h]
      exact edgeOver_comp (hw' j) _)
  choose ε hε using ε₁
  have hε' (j) : Pi.lift ε ≫ Pi.π _ j ≫ (mappingSpaceOver p z (y j) (f ≫ r j)).ι = _ :=
    (Limits.Pi.lift_comp_π_assoc _ _ _).trans (hε j)
  have : IsIso (Pi.lift ε) := isIso_evaluation_fiber hζ ha hy hy' hζ' hw' _ hε'
  -- the two evaluations are related by postcomposition with the edges `e j`
  let φ := Pi.lift fun j ↦ mappingSpaceOverPostcompose (p := p) (f := f) z (e j) (hr j) rfl
  have hφ (j) : φ ≫ Pi.π _ j ≫ (mappingSpaceOver p z (y j) (f ≫ r j)).ι =
      (mappingSpaceOver p z x f).ι ≫ rightMappingSpacePostcompose z (e j) := by
    rw [Limits.Pi.lift_comp_π_assoc, mappingSpaceOverPostcompose_ι]
  have hom : Nonempty (SSet.Homotopy (ε₀ ≫ φ) (ψ ≫ Pi.lift ε)) := by
    refine nonempty_homotopy_pi fun j ↦ nonempty_homotopy_of_comp_ι ?_
    have h₁ : (ε₀ ≫ φ) ≫ Pi.π _ j ≫ (mappingSpaceOver p z (y j) (f ≫ r j)).ι =
        pullback.fst _ _ ≫ overcategoryEvaluation l hx hζ ≫
          rightMappingSpacePostcompose z (e j) := by
      rw [Category.assoc, hφ, reassoc_of% hε₀]
    have h₂ : (ψ ≫ Pi.lift ε) ≫ Pi.π _ j ≫ (mappingSpaceOver p z (y j) (f ≫ r j)).ι =
        pullback.fst _ _ ≫ overcategoryEvaluation (a j ≫ k) (hy₁ j) hζ := by
      rw [Category.assoc, hε', ← restrict_overcategoryEvaluation k rfl (a j) (hy j) hζ]
      simp only [ψ, gap, vertexFiberMap, pullback.lift_fst_assoc, Category.assoc]
    have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z (y j)
    rw [Category.assoc, h₁, Category.assoc, h₂,
      ← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp,
      Functor.map_comp _ _ (overcategoryEvaluation (a j ≫ k) _ _),
      (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2
        (nonempty_homotopy_overcategoryEvaluation (e j) (leg j) (he j) hζ (hs j) (ht j) hx (hy₁ j))]
  have : (∏ᶜ fun j ↦ (mappingSpaceOver p z (y j) (f ≫ r j) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have : (pullback (restrictionFiberSquareLeft p d ζ) w).KanComplex :=
    have : HomotopicalAlgebra.Fibration ε₀ := (SSet.modelCategoryQuillen.fibration_iff ε₀).2
      (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ r₀)
    HomotopicalAlgebra.isFibrant_of_fibration ε₀
  have hε₀' :=
    LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ r₀
  rw [isMappingSpaceProduct_iff hr]
  refine Iff.trans (MorphismProperty.cancel_right_of_respectsIso _ ψ (Pi.lift ε)).symm ?_
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' :=
      LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h
    rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan]
      at h' hε₀' ⊢
    rw [← (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hom,
      Functor.map_comp] at h'
    exact IsIso.of_isIso_comp_left
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map ε₀) _
  · exact HigherToposTheory.rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse
      (ψ ≫ Pi.lift ε) (MorphismProperty.comp_mem _ _ _ hψ (MorphismProperty.of_isIso _ _))
      (hasSimplicialHomotopyInverse_of_homotopy_comp hε₀' h hom)

/-- Let `d : K ⟶ X` be a diagram with a vertex `l` whose inclusion is left anodyne, and let `I` be
a simplicial subset of `K` that is a coproduct of points. Suppose that `l` is joined to these points
by edges of `K`, and that `d` sends these edges to edges `e j : x ⟶ y j` over morphisms `r j` of
`C`. The comparison map from cones over `d` to cones over the restriction of `d` to `I` relative to
`p` is a trivial fibration if and only if the mapping spaces of `X` with target `x` decompose along
the edges `e j`. -/
theorem trivialKanFibrations_relativeComparison_iff_isMappingSpaceProduct [X.Quasicategory]
    {d : K ⟶ X} {k : I ⟶ K} [Mono k] {l : (Δ[0] : SSet.{u}) ⟶ K} (hl : leftAnodyneExtensions l)
    {J : Type u} {a : J → ((Δ[0] : SSet.{u}) ⟶ I)} (ha : IsColimit (Cofan.mk I a))
    {x : X _⦋0⦌} {y : J → X _⦋0⦌} (e : ∀ j, Edge x (y j)) (leg : J → ((Δ[1] : SSet.{u}) ⟶ K))
    (hs : ∀ j, stdSimplex.δ 1 ≫ leg j = l) (ht : ∀ j, stdSimplex.δ 0 ≫ leg j = a j ≫ k)
    (hx : l ≫ d = SSet.const x) (he : ∀ j, leg j ≫ d = SSet.yonedaEquiv.symm (e j).edge)
    {N : C} {R : J → C} {r : ∀ j, N ⟶ R j} (hr : ∀ j, EdgeOver p (e j) (r j))
    (hN : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N) :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison k d p) ↔
      ∀ (z : X _⦋0⦌) (M : C) (f : M ⟶ N), p.app (op ⦋0⦌) z = ComposableArrows.mk₀ M →
        IsMappingSpaceProduct p r f z x y e := by
  have ip : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have hx' : l ≫ d ≫ p = SSet.const (p.app _ x) := by rw [← Category.assoc, hx, SSet.const_comp]
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hv (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = v₀ :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rw [trivialKanFibrations_relativeComparison_iff_vertexFiberMap]
  refine ⟨fun h z M f hM ↦ ?_, fun H ζ w ↦ ?_⟩
  · -- there is a cone `w` under `p` whose value at `l` is `f`
    have hζ' : SSet.const z ≫ p = (SSet.const (p.app _ z) : (Δ[0] : SSet.{u}) ⟶ _) :=
      SSet.const_comp _ _
    let e' : Edge (p.app _ z) (p.app _ x) := Edge.mk (ComposableArrows.mk₁ f)
      ((nerve.edgeMk f).src_eq.trans hM.symm) ((nerve.edgeMk f).tgt_eq.trans hN.symm)
    have hr₀ := rlp_overcategoryEvaluation l hl hx' hζ'
    have sq : CommSq (initial.to _) (initial.to _) (overcategoryEvaluation l hx' hζ')
        (SSet.const ((rightMappingSpaceVertexEquiv _ _).symm e') : (Δ[0] : SSet.{u}) ⟶ _) :=
      ⟨initial.hom_ext _ _⟩
    have := hr₀ (initial.to (Δ[0] : SSet.{u})) (inferInstanceAs (Mono (initial.to _)))
    refine (rlp_vertexFiberMap_iff hl ha e leg hs ht hx he hr rfl hx' hζ' sq.lift fun v ↦ ?_).1
      (h _ _)
    rw [sq.fac_right]
    have hc : (SSet.const ((rightMappingSpaceVertexEquiv _ _).symm e') : (Δ[0] : SSet.{u}) ⟶ _).app
        (op ⦋0⦌) v = (rightMappingSpaceVertexEquiv _ _).symm e' := by simp [SSet.const]
    rw [hc, Equiv.apply_symm_apply]
    rfl
  · obtain ⟨z, hζ⟩ : ∃ z, ζ = SSet.const z :=
      ⟨SSet.yonedaEquiv ζ, SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const])⟩
    have hζ' : ζ ≫ p = SSet.const (p.app _ z) := by rw [hζ, SSet.const_comp]
    obtain ⟨M, hM⟩ := nerveEquiv.symm.surjective (p.app _ z)
    obtain ⟨f, hf⟩ := exists_edgeOver (p := 𝟙 (nerve C)) (rightMappingSpaceVertexEquiv _ _
      ((w ≫ overcategoryEvaluation l hx' hζ').app _ v₀)) hM.symm hN
    exact (rlp_vertexFiberMap_iff hl ha e leg hs ht hx he hr hζ hx' hζ' w
      fun v ↦ hv v ▸ hf).2 (H z M f hM.symm)

/-- A cone over a discrete diagram is a limit relative to `p` if and only if the mapping spaces of
`X` with target the cone point decompose along the legs of the cone. -/
theorem isRelativeLimitDiagram_iff_isMappingSpaceProduct [X.Quasicategory] {J : Type u}
    {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X} {x : X _⦋0⦌} {y : J → X _⦋0⦌}
    {e : ∀ j, Edge x (y j)}
    (hc : simplicialLeftConePoint.app (nerve (Discrete J)) ≫ c = SSet.const x)
    (he : ∀ j, discreteConeLeg j ≫ c = SSet.yonedaEquiv.symm (e j).edge)
    {N : C} {R : J → C} {r : ∀ j, N ⟶ R j} (hr : ∀ j, EdgeOver p (e j) (r j))
    (hN : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N) :
    IsRelativeLimitDiagram p c ↔
      ∀ (z : X _⦋0⦌) (M : C) (f : M ⟶ N), p.app (op ⦋0⦌) z = ComposableArrows.mk₀ M →
        IsMappingSpaceProduct p r f z x y e := by
  let k := simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete J))
  have : Mono k := mono_simplicialLeftConeDiagram _
  obtain ⟨H⟩ := nonempty_isColimit_discreteVertex J
  rw [isRelativeLimitDiagram_iff]
  exact trivialKanFibrations_relativeComparison_iff_isMappingSpaceProduct (k := k)
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point _) H e
    discreteConeLeg δ_one_discreteConeLeg δ_zero_discreteConeLeg hc he hr hN

end HigherAlgebra.Quasicategory
