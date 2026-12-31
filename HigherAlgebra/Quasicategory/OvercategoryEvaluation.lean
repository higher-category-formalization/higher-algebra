module

public import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
public import HigherToposTheory.Chapter2.RightMappingComparison
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter2.OvercategoryCoproducts
import LeanFormalizations.Quasicategories.LoopCospanConeFibers
-- The proof of `toSource_eq` unfolds `rightMappingSpaceOverEdgeToSource`. This definition is not
-- exposed, and its description by `coneFiberRestrictTo` is a private lemma.
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Evaluation of cones at the vertices of a diagram

Let `d : K ⟶ X` be a diagram in a simplicial set. The strict fiber over `z` of the overcategory of
`d` is the space of cones over `d` with cone point `z`. A vertex `b` of `K` with image `y` gives an
evaluation map from this space to the right mapping space from `z` to `y`.

The evaluation maps are compatible with restriction of diagrams and with maps of simplicial sets.
If `K` is the coproduct of the vertices `b`, then a cone is a family of points of the mapping
spaces. An edge of `K` from `b` to `b'` gives a triangle in `X` for every cone. In a quasicategory
the evaluation at `b'` is therefore homotopic to the evaluation at `b` followed by postcomposition
with the image of the edge.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (simplicialOvercategoryFiber simplicialOvercategoryFiberChange
  simplicialOvercategoryFiberCongr simplicialOvercategoryFiberHomEquiv
  simplicialOvercategoryFiberHomEquiv_congr_hom
  simplicialOvercategoryFiberHomEquiv_restrict simplicialOvercategoryFiberRestrict
  simplicialJoinBifunctor simplicialOvercategoryIsoShared)
open LeanFormalizations.Quasicategories (coneFiberRestrictTo leftAnodyneExtensions
  leftJoinExtensionsProjection leftJoinExtensionsRestrictTo rightMappingSpace
  rightMappingSpaceHomEquiv rightMappingSpaceMap rightMappingSpaceOverEdge
  rightMappingSpaceOverEdgeToSource rightMappingSpaceOverEdgeToTarget rightMappingSpacePostcompose
  rightMappingSpaceVertexEquiv toKanHomotopyCategory)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K K' X Y T : SSet.{u}}

/-- Evaluation of the cones over `d` with cone point `z` at a vertex `b` of the diagram with image
`y`. The cone point is given as a map `ζ` from the point that is equal to the constant map. -/
noncomputable def overcategoryEvaluation {d : K ⟶ X} {ζ : (Δ[0] : SSet.{u}) ⟶ X} {z y : X _⦋0⦌}
    (b : (Δ[0] : SSet.{u}) ⟶ K) (hb : b ≫ d = SSet.const y) (hζ : ζ = SSet.const z) :
    simplicialOvercategoryFiber d ζ ⟶ rightMappingSpace z y :=
  simplicialOvercategoryFiberRestrict b hb ζ ≫ (simplicialOvercategoryFiberCongr rfl hζ).hom ≫
    (HigherToposTheory.rightMappingSpaceIso z y).hom

variable {d : K ⟶ X} {ζ : (Δ[0] : SSet.{u}) ⟶ X} {z y : X _⦋0⦌}

/-- In terms of joins, evaluation is restriction along the vertex of the diagram. -/
theorem overcategoryEvaluation_homEquiv (b : (Δ[0] : SSet.{u}) ⟶ K) (hb : b ≫ d = SSet.const y)
    (hζ : ζ = SSet.const z) (t : T ⟶ simplicialOvercategoryFiber d ζ) :
    (rightMappingSpaceHomEquiv T z y (t ≫ overcategoryEvaluation b hb hζ)).val =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ b) ≫
        (simplicialOvercategoryFiberHomEquiv d ζ T t).val := by
  rw [overcategoryEvaluation, ← Category.assoc, ← Category.assoc,
    HigherToposTheory.rightMappingSpaceIso_probe, HigherToposTheory.rightMappingSpaceHomEquiv_val,
    simplicialOvercategoryFiberHomEquiv_congr_hom, simplicialOvercategoryFiberHomEquiv_restrict]

private theorem hom_ext_rightMappingSpace {s t : T ⟶ rightMappingSpace z y}
    (h : (rightMappingSpaceHomEquiv T z y s).val = (rightMappingSpaceHomEquiv T z y t).val) :
    s = t :=
  (rightMappingSpaceHomEquiv T z y).injective (Subtype.ext h)

/-- Evaluation after restriction of the diagram along `k` is evaluation at the image under `k`. -/
@[reassoc]
theorem restrict_overcategoryEvaluation {r : K' ⟶ X} (k : K' ⟶ K) (hk : k ≫ d = r)
    (b : (Δ[0] : SSet.{u}) ⟶ K') (hb : b ≫ r = SSet.const y) (hζ : ζ = SSet.const z) :
    simplicialOvercategoryFiberRestrict k hk ζ ≫ overcategoryEvaluation b hb hζ =
      overcategoryEvaluation (b ≫ k) (by rw [Category.assoc, hk, hb]) hζ := by
  apply hom_ext_rightMappingSpace
  rw [overcategoryEvaluation_homEquiv,
    ← Category.id_comp (simplicialOvercategoryFiberRestrict k hk ζ),
    simplicialOvercategoryFiberHomEquiv_restrict,
    ← Category.id_comp (overcategoryEvaluation (b ≫ k) _ hζ), overcategoryEvaluation_homEquiv,
    ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

/-- Evaluation is compatible with a map `q : X ⟶ Y`. -/
@[reassoc]
theorem change_overcategoryEvaluation (q : X ⟶ Y) {r : K ⟶ Y} (h : 𝟙 K ≫ d ≫ q = r)
    (b : (Δ[0] : SSet.{u}) ⟶ K) (hb : b ≫ d = SSet.const y) (hζ : ζ = SSet.const z)
    (hb' : b ≫ r = SSet.const (q.app _ y)) (hζ' : ζ ≫ q = SSet.const (q.app _ z)) :
    simplicialOvercategoryFiberChange d (𝟙 K) q h ζ ≫ overcategoryEvaluation b hb' hζ' =
      overcategoryEvaluation b hb hζ ≫ rightMappingSpaceMap q z y := by
  apply hom_ext_rightMappingSpace
  rw [overcategoryEvaluation_homEquiv,
    ← Category.id_comp (simplicialOvercategoryFiberChange d (𝟙 K) q h ζ),
    HigherToposTheory.simplicialOvercategoryFiberHomEquiv_change_id,
    LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
    ← Category.id_comp (overcategoryEvaluation b hb hζ), overcategoryEvaluation_homEquiv]
  exact (Category.assoc _ _ _).symm

/-- If the diagram is a single vertex, then evaluation at this vertex is an isomorphism. -/
theorem isIso_overcategoryEvaluation_id {d : (Δ[0] : SSet.{u}) ⟶ X} (hd : 𝟙 _ ≫ d = SSet.const y)
    (hζ : ζ = SSet.const z) : IsIso (overcategoryEvaluation (𝟙 _) hd hζ) := by
  obtain rfl : d = SSet.const y := (Category.id_comp d).symm.trans hd
  have h : simplicialOvercategoryFiberRestrict (𝟙 _) hd ζ = 𝟙 _ := by
    apply HigherToposTheory.simplicialOvercategoryFiber_hom_ext
    rw [HigherToposTheory.simplicialOvercategoryFiberHomEquiv_restrict_self, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [overcategoryEvaluation, h, Category.id_comp]
  infer_instance

/-! ### Coproducts of points -/

section Coproduct

variable {J : Type u} {a : J → ((Δ[0] : SSet.{u}) ⟶ K)} (ha : IsColimit (Cofan.mk K a))
  {w : J → X _⦋0⦌} (hw : ∀ j, a j ≫ d = SSet.const (w j)) (hζ : ζ = SSet.const z)

include ha in
/-- If the diagram is a coproduct of points, then a map to the space of cones is determined by its
evaluations. -/
theorem overcategoryEvaluation_hom_ext {s t : T ⟶ simplicialOvercategoryFiber d ζ}
    (h : ∀ j, s ≫ overcategoryEvaluation (a j) (hw j) hζ =
      t ≫ overcategoryEvaluation (a j) (hw j) hζ) : s = t := by
  refine Fan.IsLimit.hom_ext (HigherToposTheory.isLimit_simplicialOvercategoryFiberRestrictionFan a
    ha d _ hw ζ) _ _ fun j ↦ ?_
  change s ≫ simplicialOvercategoryFiberRestrict (a j) (hw j) ζ =
    t ≫ simplicialOvercategoryFiberRestrict (a j) (hw j) ζ
  simpa only [overcategoryEvaluation, ← Category.assoc, cancel_mono] using h j

include ha in
/-- If the diagram is a coproduct of points, then every family of maps to the mapping spaces comes
from a map to the space of cones. -/
theorem exists_overcategoryEvaluation_eq (s : ∀ j, T ⟶ rightMappingSpace z (w j)) :
    ∃ t : T ⟶ simplicialOvercategoryFiber d ζ,
      ∀ j, t ≫ overcategoryEvaluation (a j) (hw j) hζ = s j := by
  let H := HigherToposTheory.isLimit_simplicialOvercategoryFiberRestrictionFan a ha d _ hw ζ
  let i (j : J) := simplicialOvercategoryFiberCongr
    (rfl : (SSet.const (w j) : (Δ[0] : SSet.{u}) ⟶ X) = _) hζ ≪≫
      HigherToposTheory.rightMappingSpaceIso z (w j)
  refine ⟨Fan.IsLimit.lift H fun j ↦ s j ≫ (i j).inv, fun j ↦ ?_⟩
  change _ ≫ _ ≫ (i j).hom = _
  rw [← Category.assoc, ← Iso.eq_comp_inv]
  exact Fan.IsLimit.fac H _ j

end Coproduct

/-! ### Edges of the diagram -/

/-- The comparison of the two descriptions of the space of cones. -/
private noncomputable def fiberToShared (d : K ⟶ X) (z : X _⦋0⦌) :
    simplicialOvercategoryFiber d (SSet.const z) ⟶
      pullback (leftJoinExtensionsProjection d) (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X) :=
  pullback.lift (pullback.fst _ _ ≫ (simplicialOvercategoryIsoShared d).hom) (pullback.snd _ _) (by
    rw [Category.assoc, HigherToposTheory.simplicialOvercategoryIsoShared_projection,
      pullback.condition])

private theorem fiberToShared_restrict {r : K' ⟶ X} (k : K' ⟶ K) (h : k ≫ d = r) (z : X _⦋0⦌) :
    fiberToShared d z ≫ coneFiberRestrictTo k h z =
      simplicialOvercategoryFiberRestrict k h (SSet.const z) ≫ fiberToShared r z := by
  subst h
  apply pullback.hom_ext
  · rw [Category.assoc, LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst, fiberToShared,
      pullback.lift_fst_assoc, Category.assoc, Category.assoc, fiberToShared, pullback.lift_fst,
      HigherToposTheory.simplicialOvercategoryFiberRestrict_fst_assoc,
      HigherToposTheory.simplicialOvercategoryRestrict_isoShared]
    simp [leftJoinExtensionsRestrictTo]
  · rw [Category.assoc, LeanFormalizations.Quasicategories.coneFiberRestrictTo_snd, fiberToShared,
      pullback.lift_snd, Category.assoc, fiberToShared, pullback.lift_snd,
      HigherToposTheory.simplicialOvercategoryFiberRestrict_snd]

private theorem fiberToShared_const (z y : X _⦋0⦌) :
    fiberToShared (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) z =
      (HigherToposTheory.rightMappingSpaceIso z y).hom := by
  apply hom_ext_rightMappingSpace
  conv_rhs => rw [← Category.id_comp (HigherToposTheory.rightMappingSpaceIso z y).hom,
    HigherToposTheory.rightMappingSpaceIso_probe, HigherToposTheory.rightMappingSpaceHomEquiv_val,
    HigherToposTheory.simplicialOvercategoryFiberHomEquiv_val, Category.id_comp,
    ← HigherToposTheory.simplicialOvercategoryIsoShared_homEquiv]
  exact congrArg (fun m ↦ (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
    (Δ[0] : SSet.{u})).homEquiv _ (Under.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))).symm m).right)
    (pullback.lift_fst _ _ _)

/-- The evaluation in terms of the other description of the space of cones. -/
private theorem overcategoryEvaluation_eq (b : (Δ[0] : SSet.{u}) ⟶ K) (hb : b ≫ d = SSet.const y) :
    overcategoryEvaluation b hb (rfl : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X) = _) =
      fiberToShared d z ≫ coneFiberRestrictTo b hb z := by
  rw [fiberToShared_restrict, fiberToShared_const, overcategoryEvaluation]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

private theorem toSource_eq {x y : X _⦋0⦌} (e : Edge x y) (z : X _⦋0⦌) :
    rightMappingSpaceOverEdgeToSource z e =
      coneFiberRestrictTo (stdSimplex.δ (1 : Fin 2))
        (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x)) z := by
  unfold rightMappingSpaceOverEdgeToSource LeanFormalizations.Quasicategories.restrictOverVertex
  apply pullback.hom_ext
  · rw [LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst]
    exact pullback.lift_fst _ _ _
  · rw [LeanFormalizations.Quasicategories.coneFiberRestrictTo_snd]
    exact pullback.lift_snd _ _ _

section Edge

variable {x y : X _⦋0⦌} (e : Edge x y) (l : (Δ[1] : SSet.{u}) ⟶ K)
  (hl : l ≫ d = SSet.yonedaEquiv.symm e.edge) (hζ : ζ = SSet.const z)
  {b b' : (Δ[0] : SSet.{u}) ⟶ K} (hb : stdSimplex.δ 1 ≫ l = b) (hb' : stdSimplex.δ 0 ≫ l = b')
  (h : b ≫ d = SSet.const x) (h' : b' ≫ d = SSet.const y)

include hl hb hb'

/-- The evaluations at the ends of an edge factor through the mapping space over the image of the
edge. -/
private theorem exists_edge_evaluation :
    ∃ E : simplicialOvercategoryFiber d ζ ⟶ rightMappingSpaceOverEdge z e,
      E ≫ rightMappingSpaceOverEdgeToSource z e = overcategoryEvaluation b h hζ ∧
        E ≫ rightMappingSpaceOverEdgeToTarget z e = overcategoryEvaluation b' h' hζ := by
  subst hζ hb hb'
  refine ⟨simplicialOvercategoryFiberRestrict l hl _ ≫ fiberToShared _ z, ?_, ?_⟩
  · rw [← restrict_overcategoryEvaluation l hl, overcategoryEvaluation_eq, toSource_eq]
    exact Category.assoc _ _ _
  · rw [← restrict_overcategoryEvaluation l hl, overcategoryEvaluation_eq,
      LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    exact Category.assoc _ _ _

/-- A cone gives a triangle for every edge of the diagram. -/
theorem nonempty_compStruct_overcategoryEvaluation (s : (simplicialOvercategoryFiber d ζ) _⦋0⦌) :
    Nonempty (Edge.CompStruct
      (rightMappingSpaceVertexEquiv z x ((overcategoryEvaluation b h hζ).app _ s)) e
      (rightMappingSpaceVertexEquiv z y ((overcategoryEvaluation b' h' hζ).app _ s))) := by
  obtain ⟨E, h₁, h₂⟩ := exists_edge_evaluation e l hl hζ hb hb' h h'
  rw [← h₁, ← h₂]
  exact ⟨LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeTriangle z e _⟩

/-- In a quasicategory, the evaluation at the target of an edge of the diagram is homotopic to the
evaluation at the source followed by postcomposition with the image of the edge. -/
theorem nonempty_homotopy_overcategoryEvaluation [X.Quasicategory] :
    Nonempty (SSet.Homotopy (overcategoryEvaluation b' h' hζ)
      (overcategoryEvaluation b h hζ ≫ rightMappingSpacePostcompose z e)) := by
  obtain ⟨E, h₁, h₂⟩ := exists_edge_evaluation e l hl hζ hb hb' h h'
  have (w : X _⦋0⦌) : (rightMappingSpace z w).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z w
  have : (rightMappingSpaceOverEdge z e).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge_kanComplex z e
  rw [← h₁, ← h₂, ← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy,
    rightMappingSpacePostcompose]
  have : IsIso (toKanHomotopyCategory.map (rightMappingSpaceOverEdgeToSource z e)) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (LeanFormalizations.Quasicategories.rlp_rightMappingSpaceOverEdgeToSource z e))
  have h₃ := congrArg toKanHomotopyCategory.map
    (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection_comp z e)
  rw [Functor.map_comp, CategoryTheory.Functor.map_id, ← IsIso.eq_comp_inv, Category.id_comp] at h₃
  simp only [Functor.map_comp, Category.assoc]
  rw [h₃, IsIso.hom_inv_id_assoc]

end Edge

/-- In a quasicategory, evaluation at a vertex whose inclusion is left anodyne has the right lifting
property against all monomorphisms. -/
theorem rlp_overcategoryEvaluation [X.Quasicategory] (b : (Δ[0] : SSet.{u}) ⟶ K)
    (hl : leftAnodyneExtensions b) (hb : b ≫ d = SSet.const y) (hζ : ζ = SSet.const z) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (overcategoryEvaluation b hb hζ) := by
  subst hζ
  refine MorphismProperty.comp_mem _ _ _ ?_ (MorphismProperty.of_isIso _ _)
  rw [← HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms]
  revert hb
  generalize (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) = r
  rintro rfl
  exact HigherToposTheory.trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
    b hl d _

end HigherAlgebra.Quasicategory
