module

public import HigherAlgebra.Quasicategories.CollagePosets
public import HigherAlgebra.Quasicategory.DiscreteCommaLimits
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Quasicategory.RelativeLimit
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Products in a collage and maps to a fixed diagram

Let `k` be a diagram on an ∞-category `X` and let `S` be a full subcategory. If `k` is given at all
other objects by limits over `S`, then a map from another diagram to `k` is determined by its
restriction to `S`. We apply this to the collage of a map `i : A ⟶ B` and the nerve of a partially
ordered set. Here the limits are products if the elements of `S` above a given element are not
comparable.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open HigherAlgebra.RelativeSlices HigherAlgebra.Nerve
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

section General

variable {C O X X' : SSet.{u}} {q : C ⟶ O} {h k : X ⟶ C}

private theorem vertexAt_eq (x : X _⦋0⦌) : vertexAt x 0 = HomotopyCategory.mk x := by
  have h₀ : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
  change HomotopyCategory.mk (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = _
  rw [h₀, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Suppose that the arrows from each object `x` outside a full subcategory `X'` to objects of `X'`
are classified by a cone `c` on `x`, and that `k` takes `c` to a limit relative to `q`. Then
restriction to `X'` is a trivial Kan fibration on the space of maps from `h` to `k`. -/
theorem trivialKanFibrations_liftHomMap_of_isRelativeLimitDiagram [X.Quasicategory]
    [O.Quasicategory] (hq : categoricalFibrations q) (w : h ≫ q = k ≫ q) (i : X' ⟶ X) [Mono i]
    (hi : IsFullOnVertices i) (H : ∀ x : X _⦋0⦌, x ∉ Set.range (i.app (op ⦋0⦌)) →
      ∃ (L : SSet.{u}) (c : simplicialLeftCone L ⟶ X) (l : L ⟶ X'),
        simplicialLeftConePoint.app _ ≫ c = SSet.const x ∧
        simplicialLeftConeDiagram.app _ ≫ c = l ≫ i ∧
        (∀ {Y : SSet.{u}} (d : simplicialLeftCone Y ⟶ X) (e : Y ⟶ X'),
          simplicialLeftConePoint.app _ ≫ d = SSet.const x →
          simplicialLeftConeDiagram.app _ ≫ d = e ≫ i →
            ∃! m : Y ⟶ L, simplicialLeftConeFunctor.map m ≫ c = d) ∧
        IsRelativeLimitDiagram q (c ≫ k))
    {y' : X' ⟶ X} (hy : i ≫ 𝟙 X = y') : trivialKanFibrations (liftHomMap w i hy) := by
  have hp : categoricalFibrations (pullback.snd q (h ≫ q)) :=
    MorphismProperty.pullback_snd _ _ hq
  have := ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hp).1
  have := ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hq).1
  have : C.Quasicategory := quasicategory_of_innerFibration q
  let T := rangeVertexProperty i
  refine trivialKanFibrations_liftHomMap_of_isFullOnVertices w i hi hy
    (trivialKanFibrations_liftHomMap_of_isPointwiseRelativeRightKanExtension hq w _
      ⟨rfl, pullback.lift_snd _ _ _, fun x ↦ ?_⟩ rfl)
  by_cases hx : x ∈ Set.range (i.app (op ⦋0⦌))
  · obtain ⟨a, rfl⟩ := hx
    refine isRelativeLimitDiagram_inducedRightCommaCone_of_included _ _ _ _ ?_
    rw [vertexAt_eq]
    exact ⟨a, rfl⟩
  · obtain ⟨L, c, l, hc, hl, huniv, hlim⟩ := H x hx
    let t := fullOnVerticesIso i hi
    have ht : t.hom ≫ (fullSubcategory X T).ι = i := fullOnVerticesIso_hom_ι _ hi
    obtain ⟨m, hm, -⟩ := exists_map_comp_rightCommaCone (T := T) c (l ≫ t.hom) hc
      (by rw [hl, Category.assoc, ht])
    obtain ⟨n, hn, -⟩ := huniv (rightCommaCone T x) (rightCommaTarget T x ≫ t.inv)
      (point_rightCommaCone T x)
      (by rw [diagram_rightCommaCone, Category.assoc, (Iso.inv_comp_eq _).2 ht.symm])
    have : IsIso m := ⟨n, (huniv c l hc hl).unique
        (by rw [Functor.map_comp, Category.assoc, hn, hm])
        (by rw [CategoryTheory.Functor.map_id, Category.id_comp]),
      rightCommaLink_hom_ext (by rw [Functor.map_comp, Category.assoc, hm, hn,
        CategoryTheory.Functor.map_id, Category.id_comp])⟩
    refine isRelativeLimitDiagram_of_isPullback (IsPullback.of_hasPullback q (h ≫ q)) ?_
    refine (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions q (j := m)
      (MorphismProperty.llp_of_isIso _ _) _).2 ?_
    have e : simplicialLeftConeFunctor.map m ≫ inducedRightCommaCone (rangeVertexProperty i)
        (liftSection q k w.symm) x ≫ pullback.fst q (h ≫ q) = c ≫ k := by
      refine Eq.trans ?_ (congrArg (· ≫ k) hm)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact congrArg (simplicialLeftConeFunctor.map m ≫ rightCommaCone T x ≫ ·)
        (pullback.lift_fst _ _ _)
    exact e.symm ▸ hlim

end General

variable {A B C O : SSet.{u}} {q : C ⟶ O} {i : A ⟶ B} {P : Type u} [PartialOrder P] {S S' : Set P}

/-- Let `S'` be obtained from `S` by adding elements `y` such that the elements of `S` above `y` are
not comparable. If `k` is given at each new element by the product of its values at the elements of
`S` above it, then the restriction of maps to `k` from `S'` to `S` is a trivial Kan fibration. -/
theorem trivialKanFibrations_liftHomMap_subsetCollageMap_of_limits [A.Quasicategory]
    [B.Quasicategory] [O.Quasicategory] (hq : categoricalFibrations q) (g : nerve P ⟶ B)
    (hS : S ⊆ S') {h k : subsetCollage i g S' ⟶ C} (w : h ≫ q = k ≫ q)
    (H : ∀ y : S', y.1 ∉ S → ∃ (J : Type u) (a : J → S), (∀ j, y.1 ≤ a j) ∧
      (∀ z : S, y.1 ≤ z → ∃ j, a j = z) ∧ (∀ j j', a j ≤ a j' → j = j') ∧
        ∀ c : simplicialLeftCone (nerve (Discrete J)) ⟶ nerve S',
          simplicialLeftConePoint.app _ ≫ c = constant _ y →
            (∀ j, discreteVertex j ≫ simplicialLeftConeDiagram.app _ ≫ c =
              constant _ (Set.inclusion hS (a j))) →
              IsRelativeLimitDiagram q (c ≫ collageInr i _ ≫ k))
    {y' : subsetCollage i g S ⟶ subsetCollage i g S'}
    (hy : subsetCollageMap i g hS ≫ 𝟙 _ = y') :
    trivialKanFibrations (liftHomMap w (subsetCollageMap i g hS) hy) := by
  have hf : IsFullOnVertices (subsetCollageMap i g hS) :=
    isFullOnVertices_collageMap _ (isFullOnVertices_subsetMap hS) _
  refine trivialKanFibrations_liftHomMap_of_isRelativeLimitDiagram hq w _ hf (fun x hx ↦ ?_) hy
  obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := collage_vertex_cases x
  · exact absurd ⟨(collageInl i _).app _ b, congrArg (fun t ↦ t.app (op ⦋0⦌) b)
      (collageInl_map (i := i) _ (subsetMap_inclusion_assoc hS g))⟩ hx
  have hyS : (b.obj 0 : S').1 ∉ S := by
    have h := mem_range_subsetCollageMap_iff i g hS (𝟙 _) b
    rw [Category.id_comp, posetNerveEval_id] at h
    exact fun hbS ↦ hx (h.2 hbS)
  have hb : constant Δ[0] (b.obj 0 : S') ≫ collageInr i _ =
      SSet.const ((collageInr i (subsetInclusion S' ≫ g)).app _ b) := by
    rw [← const_eq_constant, SSet.const_comp]
  generalize (collageInr i (subsetInclusion S' ≫ g)).app _ b = x at hb hx ⊢
  generalize (b.obj 0 : S') = y at hb hyS
  obtain ⟨J, a, hya, ha, ha', hlim⟩ := H y hyS
  let I : Set P := Set.range fun j ↦ (a j).1
  have hI : I ⊆ S := by rintro _ ⟨j, rfl⟩; exact (a j).2
  obtain ⟨c, hc₀, hc₁⟩ := exists_join_hom (constant (Δ[0] : SSet.{u}) y)
    (subsetMap (hI.trans hS)) (fun v v' ↦ by
      rw [posetNerveEval_constant, ← Category.id_comp (subsetMap _), posetNerveEval_subsetMap]
      obtain ⟨j, hj⟩ := (posetNerveEval (𝟙 (nerve I)) v').2
      exact (hya j).trans hj.le)
  refine ⟨nerve I, c ≫ collageInr i _, subsetMap hI ≫ collageInr i _,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ collageInr i _) hc₀).trans hb), ?_,
    fun {Y} d e hd he ↦ ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ collageInr i _) hc₁).trans ?_)
    rw [Category.assoc, collageInr_map, subsetMap_comp_assoc]
  · have hd' : simplicialJoinInl (Δ[0] : SSet.{u}) Y ≫ d = constant Δ[0] y ≫ collageInr i _ :=
      hd.trans hb.symm
    obtain ⟨z, rfl⟩ : ∃ z : simplicialJoin (Δ[0] : SSet.{u}) Y ⟶ nerve S', z ≫ collageInr i _ = d :=
      exists_collageInr_of_join d (SSet.yonedaEquiv (𝟙 _)) _ hd'
    have hz₀ : simplicialJoinInl (Δ[0] : SSet.{u}) Y ≫ z = constant Δ[0] y := by
      rw [← cancel_mono (collageInr i _), Category.assoc, hd']
    have hmap (m : Y ⟶ nerve I) : ⋆[𝟙 (Δ[0] : SSet.{u}), m] ≫ c ≫
        collageInr i (subsetInclusion S' ≫ g) = z ≫ collageInr i _ ↔
          m ≫ subsetMap (hI.trans hS) = simplicialJoinInr _ _ ≫ z := by
      rw [← Category.assoc, cancel_mono]
      refine ⟨fun h ↦ ?_, fun h ↦ nerve_poset_join_hom_ext ?_ ?_⟩
      · rw [← h, reassoc_of% simplicialJoinInr_naturality, hc₁]
      · rw [reassoc_of% simplicialJoinInl_naturality, Category.id_comp, hc₀, hz₀]
      · rw [reassoc_of% simplicialJoinInr_naturality, hc₁, h]
    obtain ⟨r, hr⟩ := exists_lift_subsetInclusion (S := I)
      ((simplicialJoinInr _ _ ≫ z) ≫ subsetInclusion S') fun v ↦ by
        have hS' := (mem_range_subsetCollageMap_iff i g hS _ v).1
          ⟨_, congrArg (fun t ↦ t.app (op ⦋0⦌) v) (he.symm.trans (Category.assoc _ _ _).symm)⟩
        have hle := posetNerveEval_le_of_join z (SSet.yonedaEquiv (𝟙 _)) v
        rw [hz₀, posetNerveEval_constant] at hle
        obtain ⟨j, hj⟩ := ha ⟨_, hS'⟩ hle
        rw [posetNerveEval_subsetInclusion]
        exact ⟨j, congrArg Subtype.val hj⟩
    refine ⟨r, (hmap r).2 ?_, fun m hm ↦ ?_⟩
    · rw [← cancel_mono (subsetInclusion S'), Category.assoc, subsetMap_inclusion, hr]
    · rw [← cancel_mono (subsetInclusion I), hr, ← (hmap m).1 hm, Category.assoc,
        subsetMap_inclusion]
  let F : Discrete J ⥤ I := Discrete.functor fun j ↦ ⟨_, j, rfl⟩
  have hF : IsIso (nerveMap F) := by
    have : F.Full := ⟨fun {j j'} f ↦ by
      obtain ⟨j⟩ := j
      obtain ⟨j'⟩ := j'
      obtain rfl := ha' j j' (leOfHom f)
      exact ⟨𝟙 _, Subsingleton.elim _ _⟩⟩
    have : F.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
    refine isIso_nerveMap F ⟨fun j j' h ↦ ?_, ?_⟩
    · exact Discrete.ext (ha' _ _ (congrArg Subtype.val h).le)
    · rintro ⟨_, j, rfl⟩
      exact ⟨⟨j⟩, rfl⟩
  have := ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hq).1
  have : C.Quasicategory := quasicategory_of_innerFibration q
  refine (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions q (j := nerveMap F)
    (MorphismProperty.llp_of_isIso _ _) _).2 ?_
  have hlim' := hlim (simplicialLeftConeFunctor.map (nerveMap F) ≫ c) ?_ fun j ↦ ?_
  · have e {Z : SSet.{u}} (c' : Z ⟶ _) : (c' ≫ c) ≫ collageInr i _ ≫ k =
        c' ≫ (c ≫ collageInr i (subsetInclusion S' ≫ g)) ≫ k := by simp only [Category.assoc]
    exact (e _).symm ▸ hlim'
  · exact (simplicialLeftConePoint.naturality_assoc (nerveMap F) c).symm.trans
      ((Category.id_comp _).trans hc₀)
  · refine (congrArg (discreteVertex j ≫ ·) ((simplicialLeftConeDiagram.naturality_assoc
      (nerveMap F) c).symm.trans (congrArg (nerveMap F ≫ ·) hc₁))).trans ?_
    exact (SSet.const_comp _ _).trans ((const_eq_constant _).trans (congrArg (constant _)
      (subsetMap_app_obj _ ((nerveMap F).app _ (ComposableArrows.mk₀ (Discrete.mk j))))))

end

end HigherAlgebra.Quasicategory
