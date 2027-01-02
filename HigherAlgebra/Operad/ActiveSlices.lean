module

public import HigherAlgebra.Operad.ActiveJoins
public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Operad.InertEdge
public import HigherAlgebra.Operad.OperadMap
public import HigherAlgebra.Quasicategories.RelativeLinks
import HigherAlgebra.Nerve.SliceFactorizations
import HigherAlgebra.Operad.InertLiftEdges
import HigherAlgebra.Quasicategories.CocartesianReflections
import HigherAlgebra.Quasicategories.LinkCocartesianEdges
-- The private theorem `exists_inert_active_factorization` factors maps of finite pointed sets.
import all HigherAlgebra.Operad.InertActiveFactorization
-- The private theorem `commaToBase_projection` describes the projection from a relative slice.
import all HigherToposTheory.Chapter4.FiberwiseKanExtensionMaps
-- The private theorem `quasicategory_relativeLink` says that relative slices are ∞-categories.
import all HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences

/-!
# Slices of the active part

Let `i : A ⟶ B` be a map of ∞-operads and let `b` be an object of `B`. An object of the slice of `A`
over `b` is an object `a` of `A` with a map from `i a` to `b`. The inert part of this map has a
coCartesian lift in `A`, and so the slice of the active part of `A` is a reflective full
subcategory. We show that its inclusion is right anodyne.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory HigherToposTheory.PointwiseKanExtension HigherToposTheory.FiberwiseKanMap
open HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory
open HigherAlgebra.Operad.StrictConcatenation
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Operad

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {A B T : SSet.{u}} {pA : A ⟶ FinitePointed.nerve.{u}} {p : B ⟶ FinitePointed.nerve.{u}}
  {i : A ⟶ B}

/-- The object of the slice of finite pointed sets is an active map. -/
private def IsActiveVertex {σ : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    (z : (simplicialOvercategory σ) _⦋0⦌) : Prop :=
  IsActiveEdge ((simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv σ z).val)

private theorem isActiveVertex_iff (b : (Δ[0] : SSet.{u}) ⟶ B) (x : (Δ[0] : SSet.{u}) ⟶ T)
    (t : T ⟶ relativeLink i b) :
    IsActiveVertex ((commaToBase i p b).app _ (t.app _ (SSet.yonedaEquiv x))) ↔
      IsActiveEdge (coneEdge x ≫ (⋆[t, 𝟙 (Δ[0] : SSet.{u})] ≫ linkEvaluation i b) ≫ p) := by
  have e : t.app _ (SSet.yonedaEquiv x) = SSet.yonedaEquiv (x ≫ t) :=
    (SSet.yonedaEquiv_comp _ _).symm
  rw [Category.assoc, reassoc_of% coneEdge_comp x t, IsActiveVertex, vertexEquiv_commaToBase, e,
    Equiv.symm_apply_apply, coneEdge, Category.assoc]

private theorem exists_lift_active_link (hip : i ≫ p = pA)
    {g : (actSub pA : SSet.{u}) ⟶ (actSub p : SSet.{u})} (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i)
    (b : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u})) (t : T ⟶ relativeLink i (b ≫ (actSub p).ι))
    (ht : ∀ x : T _⦋0⦌, IsActiveVertex ((commaToBase i p (b ≫ (actSub p).ι)).app _ (t.app _ x))) :
    ∃ d : T ⟶ relativeLink g b, d ≫ linkPostcomp hg rfl = t := by
  let v := ⋆[t, 𝟙 (Δ[0] : SSet.{u})] ≫ linkEvaluation i (b ≫ (actSub p).ι)
  have hv₀ : simplicialJoinInl T Δ[0] ≫ v = (t ≫ linkProjection i _) ≫ i := by
    dsimp only [v]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl,
      Category.assoc]
  have hv₁ : simplicialJoinInr T Δ[0] ≫ v = b ≫ (actSub p).ι := by
    dsimp only [v]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr]
  have hv := isActiveEdge_of_coneEdge (v ≫ p) fun x ↦ (isActiveVertex_iff _ x t).1 (ht _)
  obtain ⟨v', hv'⟩ := exists_lift_actSub v hv
  obtain ⟨a', ha'⟩ := exists_lift_actSub (p := pA) (t ≫ linkProjection i _) fun e ↦ by
    have h := hv (e ≫ simplicialJoinInl _ _)
    rwa [Category.assoc, reassoc_of% hv₀, hip, ← Category.assoc t] at h
  refine ⟨linkLift v' a' ?_ ?_, link_hom_ext ?_ ?_⟩
  · rw [← cancel_mono (actSub p).ι, Category.assoc, hv', hv₀, Category.assoc a', hg,
      ← Category.assoc a', ha']
  · rw [← cancel_mono (actSub p).ι, Category.assoc, hv', hv₁]
  · rw [Category.assoc, linkPostcomp_projection, linkLift_projection_assoc, ha']
  · rw [joinMap_comp_id, Category.assoc, linkPostcomp_evaluation, linkLift_evaluation_assoc, hv']

private theorem exists_inertEdge [A.Quasicategory] (hpA : HasInertLifts pA) (x : A _⦋0⦌)
    {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f)
    (h : stdSimplex.δ 1 ≫ nerveEdge f = SSet.yonedaEquiv.symm x ≫ pA) :
    ∃ a : (Δ[1] : SSet.{u}) ⟶ A, stdSimplex.δ 1 ≫ a = SSet.yonedaEquiv.symm x ∧
      a ≫ pA = nerveEdge f ∧ IsInertEdge pA a := by
  have hx : pA.app (op ⦋0⦌) x = ComposableArrows.mk₀ M := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← h, δ_one_nerveEdge]
    exact (SSet.yonedaEquiv_symm_zero _).symm
  obtain ⟨e, he, he', he''⟩ := hpA.exists_edge hf hx
  refine ⟨e, ?_, he', ⟨M, N, f, he', hf⟩, he''⟩
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp, he, SSet.yonedaEquiv_symm_zero]

private theorem cylinder_source {X : SSet.{u}} (H : X ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = 𝟙 X)
    (z : X _⦋0⦌) : stdSimplex.δ 1 ≫ lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u})) ≫ H =
      SSet.yonedaEquiv.symm z := by
  have e : stdSimplex.δ 1 ≫ lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u})) = SSet.const z ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, ι₀_fst, CartesianMonoidalCategory.lift_fst,
        SSet.comp_const, Category.comp_id]
    · rw [Category.assoc, Category.assoc, ι₀_snd, CartesianMonoidalCategory.lift_snd,
        SSet.comp_const, Category.comp_id, stdSimplex.δ_one_eq_const]
  rw [← Category.assoc, e, Category.assoc, h₀, Category.comp_id, SSet.yonedaEquiv_symm_zero]

/-- The slice of the active part of `A` over an object of `B` is a right anodyne part of the whole
slice of `A`. -/
theorem isRightAnodyne_linkPostcomp_actSub [A.Quasicategory] [B.Quasicategory]
    (hpA : HasInertLifts pA) (hi : IsOperadMap pA p i)
    {g : (actSub pA : SSet.{u}) ⟶ (actSub p : SSet.{u})}
    (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i) (b : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u})) :
    IsRightAnodyne (linkPostcomp hg (rfl : b ≫ (actSub p).ι = _)) := by
  have hp' : InnerFibration p := (innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have := mono_linkPostcomp (actSub p).ι (actSub pA).ι hg (rfl : b ≫ (actSub p).ι = _)
  have hK := quasicategory_relativeLink i (b ≫ (actSub p).ι)
  have hπ : InnerFibration (commaToBase i p (b ≫ (actSub p).ι)) := Nerve.innerFibration_of_slice _
  obtain ⟨H, h₀, h₁, h₂⟩ := Nerve.exists_slice_deformation
    FinitePointed.inert active
    exists_inert_active_factorization
    (fun i p hi hp ↦ FinitePointed.hasUniqueLiftingProperty_of_inert_active i p hi hp)
    ((b ≫ (actSub p).ι) ≫ p)
  refine isRightAnodyne_of_cocartesian_edges IsActiveVertex _ (fun x ↦ ?_)
    (fun t ht ↦ exists_lift_active_link hi.1 hg b t ht) H h₀
    (fun z ↦ by
      obtain ⟨M, N, f, hf, h⟩ := h₂ z
      exact ⟨M, N, f, h, hf⟩) fun x ↦ ?_
  · obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.surjective x
    rw [isActiveVertex_iff]
    rw [linkPostcomp_evaluation, Category.assoc, ← Category.assoc]
    exact isActiveEdge_actSub _
  · obtain ⟨M, N, f, hf, h⟩ := h₁ ((commaToBase i p (b ≫ (actSub p).ι)).app _ x)
    let z := (commaToBase i p (b ≫ (actSub p).ι)).app _ x
    have hz : stdSimplex.δ 1 ≫ lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u})) ≫ H =
        SSet.yonedaEquiv.symm z := cylinder_source H h₀ z
    have hx : SSet.yonedaEquiv.symm x ≫ commaToBase i p (b ≫ (actSub p).ι) =
        SSet.yonedaEquiv.symm z := SSet.yonedaEquiv_symm_comp _ _
    obtain ⟨a, ha₀, ha, ha'⟩ := exists_inertEdge hpA ((linkProjection i _).app _ x) hf (by
      rw [← h, ← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 1), hz, ← hx,
        Category.assoc, commaToBase_projection hi.1, ← SSet.yonedaEquiv_symm_comp, Category.assoc])
    obtain ⟨e, he₀, he, hc⟩ := exists_cocartesian_lift_commaToBase hi.1 _
      (SSet.yonedaEquiv.symm x) (lift (SSet.const z) (𝟙 _) ≫ H) (hx.trans hz.symm) a
      (ha₀.trans (SSet.yonedaEquiv_symm_comp _ _).symm)
      (ha.trans (h.symm.trans (Category.assoc _ _ _).symm)) ha'.2 (hi.2 a ha').2
    refine ⟨e, SSet.yonedaEquiv.symm.injective (.trans ?_ he₀), he, hc⟩
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_symm_zero]

end

end HigherAlgebra.Operad
