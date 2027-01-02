module

public import HigherAlgebra.Operad.FreeAlgebras.ActiveFreeCones
public import HigherAlgebra.Quasicategories.CollageUniversalArrows
public import HigherToposTheory.Chapter1.MappingSpaces
import HigherAlgebra.Operad.FreeAlgebras.Freeness
import HigherAlgebra.Quasicategories.CollageExtension
import HigherAlgebra.Quasicategories.ConeHomotopies
-- The description of the map given by a vertex uses the definition of
-- `overMappingSpaceVertexEquiv`, which is not exposed.
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Free algebras and universal arrows

Let `i : A ⟶ B` and `j : B ⟶ O` be maps of ∞-operads and let `q : C ⟶ O` be a fibration of
∞-operads. Let `η` be a morphism of `A`-algebras in `C` from `F` to the restriction of a
`B`-algebra `F'`. If `η` exhibits `F'` as a free algebra on `F`, then `η` is a universal arrow for
the restriction functor from maps `B ⟶ C` over `O` to maps `A ⟶ C` over `O`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Adjunction
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv)
open HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory HigherAlgebra.RelativeSlices
open HigherAlgebra.Monoidal.RelativeTensorFunctor
open HigherAlgebra.Operad.FreeAlgebras HigherAlgebra.Operad.StrictConcatenation
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Operad

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {A B C O : SSet.{u}} {pA : A ⟶ FinitePointed.nerve.{u}}
  {p : B ⟶ FinitePointed.nerve.{u}} {i : A ⟶ B}
  {g : (actSub pA : SSet.{u}) ⟶ (actSub p : SSet.{u})}

/-- The homotopy `η` exhibits `F'` as a free algebra. For each object `b` of `B` over the one-point
set there is a family `G` of cones with point `F' b` on the restriction of `η` to the active slice
`K` of `A` over `b`. At the end it is the image under `F'` of the canonical cone `k` of the slice,
and at the start it is an operadic colimit. -/
@[expose] def ExhibitsFreeAlgebra (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) (j : B ⟶ O)
    (pA : A ⟶ FinitePointed.nerve.{u}) (p : B ⟶ FinitePointed.nerve.{u})
    (g : (actSub pA : SSet.{u}) ⟶ (actSub p : SSet.{u})) (F' : B ⟶ C) (η : A ⊗ Δ[1] ⟶ C) : Prop :=
  ∀ b : (actSub p : SSet.{u}) _⦋0⦌,
    p.app _ ((actSub p).ι.app _ b) = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      let K := pullback g (simplicialOvercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _))
      let k : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u}) :=
        ⋆[pullback.snd _ _, 𝟙 (Δ[0] : SSet.{u})] ≫
          (simplicialOvercategoryHomEquiv (SSet.const b) _ (𝟙 _)).val
      ∃ (G : simplicialJoin (K ⊗ (Δ[1] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
        (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})),
        simplicialJoinInl _ _ ≫ G = (pullback.fst _ _ ≫ (actSub pA).ι) ▷ _ ≫ η ∧
        simplicialJoinInr _ _ ≫ G = SSet.const b ≫ (actSub p).ι ≫ F' ∧
        ⋆[ι₁, 𝟙 (Δ[0] : SSet.{u})] ≫ G = k ≫ (actSub p).ι ≫ F' ∧
        G ≫ q = ⋆[fst _ _, 𝟙 (Δ[0] : SSet.{u})] ≫ k ≫ (actSub p).ι ≫ j ∧
        c ≫ (activeSubcomplex (q ≫ r)).ι = ⋆[ι₀, 𝟙 (Δ[0] : SSet.{u})] ≫ G ∧
        isOperadicColimit r q c

private theorem isOperadicColimitAt_of_exhibitsFreeAlgebra [A.Quasicategory] [B.Quasicategory]
    [C.Quasicategory] [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    [InnerFibration q] {j : B ⟶ O} (hj : j ≫ r = p)
    (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i) {F' : B ⟶ C} {η : A ⊗ Δ[1] ⟶ C}
    (hη : ExhibitsFreeAlgebra r q j pA p g F' η) {H : collage i (𝟙 B) ⊗ Δ[1] ⟶ C}
    (hH₁ : ι₁ ≫ H = collageToBase i (𝟙 B) ≫ F') (hA : collageInl i (𝟙 B) ▷ _ ≫ H = η)
    (hB : collageInr i (𝟙 B) ▷ _ ≫ H = fst B Δ[1] ≫ F')
    (hH : H ≫ q = fst (collage i (𝟙 B)) Δ[1] ≫ collageToBase i (𝟙 B) ≫ j)
    (b : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u}))
    (hb : b ≫ (actSub p).ι ≫ p = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) :
    IsOperadicColimitAt r q hg (ι₀ ≫ H) b := by
  obtain ⟨b, rfl⟩ : ∃ b₀, b = SSet.const b₀ :=
    ⟨_, (SSet.yonedaEquiv.symm_apply_apply b).symm.trans (SSet.yonedaEquiv_symm_zero _)⟩
  obtain ⟨G, c, hG₁, hG₂, hG₃, hG₄, hc, hcol⟩ := hη b (by
    rw [SSet.const_comp] at hb
    exact SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_zero _).trans
      (hb.trans (SSet.yonedaEquiv_symm_zero _).symm)))
  let e := pullbackSymmetry g (simplicialOvercategoryProjection
    (SSet.const b : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u})))
  have hk₀ : ⋆[pullback.snd g _, 𝟙 (Δ[0] : SSet.{u})] ≫
      (simplicialOvercategoryHomEquiv (SSet.const b) _ (𝟙 _)).val =
        ⋆[e.hom, 𝟙 (Δ[0] : SSet.{u})] ≫ linkEvaluation g (SSet.const b) := by
    rw [linkEvaluation_on_probe, pullbackSymmetry_hom_comp_fst,
      ← simplicialOvercategoryHomEquiv_naturality, Category.comp_id]
  rw [hk₀, Category.assoc] at hG₃ hG₄
  obtain ⟨d, hd⟩ := exists_activeFreeCone_lift (s := q ≫ r) hg (h := ι₀ ≫ H) (by
    rw [Category.assoc, reassoc_of% hH, ι₀_fst_assoc, hj]) (SSet.const b)
  have hd' : (d ≫ (activeSubcomplexIso (q ≫ r)).inv) ≫ (activeSubcomplex (q ≫ r)).ι =
      activeFreeCone hg (SSet.const b) ≫ ι₀ ≫ H := by
    rw [Category.assoc, activeSubcomplexIso_inv_ι, hd]
  refine ⟨_, hd', ?_⟩
  refine (isOperadicColimit_iff_of_isCofinal e.hom (isCofinal_of_isIso e.hom) _).1
    ((isOperadicColimit_iff_of_areHomotopic ?_).2 hcol)
  obtain ⟨x, hx⟩ : ∃ x : C _⦋0⦌, SSet.const b ≫ (actSub p).ι ≫ F' = SSet.const x :=
    ⟨_, SSet.const_comp _ _⟩
  let k := ⋆[e.hom, 𝟙 (Δ[0] : SSet.{u})] ≫ activeFreeCone hg (SSet.const b)
  have hk : k ≫ collageToBase i (𝟙 B) = ⋆[e.hom, 𝟙 _] ≫ linkEvaluation g _ ≫ (actSub p).ι := by
    rw [Category.assoc, activeFreeCone_toBase]
  have h := areHomotopic_of_cone_family (q := q) (f := k ▷ _ ≫ H) (x := x) (G := G)
    (e := ⋆[e.hom, 𝟙 _] ≫ linkEvaluation g _ ≫ (actSub p).ι ≫ j) (by
      rw [hG₁, ← hA, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        reassoc_of% simplicialJoinInl_naturality, inl_activeFreeCone, Category.assoc,
        pullbackSymmetry_hom_comp_snd_assoc, Category.assoc]) (by
      rw [← comp_whiskerRight_assoc, reassoc_of% simplicialJoinInr_naturality, Category.id_comp,
        inr_activeFreeCone, comp_whiskerRight_assoc, hB,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, hx, SSet.comp_const])
    (hG₂.trans hx) (by
      rw [ι₁_comp_assoc, hH₁, reassoc_of% hk, hG₃]) (by
      rw [Category.assoc, hH, CartesianMonoidalCategory.whiskerRight_fst_assoc, reassoc_of% hk]) hG₄
  rw [ι₀_comp_assoc, ← hc, Category.assoc, ← hd', ← Category.assoc] at h
  exact h

/-- The map over `O` of a point of the simplicial set of maps over `O`. -/
theorem vertexEquiv_sectionSpacePoint {q : C ⟶ O} {j : B ⟶ O} {h : B ⟶ C} (hh : h ≫ q = j) :
    (overMappingSpaceVertexEquiv (Over.mk j) (Over.mk q) (sectionSpacePoint q j h hh)).left =
      h := by
  change lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫
    (sectionSpaceHomEquiv q j Δ[0] (SSet.yonedaEquiv.symm (sectionSpacePoint q j h hh))).val = h
  rw [SSet.yonedaEquiv_symm_zero, sectionSpaceHomEquiv_const_sectionSpacePoint,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-- A morphism of algebras which exhibits `y` as a free algebra is a universal arrow at each
algebra, for the restriction of maps over `O` along `i`. -/
theorem isUniversalArrowAt_of_exhibitsFreeAlgebra [A.Quasicategory]
    [B.Quasicategory] [C.Quasicategory] [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}
    {q : C ⟶ O} {j : B ⟶ O} [(sectionSpace q j).Quasicategory]
    [(sectionSpace q (i ≫ j)).Quasicategory] (hpA : IsInfinityOperad pA) (hp : IsInfinityOperad p)
    (hr : IsInfinityOperad r) (hs : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q)
    (hconcat : ConcatenatesOperadicColimits r q) (hi : IsOperadMap pA p i) (hj : IsOperadMap p r j)
    (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i)
    {x : (sectionSpace q (i ≫ j)) _⦋0⦌} {y z : (sectionSpace q j) _⦋0⦌}
    (f : Edge x ((sectionSpaceRestrictTo q i rfl).app (op ⦋0⦌) y))
    (hx : IsOperadMap pA (q ≫ r)
      (overMappingSpaceVertexEquiv (Over.mk (i ≫ j)) (Over.mk q) x).left)
    (hy : IsOperadMap p (q ≫ r) (overMappingSpaceVertexEquiv (Over.mk j) (Over.mk q) y).left)
    (hz : IsOperadMap p (q ≫ r) (overMappingSpaceVertexEquiv (Over.mk j) (Over.mk q) z).left)
    (hf : ExhibitsFreeAlgebra r q j pA p g
      (overMappingSpaceVertexEquiv (Over.mk j) (Over.mk q) y).left
      (sectionSpaceHomEquiv q (i ≫ j) Δ[1] (SSet.yonedaEquiv.symm f.edge)).val) :
    IsUniversalArrowAt (sectionSpaceRestrictTo q i rfl) f z := by
  obtain ⟨F, hF, rfl⟩ := exists_sectionSpacePoint_eq x
  obtain ⟨F', hF', rfl⟩ := exists_sectionSpacePoint_eq y
  obtain ⟨F'', hF'', rfl⟩ := exists_sectionSpacePoint_eq z
  rw [vertexEquiv_sectionSpacePoint] at hx hy hz hf
  have hqc : categoricalFibrations q :=
    (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq.2
  have hqi : InnerFibration q :=
    ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hqc).1
  let η := (sectionSpaceHomEquiv q (i ≫ j) Δ[1] (SSet.yonedaEquiv.symm f.edge)).val
  have hηq : η ≫ q = fst _ _ ≫ i ≫ j :=
    (sectionSpaceHomEquiv q (i ≫ j) Δ[1] (SSet.yonedaEquiv.symm f.edge)).2
  have hη₁ : ι₁ ≫ η = i ≫ F' :=
    ι₁_sectionSpaceHomEquiv f (by rw [Category.assoc, hF'])
      (sectionSpaceRestrictTo_sectionSpacePoint i rfl hF' _ rfl)
  obtain ⟨H, hH₁, hA, hB, hH⟩ := exists_collage_homotopy (q := q) (i := i) (g := 𝟙 B)
    (collageToBase i (𝟙 B) ≫ F') η (by rw [hη₁, ← Category.assoc, collageInl_toBase])
    (by rw [hηq, ← Category.assoc (collageInl _ _), collageInl_toBase, Category.assoc, hF'])
  rw [← Category.assoc (collageInr _ _), collageInr_toBase, Category.id_comp] at hB
  rw [Category.assoc, hF'] at hH
  have hh : (ι₀ ≫ H) ≫ q = collageToBase i (𝟙 B) ≫ j := by
    rw [Category.assoc, hH, ι₀_fst_assoc]
  refine isUniversalArrowAt_sectionSpaceRestrictTo_of_collage hqc hF' hF'' f (h := ι₀ ≫ H) rfl hH₁
    hH hB hA (by rw [hh, Category.assoc, hF'']) ?_
  refine trivialKanFibrations_liftHomMap_collageInl_of_isFreeAt (p := p) (s := q ≫ r) (r := r)
    (j := j) hp.1 hs.1 hs.2.1 hr.1 hr.2.1 hq hh ?_ hz _
  refine isFreeAt_of_isOperadicColimitAt hpA hp hs hconcat hi hj.1 hg hh (fun e he ↦ ?_)
    (fun e he ↦ ?_) (isOperadicColimitAt_of_exhibitsFreeAlgebra hj.1 hg hf hH₁ hA hB hH)
  · rw [← ι₀_comp_assoc, hA, ι₀_sectionSpaceHomEquiv f hF rfl]
    exact hx.2 e he
  · rw [← ι₀_comp_assoc, hB, ι₀_fst_assoc]
    exact hy.2 e he

end HigherAlgebra.Operad
