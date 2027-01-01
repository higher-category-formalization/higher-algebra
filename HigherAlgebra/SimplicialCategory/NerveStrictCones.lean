module

public import HigherAlgebra.SimplicialSet.OvercategorySimplices
public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import HigherToposTheory.Chapter3.RelativeNerveFiberEquivalence
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
-- The presentation of the thickened ordinal as a correspondence and the computation of the
-- first mixed Hom of a right mapping simplex are private.
import all HigherToposTheory.Chapter3.RelativeNerveUnstraightening
import all HigherToposTheory.Chapter3.RelativeNerveFiberEquivalence

/-!
# Cones in the nerve of a simplicial category

Let `C` be a simplicial category. A chain `c` of `n` composable morphisms of `C` and an `n`-simplex
`σ` of the mapping space from the last object of `c` to an object `y` determine an `(n + 1)`-simplex
`strictCone c σ` of the nerve of `C`. The face opposite to its last vertex is the chain `c`, and its
last vertex is `y`. On the path from a vertex `i` of the chain to the last vertex, the simplex `σ`
is evaluated at the largest vertex of the chain on the path, and then composed with the morphisms of
the chain.

For a constant chain at `x`, this gives a map from the mapping space of `C` to the fiber at `x` of
the overcategory of `y`. We show that such a map is a weak homotopy equivalence if the mapping space
is a Kan complex. The proof identifies it with the map that comes from the projection of the
realization of a simplicial set by right mapping spaces.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory hiding rightMappingSpace simplicialJoinStdIso simplicialJoinBifunctor
open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.MixedPathQuotient (pt tip chain toQuotient)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open HigherToposTheory.SimplicialPresheaf.Correspondence (asSCat old apex inclusion)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherAlgebra.SimplicialCategory

noncomputable section

variable {C : Type u} [SmallCategory C] [SimplicialCategory C]

private abbrev bundled (C : Type u) [SmallCategory C] [SimplicialCategory C] :
    SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} C

private abbrev coneChain {n : ℕ} (c : ComposableArrows C n) :
    cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ bundled C :=
  (ordinaryChainSimplex c : EnrichedFunctor SSet.{u} (SimplicialThickening _) C)

private abbrev represented (y : C) : SimplicialPresheaf (bundled C) :=
  enrichedHomPresheaf (𝟙 (bundled C)) y

private def mixed {n : ℕ} (c : ComposableArrows C n) {y : C}
    (σ : (Δ[n] : SSet.{u}) ⟶ (c.obj (Fin.last n) ⟶[SSet.{u}] y)) (i : Fin (n + 1)) :
    (pt.{u} i ⟶[SSet.{u}] tip n) ⟶ (c.obj i ⟶[SSet.{u}] y) :=
  chain i ≫ subdivisionLastVertex.app ⦋n⦌ ≫ σ ≫
    eHomWhiskerRight SSet.{u} (c.map (homOfLE (Fin.le_last i))) y

private theorem whiskerRight_comp_of_eq {X X' Z T R : SSet.{u}} (e : X ⟶ X') (p : X' ⊗ Z ⟶ T)
    (k : T ⟶ R) (q : Z ⟶ R) (h : p ≫ k = snd _ _ ≫ q) :
    (e ▷ Z ≫ p) ≫ k = snd _ _ ≫ q := by
  rw [Category.assoc, h, whiskerRight_snd_assoc]

private theorem comp_eq_of_eq {V : Type*} [Category* V] {X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : V}
    (p : X₁ ⟶ X₂) (a : X₂ ⟶ X₃) (l : X₃ ⟶ X₄) (a' : X₁ ⟶ X₅) (g : X₅ ⟶ X₃) (g' : X₆ ⟶ X₄)
    {l' : X₅ ⟶ X₆} (s : X₄ ⟶ X₇) (w₁ : X₇ ⟶ X₈) {X₉ : V} (w₂ : X₈ ⟶ X₉)
    (h : p ≫ a = a' ≫ g) (h' : g ≫ l = l' ≫ g') :
    p ≫ a ≫ l ≫ s ≫ w₁ ≫ w₂ = a' ≫ l' ≫ (g' ≫ s ≫ w₁) ≫ w₂ := by
  simp only [Category.assoc]
  rw [reassoc_of% h, reassoc_of% h']

private theorem precomp_lastVertex {n : ℕ} (j i : Fin (n + 1)) :
    eComp SSet.{u} (pt.{u} j) (pt i) (tip n) ≫ chain j ≫ subdivisionLastVertex.app ⦋n⦌ =
      snd _ _ ≫ chain i ≫ subdivisionLastVertex.app ⦋n⦌ := by
  have h := congrArg (· ≫ subdivisionQuotientProjection.app ⦋n⦌)
    (MixedPathQuotient.precomp_map.{u} j i)
  simpa only [toQuotient, Category.assoc, ← NatTrans.comp_app,
    subdivisionCollapseQuotientMap_projection] using h

private def coneMixed {n : ℕ} (c : ComposableArrows C n) {y : C}
    (σ : (Δ[n] : SSet.{u}) ⟶ (c.obj (Fin.last n) ⟶[SSet.{u}] y))
    (i : cosimplicialThickening.{u}.obj ⦋n⦌) :
    (conePresheaf n).value i ⟶ (represented y).value ((coneChain c).obj i) :=
  mixed c σ i.as.down

private theorem whiskerRight_eq {x x' : C} (f : x ⟶ x') (y : C) (X : SSet.{u}) :
    ((toUnit X ≫ eHomEquiv SSet.{u} f) ▷ (x' ⟶[SSet.{u}] y)) ≫ eComp SSet.{u} x x' y =
      snd _ _ ≫ eHomWhiskerRight SSet.{u} f y := by
  rw [comp_whiskerRight, Category.assoc, eHomWhiskerRight]
  have h : toUnit X ▷ (x' ⟶[SSet.{u}] y) = snd _ _ ≫ (λ_ _).inv := by
    ext <;> simp
  rw [h, Category.assoc]

private theorem mixed_action {n : ℕ} (c : ComposableArrows C n) {y : C}
    (σ : (Δ[n] : SSet.{u}) ⟶ (c.obj (Fin.last n) ⟶[SSet.{u}] y))
    (i j : cosimplicialThickening.{u}.obj ⦋n⦌) :
    (conePresheaf n).action i j ≫ coneMixed c σ i =
      ((coneChain c).map i j ⊗ₘ coneMixed c σ j) ≫
        (represented y).action ((coneChain c).obj i) ((coneChain c).obj j) := by
  rcases i with ⟨⟨i⟩⟩
  rcases j with ⟨⟨j⟩⟩
  let uᵢ : cosimplicialThickening.{u}.obj ⦋n⦌ := ⟨⟨i⟩⟩
  let uⱼ : cosimplicialThickening.{u}.obj ⦋n⦌ := ⟨⟨j⟩⟩
  erw [enrichedHomPresheaf_action (relativeConeOldInclusion n) (tip n) uᵢ uⱼ,
    enrichedHomPresheaf_action (𝟙 (bundled C)) y]
  let e := (relativeConeOldInclusion.{u} n).map uᵢ uⱼ
  let a : (uᵢ ⟶[SSet.{u}] uⱼ) ⟶ (c.obj i ⟶[SSet.{u}] c.obj j) := (coneChain c).map uᵢ uⱼ
  change (e ▷ _ ≫ eComp SSet.{u} (pt.{u} i) (pt j) (tip n)) ≫ mixed c σ i =
    (a ⊗ₘ mixed c σ j) ≫ 𝟙 _ ▷ _ ≫ eComp SSet.{u} (c.obj i) (c.obj j) y
  by_cases h : i ≤ j
  · have ha : a = toUnit _ ≫ eHomEquiv SSet.{u} (c.map (homOfLE h)) :=
      ordinaryChainSimplex_map c uᵢ uⱼ h
    have h₁ := precomp_lastVertex.{u} i j
    have h₂ : c.map (homOfLE (Fin.le_last i)) =
        c.map (homOfLE h) ≫ c.map (homOfLE (Fin.le_last j)) := by
      rw [← c.map_comp]; rfl
    rw [id_whiskerRight, Category.id_comp, tensorHom_def', Category.assoc, ha, whiskerRight_eq,
      whiskerLeft_snd_assoc]
    rw [mixed, mixed, h₂, eHomWhiskerRight_comp]
    let r := σ ≫ eHomWhiskerRight SSet.{u} (c.map (homOfLE (Fin.le_last j))) y ≫
      eHomWhiskerRight SSet.{u} (c.map (homOfLE h)) y
    have h₃ := congrArg (· ≫ r) h₁
    simp only [Category.assoc] at h₃
    have h₄ := whiskerRight_comp_of_eq e (eComp SSet.{u} (pt.{u} i) (pt j) (tip n)) _ _ h₃
    simpa only [Category.assoc] using h₄
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g⟩
    exact absurd (SimplicialThickening.Path.le
      (show SimplicialThickening.Path (ULift.up i : ULift.{u} (Fin (n + 1))) (ULift.up j) from
        f.obj 0)) h

/-- The simplicial functor on the thickened ordinal. -/
private def coneFunctor {n : ℕ} (c : ComposableArrows C n) {y : C}
    (σ : (Δ[n] : SSet.{u}) ⟶ (c.obj (Fin.last n) ⟶[SSet.{u}] y)) :
    cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ bundled C :=
  (coneModelIso n).inv ≫ correspondenceMapAlong (coneChain c) (coneMixed c σ) (mixed_action c σ) ≫
    enrichedHomPresheafEvaluation (𝟙 (bundled C)) y

variable {n : ℕ} (c : ComposableArrows C n) {y : C}
  (σ : (Δ[n] : SSet.{u}) ⟶ (c.obj (Fin.last n) ⟶[SSet.{u}] y))

private theorem coneFunctor_old :
    relativeConeOldInclusion.{u} n ≫ coneFunctor c σ = coneChain c := by
  rw [coneFunctor, ← Category.assoc, oldIncl_coneModelIso_inv, ← Category.assoc,
    correspondenceMapAlong_inclusion, Category.assoc]
  exact (congrArg (coneChain c ≫ ·)
    (enrichedHomPresheafEvaluation_inclusion (𝟙 (bundled C)) y)).trans (Category.comp_id _)

private theorem coneFunctor_tip : (coneFunctor c σ).obj (tip n) = y := by
  change (correspondenceMapAlong (coneChain c) (coneMixed c σ) (mixed_action c σ) ≫
    enrichedHomPresheafEvaluation (𝟙 (bundled C)) y).obj ((coneModelIso n).inv.obj (tip n)) = _
  rw [coneModelIso_inv_tip]
  rfl

private theorem coneFunctor_pt (i : Fin (n + 1)) : (coneFunctor c σ).obj (pt i) = c.obj i :=
  congrArg (fun G : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ bundled C ↦ G.obj ⟨⟨i⟩⟩)
    (coneFunctor_old c σ)

private theorem coneFunctor_mixed (i : Fin (n + 1)) :
    homMap (coneFunctor c σ) (coneFunctor_pt c σ i) (coneFunctor_tip c σ) = mixed c σ i := by
  let P := conePresheaf.{u} n
  let a : cosimplicialThickening.{u}.obj ⦋n⦌ := ⟨⟨i⟩⟩
  let g := correspondenceMapAlong (coneChain c) (coneMixed c σ) (mixed_action c σ) ≫
    enrichedHomPresheafEvaluation (𝟙 (bundled C)) y
  have h : coneModelEvaluation n ≫ coneFunctor c σ = g := by
    change (coneModelIso n).hom ≫ (coneModelIso n).inv ≫ g = g
    exact Iso.hom_inv_id_assoc _ _
  have w := homMap_comp (F := coneModelEvaluation n) (G := coneFunctor c σ) (H := g)
    h (a := old P a) (b := apex P) rfl rfl (coneFunctor_pt c σ i)
      (coneFunctor_tip c σ) rfl rfl
  change 𝟙 _ ≫ _ = (mixed c σ i ≫ 𝟙 _) ≫ 𝟙 _ at w
  exact ((Category.id_comp _).symm.trans w).trans
    ((Category.comp_id _).trans (Category.comp_id _))

private theorem ordinaryChain_restrict {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    cosimplicialThickening.{u}.map α ≫ coneChain c =
      coneChain (c.whiskerLeft α.toOrderHom.monotone.functor) :=
  ((ordinaryToSimplicialNerve C).naturality_apply α.op c).symm

/-- The simplicial functors are compatible with monotone maps. -/
private theorem thickeningMap_coneFunctor {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    MixedPathQuotient.thickeningMap.{u} α ≫ coneFunctor c σ =
      coneFunctor (c.whiskerLeft α.toOrderHom.monotone.functor) (stdSimplex.map α ≫ σ ≫
        eHomWhiskerRight SSet.{u}
          (c.map (homOfLE (Fin.le_last (α.toOrderHom (Fin.last m))))) y) := by
  let d := c.whiskerLeft α.toOrderHom.monotone.functor
  let τ : (Δ[m] : SSet.{u}) ⟶ (d.obj (Fin.last m) ⟶[SSet.{u}] y) := stdSimplex.map α ≫ σ ≫
    eHomWhiskerRight SSet.{u} (c.map (homOfLE (Fin.le_last (α.toOrderHom (Fin.last m))))) y
  let T : cosimplicialThickening.{u}.obj ⦋m + 1⦌ ⟶ cosimplicialThickening.{u}.obj ⦋n + 1⦌ :=
    MixedPathQuotient.thickeningMap α
  have h₀ : relativeConeOldInclusion m ≫ (T ≫ coneFunctor c σ) =
      relativeConeOldInclusion m ≫ coneFunctor d τ := by
    rw [coneFunctor_old, ← ordinaryChain_restrict, ← coneFunctor_old c σ, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ coneFunctor c σ) (oldIncl_thickeningMap α)
  have h₁ : (T ≫ coneFunctor c σ).obj (tip m) = (coneFunctor d τ).obj (tip m) :=
    (congrArg (coneFunctor c σ).obj (MixedPathQuotient.thickeningMap_tip α)).trans
      ((coneFunctor_tip c σ).trans (coneFunctor_tip d τ).symm)
  apply coneOrdinal_hom_ext h₀ h₁
  intro i
  apply homMap_cancel_transport _ h₁ (coneFunctor_pt d τ i) (coneFunctor_tip d τ)
  have h := homMap_comp (F := T) (G := coneFunctor c σ)
    (H := T ≫ coneFunctor c σ) rfl (MixedPathQuotient.thickeningMap_pt α i)
    (MixedPathQuotient.thickeningMap_tip α)
    (coneFunctor_pt c σ (α.toOrderHom i)) (coneFunctor_tip c σ)
    ((congrArg (coneFunctor c σ).obj (MixedPathQuotient.thickeningMap_pt α i)).trans
      (coneFunctor_pt c σ (α.toOrderHom i)))
    ((congrArg (coneFunctor c σ).obj (MixedPathQuotient.thickeningMap_tip α)).trans
      (coneFunctor_tip c σ))
  refine h.symm.trans (Eq.trans ?_ (coneFunctor_mixed d τ i).symm)
  rw [coneFunctor_mixed]
  change MixedPathQuotient.pathMap α i ≫ mixed c σ (α.toOrderHom i) = _
  let w₁ := eHomWhiskerRight SSet.{u}
    (c.map (homOfLE (Fin.le_last (α.toOrderHom (Fin.last m))))) y
  let w₂ := eHomWhiskerRight SSet.{u} (d.map (homOfLE (Fin.le_last i))) y
  have h₂ : eHomWhiskerRight SSet.{u} (c.map (homOfLE (Fin.le_last (α.toOrderHom i)))) y =
      w₁ ≫ w₂ :=
    (congrArg (fun f ↦ eHomWhiskerRight SSet.{u} f y)
      ((congrArg c.map (Subsingleton.elim _ _)).trans (c.map_comp
        (homOfLE (α.toOrderHom.monotone (Fin.le_last i)))
          (homOfLE (Fin.le_last (α.toOrderHom (Fin.last m))))))).trans
      (eHomWhiskerRight_comp SSet.{u} _ _ _)
  have h₃ := MixedPathQuotient.chain_naturality.{u} α i
  have h₄ := subdivisionLastVertex.{u}.naturality α
  rw [mixed, h₂]
  exact comp_eq_of_eq _ _ _ _ _ _ σ w₁ w₂ h₃ h₄

private theorem stdSimplex_map_yonedaEquiv_symm {A B : SSet.{u}} {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : A _⦋n⦌) (w : A ⟶ B) : stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ ≫ w =
      SSet.yonedaEquiv.symm (w.app (op ⦋m⦌) (A.map α.op σ)) := by
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality]
  simp only [Equiv.apply_symm_apply]

/-- The simplex of the nerve that belongs to a chain `c` of `C` and a simplex `σ` of the mapping
space from the last object of `c` to `y`. -/
def strictCone {n : ℕ} (c : ComposableArrows C n) {y : C}
    (σ : (c.obj (Fin.last n) ⟶[SSet.{u}] y) _⦋n⦌) : (SimplicialNerve C) _⦋n + 1⦌ :=
  coneFunctor c (SSet.yonedaEquiv.symm σ)

/-- A monotone map acts on the chain and on the simplex of the mapping space. -/
theorem strictCone_map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ComposableArrows C n) {y : C}
    (σ : (c.obj (Fin.last n) ⟶[SSet.{u}] y) _⦋n⦌) :
    (SimplicialNerve C).map
        (SimplexCategory.mkHom (RightMappingSpace.extendLast α.toOrderHom)).op (strictCone c σ) =
      strictCone (c.whiskerLeft α.toOrderHom.monotone.functor)
        ((eHomWhiskerRight SSet.{u}
          (c.map (homOfLE (Fin.le_last (α.toOrderHom (Fin.last m))))) y).app (op ⦋m⦌)
            ((c.obj (Fin.last n) ⟶[SSet.{u}] y).map α.op σ)) := by
  have h : SimplexCategory.mkHom (RightMappingSpace.extendLast α.toOrderHom) =
      MixedPathQuotient.coneMap α := by
    ext i : 3
    induction i using Fin.lastCases with
    | last =>
      exact (RightMappingSpace.extendLast_last _).trans (MixedPathQuotient.coneMap_last α).symm
    | cast i =>
      exact (RightMappingSpace.extendLast_castSucc _ i).trans
        (MixedPathQuotient.coneMap_castSucc α i).symm
  rw [h]
  refine (thickeningMap_coneFunctor c (SSet.yonedaEquiv.symm σ) α).trans ?_
  refine congrArg (coneFunctor (c.whiskerLeft α.toOrderHom.monotone.functor)) ?_
  exact stdSimplex_map_yonedaEquiv_symm α σ _

/-- The face opposite to the last vertex is the chain. -/
theorem δ_last_strictCone {n : ℕ} (c : ComposableArrows C n) {y : C}
    (σ : (c.obj (Fin.last n) ⟶[SSet.{u}] y) _⦋n⦌) :
    (SimplicialNerve C).δ (Fin.last (n + 1)) (strictCone c σ) =
      (ordinaryToSimplicialNerve C).app (op ⦋n⦌) c := by
  have h : SimplexCategory.δ (Fin.last (n + 1)) = AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌ := by
    ext i : 3
    rw [AugmentedSimplexCategory.inl'_eval]
    exact Fin.succAbove_last_apply i
  change (SimplicialNerve C).map (SimplexCategory.δ (Fin.last (n + 1))).op _ = _
  rw [h]
  exact (congrArg (· ≫ coneFunctor c (SSet.yonedaEquiv.symm σ)) (oldIncl_eq n)).symm.trans
    (coneFunctor_old c _)

/-- The vertex of the nerve at an object. -/
abbrev nerveVertex (y : C) : (SimplicialNerve C) _⦋0⦌ :=
  (ordinaryToSimplicialNerve C).app (op ⦋0⦌) (nerveEquiv.symm y)

/-- The object of the vertex of the nerve at `y` is `y`. -/
theorem coherentNerveVertexEquiv_nerveVertex (y : C) :
    coherentNerveVertexEquiv (EnrichedCat.of SSet.{u} C) (nerveVertex (C := C) y) = y :=
  coherentNerveVertexEquiv_eval _

/-- The last vertex is `y`. -/
theorem last_strictCone {n : ℕ} (c : ComposableArrows C n) {y : C}
    (σ : (c.obj (Fin.last n) ⟶[SSet.{u}] y) _⦋n⦌) :
    (SimplicialNerve C).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op
      (strictCone c σ) = nerveVertex y := by
  apply (coherentNerveVertexEquiv (EnrichedCat.of SSet.{u} C)).injective
  rw [coherentNerveVertexEquiv_nerveVertex]
  exact (coherentNerveVertexEquiv_eval _).trans (coneFunctor_tip c _)

section Fiber

/-- The simplex of `D` that belongs to a simplex of a right mapping space is the one that belongs to
its image in the overcategory. -/
private theorem toSimplex_eq_overcategory {D : SSet.{u}} {x y : D _⦋0⦌} {n : ℕ}
    (s : (rightMappingSpace x y) _⦋n⦌) : RightMappingSpace.toSimplex s =
      Overcategory.toSimplex ((pullback.fst (leftJoinExtensionsProjection
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) (SSet.const x)).app (op ⦋n⦌) s) := by
  let p : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const y)
  let adj := simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})
  let r := pullback.fst (leftJoinExtensionsProjection
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)
  let g : Δ[n] ⟶ leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) :=
    SSet.yonedaEquiv.symm s ≫ r
  let a := (adj.homEquiv Δ[n] p).symm g
  have h := simplicialJoinUnderRight_homEquiv_app_right a (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 Δ[n]))
  have h₁ : adj.homEquiv Δ[n] p a = g := Equiv.apply_symm_apply _ _
  have h₂ : g.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 Δ[n])) = r.app (op ⦋n⦌) s := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    exact (SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm s) r).trans
      (congrArg (r.app (op ⦋n⦌)) (Equiv.apply_symm_apply _ _))
  refine congrArg (fun k ↦ SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ k)) ?_
  change a.right = (r.app (op ⦋n⦌) s).right
  have h₃ : simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 Δ[n])) ×ₘ
      𝟙 (Δ[0] : SSet.{u})) ≫ a.right = a.right := by
    rw [Equiv.symm_apply_apply]
    exact (congrArg (· ≫ a.right) (simplicialJoinBifunctor.map_id _)).trans (Category.id_comp _)
  refine h₃.symm.trans (h.symm.trans ?_)
  refine Eq.trans (congrArg (fun k : Δ[n] ⟶ leftJoinExtensions
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) ↦ (k.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 Δ[n]))).right)
      h₁) (congrArg (fun k ↦ (k : _).right) h₂)

variable {C₀ : Type u} [SmallCategory C₀] (φ : C₀ ⥤ C)

/-- The constant chain at an object. -/
abbrev constChain (x : C₀) (n : ℕ) : ComposableArrows C₀ n :=
  (nerve C₀).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (nerveEquiv.symm x)

private theorem homMap_strictCone {x : C₀} {y : C} {n : ℕ}
    (σ : (φ.obj x ⟶[SSet.{u}] y) _⦋n⦌) (i : Fin (n + 1)) :
    homMap (coneFunctor (constChain x n ⋙ φ) (SSet.yonedaEquiv.symm σ))
        (coneFunctor_pt (constChain x n ⋙ φ) (SSet.yonedaEquiv.symm σ) i)
        (coneFunctor_tip (constChain x n ⋙ φ) (SSet.yonedaEquiv.symm σ)) =
      chain i ≫ subdivisionLastVertex.app ⦋n⦌ ≫ SSet.yonedaEquiv.symm σ := by
  rw [coneFunctor_mixed, mixed]
  have h : (constChain x n ⋙ φ).map (homOfLE (Fin.le_last i)) = 𝟙 (φ.obj x) := φ.map_id x
  have h' : eHomWhiskerRight SSet.{u} ((constChain x n ⋙ φ).map (homOfLE (Fin.le_last i))) y =
      𝟙 _ := (congrArg (fun f ↦ eHomWhiskerRight SSet.{u} f y) h).trans (eHomWhiskerRight_id _ _ _)
  rw [h']
  rfl

private theorem isIso_map_of_comp_iso {V V' : Type*} [Category* V] [Category* V'] (F : V ⥤ V')
    {X Y Z : V} (f : X ⟶ Y) (e : Y ≅ Z) (h : IsIso (F.map (f ≫ e.hom))) : IsIso (F.map f) := by
  rw [F.map_comp] at h
  exact IsIso.of_isIso_comp_right (F.map f) (F.map e.hom)

private theorem weakEquivalence_of_strictCone_aux
    [(simplicialNerveFunctor.obj (bundled C)).Quasicategory] {x : C₀} {y : C}
    [(φ.obj x ⟶[SSet.{u}] y).KanComplex]
    {a b : (simplicialNerveFunctor.obj (bundled C)) _⦋0⦌}
    (ha : (coherentNerveVertexEquiv (bundled C)).symm (φ.obj x) = a)
    (hb : (coherentNerveVertexEquiv (bundled C)).symm y = b)
    (f : (φ.obj x ⟶[SSet.{u}] y) ⟶ rightMappingSpace a b)
    (hf : ∀ (n : ℕ) (σ : (φ.obj x ⟶[SSet.{u}] y) _⦋n⦌),
      RightMappingSpace.toSimplex (f.app (op ⦋n⦌) σ) = strictCone (constChain x n ⋙ φ) σ) :
    simplicialGeometricWeakEquivalences f := by
  subst ha hb
  let S := φ.obj x ⟶[SSet.{u}] y
  let a := (coherentNerveVertexEquiv (bundled C)).symm (φ.obj x)
  let b := (coherentNerveVertexEquiv (bundled C)).symm y
  let e := coherentNerveRightMappingIsoOfObjects (C := bundled C) (φ.obj x) y
  let g := f ≫ (rightMappingSpaceIso a b).inv
  have key : g ≫ e.hom =
      (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app S := by
    rw [coherentRightMappingProjection_eq]
    apply SSet.hom_ext
    intro d
    induction d using Opposite.rec with | op d =>
    induction d using SimplexCategory.rec with | _ n =>
    apply ConcreteCategory.hom_ext
    intro σ
    apply firstWeightLeg_detects n S
    let q := SSet.yonedaEquiv.symm σ ≫ g
    have hq : (rightMappingSpaceStdSimplexEquiv a b n q).val =
        SSet.yonedaEquiv.symm (strictCone (constChain x n ⋙ φ) σ) := by
      have h₁ : q ≫ (rightMappingSpaceIso a b).hom = SSet.yonedaEquiv.symm (f.app (op ⦋n⦌) σ) := by
        apply SSet.yonedaEquiv.injective
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, SSet.yonedaEquiv_comp]
        simp only [Equiv.apply_symm_apply]
      have h₂ := (congrArg (fun k ↦ (rightMappingSpaceHomEquiv Δ[n] a b k).val) h₁).symm.trans
        ((rightMappingSpaceIso_probe a b q).trans (rightMappingSpaceHomEquiv_val q))
      rw [rightMappingSpaceStdSimplexEquiv_val, ← hf n σ, ← h₂]
      exact (Equiv.symm_apply_apply _ _).symm
    have h₁ := firstWeightLeg_generator (D := bundled C) (φ.obj x) y q
      (coneFunctor (constChain x n ⋙ φ) (SSet.yonedaEquiv.symm σ)) hq
      (coneFunctor_pt (constChain x n ⋙ φ) (SSet.yonedaEquiv.symm σ) (Fin.last n).rev)
      (coneFunctor_tip (constChain x n ⋙ φ) (SSet.yonedaEquiv.symm σ))
    have hv : SSet.yonedaEquiv (q ≫ e.hom) = (g ≫ e.hom).app (op ⦋n⦌) σ := by
      rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hQ := rightMappingRealizationProjection_mate_app coherentRealizationObjectsIso
      coherentRealizationStdSimplexIso coherentRightMapping_preserves σ
    have hP := rightMappingCoherentWeightProjection_mixed
      coherentRealizationObjectsIso coherentRealizationStdSimplexIso
        coherentRightMapping_preserves (Fin.last n).rev
    refine (congrArg (fun t ↦ firstWeightLeg n ≫
      rightMappingSingularSimplexEquiv coherentRealizationObjectsIso S ⦋n⦌ t) hv.symm).trans
        (h₁.trans ((homMap_strictCone φ σ (Fin.last n).rev).trans ?_))
    refine Eq.trans ?_ (congrArg (firstWeightLeg n ≫ ·) hQ.symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ SSet.yonedaEquiv.symm σ) hP.symm).trans (Category.assoc _ _ _))
  have : (HigherToposTheory.rightMappingSpace a b).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex _ _
  have := rightMappingSpace_kanComplex a b
  have h := isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
    isIso_map_coherentRightMappingProjection S
  rw [← key, Category.assoc] at h
  exact simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
    (isIso_map_of_comp_iso toKanHomotopyCategory f ((rightMappingSpaceIso a b).symm ≪≫ e) h)

/-- The vertex of the mapping space given by a morphism of `C`. -/
@[expose] def homVertex {x y : C} (f : x ⟶ y) : (x ⟶[SSet.{u}] y) _⦋0⦌ :=
  (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit

private theorem comp_yonedaEquiv_symm_homVertex {x y : C} (f : x ⟶ y) {X : SSet.{u}}
    (g : X ⟶ Δ[0]) : g ≫ SSet.yonedaEquiv.symm (homVertex f) =
      toUnit X ≫ eHomEquiv SSet.{u} f := by
  have h : SSet.yonedaEquiv.symm (homVertex f) = toUnit Δ[0] ≫ eHomEquiv SSet.{u} f := by
    rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_comp]
    rfl
  rw [h, comp_toUnit_assoc]

/-- The simplex that belongs to the identity of an object is degenerate. -/
theorem strictCone_homVertex_id (x : C₀) :
    strictCone (constChain x 0 ⋙ φ) (homVertex (𝟙 (φ.obj x))) =
      (SimplicialNerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (nerveVertex (φ.obj x)) := by
  let c : ComposableArrows C 0 := constChain x 0 ⋙ φ
  let d : ComposableArrows C 1 := constChain x 1 ⋙ φ
  let σ := SSet.yonedaEquiv.symm (homVertex (𝟙 (φ.obj x)))
  have hd : coneChain d =
      (SimplicialNerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (nerveVertex (φ.obj x)) := by
    refine Eq.trans ?_ ((ordinaryToSimplicialNerve C).naturality_apply
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (nerveEquiv.symm (φ.obj x)))
    refine congrArg ordinaryChainSimplex (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ ?_)
    refine (φ.map_id x).trans ?_
    change 𝟙 (φ.obj x) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
  refine Eq.trans ?_ hd
  have h₀ : relativeConeOldInclusion.{u} 0 ≫ coneFunctor c σ =
      relativeConeOldInclusion 0 ≫ coneChain d := by
    refine (coneFunctor_old c σ).trans ?_
    rw [oldIncl_eq]
    exact (ordinaryChain_restrict d (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)).symm
  refine coneOrdinal_hom_ext h₀ (coneFunctor_tip c σ) fun i ↦ ?_
  refine (homMap_strictCone φ (homVertex (𝟙 (φ.obj x))) i).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (comp_yonedaEquiv_symm_homVertex _ _)).trans ?_
  refine Eq.trans ?_ (ordinaryChainSimplex_map d ⟨⟨i.castSucc⟩⟩ ⟨⟨Fin.last 1⟩⟩
    (Fin.le_last _)).symm
  exact congrArg (fun f ↦ toUnit _ ≫ eHomEquiv SSet.{u} f) (φ.map_id x).symm

/-- A map from a mapping space of `C` to the fiber of an overcategory of the nerve is a weak
homotopy equivalence if it is given by the simplices `strictCone` of constant chains. -/
theorem weakEquivalence_of_strictCone [(SimplicialNerve C).Quasicategory] {x : C₀} {y : C}
    [(φ.obj x ⟶[SSet.{u}] y).KanComplex] {a b : (SimplicialNerve C) _⦋0⦌}
    (ha : a = nerveVertex (φ.obj x)) (hb : b = nerveVertex y)
    (f : (φ.obj x ⟶[SSet.{u}] y) ⟶ pullback (leftJoinExtensionsProjection
      (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _))
    (hf : ∀ (n : ℕ) (σ : (φ.obj x ⟶[SSet.{u}] y) _⦋n⦌),
      Overcategory.toSimplex ((pullback.fst (leftJoinExtensionsProjection
        (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)).app
          (op ⦋n⦌) (f.app (op ⦋n⦌) σ)) =
        strictCone (constChain x n ⋙ φ) σ) :
    simplicialGeometricWeakEquivalences f := by
  have : (simplicialNerveFunctor.obj (bundled C)).Quasicategory :=
    inferInstanceAs (SimplicialNerve C).Quasicategory
  exact weakEquivalence_of_strictCone_aux φ (a := a) (b := b)
    ((Equiv.symm_apply_eq _).2 ((coherentNerveVertexEquiv_nerveVertex _).symm.trans
      (congrArg (coherentNerveVertexEquiv (bundled C)) ha.symm)))
    ((Equiv.symm_apply_eq _).2 ((coherentNerveVertexEquiv_nerveVertex _).symm.trans
      (congrArg (coherentNerveVertexEquiv (bundled C)) hb.symm))) f
    fun n σ ↦ (toSimplex_eq_overcategory _).trans (hf n σ)

end Fiber

end

end HigherAlgebra.SimplicialCategory
