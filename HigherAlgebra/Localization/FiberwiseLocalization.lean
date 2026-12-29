module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherAlgebra.Quasicategory.LocalizationHorns
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.CylinderUniverseLift
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import HigherToposTheory.Chapter6.HypercompleteModelPresentation
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Localization morphisms in the fibers of a coCartesian fibration

Let `p : X ⟶ O` be a coCartesian fibration and `P` a property of the objects of `X`. An edge `k` of
the fiber over an object `U` whose target has the property `P` can be a localization morphism for
`P` in the fiber but not in `X`. We show that `k` is a localization morphism in `X` if for every
edge `U ⟶ V` of `O` the transport of `k` to the fiber over `V` is inverted by the objects of this
fiber with the property `P` (`isLocalizationMorphism_of_isEdgeTransport`).

By the description of localization morphisms in terms of outer horns it is enough to prove this
after base change along a simplex `c : Δ[n] ⟶ O` whose first edge is constant at `U`. In the base
change let `z` be an object with `P` over a vertex `i ≥ 1`. The edge `k` is the composite of a
coCartesian edge over `0 ⟶ 1` and a copy of `k` in the fiber over `1`. Composition with a
coCartesian edge is an equivalence on the mapping spaces into objects that lie over the target of
the edge or over a later vertex. Hence `z` inverts the first edge, and it inverts the copy of `k`
if and only if it inverts the transport of `k` along `1 ⟶ i`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory
open HigherToposTheory.ColimitCompletion (edgeSource_yonedaEquiv_symm edgeTarget_yonedaEquiv_symm)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (isTerminal_rightMappingSpace_stdSimplex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

open Quasicategory

variable {X O : SSet.{u}} {p : X ⟶ O}

private theorem nonempty_edge_of_le {N : ℕ} {a b : (Δ[N] : SSet.{u}) _⦋0⦌} (h : a 0 ≤ b 0) :
    Nonempty (Edge a b) := by
  refine ⟨Edge.mk (stdSimplex.edge N (a 0) (b 0) h) ?_ ?_⟩ <;>
    exact stdSimplex.obj₀Equiv.injective rfl

/-! ### Base change to a simplex -/

section

variable {N : ℕ} (c : (Δ[N] : SSet.{u}) ⟶ O) (t : (Δ[N] : SSet.{u}) _⦋0⦌)

/-- The inclusion of the fiber over `c(t)` in the base change along `c`. -/
private noncomputable def fiberLift (p : X ⟶ O) :
    strictFiber p (c.app (op ⦋0⦌) t) ⟶ pullback p c :=
  pullback.lift (pullback.fst _ _) (SSet.const t) (by
    rw [pullback.condition, SSet.comp_const, SSet.const_comp])

private theorem fiberLift_fst : fiberLift c t p ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

private theorem fiberLift_snd : fiberLift c t p ≫ pullback.snd _ _ = SSet.const t :=
  pullback.lift_snd _ _ _

private theorem isPullback_fiberLift :
    IsPullback (fiberLift c t p) (pullback.snd _ _) (pullback.snd p c) (SSet.const t) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst p c) (h₂₂ := c) (v₁₃ := p) ?_ ?_
    (IsPullback.of_hasPullback p c)
  · rw [fiberLift_fst, SSet.const_comp]
    exact IsPullback.of_hasPullback _ _
  · rw [fiberLift_snd, SSet.comp_const]

private theorem exists_fiberLift_app {z : (pullback p c) _⦋0⦌}
    (hz : (pullback.snd p c).app (op ⦋0⦌) z = t) : ∃ y, (fiberLift c t p).app (op ⦋0⦌) y = z := by
  let l := (isPullback_fiberLift c t (p := p)).lift (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) (𝟙 _) (by
    rw [SSet.const_comp, hz, Category.id_comp])
  refine ⟨SSet.yonedaEquiv l, ?_⟩
  rw [← SSet.yonedaEquiv_comp, IsPullback.lift_fst, SSet.yonedaEquiv_const]

private theorem quasicategory_pullback [InnerFibration p] : (pullback p c).Quasicategory :=
  have : InnerFibration (pullback.snd p c) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback p c) (mem_innerFibrations p))
  quasicategory_of_innerFibration (pullback.snd p c)

private theorem nonempty_isTerminal_rightMappingSpace (a : (Δ[N] : SSet.{u}) _⦋0⦌) :
    Nonempty (IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace a a)) := by
  rw [← stdSimplex.obj₀Equiv.symm_apply_apply a]
  exact ⟨isTerminal_rightMappingSpace_stdSimplex le_rfl⟩

private theorem fiberLift_isFullyFaithful [InnerFibration p] :
    SimplicialMap.IsFullyFaithful (fiberLift c t p) := by
  have := quasicategory_strictFiber (p := p) (c.app (op ⦋0⦌) t)
  have : (pullback p c).Quasicategory := quasicategory_pullback c
  refine (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    _).2 fun x y ↦ ?_
  have hj (x : (strictFiber p (c.app (op ⦋0⦌) t)) _⦋0⦌) :
      (pullback.snd p c).app (op ⦋0⦌) ((fiberLift c t p).app (op ⦋0⦌) x) = t := by
    refine (ConcreteCategory.congr_hom (congr_app (fiberLift_snd c t) (op ⦋0⦌)) x).trans ?_
    exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ (Δ[N] : SSet.{u}).map f.op t)
      (Subsingleton.elim _ (𝟙 _))).trans (by simp)
  have := isIso_rightMappingSpaceMap_of_isPullback (isPullback_fiberLift c t (p := p)) x y
    (nonempty_isTerminal_rightMappingSpace_point _ _).some
    (by rw [hj, hj]; exact (nonempty_isTerminal_rightMappingSpace t).some)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    ((fiberLift c t p).app (op ⦋0⦌) x) ((fiberLift c t p).app (op ⦋0⦌) y)
  exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    inferInstance

/-- The objects of the base change along `c` over the vertex `t` with the property `P`. -/
private def overVertex (P : ObjectProperty X.HomotopyCategory) :
    ObjectProperty (pullback p c).HomotopyCategory := fun z ↦
  P ((mapHomotopyCategory (pullback.fst p c)).obj z) ∧
    (pullback.snd p c).app (op ⦋0⦌) (HomotopyCategory.objEquiv z) = t

variable {c t}

/-- An edge of the fiber over a vertex `t` of a simplex is inverted by the objects with `P` over a
vertex `t'` after `t` if its transport to the fiber over `t'` is. -/
private theorem mem_arrowsInvertedBy_overVertex [X.Quasicategory] [InnerFibration p]
    {P : ObjectProperty X.HomotopyCategory}
    {t' : (Δ[N] : SSet.{u}) _⦋0⦌} (ε : Edge t t')
    {G : strictFiber p (c.app (op ⦋0⦌) t) ⟶ strictFiber p (c.app (op ⦋0⦌) t')}
    {H : strictFiber p (c.app (op ⦋0⦌) t) ⊗ Δ[1] ⟶ X} (hG : IsEdgeTransport p (ε.map c) G H)
    {k : (Δ[1] : SSet.{u}) ⟶ strictFiber p (c.app (op ⦋0⦌) t)}
    (hk : k ≫ G ∈ arrowsInvertedBy
      (P.inverseImage (mapHomotopyCategory (pullback.fst p (SSet.const (c.app (op ⦋0⦌) t')))))) :
    k ≫ fiberLift c t p ∈ arrowsInvertedBy (overVertex c t' P) := by
  have := quasicategory_strictFiber (p := p) (c.app (op ⦋0⦌) t')
  have : (pullback p c).Quasicategory := quasicategory_pullback c
  have hε : SSet.yonedaEquiv.symm (ε.map c).edge = SSet.yonedaEquiv.symm ε.edge ≫ c := by
    rw [Edge.map_edge, SSet.yonedaEquiv_symm_comp]
  let H' : strictFiber p (c.app (op ⦋0⦌) t) ⊗ Δ[1] ⟶ pullback p c :=
    pullback.lift H (snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge)
      (by rw [hG.comp_eq, hε, Category.assoc])
  have e₀ : ι₀ ≫ H' = fiberLift c t p := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hG.ι₀_comp, fiberLift_fst]
    · rw [Category.assoc, pullback.lift_snd, fiberLift_snd, ← Category.assoc, ι₀_snd,
        SSet.const_comp]
      exact congrArg SSet.const (edgeSource_yonedaEquiv_symm ε)
  have e₁ : ι₁ ≫ H' = G ≫ fiberLift c t' p := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hG.ι₁_comp, Category.assoc, fiberLift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, fiberLift_snd, ← Category.assoc,
        ι₁_snd, SSet.comp_const, SSet.const_comp]
      exact congrArg SSet.const (edgeTarget_yonedaEquiv_symm ε)
  have e₂ (x) : lift (SSet.const x) (𝟙 _) ≫ H' ∈ arrowsInvertedBy (overVertex c t' P) := by
    refine mem_arrowsInvertedBy_of_isCocartesianEdge (q := pullback.snd p c)
      (isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback p c) _ ?_) fun z hz ↦ ?_
    · rw [Category.assoc, pullback.lift_fst]
      exact hG.isCocartesianEdge x
    · have h₁ : (lift (SSet.const x) (𝟙 _) ≫ H') ≫ pullback.snd p c =
          SSet.yonedaEquiv.symm ε.edge := by
        rw [Category.assoc, pullback.lift_snd, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
          Category.id_comp]
      refine le_of_eq (congrArg (fun x : (Δ[N] : SSet.{u}) _⦋0⦌ ↦ x 0) (Eq.trans ?_ hz.2.symm))
      refine (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) _).trans
        (edgeTarget_yonedaEquiv_symm ε)
  have e₃ : k ≫ G ≫ fiberLift c t' p ∈ arrowsInvertedBy (overVertex c t' P) := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨y, rfl⟩ := exists_fiberLift_app c t' hz'
    rw [← Category.assoc, ← HypercompletePresentation.isEquivalenceEdge_representedEdge_comp_iff
      (fiberLift_isFullyFaithful c t')]
    refine hk y ((congrArg (fun f ↦ P ((mapHomotopyCategory f).obj (HomotopyCategory.mk y)))
      (fiberLift_fst c t' (p := p))).mp hz)
  obtain ⟨σ, τ, h₁, h₂, h₃, h₄, h₅⟩ := exists_naturalityTriangles H' k
  have h := (arrowsInvertedBy_twoOfThree _ τ).1 (h₄ ▸ e₂ _) (by rw [h₅, e₁]; exact e₃)
  have h' := (arrowsInvertedBy_twoOfThree _ σ).2.2 (h₃ ▸ e₂ _) (h₁ ▸ h)
  rwa [h₂, e₀] at h'

end

/-! ### The criterion -/

/-- Let `p` be a coCartesian fibration and `k` an edge of the fiber over `U` whose target has the
property `P`. Suppose that every edge `U ⟶ V` has a transport that sends `k` to an edge that is
inverted by the objects of the fiber over `V` with the property `P`. Then `k` is a localization
morphism for `P` in the total space. -/
theorem isLocalizationMorphism_of_isEdgeTransport [O.Quasicategory] (hp : IsCocartesianFibration p)
    {P : ObjectProperty X.HomotopyCategory} {U : O _⦋0⦌} {k : (Δ[1] : SSet.{u}) ⟶ strictFiber p U}
    (hk : P (HomotopyCategory.mk (edgeTarget (k ≫ pullback.fst p (SSet.const U)))))
    (h : ∀ ⦃V : O _⦋0⦌⦄ (g : Edge U V), ∃ G H, IsEdgeTransport p g G H ∧
      k ≫ G ∈ arrowsInvertedBy
        (P.inverseImage (mapHomotopyCategory (pullback.fst p (SSet.const V))))) :
    IsLocalizationMorphism P (k ≫ pullback.fst p (SSet.const U)) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : X.Quasicategory := quasicategory_of_innerFibration p
  refine (isLocalizationMorphism_iff_forall_horn P _).2 ⟨hk, fun n d hd hP ↦ ?_⟩
  let ε := LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} n ≫
    (horn (0 + n + 2) 0).ι
  obtain ⟨c, hc⟩ := PointwiseKanExtension.exists_firstOuterHornExtension_of_const_initialEdge n
    (d ≫ p) U (by
    rw [show firstOuterHornInitialEdge.{u} n = _ from (cancel_mono (horn (0 + n + 2) 0).ι).1
      ((firstOuterHornInitialEdge_ι n).trans
        (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι n).symm),
      reassoc_of% hd, pullback.condition, SSet.comp_const, SSet.comp_const])
  have hε : ε ≫ c = SSet.const U := by
    rw [Category.assoc, hc, reassoc_of% hd, pullback.condition, SSet.comp_const, SSet.comp_const]
  obtain ⟨t, ht⟩ : ∃ t, edgeTarget ε = t := ⟨_, rfl⟩
  obtain rfl : c.app (op ⦋0⦌) t = U := by
    rw [← ht]
    refine (ConcreteCategory.comp_apply _ _ _).symm.trans
      ((ConcreteCategory.congr_hom (congr_app hε (op ⦋0⦌)) _).trans ?_)
    exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ O.map f.op U) (Subsingleton.elim _ (𝟙 _))).trans (by simp)
  have : (pullback p c).Quasicategory := quasicategory_pullback c
  let P' : ObjectProperty (pullback p c).HomotopyCategory := fun z ↦
    P ((mapHomotopyCategory (pullback.fst p c)).obj z) ∧
      t 0 ≤ ((pullback.snd p c).app (op ⦋0⦌) (HomotopyCategory.objEquiv z)) 0
  let d' : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ pullback p c := pullback.lift d (horn _ _).ι hc.symm
  let k' := LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ d'
  have hk₁ : k' ≫ pullback.fst p c = k ≫ pullback.fst _ _ := by
    rw [Category.assoc, pullback.lift_fst, hd]
  have hk₂ : k' ≫ pullback.snd p c = ε := by
    rw [Category.assoc, pullback.lift_snd]
  -- `k'` is the composite of a coCartesian edge and a copy of `k` in the fiber over `t`
  let σ : (Δ[2] : SSet.{u}) ⟶ pullback p c :=
    pullback.lift (stdSimplex.σ 0 ≫ k ≫ pullback.fst _ _) (stdSimplex.σ 1 ≫ ε) (by
      simp only [Category.assoc, hε, pullback.condition, SSet.comp_const])
  have hσ₁ : stdSimplex.δ 1 ≫ σ = k' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hk₁, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, hk₂, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
        Category.id_comp]
  have hσ₀ : stdSimplex.δ 0 ≫ σ = k ≫ fiberLift c t p := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, fiberLift_fst, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, fiberLift_snd, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) by decide,
        SSet.const_comp, SSet.comp_const]
      exact congrArg SSet.const ht
  have hσ₂ : stdSimplex.δ 2 ≫ σ ∈ arrowsInvertedBy P' := by
    refine mem_arrowsInvertedBy_of_isCocartesianEdge (q := pullback.snd p c)
      (isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback p c) _ ?_) fun z hz ↦ ?_
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) by decide,
        SSet.const_comp]
      exact (isCocartesianEdge_iff_shared _ _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p _
          ((isIso_homMk_iff_nonempty_invStruct _).1 (isEquivalenceEdge_const _)))
    · refine le_trans (le_of_eq (congrArg (fun x : (Δ[0 + n + 2] : SSet.{u}) _⦋0⦌ ↦ x 0) ?_)) hz.2
      have h₁ : (stdSimplex.δ 2 ≫ σ) ≫ pullback.snd p c = ε := by
        rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
          show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
          Category.id_comp]
      exact (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) _).trans ht
  have hk' : IsLocalizationMorphism P' k' := by
    refine (isLocalizationMorphism_iff_mem_arrowsInvertedBy P' k').2 ⟨⟨?_, ?_⟩, ?_⟩
    · have := congrArg (fun f ↦ P (HomotopyCategory.mk (edgeTarget f))) hk₁
      exact this.mpr hk
    · have := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[0 + n + 2] ↦ (edgeTarget f) 0) hk₂
      exact le_of_eq ((congrArg (fun x : (Δ[0 + n + 2] : SSet.{u}) _⦋0⦌ ↦ x 0) ht.symm).trans
        this.symm)
    · rw [← hσ₁]
      refine (arrowsInvertedBy_twoOfThree P' σ).1 hσ₂ (hσ₀ ▸ fun z hz ↦ ?_)
      let t' := (pullback.snd p c).app (op ⦋0⦌) z
      obtain ⟨η⟩ := nonempty_edge_of_le (show t 0 ≤ t' 0 from hz.2)
      obtain ⟨G, H, hG, hG'⟩ := h (η.map c)
      exact mem_arrowsInvertedBy_overVertex η hG hG' z ⟨hz.1, rfl⟩
  have hd' (v : (Λ[0 + n + 2, 0] : SSet.{u}) _⦋0⦌) (hv : stdSimplex.obj₀Equiv v.val ≠ 0) :
      P' (HomotopyCategory.mk (d'.app (op ⦋0⦌) v)) := by
    constructor
    · have := congrArg (fun f ↦ P (HomotopyCategory.mk (f.app (op ⦋0⦌) v)))
        (pullback.lift_fst d (horn _ _).ι hc.symm)
      exact this.mpr (hP v hv)
    · have h₁ : t 0 = 1 := by
        rw [← ht]
        exact congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[0 + n + 2] ↦ (edgeTarget f) 0)
          (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι n)
      have h₂ := congrArg (fun f ↦ (f.app (op ⦋0⦌) v) 0)
        (pullback.lift_snd d (horn _ _).ι hc.symm)
      exact (h₁.trans_le (Fin.one_le_of_ne_zero hv)).trans_eq h₂.symm
  obtain ⟨D, hD⟩ := ((isLocalizationMorphism_iff_forall_horn P' k').1 hk').2 n d' rfl hd'
  exact ⟨D ≫ pullback.fst _ _, by rw [reassoc_of% hD, pullback.lift_fst]⟩

end HigherAlgebra.Localization
