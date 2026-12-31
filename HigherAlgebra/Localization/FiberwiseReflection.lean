module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Localization.FiberwiseLocalization
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Localization.ProductTests
import HigherAlgebra.Localization.RelativeReflection
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter5.CylinderUniverseLift
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter5.ReflectorUnitEdges
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.HypercompleteModelPresentation
import HigherToposTheory.Chapter6.LeftExactLocalizations.RightImageUnit
import HigherToposTheory.Chapter6.LocalizationIntersection
import HigherToposTheory.Chapter6.TruncationFiniteProducts
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation

/-!
# Fiberwise reflective subcategories of coCartesian fibrations

Let `p : C ⟶ D` be a coCartesian fibration of quasicategories and let `P` be a property of the
objects of `C`, defining a full subcategory `C' ⊆ C`. Suppose that for each vertex `d` of `D`, the
inclusion of the fiber of `C'` into the fiber `C_d` admits a left adjoint `L d`, and that every
fiber transport `F : C_d ⟶ C_{d'}` induced by `p` along an edge `g : d ⟶ d'` carries
`L d`-equivalences to `L d'`-equivalences.

Then:
* The restriction `C'.ι ≫ p : C' ⟶ D` is a coCartesian fibration
  (`isCocartesianFibration_of_fiberwise_leftAdjoint`).
* For every edge `f : Δ¹ ⟶ C'` lying over `g : d ⟶ d'` and every transport `(F, H)` along `g`,
  there exists an induced edge `α : Δ¹ ⟶ C_{d'}` factoring `f` through the `p`-coCartesian lift
  of `g` at the source of `f` (`exists_induced_edge_of_isEdgeTransport`), and `f` is
  `(C'.ι ≫ p)`-coCartesian if and only if `α` is an `L d'`-equivalence
  (`isCocartesianEdge_iff_of_fiberwise_leftAdjoint`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherAlgebra.Quasicategory
open HigherToposTheory
open HigherToposTheory.ColimitCompletion (edgeTarget_yonedaEquiv_symm)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories
  (ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

/-! ### Localization equivalences without isomorphism closure -/

section

variable {X : SSet.{u}}

/-- The closure of an object property under isomorphisms in the homotopy category. -/
private def isoClosure (P : ObjectProperty X.HomotopyCategory) :
    ObjectProperty X.HomotopyCategory :=
  fun x ↦ ∃ y, P y ∧ Nonempty (y ≅ x)

private instance isClosedUnderIsomorphisms_isoClosure (P : ObjectProperty X.HomotopyCategory) :
    (isoClosure P).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨y, hy, ⟨i⟩⟩ ↦ ⟨y, hy, ⟨i ≪≫ e⟩⟩

private theorem le_isoClosure (P : ObjectProperty X.HomotopyCategory) : P ≤ isoClosure P :=
  fun x hx ↦ ⟨x, hx, ⟨Iso.refl x⟩⟩

private theorem arrowsInvertedBy_isoClosure [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) :
    arrowsInvertedBy (isoClosure P) = arrowsInvertedBy P := by
  ext f
  refine ⟨fun hf ↦ arrowsInvertedBy_anti (le_isoClosure P) hf, fun hf z hz ↦ ?_⟩
  rcases hz with ⟨w, hw, ⟨i⟩⟩
  induction w using HomotopyCategory.rec with
  | mk w =>
    exact (HypercompletePresentation.isEquivalenceEdge_representedEdge_iff_of_iso i f).1 (hf w hw)

private theorem essentialImageProperty_of_leftAdjoint_fullSubcategory_eq_isoClosure
    [X.Quasicategory] {P : ObjectProperty X.HomotopyCategory}
    {L : X ⟶ (HigherToposTheory.fullSubcategory X P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (HigherToposTheory.fullSubcategory X P).ι) :
    essentialImageProperty (L ≫ (HigherToposTheory.fullSubcategory X P).ι) = isoClosure P := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  ext x
  induction x using HomotopyCategory.rec with | mk x => ?_
  constructor
  · rintro ⟨y, ⟨i⟩⟩
    induction y using HomotopyCategory.rec with | mk y => ?_
    exact ⟨_, (mem_fullSubcategory_obj_zero P _).1 (L.app (op ⦋0⦌) y).property, ⟨i⟩⟩
  · rintro ⟨z, hz, ⟨i⟩⟩
    induction z using HomotopyCategory.rec with | mk z => ?_
    obtain ⟨h⟩ := AdjunctionUnitTransformation.component_invStruct_at_right_image η hη
      (isFullyFaithful_fullSubcategory_ι P) ⟨z, (mem_fullSubcategory_obj_zero P z).2 hz⟩
    have : IsIso (homMk (η.component z)) := (isIso_homMk_iff_nonempty_invStruct _).2 ⟨h⟩
    exact ⟨HomotopyCategory.mk z, ⟨(asIso (homMk (η.component z))).symm ≪≫ i⟩⟩

/-- An edge is carried to an equivalence by a left adjoint `L` to the inclusion of a full
subcategory on `P` if and only if it is inverted by all objects with the property `P`. -/
theorem isEquivalenceEdge_comp_leftAdjoint_iff [X.Quasicategory]
    {P : ObjectProperty X.HomotopyCategory}
    {L : X ⟶ (HigherToposTheory.fullSubcategory X P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (HigherToposTheory.fullSubcategory X P).ι)
    (u : (Δ[1] : SSet.{u}) ⟶ X) :
    IsEquivalenceEdge (u ≫ L) ↔ u ∈ arrowsInvertedBy P := by
  have : (HigherToposTheory.fullSubcategory X P : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have h1 : IsEquivalenceEdge (u ≫ L) ↔
      IsEquivalenceEdge (u ≫ L ≫ (HigherToposTheory.fullSubcategory X P).ι) := by
    rw [← Category.assoc]
    exact ⟨fun hu ↦ UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hu _,
      fun hu ↦ SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨P, rfl⟩ _ hu⟩
  rw [h1, isEquivalenceEdge_iff_invertedBy_essentialImage
      (isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hL),
    essentialImageProperty_of_leftAdjoint_fullSubcategory_eq_isoClosure hL,
    arrowsInvertedBy_isoClosure]

end

/-! ### Simplicial helpers -/

section

variable {X Y : SSet.{u}}

private theorem firstOuterHornInitialEdge_zero :
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁.{u} := by
  rw [← cancel_mono (horn 2 0).ι]
  refine (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι 0).trans ?_
  rw [horn₂₀.ι₀₁, horn.ι_ι]
  exact congrArg stdSimplex.map (by decide)

private theorem firstOuterHornInitialEdge_one :
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 1 =
      stdSimplex.δ (2 : Fin 3) ≫ horn.ι (0 : Fin 4) 3 (by decide) := by
  rw [← cancel_mono (horn 3 (0 : Fin 4)).ι, Category.assoc, horn.ι_ι]
  refine (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι 1).trans ?_
  refine Eq.trans ?_ (stdSimplex.map_comp (SimplexCategory.δ (2 : Fin 3))
    (SimplexCategory.δ (3 : Fin 4)))
  exact congrArg stdSimplex.map (by decide)

/-- Every triangle in the base with first edge `p(e)` and long edge `p(f)` lifts to a triangle
with first edge `e` and long edge `f`, provided `e` is `p`-coCartesian. -/
private theorem exists_triangle_of_isCocartesianEdge {p : X ⟶ Y} {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : IsCocartesianEdge p e) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hef : stdSimplex.δ (1 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ f)
    (c : (Δ[2] : SSet.{u}) ⟶ Y) (hc₂ : stdSimplex.δ (2 : Fin 3) ≫ c = e ≫ p)
    (hc₁ : stdSimplex.δ (1 : Fin 3) ≫ c = f ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ (2 : Fin 3) ≫ σ = e ∧ stdSimplex.δ (1 : Fin 3) ≫ σ = f ∧ σ ≫ p = c := by
  let H := horn₂₀.isPushout.{u}
  let d := H.desc e f hef
  have hd₂ : horn₂₀.ι₀₁ ≫ d = e := H.inl_desc _ _ _
  have hd₁ : horn₂₀.ι₀₂ ≫ d = f := H.inr_desc _ _ _
  have sq : CommSq d (horn 2 0).ι p c := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₂, ← Category.assoc, horn.ι_ι, hc₂]
    · rw [← Category.assoc, hd₁, ← Category.assoc, horn.ι_ι, hc₁]⟩
  obtain ⟨l⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p e).1 he 0 sq
    (by rw [firstOuterHornInitialEdge_zero]; exact hd₂)).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, l.fac_left, hd₂]
  · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, l.fac_left, hd₁]

/-- Two composable edges over two faces of a triangle in the base of an inner fibration lift to a
triangle over it. -/
private theorem exists_triangle_of_innerFibration (p : X ⟶ Y) [InnerFibration p]
    {e f : (Δ[1] : SSet.{u}) ⟶ X}
    (h : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ f)
    (c : (Δ[2] : SSet.{u}) ⟶ Y) (hc₂ : stdSimplex.δ (2 : Fin 3) ≫ c = e ≫ p)
    (hc₀ : stdSimplex.δ (0 : Fin 3) ≫ c = f ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ (2 : Fin 3) ≫ σ = e ∧ stdSimplex.δ (0 : Fin 3) ≫ σ = f ∧ σ ≫ p = c := by
  obtain ⟨a, ha₂, ha₀⟩ := horn₂₁.isPushout.exists_desc e f h
  have sq : CommSq a (horn 2 1).ι p c := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, ha₂, ← Category.assoc, horn.ι_ι, hc₂]
    · rw [← Category.assoc, ha₀, ← Category.assoc, horn.ι_ι, hc₀]⟩
  obtain ⟨l⟩ := ((mem_innerFibrations p _
    (innerHornInclusions.intro (1 : Fin 3) (by decide) (by decide))).sq_hasLift sq).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι_assoc (1 : Fin 3) (2 : Fin 3) (by decide), l.fac_left, ha₂]
  · rw [← horn.ι_ι_assoc (1 : Fin 3) (0 : Fin 3) (by decide), l.fac_left, ha₀]

/-- If the last edge of a triangle in a quasicategory is an equivalence, then the first edge is a
composite of the long edge with an inverse equivalence. -/
private theorem exists_inverse_triangle [Y.Quasicategory] (s : (Δ[2] : SSet.{u}) ⟶ Y)
    (h : IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ s)) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ Y, stdSimplex.δ (2 : Fin 3) ≫ t = stdSimplex.δ (1 : Fin 3) ≫ s ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = stdSimplex.δ (2 : Fin 3) ≫ s ∧
      IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ t) := by
  obtain ⟨r, rfl⟩ := SSet.yonedaEquiv.symm.surjective s
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, τ, rfl⟩ := Edge.CompStruct.exists_of_simplex r
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀] at h
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct e₁₂).1
    (isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _) h)
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show homMk e₀₂ ≫ homMk I.inv = homMk e₀₁ by
      rw [← HomotopyCategory.homMk_comp_homMk τ, Category.assoc,
        HomotopyCategory.homMk_comp_homMk I.homInvId, HomotopyCategory.homMk_id, Category.comp_id])
  refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, τ.d₁]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, τ.d₂]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
    exact isIso_homMk_of_edge_eq I.inv _ (Equiv.apply_symm_apply _ _).symm
      ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨⟨_, I.invHomId, I.homInvId⟩⟩)

/-- An equivalence is coCartesian for every inner fibration. -/
private theorem isCocartesianEdge_of_isEquivalenceEdge [X.Quasicategory] [Y.Quasicategory]
    (q : X ⟶ Y) [InnerFibration q] {e : (Δ[1] : SSet.{u}) ⟶ X} (h : IsEquivalenceEdge e) :
    IsCocartesianEdge q e :=
  (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct q e
      ((isIso_homMk_iff_nonempty_invStruct _).1 h))

/-- In a triangle with coCartesian first edge, the last edge is coCartesian if and only if the long
edge is. -/
private theorem isCocartesianEdge_last_iff_long [Y.Quasicategory] (q : X ⟶ Y) [InnerFibration q]
    (σ : (Δ[2] : SSet.{u}) ⟶ X) (h : IsCocartesianEdge q (stdSimplex.δ (2 : Fin 3) ≫ σ)) :
    IsCocartesianEdge q (stdSimplex.δ (0 : Fin 3) ≫ σ) ↔
      IsCocartesianEdge q (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  simp only [isCocartesianEdge_iff_shared] at h ⊢
  exact isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first q σ h

/-- If two edges of a triangle in a quasicategory are equivalences, then so is the third. -/
private theorem isEquivalenceEdge_twoOfThree [X.Quasicategory] (σ : (Δ[2] : SSet.{u}) ⟶ X) :
    (IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) →
      IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ) →
      IsEquivalenceEdge (stdSimplex.δ (1 : Fin 3) ≫ σ)) ∧
    (IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ) →
      IsEquivalenceEdge (stdSimplex.δ (1 : Fin 3) ≫ σ) →
      IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ)) := by
  have h := isSEquivalence_twoOfThree (C := X) ∅ σ
  simp only [isSEquivalence_empty_iff] at h
  exact ⟨h.1, h.2.2⟩

/-- Every edge of a smaller full subcategory is coCartesian for the inclusion into a larger full
subcategory. -/
private theorem isCocartesianEdge_fullSubcategory_inclusion {P Q : ObjectProperty X.HomotopyCategory}
    (hPQ : P ≤ Q) (e : (Δ[1] : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory X P : SSet.{u})) :
    IsCocartesianEdge
      (Subcomplex.lift (HigherToposTheory.fullSubcategory X P).ι
        (range_le_fullSubcategory_of_vertices Q _ fun v ↦ hPQ _ (prop_fullSubcategory v))) e := by
  let j : (HigherToposTheory.fullSubcategory X P : SSet.{u}) ⟶
      (HigherToposTheory.fullSubcategory X Q : SSet.{u}) :=
    Subcomplex.lift (HigherToposTheory.fullSubcategory X P).ι
      (range_le_fullSubcategory_of_vertices Q _ fun v ↦ hPQ _ (prop_fullSubcategory v))
  have hj : j ≫ (HigherToposTheory.fullSubcategory X Q).ι =
      (HigherToposTheory.fullSubcategory X P).ι := Subcomplex.lift_ι _ _
  refine (isCocartesianEdge_iff_hasLift_firstOuterHorn j e).2 fun n d c sq _ ↦ ?_
  have hr : Subcomplex.range (c ≫ (HigherToposTheory.fullSubcategory X Q).ι) ≤
      HigherToposTheory.fullSubcategory X P := by
    refine range_le_fullSubcategory_of_vertices P _ fun v ↦ ?_
    let v' : (Λ[0 + n + 2, (0 : Fin (0 + n + 3))] : SSet.{u}) _⦋0⦌ :=
      ⟨v, by rw [horn_obj_zero]; trivial⟩
    have hv := ConcreteCategory.congr_hom
      (congr_app (sq.w =≫ (HigherToposTheory.fullSubcategory X Q).ι) (op ⦋0⦌)) v'
    have hP := prop_fullSubcategory (d.app (op ⦋0⦌) v')
    rw [Category.assoc, hj] at hv
    exact (congrArg (fun t ↦ P (HomotopyCategory.mk t)) hv).mp hP
  refine CommSq.HasLift.mk'
    ⟨Subcomplex.lift (c ≫ (HigherToposTheory.fullSubcategory X Q).ι) hr, ?_, ?_⟩
  · rw [← cancel_mono (HigherToposTheory.fullSubcategory X P).ι, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc, ← sq.w, Category.assoc, hj]
  · rw [← cancel_mono (HigherToposTheory.fullSubcategory X Q).ι, Category.assoc, hj,
      Subcomplex.lift_ι]

/-- An edge of a fiber is an equivalence if its image in the total space is an equivalence. -/
private theorem isEquivalenceEdge_of_comp_pullback_fst [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ Y} [InnerFibration p] {d : Y _⦋0⦌} {k : (Δ[1] : SSet.{u}) ⟶ strictFiber p d}
    (hk : IsEquivalenceEdge (k ≫ pullback.fst p (SSet.const d))) : IsEquivalenceEdge k := by
  have := quasicategory_strictFiber (p := p) d
  have : InnerFibration (pullback.snd p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ Y)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (mem_innerFibrations p))
  obtain ⟨r, rfl⟩ := SSet.yonedaEquiv.symm.surjective k
  obtain ⟨a, b, e, rfl⟩ := Edge.exists_of_simplex r
  refine isIso_homMk_of_edge_eq e _ (Equiv.apply_symm_apply _ _).symm
    ((isIso_homMk_iff_nonempty_invStruct e).2 (nonempty_invStruct_of_isCocartesianEdge
      (p := pullback.snd p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ Y)) e
      (isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback p _) _
        (isCocartesianEdge_of_isEquivalenceEdge p hk))
      ((isIso_homMk_iff_nonempty_invStruct _).1 ?_)))
  refine isIso_homMk_of_edge_eq _ _ ?_
    (UniversalToposSheafMorphisms.isEquivalenceEdge_const (stdSimplex.obj₀Equiv.symm 0))
  exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A triangle lifts to a full subcategory if all its vertices belong to the subcategory. -/
private theorem exists_lift_triangle {P : ObjectProperty X.HomotopyCategory}
    (s : (Δ[2] : SSet.{u}) ⟶ X)
    (h0 : P (HomotopyCategory.mk ((stdSimplex.δ (2 : Fin 3) ≫ s).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))))
    (h1 : P (HomotopyCategory.mk ((stdSimplex.δ (2 : Fin 3) ≫ s).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1))))
    (h2 : P (HomotopyCategory.mk ((stdSimplex.δ (0 : Fin 3) ≫ s).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1)))) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory X P : SSet.{u}),
      t ≫ (HigherToposTheory.fullSubcategory X P).ι = s := by
  refine ⟨Subcomplex.lift s (range_le_fullSubcategory_of_vertices P s fun v ↦ ?_),
    Subcomplex.lift_ι _ _⟩
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k
  · have hv : (stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective rfl
    exact hv ▸ h0
  · have hv : (stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        stdSimplex.obj₀Equiv.symm 1 := stdSimplex.obj₀Equiv.injective rfl
    exact hv ▸ h1
  · have hv : (stdSimplex.δ (0 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        stdSimplex.obj₀Equiv.symm 2 := stdSimplex.obj₀Equiv.injective rfl
    exact hv ▸ h2

private theorem app_zero_eq_of_δ_one_comp {f : (Δ[1] : SSet.{u}) ⟶ X} {x : X _⦋0⦌}
    (h : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const x) :
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
  have h' := congrArg SSet.yonedaEquiv h
  rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    SSet.yonedaEquiv_const] at h'

private theorem app_one_eq_of_δ_zero_comp {f : (Δ[1] : SSet.{u}) ⟶ X} {x : X _⦋0⦌}
    (h : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const x) :
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = x := by
  have h' := congrArg SSet.yonedaEquiv h
  rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    SSet.yonedaEquiv_const] at h'

private theorem edgeTarget_eq_app_one (f : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeTarget f = f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
  congrArg (f.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective rfl)

private theorem edgeSource_eq_app_zero (f : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeSource f = f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
  congrArg (f.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective rfl)

private theorem δ_one_comp_lift_const {Z : SSet.{u}} {c : X _⦋0⦌} {H : X ⊗ Δ[1] ⟶ Z}
    {inc : X ⟶ Z} (h₀ : ι₀ ≫ H = inc) :
    stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const c) (𝟙 (Δ[1] : SSet.{u})) ≫ H =
      SSet.const (inc.app (op ⦋0⦌) c) := by
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
  have h1 : lift (SSet.const c) (stdSimplex.δ (1 : Fin 2)) = SSet.const c ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, ι₀_fst, Category.comp_id]
    · rw [CartesianMonoidalCategory.lift_snd, Category.assoc, ι₀_snd,
        stdSimplex.δ_one_eq_const, SSet.comp_const]
  rw [h1, Category.assoc, h₀, SSet.const_comp]

private theorem δ_zero_comp_lift_const {Z : SSet.{u}} {c : X _⦋0⦌} {H : X ⊗ Δ[1] ⟶ Z}
    {F : X ⟶ Y} {inc : Y ⟶ Z} (h₁ : ι₁ ≫ H = F ≫ inc) :
    stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const c) (𝟙 (Δ[1] : SSet.{u})) ≫ H =
      SSet.const ((F ≫ inc).app (op ⦋0⦌) c) := by
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
  have h0 : lift (SSet.const c) (stdSimplex.δ (0 : Fin 2)) = SSet.const c ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, ι₁_fst, Category.comp_id]
    · rw [CartesianMonoidalCategory.lift_snd, Category.assoc, ι₁_snd,
        stdSimplex.δ_zero_eq_const, SSet.comp_const]
  rw [h0, Category.assoc, h₁, SSet.const_comp]

end

/-! ### Main results -/

section

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
  {P : ObjectProperty C.HomotopyCategory}

/-- The induced property on the strict fiber over `d`. -/
abbrev fiberProperty (p : C ⟶ D) (P : ObjectProperty C.HomotopyCategory) (d : D _⦋0⦌) :
    ObjectProperty (strictFiber p d).HomotopyCategory :=
  P.inverseImage (mapHomotopyCategory (pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)))

omit [C.Quasicategory] [D.Quasicategory] in
/-- Existence of an induced morphism `α : Δ¹ ⟶ fiber d'` factoring an edge `f` of `C'` through the
`p`-coCartesian lift of `g` from `c` along a transport `(F, H)`. -/
theorem exists_induced_edge_of_isEdgeTransport {d d' : D _⦋0⦌} {g : Edge d d'}
    {F : strictFiber p d ⟶ strictFiber p d'} {H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (hT : IsEdgeTransport p g F H)
    {f : (Δ[1] : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory C P : SSet.{u})}
    (c : (strictFiber p d) _⦋0⦌)
    (hfp : f ≫ (HigherToposTheory.fullSubcategory C P).ι ≫ p = SSet.yonedaEquiv.symm g.edge)
    (hc : (pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌) c =
      (f ≫ (HigherToposTheory.fullSubcategory C P).ι).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) :
    ∃ (α : (Δ[1] : SSet.{u}) ⟶ strictFiber p d') (σ : (Δ[2] : SSet.{u}) ⟶ C),
      stdSimplex.δ (2 : Fin 3) ≫ σ = lift (SSet.const c) (𝟙 _) ≫ H ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = α ≫ pullback.fst p (SSet.const d') ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = f ≫ (HigherToposTheory.fullSubcategory C P).ι ∧
      σ ≫ p = stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge := by
  let e_c := lift (SSet.const c) (𝟙 (Δ[1] : SSet.{u})) ≫ H
  have he_p : e_c ≫ p = SSet.yonedaEquiv.symm g.edge := by
    rw [Category.assoc, hT.comp_eq, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
      Category.id_comp]
  have hef : stdSimplex.δ (1 : Fin 2) ≫ e_c =
      stdSimplex.δ (1 : Fin 2) ≫ f ≫ (HigherToposTheory.fullSubcategory C P).ι := by
    rw [δ_one_comp_lift_const hT.ι₀_comp, stdSimplex.δ_one_eq_const, SSet.const_comp, hc]
  obtain ⟨σ, hσ₂, hσ₁, hσp⟩ := exists_triangle_of_isCocartesianEdge (hT.isCocartesianEdge c)
    (f ≫ (HigherToposTheory.fullSubcategory C P).ι) hef
    (stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge)
    (by
      rw [← Category.assoc,
        show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
        Category.id_comp, he_p])
    (by
      rw [← Category.assoc,
        show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
        Category.id_comp, Category.assoc, hfp])
  have hσ₀p : (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ p =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const d' := by
    rw [Category.assoc, hσp, ← Category.assoc,
      show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) by decide,
      SSet.const_comp, SSet.comp_const]
    exact congrArg SSet.const (edgeTarget_yonedaEquiv_symm g)
  refine ⟨pullback.lift (stdSimplex.δ (0 : Fin 3) ≫ σ) (stdSimplex.isTerminalObj₀.from _) hσ₀p,
    σ, hσ₂, (pullback.lift_fst _ _ _).symm, hσ₁, hσp⟩

/-- Under the fiberwise reflective hypotheses, the isomorphism closure `isoClosure P` admits a
reflector over `D`. -/
private theorem exists_reflection_over_isoClosure (hp : IsCocartesianFibration p)
    {L : ∀ d : D _⦋0⦌, strictFiber p d ⟶
      (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d) : SSet.{u})}
    (hL : ∀ d : D _⦋0⦌, IsQuasicategoryLeftAdjoint (L d)
      (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d)).ι)
    (hTrans : ∀ (d d' : D _⦋0⦌) (g : Edge d d')
      (F : strictFiber p d ⟶ strictFiber p d') (H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C),
      IsEdgeTransport p g F H → ∀ u : (Δ[1] : SSet.{u}) ⟶ strictFiber p d,
        IsEquivalenceEdge (u ≫ L d) → IsEquivalenceEdge ((u ≫ F) ≫ L d')) :
    ∃ (R : C ⟶ (HigherToposTheory.fullSubcategory C (isoClosure P) : SSet.{u}))
      (η : AdjunctionUnitTransformation R
        (HigherToposTheory.fullSubcategory C (isoClosure P)).ι),
      R ≫ (HigherToposTheory.fullSubcategory C (isoClosure P)).ι ≫ p = p ∧
      η.h ≫ p = fst _ _ ≫ p ∧ η.IsUnit := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  refine exists_reflection_over (P := isoClosure P) hp fun x ↦ ?_
  let d := p.app (op ⦋0⦌) x
  have := quasicategory_strictFiber (p := p) d
  let c : (strictFiber p d) _⦋0⦌ := strictFiberVertex p x rfl
  obtain ⟨Hd, h₀, h₁, hHd⟩ := (hL d).exists_unitCylinder
  let u : (Δ[1] : SSet.{u}) ⟶ strictFiber p d := lift (SSet.const c) (𝟙 _) ≫ Hd
  have hu_inv : u ∈ arrowsInvertedBy (fiberProperty p P d) := (hHd c).1
  have hu_tgt_eq :
      (u ≫ pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1) =
      (pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌)
        ((L d ≫ (HigherToposTheory.fullSubcategory _ _).ι).app (op ⦋0⦌) c) :=
    app_one_eq_of_δ_zero_comp (by
      rw [← Category.assoc, δ_zero_comp_lift_const h₁, SSet.const_comp])
  have hu_tgt : P (HomotopyCategory.mk
      (edgeTarget (u ≫ pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)))) := by
    rw [edgeTarget_eq_app_one, hu_tgt_eq]
    exact (mem_fullSubcategory_obj_zero (fiberProperty p P d) _).1
      ((L d).app (op ⦋0⦌) c).property
  have hlocP : IsLocalizationMorphism P (u ≫ pullback.fst p (SSet.const d)) := by
    refine isLocalizationMorphism_of_isEdgeTransport hp hu_tgt fun V g ↦ ?_
    obtain ⟨G, H, hG⟩ := exists_isEdgeTransport hp g
    have := quasicategory_strictFiber (p := p) V
    refine ⟨G, H, hG, (isEquivalenceEdge_comp_leftAdjoint_iff (hL V) (u ≫ G)).1
      (hTrans d V g G H hG u ((isEquivalenceEdge_comp_leftAdjoint_iff (hL d) u).2 hu_inv))⟩
  have hlocQ : IsLocalizationMorphism (isoClosure P) (u ≫ pullback.fst p (SSet.const d)) := by
    rw [isLocalizationMorphism_iff_mem_arrowsInvertedBy, arrowsInvertedBy_isoClosure]
    exact ⟨le_isoClosure P _ hu_tgt, ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).1 hlocP).2⟩
  have hu_src_eq :
      (u ≫ pullback.fst p (SSet.const d)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    refine (app_zero_eq_of_δ_one_comp ?_).trans (strictFiberVertex_fst p x rfl)
    rw [← Category.assoc, δ_one_comp_lift_const (inc := 𝟙 _) h₀, SSet.const_comp]
    rfl
  let y := (u ≫ pullback.fst p (SSet.const d)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨e, he⟩ := HigherAlgebra.Quasicategories.exists_edge_yonedaEquiv_symm
    (u ≫ pullback.fst p (SSet.const d)) hu_src_eq rfl
  refine ⟨y, e, he.symm ▸ hlocQ, ?_⟩
  refine (isIso_homMk_iff_nonempty_invStruct (e.map p)).2
    ⟨(Edge.InvStruct.invStructId d).ofEq ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he, Category.assoc, pullback.condition,
    SSet.comp_const, SSet.comp_const, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- The "if" direction of the coCartesian edge criterion: if the induced edge `α` is an
`L d'`-equivalence, then `f` is `(C'.ι ≫ p)`-coCartesian. -/
private theorem isCocartesianEdge_of_isEquivalenceEdge_induced (hp : IsCocartesianFibration p)
    {L : ∀ d : D _⦋0⦌, strictFiber p d ⟶
      (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d) : SSet.{u})}
    (hL : ∀ d : D _⦋0⦌, IsQuasicategoryLeftAdjoint (L d)
      (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d)).ι)
    (hTrans : ∀ (d d' : D _⦋0⦌) (g : Edge d d')
      (F : strictFiber p d ⟶ strictFiber p d') (H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C),
      IsEdgeTransport p g F H → ∀ u : (Δ[1] : SSet.{u}) ⟶ strictFiber p d,
        IsEquivalenceEdge (u ≫ L d) → IsEquivalenceEdge ((u ≫ F) ≫ L d'))
    {d d' : D _⦋0⦌} {g : Edge d d'}
    {F : strictFiber p d ⟶ strictFiber p d'} {H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (hT : IsEdgeTransport p g F H)
    {f : (Δ[1] : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory C P : SSet.{u})}
    {c : (strictFiber p d) _⦋0⦌}
    {α : (Δ[1] : SSet.{u}) ⟶ strictFiber p d'} {σ : (Δ[2] : SSet.{u}) ⟶ C}
    (hσ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = lift (SSet.const c) (𝟙 _) ≫ H)
    (hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = α ≫ pullback.fst p (SSet.const d'))
    (hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = f ≫ (HigherToposTheory.fullSubcategory C P).ι)
    (hα : IsEquivalenceEdge (α ≫ L d')) :
    IsCocartesianEdge ((HigherToposTheory.fullSubcategory C P).ι ≫ p) f := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := quasicategory_strictFiber (p := p) d'
  obtain ⟨R, η, hRp, -, hη⟩ := exists_reflection_over_isoClosure hp hL hTrans
  have : (HigherToposTheory.fullSubcategory C (isoClosure P) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hR : IsQuasicategoryLeftAdjoint R (HigherToposTheory.fullSubcategory C (isoClosure P)).ι :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩
  have := innerFibration_fullSubcategory_ι_comp (P := isoClosure P) (p := p)
  -- `α ≫ inc d'` is a `P`-localization morphism in `C`, hence inverted by `R`
  have hα_tgt : P (HomotopyCategory.mk
      (edgeTarget (α ≫ pullback.fst p (SSet.const d')))) := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ (α ≫ pullback.fst p (SSet.const d')) =
        SSet.const ((f ≫ (HigherToposTheory.fullSubcategory C P).ι).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1)) := by
      rw [← hσ₀, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) by decide,
        Category.assoc, hσ₁, stdSimplex.δ_zero_eq_const, SSet.const_comp]
    rw [edgeTarget_eq_app_one, app_one_eq_of_δ_zero_comp h1]
    exact prop_fullSubcategory (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  have hα_loc : IsLocalizationMorphism P (α ≫ pullback.fst p (SSet.const d')) := by
    refine isLocalizationMorphism_of_isEdgeTransport hp hα_tgt fun V h ↦ ?_
    obtain ⟨G, HG, hG⟩ := exists_isEdgeTransport hp h
    have := quasicategory_strictFiber (p := p) V
    exact ⟨G, HG, hG, (isEquivalenceEdge_comp_leftAdjoint_iff (hL V) (α ≫ G)).1
      (hTrans d' V h G HG hG α hα)⟩
  have hα_R : IsEquivalenceEdge ((α ≫ pullback.fst p (SSet.const d')) ≫ R) := by
    rw [isEquivalenceEdge_comp_leftAdjoint_iff hR, arrowsInvertedBy_isoClosure]
    exact ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).1 hα_loc).2
  -- Therefore `(f ≫ C'.ι) ≫ R` is `((fullSubcategory C (isoClosure P)).ι ≫ p)`-coCartesian
  have he_R : IsCocartesianEdge ((HigherToposTheory.fullSubcategory C (isoClosure P)).ι ≫ p)
      ((lift (SSet.const c) (𝟙 _) ≫ H) ≫ R) :=
    isCocartesianEdge_comp_reflector_over hR hRp (hT.isCocartesianEdge c)
  have hf_R : IsCocartesianEdge ((HigherToposTheory.fullSubcategory C (isoClosure P)).ι ≫ p)
      ((f ≫ (HigherToposTheory.fullSubcategory C P).ι) ≫ R) := by
    have h := isCocartesianEdge_last_iff_long
      ((HigherToposTheory.fullSubcategory C (isoClosure P)).ι ≫ p)
      (σ ≫ R) (by rw [← Category.assoc, hσ₂]; exact he_R)
    rw [← Category.assoc, hσ₀, ← Category.assoc, hσ₁] at h
    exact h.1 (isCocartesianEdge_of_isEquivalenceEdge _ hα_R)
  -- Compare `f` with `(f ≫ C'.ι) ≫ R` inside `fullSubcategory C (isoClosure P)` using `η`
  let j : (HigherToposTheory.fullSubcategory C P : SSet.{u}) ⟶
      (HigherToposTheory.fullSubcategory C (isoClosure P) : SSet.{u}) :=
    Subcomplex.lift (HigherToposTheory.fullSubcategory C P).ι
      (range_le_fullSubcategory_of_vertices (isoClosure P) _
        fun v ↦ le_isoClosure P _ (prop_fullSubcategory v))
  have hj : j ≫ (HigherToposTheory.fullSubcategory C (isoClosure P)).ι =
      (HigherToposTheory.fullSubcategory C P).ι :=
    Subcomplex.lift_ι _ _
  obtain ⟨σ₁, σ₂, t₁, t₄, t₅, t₂, t₃⟩ :=
    exists_naturalityTriangles η.h (f ≫ (HigherToposTheory.fullSubcategory C P).ι)
  rw [η.h₀, Category.comp_id] at t₄
  rw [η.h₁] at t₃
  have hQ_src : isoClosure P (HomotopyCategory.mk
      (edgeSource (f ≫ (HigherToposTheory.fullSubcategory C P).ι))) := by
    rw [edgeSource_eq_app_zero]
    exact le_isoClosure P _ (prop_fullSubcategory (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
  have hQ_tgt : isoClosure P (HomotopyCategory.mk
      (edgeTarget (f ≫ (HigherToposTheory.fullSubcategory C P).ι))) := by
    rw [edgeTarget_eq_app_one]
    exact le_isoClosure P _ (prop_fullSubcategory (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
  have hη_loc := (isUnit_iff_forall_isLocalizationMorphism η).1 hη
  have hη_eqv (x : C _⦋0⦌) (hx : isoClosure P (HomotopyCategory.mk x)) :
      IsEquivalenceEdge (lift (SSet.const x) (𝟙 _) ≫ η.h) := by
    rw [← homEdge_yoneda]
    exact isIso_homMk_of_edge_eq (homEdge η x) _ (Equiv.apply_symm_apply _ _).symm
      ((hη_loc x).isIso_homMk_of_mem hx)
  have hη_tgt (x : C _⦋0⦌) :
      isoClosure P (HomotopyCategory.mk
        ((lift (SSet.const x) (𝟙 _) ≫ η.h).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
    rw [app_one_eq_of_δ_zero_comp (δ_zero_comp_lift_const η.h₁)]
    exact prop_fullSubcategory (R.app (op ⦋0⦌) x)
  have hη_src (x : C _⦋0⦌) :
      (lift (SSet.const x) (𝟙 _) ≫ η.h).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x :=
    app_zero_eq_of_δ_one_comp (by simpa using δ_one_comp_lift_const (inc := 𝟙 _) η.h₀)
  obtain ⟨τ₁, hτ₁⟩ := exists_lift_triangle (P := isoClosure P) σ₁
    (by rw [t₄, ← edgeSource_eq_app_zero]; exact hQ_src)
    (by rw [t₄, ← edgeTarget_eq_app_one]; exact hQ_tgt)
    (by rw [t₅]; exact hη_tgt _)
  obtain ⟨τ₂, hτ₂⟩ := exists_lift_triangle (P := isoClosure P) σ₂
    (by rw [t₂, hη_src]; exact hQ_src)
    (by rw [t₂]; exact hη_tgt _)
    (by rw [t₃, ← Category.assoc]; exact prop_fullSubcategory _)
  have hτ₂_2 : IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ τ₂) := by
    have h : IsEquivalenceEdge ((stdSimplex.δ (2 : Fin 3) ≫ τ₂) ≫
        (HigherToposTheory.fullSubcategory C (isoClosure P)).ι) := by
      rw [Category.assoc, hτ₂, t₂]; exact hη_eqv _ hQ_src
    exact SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨isoClosure P, rfl⟩ _ h
  have hτ₁_0 : IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ τ₁) := by
    have h : IsEquivalenceEdge ((stdSimplex.δ (0 : Fin 3) ≫ τ₁) ≫
        (HigherToposTheory.fullSubcategory C (isoClosure P)).ι) := by
      rw [Category.assoc, hτ₁, t₅]; exact hη_eqv _ hQ_tgt
    exact SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨isoClosure P, rfl⟩ _ h
  have hτ₂_0 : stdSimplex.δ (0 : Fin 3) ≫ τ₂ =
      (f ≫ (HigherToposTheory.fullSubcategory C P).ι) ≫ R := by
    rw [← cancel_mono (HigherToposTheory.fullSubcategory C (isoClosure P)).ι, Category.assoc, hτ₂,
      t₃]
    simp only [Category.assoc]
  have hτ₁_2 : stdSimplex.δ (2 : Fin 3) ≫ τ₁ = f ≫ j := by
    rw [← cancel_mono (HigherToposTheory.fullSubcategory C (isoClosure P)).ι, Category.assoc, hτ₁,
      t₄, Category.assoc, hj]
  have hτ₁_1 : stdSimplex.δ (1 : Fin 3) ≫ τ₁ = stdSimplex.δ (1 : Fin 3) ≫ τ₂ := by
    rw [← cancel_mono (HigherToposTheory.fullSubcategory C (isoClosure P)).ι, Category.assoc, hτ₁,
      Category.assoc, hτ₂, t₁]
  have hdiag : IsCocartesianEdge ((HigherToposTheory.fullSubcategory C (isoClosure P)).ι ≫ p)
      (stdSimplex.δ (1 : Fin 3) ≫ τ₁) := by
    rw [hτ₁_1]
    exact (isCocartesianEdge_last_iff_long _ τ₂
      (isCocartesianEdge_of_isEquivalenceEdge _ hτ₂_2)).1 (hτ₂_0 ▸ hf_R)
  obtain ⟨τ₁', hτ₁'2, hτ₁'1, hτ₁'0⟩ := exists_inverse_triangle τ₁ hτ₁_0
  have hfj : IsCocartesianEdge ((HigherToposTheory.fullSubcategory C (isoClosure P)).ι ≫ p)
      (f ≫ j) := by
    rw [← hτ₁_2, ← hτ₁'1]
    exact (isCocartesianEdge_last_iff_long _ τ₁' (hτ₁'2 ▸ hdiag)).1
      (isCocartesianEdge_of_isEquivalenceEdge _ hτ₁'0)
  have hcomp : j ≫ (HigherToposTheory.fullSubcategory C (isoClosure P)).ι ≫ p =
      (HigherToposTheory.fullSubcategory C P).ι ≫ p := by
    rw [← Category.assoc, hj]
  rw [← hcomp]
  exact Operads.isCocartesianEdge_comp j
    ((HigherToposTheory.fullSubcategory C (isoClosure P)).ι ≫ p) f
    (isCocartesianEdge_fullSubcategory_inclusion (le_isoClosure P) f) hfj

/-- Helper constructing a `(C'.ι ≫ p)`-coCartesian lift of `g` from `c` by composing the
`p`-coCartesian lift `e_c` with the fiberwise localization unit at `F c`. -/
private theorem exists_localized_cocartesian_lift (hp : IsCocartesianFibration p)
    {L : ∀ d : D _⦋0⦌, strictFiber p d ⟶
      (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d) : SSet.{u})}
    (hL : ∀ d : D _⦋0⦌, IsQuasicategoryLeftAdjoint (L d)
      (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d)).ι)
    (hTrans : ∀ (d d' : D _⦋0⦌) (g : Edge d d')
      (F : strictFiber p d ⟶ strictFiber p d') (H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C),
      IsEdgeTransport p g F H → ∀ u : (Δ[1] : SSet.{u}) ⟶ strictFiber p d,
        IsEquivalenceEdge (u ≫ L d) → IsEquivalenceEdge ((u ≫ F) ≫ L d'))
    {d d' : D _⦋0⦌} {g : Edge d d'}
    {F : strictFiber p d ⟶ strictFiber p d'} {H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (hT : IsEdgeTransport p g F H) (c : (strictFiber p d) _⦋0⦌)
    (hcP : P (HomotopyCategory.mk ((pullback.fst p (SSet.const d)).app (op ⦋0⦌) c))) :
    ∃ (f : (Δ[1] : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory C P : SSet.{u}))
      (u : (Δ[1] : SSet.{u}) ⟶ strictFiber p d') (σ : (Δ[2] : SSet.{u}) ⟶ C),
      stdSimplex.δ (2 : Fin 3) ≫ σ = lift (SSet.const c) (𝟙 _) ≫ H ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = u ≫ pullback.fst p (SSet.const d') ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = f ≫ (HigherToposTheory.fullSubcategory C P).ι ∧
      σ ≫ p = stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge ∧
      IsEquivalenceEdge (u ≫ L d') ∧
      IsCocartesianEdge ((HigherToposTheory.fullSubcategory C P).ι ≫ p) f := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := quasicategory_strictFiber (p := p) d'
  obtain ⟨H', h'₀, h'₁, hH'⟩ := (hL d').exists_unitCylinder
  let u : (Δ[1] : SSet.{u}) ⟶ strictFiber p d' := lift (SSet.const (F.app (op ⦋0⦌) c)) (𝟙 _) ≫ H'
  let e_c := lift (SSet.const c) (𝟙 (Δ[1] : SSet.{u})) ≫ H
  have he_p : e_c ≫ p = SSet.yonedaEquiv.symm g.edge := by
    rw [Category.assoc, hT.comp_eq, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
      Category.id_comp]
  have hu_src : stdSimplex.δ (1 : Fin 2) ≫ u = SSet.const (F.app (op ⦋0⦌) c) := by
    simpa using δ_one_comp_lift_const (inc := 𝟙 _) h'₀
  have hcomp : stdSimplex.δ (0 : Fin 2) ≫ e_c =
      stdSimplex.δ (1 : Fin 2) ≫ u ≫ pullback.fst p (SSet.const d') := by
    rw [δ_zero_comp_lift_const hT.ι₁_comp, ← Category.assoc, hu_src, SSet.const_comp]
    rfl
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_triangle_of_innerFibration p hcomp
    (stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge)
    (by
      rw [← Category.assoc,
        show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
        Category.id_comp, he_p])
    (by
      rw [← Category.assoc,
        show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) by decide,
        SSet.const_comp, Category.assoc, pullback.condition, SSet.comp_const]
      exact congrArg SSet.const (edgeTarget_yonedaEquiv_symm g))
  have hr : Subcomplex.range (stdSimplex.δ (1 : Fin 3) ≫ σ) ≤
      HigherToposTheory.fullSubcategory C P := by
    refine range_le_fullSubcategory_of_vertices P _ fun v ↦ ?_
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases k
    · have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σ =
          SSet.const ((pullback.fst p (SSet.const d)).app (op ⦋0⦌) c) := by
        rw [← Category.assoc,
          show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) by decide,
          Category.assoc, hσ₂, δ_one_comp_lift_const hT.ι₀_comp]
      exact (app_zero_eq_of_δ_one_comp h0).symm ▸ hcP
    · have h1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σ =
          SSet.const ((pullback.fst p (SSet.const d')).app (op ⦋0⦌)
            ((L d' ≫ (HigherToposTheory.fullSubcategory _ _).ι).app (op ⦋0⦌)
              (F.app (op ⦋0⦌) c))) := by
        rw [← Category.assoc,
          show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) by decide,
          Category.assoc, hσ₀, ← Category.assoc, δ_zero_comp_lift_const h'₁, SSet.const_comp]
      exact (app_one_eq_of_δ_zero_comp h1).symm ▸
        (mem_fullSubcategory_obj_zero (fiberProperty p P d') _).1
          ((L d').app (op ⦋0⦌) (F.app (op ⦋0⦌) c)).property
  let f : (Δ[1] : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory C P : SSet.{u}) :=
    Subcomplex.lift _ hr
  have hfι : f ≫ (HigherToposTheory.fullSubcategory C P).ι = stdSimplex.δ (1 : Fin 3) ≫ σ :=
    Subcomplex.lift_ι _ _
  exact ⟨f, u, σ, hσ₂, hσ₀, hfι.symm, hσp, (hH' _).2,
    isCocartesianEdge_of_isEquivalenceEdge_induced hp hL hTrans hT hσ₂ hσ₀ hfι.symm (hH' _).2⟩

/-- Higher Algebra, Lemma 2.2.4.11 (1): a fiberwise reflective full subcategory of a coCartesian
fibration whose fiberwise equivalences are preserved by fiber transport is a coCartesian fibration. -/
theorem isCocartesianFibration_of_fiberwise_leftAdjoint (hp : IsCocartesianFibration p)
    {L : ∀ d : D _⦋0⦌, strictFiber p d ⟶
      (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d) : SSet.{u})}
    (hL : ∀ d : D _⦋0⦌, IsQuasicategoryLeftAdjoint (L d)
      (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d)).ι)
    (hTrans : ∀ (d d' : D _⦋0⦌) (g : Edge d d')
      (F : strictFiber p d ⟶ strictFiber p d') (H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C),
      IsEdgeTransport p g F H → ∀ u : (Δ[1] : SSet.{u}) ⟶ strictFiber p d,
        IsEquivalenceEdge (u ≫ L d) → IsEquivalenceEdge ((u ≫ F) ≫ L d')) :
    IsCocartesianFibration ((HigherToposTheory.fullSubcategory C P).ι ≫ p) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge _).2
    ⟨innerFibration_fullSubcategory_ι_comp, fun g x hx ↦ ?_⟩
  let gEdge := Edge.mk' (SSet.yonedaEquiv g)
  have hg : SSet.yonedaEquiv.symm gEdge.edge = g := Equiv.symm_apply_apply _ _
  obtain ⟨F, H, hT⟩ := exists_isEdgeTransport hp gEdge
  have hx0 : p.app (op ⦋0⦌) (SSet.yonedaEquiv (x ≫ (HigherToposTheory.fullSubcategory C P).ι)) =
      D.δ (1 : Fin 2) (SSet.yonedaEquiv g) := by
    have h1 := congrArg SSet.yonedaEquiv hx
    rw [← Category.assoc, SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp] at h1
    exact h1
  let c : (strictFiber p (D.δ (1 : Fin 2) (SSet.yonedaEquiv g))) _⦋0⦌ :=
    strictFiberVertex p (SSet.yonedaEquiv (x ≫ (HigherToposTheory.fullSubcategory C P).ι)) hx0
  have hcP : P (HomotopyCategory.mk ((pullback.fst p (SSet.const _)).app (op ⦋0⦌) c)) := by
    rw [strictFiberVertex_fst]
    exact prop_fullSubcategory (SSet.yonedaEquiv x)
  obtain ⟨f, u, σ, hσ₂, -, hσ₁, hσp, -, hf⟩ :=
    exists_localized_cocartesian_lift hp hL hTrans hT c hcP
  refine ⟨f, ?_, ?_, hf⟩
  · rw [← cancel_mono (HigherToposTheory.fullSubcategory C P).ι, Category.assoc, ← hσ₁,
      ← Category.assoc,
      show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) by decide,
      Category.assoc, hσ₂, δ_one_comp_lift_const hT.ι₀_comp, strictFiberVertex_fst,
      ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  · rw [← Category.assoc, ← hσ₁, Category.assoc, hσp, ← Category.assoc,
      show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
      Category.id_comp, hg]

/-- Higher Algebra, Lemma 2.2.4.11 (2): an edge `f` of `C'` over `g : d ⟶ d'` is
`(C'.ι ≫ p)`-coCartesian if and only if its induced edge `α` in `fiber d'` is an
`L d'`-equivalence. -/
theorem isCocartesianEdge_iff_of_fiberwise_leftAdjoint (hp : IsCocartesianFibration p)
    {L : ∀ d : D _⦋0⦌, strictFiber p d ⟶
      (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d) : SSet.{u})}
    (hL : ∀ d : D _⦋0⦌, IsQuasicategoryLeftAdjoint (L d)
      (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d)).ι)
    (hTrans : ∀ (d d' : D _⦋0⦌) (g : Edge d d')
      (F : strictFiber p d ⟶ strictFiber p d') (H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C),
      IsEdgeTransport p g F H → ∀ u : (Δ[1] : SSet.{u}) ⟶ strictFiber p d,
        IsEquivalenceEdge (u ≫ L d) → IsEquivalenceEdge ((u ≫ F) ≫ L d'))
    {d d' : D _⦋0⦌} {g : Edge d d'}
    {F : strictFiber p d ⟶ strictFiber p d'} {H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (hT : IsEdgeTransport p g F H)
    {f : (Δ[1] : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory C P : SSet.{u})}
    {c : (strictFiber p d) _⦋0⦌}
    (hfp : f ≫ (HigherToposTheory.fullSubcategory C P).ι ≫ p = SSet.yonedaEquiv.symm g.edge)
    (hc : (pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌) c =
      (f ≫ (HigherToposTheory.fullSubcategory C P).ι).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))
    {α : (Δ[1] : SSet.{u}) ⟶ strictFiber p d'} {σ : (Δ[2] : SSet.{u}) ⟶ C}
    (hσ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = lift (SSet.const c) (𝟙 _) ≫ H)
    (hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = α ≫ pullback.fst p (SSet.const d'))
    (hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = f ≫ (HigherToposTheory.fullSubcategory C P).ι)
    (hσp : σ ≫ p = stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge) :
    IsCocartesianEdge ((HigherToposTheory.fullSubcategory C P).ι ≫ p) f ↔
      IsEquivalenceEdge (α ≫ L d') := by
  refine ⟨fun hf ↦ ?_, isCocartesianEdge_of_isEquivalenceEdge_induced hp hL hTrans hT hσ₂ hσ₀ hσ₁⟩
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := quasicategory_strictFiber (p := p) d'
  have : (HigherToposTheory.fullSubcategory C P : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (HigherToposTheory.fullSubcategory (strictFiber p d')
      (fiberProperty p P d') : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have := innerFibration_fullSubcategory_ι_comp (P := P) (p := p)
  have hcP : P (HomotopyCategory.mk ((pullback.fst p (SSet.const d)).app (op ⦋0⦌) c)) := by
    rw [hc]
    exact prop_fullSubcategory (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨f_loc, u, σ_loc, hloc₂, hloc₀, hloc₁, hlocp, huL, hf_loc⟩ :=
    exists_localized_cocartesian_lift hp hL hTrans hT c hcP
  -- Compare `f_loc` and `f` in `C'` via an equivalence `k` over `d'`
  have hfloc_src : stdSimplex.δ (1 : Fin 2) ≫ f_loc = stdSimplex.δ (1 : Fin 2) ≫ f := by
    rw [← cancel_mono (HigherToposTheory.fullSubcategory C P).ι, Category.assoc, Category.assoc,
      ← hloc₁, ← hσ₁, ← Category.assoc, ← Category.assoc,
      show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) by decide,
      Category.assoc, Category.assoc, hloc₂, hσ₂]
  have hfloc_p : f_loc ≫ (HigherToposTheory.fullSubcategory C P).ι ≫ p =
      SSet.yonedaEquiv.symm g.edge := by
    rw [← Category.assoc, ← hloc₁, Category.assoc, hlocp, ← Category.assoc,
      show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
      Category.id_comp]
  obtain ⟨τ, hτ₂, hτ₁, hτp⟩ := exists_triangle_of_isCocartesianEdge hf_loc f hfloc_src
    (stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge)
    (by
      rw [← Category.assoc,
        show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
        Category.id_comp, hfloc_p])
    (by
      rw [← Category.assoc,
        show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
        Category.id_comp, hfp])
  let k := stdSimplex.δ (0 : Fin 3) ≫ τ
  have hk_cocart : IsCocartesianEdge ((HigherToposTheory.fullSubcategory C P).ι ≫ p) k :=
    (isCocartesianEdge_last_iff_long _ τ (hτ₂.symm ▸ hf_loc)).2 (hτ₁.symm ▸ hf)
  have hk_p : k ≫ (HigherToposTheory.fullSubcategory C P).ι ≫ p = SSet.const d' := by
    rw [Category.assoc, hτp, ← Category.assoc,
      show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) by decide,
      SSet.const_comp]
    exact congrArg SSet.const (edgeTarget_yonedaEquiv_symm g)
  have hk_eqv : IsEquivalenceEdge k := by
    obtain ⟨a, b, e, he⟩ := Edge.exists_of_simplex (SSet.yonedaEquiv k)
    have hke : SSet.yonedaEquiv.symm e.edge = k := by
      rw [he, Equiv.symm_apply_apply]
    rw [← hke] at hk_cocart hk_p ⊢
    refine isIso_homMk_of_edge_eq e _ (Equiv.apply_symm_apply _ _).symm
      ((isIso_homMk_iff_nonempty_invStruct e).2 (nonempty_invStruct_of_isCocartesianEdge
        (p := (HigherToposTheory.fullSubcategory C P).ι ≫ p) e hk_cocart
        ((isIso_homMk_iff_nonempty_invStruct _).1 ?_)))
    refine isIso_homMk_of_edge_eq _ _ ?_ (UniversalToposSheafMorphisms.isEquivalenceEdge_const d')
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hk_p, Edge.mk'_edge, Equiv.symm_apply_apply]
  let k' : (Δ[1] : SSet.{u}) ⟶ strictFiber p d' :=
    pullback.lift (k ≫ (HigherToposTheory.fullSubcategory C P).ι)
      (stdSimplex.isTerminalObj₀.from _)
      (by rw [Category.assoc, hk_p, SSet.comp_const])
  have hk'fst : k' ≫ pullback.fst p (SSet.const d') =
      k ≫ (HigherToposTheory.fullSubcategory C P).ι :=
    pullback.lift_fst _ _ _
  have hk'_eqv : IsEquivalenceEdge k' :=
    isEquivalenceEdge_of_comp_pullback_fst (hk'fst.symm ▸
      UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hk_eqv _)
  -- Compose `u` and `k'` in `strictFiber p d'`
  have huk : stdSimplex.δ (0 : Fin 2) ≫ u = stdSimplex.δ (1 : Fin 2) ≫ k' := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hk'fst, ← hloc₀, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) by decide,
        Category.assoc, hloc₁, ← hτ₂, ← Category.assoc, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) by decide]
      simp only [k, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨ρ, hρ₂, hρ₀, -⟩ := exists_triangle_of_innerFibration
    (pullback.snd p (SSet.const d' : (Δ[0] : SSet.{u}) ⟶ D)) huk
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let v := stdSimplex.δ (1 : Fin 3) ≫ ρ
  have hvL : IsEquivalenceEdge (v ≫ L d') := by
    have h := (isEquivalenceEdge_twoOfThree (ρ ≫ L d')).1
    rw [← Category.assoc, hρ₂, ← Category.assoc, hρ₀, ← Category.assoc] at h
    exact h huL (UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hk'_eqv _)
  -- Fill the inner horn `Λ[3, 2]` in `C` to get a 2-simplex `σ'` with `δ 0 = v ≫ inc d'`
  let s₃ : (Δ[3] : SSet.{u}) ⟶ D :=
    stdSimplex.σ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge
  have hs₃_0 : stdSimplex.δ (0 : Fin 4) ≫ s₃ = SSet.const d' := by
    rw [← Category.assoc, ← Category.assoc,
      show (stdSimplex.δ (0 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3)) ≫ stdSimplex.σ (1 : Fin 2) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[2] : SSet.{u}) ⟶ Δ[1]) by decide,
      SSet.const_comp]
    exact congrArg SSet.const (edgeTarget_yonedaEquiv_symm g)
  have hs₃_1 : stdSimplex.δ (1 : Fin 4) ≫ s₃ =
      stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge := by
    rw [← Category.assoc, ← Category.assoc,
      show (stdSimplex.δ (1 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3)) ≫ stdSimplex.σ (1 : Fin 2) =
        (stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]) by decide]
  have hs₃_2 : stdSimplex.δ (2 : Fin 4) ≫ s₃ =
      stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge := by
    rw [← Category.assoc, ← Category.assoc,
      show (stdSimplex.δ (2 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3)) ≫ stdSimplex.σ (1 : Fin 2) =
        (stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]) by decide]
  have hs₃_3 : stdSimplex.δ (3 : Fin 4) ≫ s₃ =
      stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge := by
    rw [← Category.assoc, ← Category.assoc,
      show (stdSimplex.δ (3 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3)) ≫ stdSimplex.σ (1 : Fin 2) =
        (stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]) by decide]
  let G₁ (j : Fin 4) (_ : j ≠ 2) : (Δ[2] : SSet.{u}) ⟶ C :=
    if j = 0 then ρ ≫ pullback.fst p (SSet.const d')
    else if j = 1 then τ ≫ (HigherToposTheory.fullSubcategory C P).ι
    else σ_loc
  have hG₁ : horn.IsCompatible (i := (2 : Fin 4)) G₁ := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      try first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact absurd hij (by decide)
    · -- (0, 1): δ 0 ≫ G₁ 0 = δ 0 ≫ G₁ 1
      change stdSimplex.δ (0 : Fin 3) ≫ ρ ≫ pullback.fst p (SSet.const d') =
        stdSimplex.δ (0 : Fin 3) ≫ τ ≫ (HigherToposTheory.fullSubcategory C P).ι
      rw [← Category.assoc, hρ₀, hk'fst, ← Category.assoc]
    · -- (0, 3): δ 2 ≫ G₁ 0 = δ 0 ≫ G₁ 3
      change stdSimplex.δ (2 : Fin 3) ≫ ρ ≫ pullback.fst p (SSet.const d') =
        stdSimplex.δ (0 : Fin 3) ≫ σ_loc
      rw [← Category.assoc, hρ₂, hloc₀]
    · -- (1, 3): δ 2 ≫ G₁ 1 = δ 1 ≫ G₁ 3
      change stdSimplex.δ (2 : Fin 3) ≫ τ ≫ (HigherToposTheory.fullSubcategory C P).ι =
        stdSimplex.δ (1 : Fin 3) ≫ σ_loc
      rw [← Category.assoc, hτ₂, hloc₁]
  have sq₁ : CommSq hG₁.desc (horn 3 (2 : Fin 4)).ι p s₃ := ⟨by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, hG₁.ι_desc, ← Category.assoc, horn.ι_ι]
    fin_cases j
    · change (ρ ≫ pullback.fst p (SSet.const d')) ≫ p = stdSimplex.δ (0 : Fin 4) ≫ s₃
      rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, hs₃_0]
    · change (τ ≫ (HigherToposTheory.fullSubcategory C P).ι) ≫ p = stdSimplex.δ (1 : Fin 4) ≫ s₃
      rw [Category.assoc, hτp, hs₃_1]
    · exact absurd rfl hj
    · change σ_loc ≫ p = stdSimplex.δ (3 : Fin 4) ≫ s₃
      rw [hlocp, hs₃_3]⟩
  obtain ⟨W⟩ := ((mem_innerFibrations p _
    (innerHornInclusions.intro (2 : Fin 4) (by decide) (by decide))).sq_hasLift sq₁).exists_lift
  have hW_j (j : Fin 4) (hj : j ≠ 2) : stdSimplex.δ j ≫ W.l = G₁ j hj := by
    rw [← horn.ι_ι (2 : Fin 4) j hj, Category.assoc, W.fac_left, hG₁.ι_desc]
  let σ' : (Δ[2] : SSet.{u}) ⟶ C := stdSimplex.δ (2 : Fin 4) ≫ W.l
  have hσ'₂ : stdSimplex.δ (2 : Fin 3) ≫ σ' = lift (SSet.const c) (𝟙 _) ≫ H := by
    rw [← Category.assoc,
      show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
        stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) by decide,
      Category.assoc, hW_j 3 (by decide)]
    exact hloc₂
  have hσ'₁ : stdSimplex.δ (1 : Fin 3) ≫ σ' = f ≫ (HigherToposTheory.fullSubcategory C P).ι := by
    rw [← Category.assoc,
      show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
        stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) by decide,
      Category.assoc, hW_j 1 (by decide)]
    change stdSimplex.δ (1 : Fin 3) ≫ τ ≫ (HigherToposTheory.fullSubcategory C P).ι = _
    rw [← Category.assoc, hτ₁]
  have hσ'₀ : stdSimplex.δ (0 : Fin 3) ≫ σ' = v ≫ pullback.fst p (SSet.const d') := by
    rw [← Category.assoc,
      show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
        stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) by decide,
      Category.assoc, hW_j 0 (by decide)]
    change stdSimplex.δ (1 : Fin 3) ≫ ρ ≫ pullback.fst p (SSet.const d') = _
    rw [← Category.assoc]
  have hσ'p : σ' ≫ p = stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge := by
    rw [Category.assoc, W.fac_right, hs₃_2]
  -- Fill the outer horn `Λ[3, 0]` in `C` using `IsCocartesianEdge p e_c` to relate `α` and `v`
  let G₂ (j : Fin 4) (_ : j ≠ 0) : (Δ[2] : SSet.{u}) ⟶ C :=
    if j = 1 then stdSimplex.σ (1 : Fin 2) ≫ f ≫ (HigherToposTheory.fullSubcategory C P).ι
    else if j = 2 then σ'
    else σ
  have hG₂ : horn.IsCompatible (i := (0 : Fin 4)) G₂ := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      try first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact absurd hij (by decide)
    · -- (1, 2): δ 1 ≫ G₂ 1 = δ 1 ≫ G₂ 2
      change stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫
          f ≫ (HigherToposTheory.fullSubcategory C P).ι =
        stdSimplex.δ (1 : Fin 3) ≫ σ'
      rw [hσ'₁, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
        Category.id_comp]
    · -- (1, 3): δ 2 ≫ G₂ 1 = δ 1 ≫ G₂ 3
      change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫
          f ≫ (HigherToposTheory.fullSubcategory C P).ι =
        stdSimplex.δ (1 : Fin 3) ≫ σ
      rw [hσ₁, ← Category.assoc,
        show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) by decide,
        Category.id_comp]
    · -- (2, 3): δ 2 ≫ G₂ 2 = δ 2 ≫ G₂ 3
      change stdSimplex.δ (2 : Fin 3) ≫ σ' = stdSimplex.δ (2 : Fin 3) ≫ σ
      rw [hσ'₂, hσ₂]
  have sq₂ : CommSq hG₂.desc (horn 3 (0 : Fin 4)).ι p s₃ := ⟨by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, hG₂.ι_desc, ← Category.assoc, horn.ι_ι]
    fin_cases j
    · exact absurd rfl hj
    · change (stdSimplex.σ (1 : Fin 2) ≫ f ≫ (HigherToposTheory.fullSubcategory C P).ι) ≫ p =
        stdSimplex.δ (1 : Fin 4) ≫ s₃
      rw [Category.assoc, Category.assoc, hfp, hs₃_1]
    · change σ' ≫ p = stdSimplex.δ (2 : Fin 4) ≫ s₃
      rw [hσ'p, hs₃_2]
    · change σ ≫ p = stdSimplex.δ (3 : Fin 4) ≫ s₃
      rw [hσp, hs₃_3]⟩
  obtain ⟨L₃⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p _).1
    (hT.isCocartesianEdge c) 1 sq₂ (by
      rw [firstOuterHornInitialEdge_one, Category.assoc, hG₂.ι_desc]
      exact hσ₂)).exists_lift
  have hL₃_j (j : Fin 4) (hj : j ≠ 0) : stdSimplex.δ j ≫ L₃.l = G₂ j hj := by
    rw [← horn.ι_ι (0 : Fin 4) j hj, Category.assoc, L₃.fac_left, hG₂.ι_desc]
  let θ : (Δ[2] : SSet.{u}) ⟶ strictFiber p d' :=
    pullback.lift (stdSimplex.δ (0 : Fin 4) ≫ L₃.l) (stdSimplex.isTerminalObj₀.from _)
      (by rw [Category.assoc, L₃.fac_right, hs₃_0, SSet.comp_const])
  have hθ_fst : θ ≫ pullback.fst p (SSet.const d') = stdSimplex.δ (0 : Fin 4) ≫ L₃.l :=
    pullback.lift_fst _ _ _
  have hθ₂ : stdSimplex.δ (2 : Fin 3) ≫ θ = α := by
    apply pullback.hom_ext
    · rw [Category.assoc, hθ_fst, ← Category.assoc,
        show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
          stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) by decide,
        Category.assoc, hL₃_j 3 (by decide)]
      exact hσ₀
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hθ₁ : stdSimplex.δ (1 : Fin 3) ≫ θ = v := by
    apply pullback.hom_ext
    · rw [Category.assoc, hθ_fst, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
          stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) by decide,
        Category.assoc, hL₃_j 2 (by decide)]
      exact hσ'₀
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hθ₀ : IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ θ) := by
    refine isEquivalenceEdge_of_comp_pullback_fst ?_
    rw [Category.assoc, hθ_fst, ← Category.assoc,
      show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
        stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) by decide,
      Category.assoc, hL₃_j 1 (by decide)]
    change IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫
      f ≫ (HigherToposTheory.fullSubcategory C P).ι)
    rw [← Category.assoc,
      show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) by decide,
      SSet.const_comp]
    exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _
  have h := (isEquivalenceEdge_twoOfThree (θ ≫ L d')).2
  simp only [← Category.assoc, hθ₁, hθ₂] at h
  exact h (UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hθ₀ _) hvL

end

end HigherAlgebra.Localization
