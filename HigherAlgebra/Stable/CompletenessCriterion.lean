module

public import HigherAlgebra.Quasicategories.MappingSpaceFamilies
public import HigherAlgebra.Stable.LeftCompletionFunctor
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.TransformationMappingSpaces
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.OrthogonalObjects
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter6.HypercompleteModelPresentation
import HigherToposTheory.Chapter6.LocalicLeftRestriction
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# A criterion for left completeness

Let `C` be a stable quasicategory with a t-structure and let `θ` be a canonical functor to the left
completion, so `θ x` is the tower of the truncations `τ≤-n x`. We show that `θ` is an equivalence
under two conditions on diagrams indexed by the integers. First, every map in the homotopy category
from a constant diagram to a diagram `r` with `r n` in `C≥c-n` for all `n` is zero. Second, for each
tower `y` there is a map from a constant diagram to `y` whose value at `n` is the truncation
`τ≤-n`, for all `n`.

The functor that sends `x` to the constant diagram on `x` is fully faithful. The constant diagrams
are, up to equivalence, the diagrams all of whose maps are equivalences, and on them the evaluation
at `0` is an inverse. The natural transformation from the constant diagram to `θ x` is a pointwise
truncation, and by the first condition its fiber receives no maps from constant diagrams. So
composition with it is an equivalence on both sides, and `θ` is fully faithful. By the second
condition each tower is the truncation of a constant diagram, so `θ` is essentially surjective.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.LocalEquivalences (nativePrecomposition)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homotopyPrecomp
  homEdge_homotopyPrecomp areHomotopic_of_homotopy areHomotopic_of_comp_fullSubcategory_ι)
open HigherToposTheory.WeakExponentialLimit (constantDiagrams)
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}}

/-- The maps of a constant diagram are degenerate. -/
theorem towerEdge_constantDiagrams (x : C _⦋0⦌) {m n : ℤ} (h : m ≤ n) :
    SSet.yonedaEquiv.symm (towerEdge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) h).edge =
      SSet.const x := by
  rw [yonedaEquiv_symm_towerEdge, constantDiagrams_app, constVertex,
    Equiv.symm_apply_apply, SSet.comp_const]

/-- The constant diagram on the value of `x` at `n` is the diagram `x` composed with the constant
function `n`. -/
theorem evalAtVertex_constantDiagrams (n : ℤ) :
    evalAtVertex (intVertex n) C ≫ constantDiagrams intNerve C =
      reindexDiagram C (fun _ ↦ n) monotone_const := by
  have h : intMap.{u} (fun _ ↦ n) monotone_const = SSet.const (intVertex n) :=
    intNerve_hom_ext fun x ↦ by rw [level_intMap, const_app_zero_vertex, level_intVertex]
  apply uncurry_injective
  rw [reindexDiagram, uncurry_pre, h, uncurry_natural_left, constantDiagrams, uncurry_curry]
  have h' : (SSet.const (intVertex n) : intNerve.{u} ⟶ intNerve) ▷ (ihom intNerve.{u}).obj C =
      snd _ _ ≫ lift (SSet.const (intVertex n)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [h', Category.assoc]
  exact CartesianMonoidalCategory.whiskerLeft_snd _ _

variable [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- The transformation between two reindexed diagrams is invertible on the diagrams all of whose
maps are equivalences. -/
private theorem areHomotopic_reindexDiagram {A : SSet.{u}} (i : A ⟶ (ihom intNerve.{u}).obj C)
    (hi : ∀ (x : A _⦋0⦌) (m n : ℤ) (h : m ≤ n),
      IsIso (homMk (towerEdge (i.app (op ⦋0⦌) x) h)))
    (v w : ℤ → ℤ) (hv : Monotone v) (hw : Monotone w) (h : ∀ n, v n ≤ w n) :
    AreHomotopic (i ≫ reindexDiagram C v hv) (i ≫ reindexDiagram C w hw) := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨η, hη⟩ := exists_homotopy_reindexDiagram C v w hv hw h
  refine areHomotopic_of_homotopy (homotopyPrecomp i η) fun x ↦ ?_
  rw [homEdge_homotopyPrecomp]
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun k ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n, intVertex n = k := ⟨_, intVertex_level k⟩
  refine isIso_homMk_of_edge_eq (towerEdge (i.app (op ⦋0⦌) x) (h n)) _ ?_ (hi x _ _ (h n))
  apply SSet.yonedaEquiv.symm.injective
  rw [← hη, ← Category.assoc, ← homEdge_yoneda η]
  exact (yonedaEquiv_symm_edge_map _ _).symm

/-- The functor that sends an object to its constant diagram is fully faithful. -/
theorem isFullyFaithful_constantDiagrams :
    SimplicialMap.IsFullyFaithful (constantDiagrams intNerve C) := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  -- The constant diagrams are the diagrams all of whose maps are equivalences.
  let D := fullSubcategory ((ihom intNerve.{u}).obj C) fun X ↦ ∀ (m n : ℤ) (h : m ≤ n),
    IsIso (homMk (towerEdge (SSet.HomotopyCategory.objEquiv X) h))
  have : (D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hD (x : (D : SSet.{u}) _⦋0⦌) (m n : ℤ) (h : m ≤ n) :
      IsIso (homMk (towerEdge (D.ι.app (op ⦋0⦌) x) h)) :=
    (mem_fullSubcategory_obj_zero _ _).1 x.2 m n h
  let c : C ⟶ (D : SSet.{u}) := SSet.Subcomplex.lift (constantDiagrams intNerve C)
    (range_le_fullSubcategory_of_vertices _ _ fun x m n h ↦ by
      exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.const x))) _
        ((congrArg SSet.yonedaEquiv (towerEdge_constantDiagrams x h)).symm.trans
          (Equiv.apply_symm_apply _ _)) (isEquivalenceEdge_const x))
  have hc : c ≫ D.ι = constantDiagrams intNerve C := SSet.Subcomplex.lift_ι _ _
  let e : (D : SSet.{u}) ⟶ C := D.ι ≫ evalAtVertex (intVertex 0) C
  have h₁ : c ≫ e = 𝟙 C := by
    rw [← constantDiagrams_comp_evalAtVertex (intVertex 0), ← hc, Category.assoc]
  have h₂ : AreHomotopic (e ≫ c) (𝟙 _) := by
    refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
    rw [Category.assoc, hc, Category.assoc, evalAtVertex_constantDiagrams, Category.id_comp]
    have ha := areHomotopic_reindexDiagram D.ι hD id (fun n ↦ max n 0) monotone_id
      (monotone_id.max monotone_const) fun n ↦ le_max_left n 0
    have hb := areHomotopic_reindexDiagram D.ι hD (fun _ ↦ 0) (fun n ↦ max n 0) monotone_const
      (monotone_id.max monotone_const) fun n ↦ le_max_right n 0
    have hid : reindexDiagram C id monotone_id = 𝟙 _ := by
      rw [reindexDiagram, intMap_id, MonoidalClosed.pre_id]
      rfl
    rw [hid, Category.comp_id] at ha
    exact hb.trans ha.symm
  have hce : SSet.categoricalEquivalences c := by
    refine (SSet.categoricalEquivalences_iff_exists_inverse c).2 ⟨e, ?_, ?_⟩
    · rw [h₁]
    · exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂
  rw [← hc]
  exact ((SimplicialMap.isGeometricEquivalence_iff c).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences c).2 hce)).1.comp
      (isFullyFaithful_fullSubcategory_ι _)

omit [C.Quasicategory] in
private theorem lift_curry_evalAtVertex (g : (intNerve.{u} ⊗ C) ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (x : C _⦋0⦌) (k : intNerve.{u} _⦋0⦌) :
    (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ curry ((α_ intNerve C Δ[1]).inv ≫ g)) ≫
      evalAtVertex k C = lift (SSet.const (k, x)) (𝟙 _) ≫ g := by
  rw [comp_evalAtVertex, uncurry_natural_left, uncurry_curry]
  rfl

omit [C.Quasicategory] in
/-- The natural transformation of a canonical functor to the left completion, as a transformation
from the constant diagrams to the towers. -/
private theorem IsLeftCompletionFunctor.exists_homotopy {θ : C ⟶ leftCompletion Q}
    (hθ : IsLeftCompletionFunctor Q θ) :
    ∃ η : SSet.Homotopy (constantDiagrams intNerve C) (θ ≫ (leftCompletion Q).ι),
      ∀ (x : C _⦋0⦌) (k : intNerve.{u} _⦋0⦌), IsLocalizationMorphism (shift Q (-level k))
        (SSet.yonedaEquiv.symm ((homEdge η x).map (evalAtVertex k C)).edge) := by
  obtain ⟨η, hη⟩ := hθ
  let ζ : SSet.Homotopy (constantDiagrams intNerve C) (θ ≫ (leftCompletion Q).ι) :=
    ⟨curry ((α_ intNerve C (Δ[1] : SSet.{u})).inv ≫ η.h),
      (curry_natural_left _ _).symm.trans (congrArg curry η.h₀),
      (curry_natural_left _ _).symm.trans ((congrArg curry η.h₁).trans (curry_uncurry _)),
      ((SSet.Subcomplex.isInitialBot).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩
  refine ⟨ζ, fun x k ↦ ?_⟩
  have h₁ := hη (level k) x
  rw [intVertex_level] at h₁
  have h₂ := lift_curry_evalAtVertex η.h x k
  have h₃ : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫
      curry ((α_ intNerve C (Δ[1] : SSet.{u})).inv ≫ η.h) =
        SSet.yonedaEquiv.symm (homEdge ζ x).edge := (homEdge_yoneda ζ x).symm
  rw [yonedaEquiv_symm_edge_map, ← h₃]
  exact (congrArg (IsLocalizationMorphism _) h₂).mpr h₁

/-- **Criterion for left completeness.** Let `θ` be a canonical functor to the left completion of a
stable quasicategory with a t-structure. Assume that a constant diagram has only the zero map to a
diagram `r` with `r n` in `P[c-n]` for all `n`, and that for each tower `y` there is a map from a
constant diagram to `y` whose value at each `n` is a localization with respect to `Q[-n]`. Then `θ`
is a categorical equivalence. -/
theorem IsLeftCompletionFunctor.categoricalEquivalences (hC : IsStable C) (h : IsTStructure P Q)
    {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ)
    (hK : ∀ (c : ℤ) (z : C _⦋0⦌) (r : ((ihom intNerve.{u}).obj C) _⦋0⦌),
      diagonalShift P c (mk r) →
        Subsingleton (mk ((constantDiagrams intNerve C).app (op ⦋0⦌) z) ⟶ mk r))
    (hT : ∀ y ∈ (leftCompletion Q).obj (op ⦋0⦌),
      ∃ (x : C _⦋0⦌) (e : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) y),
        ∀ n : ℤ, IsLocalizationMorphism (shift Q (-n))
          (SSet.yonedaEquiv.symm (e.map (evalAtVertex (intVertex n) C)).edge)) :
    SSet.categoricalEquivalences θ := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hE := hC.functorCategory intNerve.{u}
  obtain ⟨η, hη⟩ := hθ.exists_homotopy
  have hpair (k : intNerve.{u} _⦋0⦌) := h.isTruncationPair_add_one hC (-level k)
  have hmono {k l : intNerve.{u} _⦋0⦌} (e : Edge k l) : shift Q (-level l) ≤ shift Q (-level k) :=
    h.shift_right_mono hC (neg_le_neg (level_le e))
  have hloc {x y : ((ihom intNerve.{u}).obj C) _⦋0⦌} (e : Edge x y)
      (he : ∀ k, IsLocalizationMorphism (shift Q (-level k))
        (SSet.yonedaEquiv.symm (e.map (evalAtVertex k C)).edge)) :
      IsLocalizationMorphism (pointwiseProperty fun k ↦ shift Q (-level k))
        (SSet.yonedaEquiv.symm e.edge) :=
    isLocalizationMorphism_pointwiseProperty hC hpair hmono e he
  -- The classes for the fibers of the localizations.
  let A : ObjectProperty ((ihom intNerve.{u}).obj C).HomotopyCategory :=
    fun X ↦ ∃ c, diagonalShift P c X
  have hA {x y : ((ihom intNerve.{u}).obj C) _⦋0⦌} (hs : IsSuspension x y) :
      A (mk x) ↔ A (mk y) := by
    have key (c : ℤ) : diagonalShift P c (mk x) ↔ diagonalShift P (c + 1) (mk y) := by
      refine forall_congr' fun k ↦ ?_
      have := (hs.map hE hC (isExact_evalAtVertex hC k)).shift_one_iff hC
        (isClosedUnderIsomorphisms_shift hC h.1 (c - level k))
      rw [shift_shift hC h.1, sub_add_eq_add_sub] at this
      exact this.symm
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c + 1, (key c).1 hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨c - 1, (key _).2 (by simpa using hc)⟩⟩
  have hT' : SimplicialMap.IsFullyFaithful (θ ≫ (leftCompletion Q).ι) := by
    refine isFullyFaithful_of_homotopy η (fun x y ↦ ?_) (fun x y ↦ ?_)
      isFullyFaithful_constantDiagrams
    · exact ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).1
        (hloc _ (hη x))).2 _ (hloc _ (hη y)).prop_target
    · obtain ⟨r, f, hf⟩ := hE.exists_hasFiberSequence_left (homEdge η y)
      refine hf.isIso_nativePrecomposition_opEdge hE hA ⟨1, ?_⟩ fun a ⟨c, hc⟩ ↦ hK c x a hc
      have := pointwiseProperty_of_isLocalizationMorphism hC hpair hf (hη y)
      intro k
      rw [sub_eq_neg_add]
      exact this k
  refine categoricalEquivalences_of_fullyFaithful_comp rfl hT'
    (isFullyFaithful_fullSubcategory_ι _) fun y ↦ ?_
  obtain ⟨x, e, he⟩ := hT y.1 y.2
  obtain ⟨m, hm, -⟩ := (hloc _ (hη x)).exists_isIso_comp (hloc e fun k ↦ by
    have := he (level k)
    rwa [intVertex_level] at this)
  exact ⟨x, ⟨@asIso _ _ _ _ (homMk m) hm⟩⟩

end HigherAlgebra.Stable
