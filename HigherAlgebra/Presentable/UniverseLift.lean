module

public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.SmallAccessibleIdempotentComplete
-- The comparisons of mapping spaces, of undercategories and of cones with their lifts to an
-- arbitrary larger universe are private there.
import all HigherToposTheory.Chapter6.ConnectivityUniverseLift
import all HigherToposTheory.Chapter6.SlicePresentability
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Presentability and universe lifts

Let `C` be a quasicategory, and lift it to a larger universe. We compare presentability of `C` with
presentability of the lift, for a fixed universe of small sets.

* If the lift is presentable, then so is `C` (`isPresentableQuasicategory_of_uliftFunctor`). There
  is no condition on the universes. If small sets lie in the universe of `C`, then the small
  subcategory of compact objects, the small filtered diagrams and the mapping spaces all descend.
  Otherwise every simplicial set in the universe of `C` is small, and then `C` is accessible because
  it is idempotent complete.
* If `C` is presentable and its universe contains the universe of small sets as an element, then the
  lift is presentable (`isPresentableQuasicategory_uliftFunctor_obj`). Here we lift a presentation
  of `C` by an `∞`-category of Ind-objects.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (fullyFaithfulSSetULift uliftStdIso quasicategory_ulift_iff)
open HigherToposTheory.IndAmbient (liftUnderIso liftUnderIso_projection lift_const)
open scoped Simplicial CategoryTheory.Prod

universe w v u

namespace HigherAlgebra.Presentable

private abbrev Lift := SSet.uliftFunctor.{v, u}

private theorem univLE_or_univLE : UnivLE.{w, u} ∨ UnivLE.{u, w} := by
  by_contra! h
  obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ : (∃ α : Type w, ¬ Small.{u} α) ∧ ∃ β : Type u, ¬ Small.{w} β :=
    ⟨by_contra fun h' ↦ h.1 ⟨fun α ↦ by_contra fun hα ↦ h' ⟨α, hα⟩⟩,
      by_contra fun h' ↦ h.2 ⟨fun β ↦ by_contra fun hβ ↦ h' ⟨β, hβ⟩⟩⟩
  rcases le_total (Cardinal.lift.{u} (Cardinal.mk α)) (Cardinal.lift.{w} (Cardinal.mk β)) with h | h
  · obtain ⟨f⟩ := Cardinal.lift_mk_le'.1 h
    exact hα (small_of_injective f.injective)
  · obtain ⟨f⟩ := Cardinal.lift_mk_le'.1 h
    exact hβ (small_of_injective f.injective)

private theorem isKappaFiltered_lift {K : SSet.{u}} {κ : Cardinal.{w}} :
    IsKappaFiltered (Lift.{v}.obj K) κ ↔ IsKappaFiltered K κ := by
  rw [isKappaFiltered_iff_shared, isKappaFiltered_iff_shared]
  exact LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K κ

/-- A small simplicial set in the larger universe is the lift of a small simplicial set, if small
sets lie in the smaller universe. -/
private theorem exists_lift_iso [UnivLE.{w, u}] (K : SSet.{max u v})
    [hK : FunctorToTypes.Small.{w} K] :
    ∃ (J : SSet.{u}) (_ : FunctorToTypes.Small.{w} J), Nonempty (Lift.{v}.obj J ≅ K) := by
  have : FunctorToTypes.Small.{u} K := fun d ↦ small_map (equivShrink.{w} (K.obj d))
  let e := IndAmbient.shrinkLiftIso.{u, v} K
  exact ⟨_, fun d ↦ small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective), ⟨e⟩⟩

variable {C : SSet.{u}}

private theorem exists_colimit_of_lift {K : SSet.{u}} (d : K ⟶ C)
    (h : ∃ q : simplicialRightCone (Lift.{v}.obj K) ⟶ Lift.{v}.obj C,
      simplicialRightConeDiagram.app (Lift.{v}.obj K) ≫ q = Lift.{v}.map d ∧ IsColimitDiagram q) :
    ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q := by
  obtain ⟨q, hq, hq'⟩ := h
  refine ⟨IndAmbient.descendCone.{u, v} q, fullyFaithfulSSetULift.{u, v}.map_injective ?_, ?_⟩
  · refine (IndAmbient.liftCone_diagram.{u, v} _).symm.trans ?_
    rw [IndAmbient.liftCone_descendCone]
    exact hq
  · rwa [← IndAmbient.isColimitDiagram_liftCone_iff.{u, v}, IndAmbient.liftCone_descendCone]

/-- If the lift of a quasicategory to a larger universe has small colimits, then so does the
quasicategory. -/
theorem admitsSmallColimits_of_uliftFunctor
    (h : PresheafAmbient.AdmitsSmallColimits.{w} ((SSet.uliftFunctor.{v, u}).obj C)) :
    PresheafAmbient.AdmitsSmallColimits.{w} C := fun {K} _ d ↦
  have := IndAmbient.small_lift.{u, v, w} K
  exists_colimit_of_lift.{v} d (h _)

variable [C.Quasicategory]

private theorem hasSmallKappaFilteredColimits_of_lift {κ : Cardinal.{w}}
    (h : HasSmallKappaFilteredColimits.{max u v, w, w} (Lift.{v}.obj C) κ) :
    HasSmallKappaFilteredColimits.{u, w, w} C κ where
  quasicategory := inferInstance
  isRegular := h.isRegular
  exists_colimit {K} _ hK d :=
    have := IndAmbient.small_lift.{u, v, w} K
    exists_colimit_of_lift.{v} d (h.exists_colimit (isKappaFiltered_lift.2 hK) _)

private theorem isKappaCompactObject_of_lift {κ : Cardinal.{w}} {x : C _⦋0⦌}
    (h : IsKappaCompactObject.{max u v, w, w} (C := Lift.{v}.obj C) κ (ULift.up x)) :
    IsKappaCompactObject.{u, w, w} κ x := by
  have := (quasicategory_ulift_iff.{u, v} C).2 inferInstance
  refine ⟨hasSmallKappaFilteredColimits_of_lift.{w, v} h.1, fun {K} _ hK c hc ↦ ?_⟩
  have := IndAmbient.small_lift.{u, v, w} K
  have h' := h.2 (isKappaFiltered_lift.2 hK) (IndAmbient.liftCone.{u, v} c)
    ((IndAmbient.isColimitDiagram_liftCone_iff.{u, v} c).2 hc)
  exact (isColimitDiagram_compactTestCone_iff x c).2
    ((geometric_pullback_liftCone_iff _ c _ (liftUnderIso.{u, v} x)
      (liftUnderIso_projection.{u, v} x)).1 ((isColimitDiagram_compactTestCone_iff _ _).1 h'))

private theorem isEssentiallySmallSpace_of_lift [UnivLE.{w, u}] {X : SSet.{u}}
    (h : IsEssentiallySmallSpace.{w} (Lift.{v}.obj X)) : IsEssentiallySmallSpace.{w} X := by
  obtain ⟨K, _, _, f, hf⟩ := h
  obtain ⟨J, hJ, ⟨e⟩⟩ := exists_lift_iso.{w, v, u} K
  refine ⟨J, hJ, (LeanFormalizations.Quasicategories.kanComplex_ulift_iff J).1
    (kanComplex_of_iso e), fullyFaithfulSSetULift.{u, v}.preimage (e.hom ≫ f), ?_⟩
  rw [← simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, v}]
  refine (congrArg _ (fullyFaithfulSSetULift.{u, v}.map_preimage _)).mpr ?_
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (MorphismProperty.of_isIso simplicialGeometricWeakEquivalences e.hom) hf

omit [C.Quasicategory] in
private theorem isLocallySmallQuasicategory_of_lift [UnivLE.{w, u}]
    (h : IsLocallySmallQuasicategory.{w} (Lift.{v}.obj C)) : IsLocallySmallQuasicategory.{w} C :=
  fun x y ↦ isEssentiallySmallSpace_of_lift.{w, v} (essentiallySmallSpace_iso
    (liftRightMappingIso.{u, v} x y).symm (h (ULift.up x) (ULift.up y)))

/-- Accessibility descends from a larger universe, if small sets lie in the smaller universe. -/
private theorem isAccessibleQuasicategory_of_lift [UnivLE.{w, u}]
    (h : IsAccessibleQuasicategory.{w} (Lift.{v}.obj C)) : IsAccessibleQuasicategory.{w} C := by
  have := (quasicategory_ulift_iff.{u, v} C).2 inferInstance
  obtain ⟨hs, κ, hκ, B, _, _, f, hf, hc, hg⟩ := h
  let ff := fullyFaithfulSSetULift.{u, v}
  obtain ⟨B₀, hB₀, ⟨e⟩⟩ := exists_lift_iso.{w, v, u} B
  have : (Lift.{v}.obj B₀).Quasicategory := quasicategory_of_iso e
  have hq : B₀.Quasicategory := (quasicategory_ulift_iff.{u, v} B₀).1 inferInstance
  let f₀ : B₀ ⟶ C := ff.preimage (e.hom ≫ f)
  have hf₀ : Lift.{v}.map f₀ = e.hom ≫ f := ff.map_preimage _
  refine ⟨isLocallySmallQuasicategory_of_lift.{w, v} hs, κ,
    hasSmallKappaFilteredColimits_of_lift.{w, v} hκ, B₀, hq, hB₀, f₀, ?_, fun b ↦ ?_, fun x ↦ ?_⟩
  · rw [← isFullyFaithful_ulift_iff.{u, v}, hf₀]
    exact isFullyFaithful_comp ((SimplicialMap.isGeometricEquivalence_iff e.hom).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso e.hom))).1 hf
  · refine isKappaCompactObject_of_lift.{w, v} ?_
    have h := hc (e.hom.app (op ⦋0⦌) (ULift.up b))
    change IsKappaCompactObject κ ((e.hom ≫ f).app (op ⦋0⦌) (ULift.up b)) at h
    rwa [← hf₀] at h
  · obtain ⟨K, _, hK, d, c, hcd, hc', ⟨i⟩⟩ := hg (ULift.up x)
    obtain ⟨J, hJ, ⟨a⟩⟩ := exists_lift_iso.{w, v, u} K
    let c' : simplicialRightCone (Lift.{v}.obj J) ⟶ Lift.{v}.obj C :=
      simplicialJoinBifunctor.map (a.hom ×ₘ 𝟙 Δ[0]) ≫ c
    let c₀ : simplicialRightCone J ⟶ C := IndAmbient.descendCone.{u, v} c'
    have hc₀ : IndAmbient.liftCone.{u, v} c₀ = c' := IndAmbient.liftCone_descendCone c'
    refine ⟨J, hJ, isKappaFiltered_lift.{w, v}.1 ((isKappaFiltered_iff_of_iso a κ).2 hK),
      ff.preimage (a.hom ≫ d ≫ e.inv), c₀, ff.map_injective ?_, ?_, ?_⟩
    · refine (IndAmbient.liftCone_diagram.{u, v} c₀).symm.trans ?_
      refine Eq.trans ?_ (Lift.{v}.map_comp _ _).symm
      refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (ff.map_preimage _) hf₀).symm
      rw [hc₀]
      have ha : simplicialRightConeDiagram.app (Lift.{v}.obj J) ≫ c' =
          a.hom ≫ simplicialRightConeDiagram.app K ≫ c := by
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c)
          (simplicialRightConeDiagram.naturality a.hom).symm).trans (Category.assoc _ _ _))
      rw [ha, hcd, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    · rw [← IndAmbient.isColimitDiagram_liftCone_iff.{u, v}, hc₀]
      exact (isColimitDiagram_precomp_iso_iff a c).2 hc'
    · refine (homotopyCategory_ulift_iso_iff.{u, v} (C := C) _ _).1 ?_
      have h : simplicialJoinInr _ Δ[0] ≫ c' = (uliftStdIso.{u, v} ⦋0⦌).inv ≫
          Lift.{v}.map (simplicialJoinInr J Δ[0] ≫ c₀) := by
        rw [← hc₀]
        exact IndAmbient.liftCone_point.{u, v} c₀
      have hr : simplicialJoinInr _ Δ[0] ≫ c' = simplicialJoinInr K Δ[0] ≫ c :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c)
          ((simplicialJoinInr_naturality a.hom (𝟙 Δ[0])).trans (Category.id_comp _)))
      rw [hr] at h
      have h' : c.app (op ⦋0⦌) (simplicialRightConeVertex K) =
          ULift.up (c₀.app (op ⦋0⦌) (simplicialRightConeVertex J)) :=
        congrArg (fun m ↦ SSet.yonedaEquiv m) h
      exact ⟨eqToIso (congrArg _ h'.symm) ≪≫ i⟩

/-- A quasicategory in a universe of small sets that has small colimits is accessible. -/
private theorem isAccessibleQuasicategory_of_univLE [UnivLE.{u, w}]
    (h : PresheafAmbient.AdmitsSmallColimits.{w} C) : IsAccessibleQuasicategory.{w} C := by
  have hs (K : SSet.{u}) : FunctorToTypes.Small.{w} K := fun n ↦ UnivLE.small (K.obj n)
  have hc {κ : Cardinal.{u}} (hκ : κ.IsRegular) : HasSmallKappaFilteredColimits.{u, u, u} C κ :=
    ⟨inferInstance, hκ, fun {K} _ _ d ↦ have := hs K; h (K := K) d⟩
  obtain ⟨-, κ, hκ, B, hB, -, f, hf, hf', hg⟩ :=
    (isAccessibleQuasicategory_iff_isIdempotentComplete C).2
      (hc Cardinal.isRegular_aleph0).isIdempotentComplete
  let τ : Cardinal.{w} := Cardinal.mk (Shrink.{w} κ.out)
  have hτ : Cardinal.lift.{u} τ = Cardinal.lift.{w} κ := by
    rw [← Cardinal.mk_out κ]
    exact (Cardinal.lift_mk_eq'.2 ⟨equivShrink.{w} κ.out⟩).symm.trans (by simp)
  have hf₁ (K : SSet.{u}) : IsKappaFiltered K τ ↔ IsKappaFiltered K κ := by
    rw [← isKappaFiltered_lift_iff.{u, w, u} K τ, hτ, isKappaFiltered_lift_iff]
  have hτ' : τ.IsRegular := by
    rw [← Cardinal.isRegular_lift_iff.{u}, hτ, Cardinal.isRegular_lift_iff]
    exact hκ.isRegular
  have hc' : HasSmallKappaFilteredColimits.{u, w, w} C τ :=
    ⟨inferInstance, hτ', fun {K} _ _ d ↦ h (K := K) d⟩
  refine ⟨fun x y ↦ ⟨rightMappingSpace x y, hs _, rightMappingSpace_kanComplex x y, 𝟙 _,
    simplicialGeometricWeakEquivalences.id_mem _⟩, τ, hc', B, hB, hs B, f, hf,
      fun b ↦ ⟨hc', fun {K} _ hK c hc ↦ ?_⟩, fun x ↦ ?_⟩
  · have : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
    exact (hf' b).2 ((hf₁ K).1 hK) c hc
  · obtain ⟨K, -, hK, d⟩ := hg x
    exact ⟨K, hs K, (hf₁ K).2 hK, d⟩

/-- If the lift of a quasicategory to a larger universe is presentable, then so is the
quasicategory. The universe of the small sets is arbitrary. -/
theorem isPresentableQuasicategory_of_uliftFunctor
    (h : IsPresentableQuasicategory.{w} ((SSet.uliftFunctor.{v, u}).obj C)) :
    IsPresentableQuasicategory.{w} C := by
  have hc : PresheafAmbient.AdmitsSmallColimits.{w} C :=
    admitsSmallColimits_of_uliftFunctor.{w, v} h.2
  refine ⟨?_, hc⟩
  rcases univLE_or_univLE.{w, u} with _ | _
  · exact isAccessibleQuasicategory_of_lift.{w, v} h.1
  · exact isAccessibleQuasicategory_of_univLE hc

/-- Two successive lifts are one lift. -/
private def liftLiftIso (X : SSet.{w}) :
    Lift.{v}.obj (Lift.{u}.obj X) ≅ Lift.{max u v}.obj X :=
  NatIso.ofComponents (fun _ ↦ (Equiv.ulift.trans (Equiv.ulift.trans Equiv.ulift.symm)).toIso)
    fun _ ↦ rfl

/-- The lift of a presentable quasicategory to a larger universe is presentable. -/
theorem isPresentableQuasicategory_uliftFunctor_obj {C : SSet.{max (w + 1) u}} [C.Quasicategory]
    (h : IsPresentableQuasicategory.{w} C) :
    IsPresentableQuasicategory.{w} ((SSet.uliftFunctor.{v, max (w + 1) u}).obj C) := by
  have := (quasicategory_ulift_iff.{max (w + 1) u, v} C).2 inferInstance
  have hD {D : SSet.{max (w + 1) u}} [D.Quasicategory] :
      IsPresentableQuasicategory.{w} D ↔ HasKappaClosedIndPresentation.{w, u} D :=
    (isPresentableQuasicategory_tfae.{w, u} D).out 1 4
  have hD' {D : SSet.{max (w + 1) u v}} [D.Quasicategory] :
      IsPresentableQuasicategory.{w} D ↔ HasKappaClosedIndPresentation.{w, max u v} D :=
    (isPresentableQuasicategory_tfae.{w, max u v} D).out 1 4
  obtain ⟨κ, A, hA, F, hF⟩ := hD.1 h
  refine hD'.2 ⟨κ, A, hA,
    (liftLiftIso.{w + 1, v, u} _).inv ≫ (SSet.uliftFunctor.{v, max (w + 1) u}).map F, ?_⟩
  exact categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso categoricalEquivalences _)
    ((categoricalEquivalences_uliftFunctor_map_iff F).2 hF)

end HigherAlgebra.Presentable
