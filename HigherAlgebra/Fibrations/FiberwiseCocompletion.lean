module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherAlgebra.Quasicategory.FiberwiseRightAdjoints
public import HigherToposTheory.Chapter5.FreeCocompletionExistence
import HigherAlgebra.Fibrations.ClassifiedColimits
import HigherAlgebra.Fibrations.ClassifiedTransformations
import HigherAlgebra.Fibrations.FiberMaps
import HigherAlgebra.Fibrations.FiberwiseRelations
import HigherAlgebra.Fibrations.InvertedCocartesianEdges
import HigherAlgebra.Fibrations.UniverseLift
import HigherAlgebra.Limits.FreeCocompletionUnit
import HigherAlgebra.Limits.FreeCocompletionUniverse
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.OvercategoryBaseChange
import HigherAlgebra.Quasicategory.TransportNaturality
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter5.BicartesianClassificationDuality
import HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint

/-!
# Fiberwise free cocompletions of coCartesian fibrations

Let `q : X ⟶ S` be a coCartesian fibration of small simplicial sets, and let `𝒦` be an
essentially small class of shapes. For relations on the fibers of `q` that are stable under
transport, we construct a coCartesian fibration over `S` whose fibers are the free cocompletions of
the fibers of `q` with these relations.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Limits HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint
open HigherToposTheory.CartesianSectionsTransport (strictFiberULiftIso strictFiberULiftIso_hom_fst)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (uliftStdIso fullyFaithfulSSetULift quasicategory_ulift_iff)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Fibrations

noncomputable section

private theorem carriesToColimits_empty {C D : SSet.{v}} (f : C ⟶ D) : CarriesToColimits ∅ f :=
  fun _ _ h ↦ False.elim h

private theorem areEquivalentFunctors_printedYonedaEmbedding {A : SSet.{u}} {C P : SSet.{u + 1}}
    [A.Quasicategory] [C.Quasicategory] (e : SSet.uliftFunctor.{u + 1, u}.obj A ≅ C) {j : C ⟶ P}
    (h : IsFreeCocompletion smallShapes.{u, u + 1} ∅ j) :
    AreEquivalentFunctors j (printedYonedaEmbedding A) := by
  have : (SSet.uliftFunctor.{u + 1, u}.obj A).Quasicategory :=
    (quasicategory_ulift_iff A).2 inferInstance
  have hA := isFreeCocompletion_printedYonedaEmbedding A
  have := hA.quasicategory
  have he : categoricalEquivalences e.inv := categoricalEquivalences.of_isIso _
  have h' : IsFreeCocompletion smallShapes.{u, u + 1} ∅ (e.inv ≫ printedYonedaEmbedding A) :=
    isFreeCocompletion_of_equiv hA he (categoricalEquivalences.id_mem _)
      (by rw [Category.comp_id]; exact AreHomotopic.refl _) (fun _ h ↦ False.elim h)
      fun _ _ _ ↦ iff_of_true (carriesToColimits_empty _) (carriesToColimits_empty _)
  obtain ⟨f, -, hf, hj⟩ := h.exists_comparison h'
  exact ⟨_, f, he, hf, hj⟩

/-- The relations on the fibers of the lifted fibration. -/
private abbrev liftedRelations {X S : SSet.{u}} {q : X ⟶ S}
    (R : ∀ s : S _⦋0⦌, DiagramCollection (strictFiber q s))
    (s : (SSet.uliftFunctor.{u + 1, u}.obj S) _⦋0⦌) :
    DiagramCollection (strictFiber (SSet.uliftFunctor.{u + 1, u}.map q) s) :=
  mapDiagrams (strictFiberULiftIso q s).hom (universeLiftDiagrams.{u, u + 1} (R s.down))

/-- The fibers of a coCartesian fibration of small simplicial sets embed into the fibers of a
coCartesian fibration of presheaves. -/
private theorem exists_fiberwise_presheaves {X S : SSet.{u}} [S.Quasicategory] {q : X ⟶ S}
    (hq : IsCocartesianFibration q) :
    ∃ (E : SSet.{u + 1}) (r : E ⟶ SSet.uliftFunctor.{u + 1, u}.obj S)
      (y : SSet.uliftFunctor.{u + 1, u}.obj X ⟶ E)
      (hy : y ≫ r = SSet.uliftFunctor.{u + 1, u}.map q),
      IsCocartesianFibration r ∧
      (∀ e, IsCocartesianEdge (SSet.uliftFunctor.{u + 1, u}.map q) e →
        IsCocartesianEdge r (e ≫ y)) ∧
      (∀ s, ∃ A : SSet.{u}, A.Quasicategory ∧
        AreEquivalentFunctors (mapOnFibers hy s) (printedYonedaEmbedding A)) ∧
      ∀ ⦃s t⦄ (g : Edge s t) ⦃F : strictFiber r s ⟶ strictFiber r t⦄
        ⦃H : strictFiber r s ⊗ Δ[1] ⟶ E⦄, IsEdgeTransport r g F H →
          PreservesColimitsIndexedBy smallShapes.{u, u + 1} F := by
  have : (SSet.uliftFunctor.{u + 1, u}.obj S).Quasicategory :=
    (quasicategory_ulift_iff S).2 inferInstance
  have hqL : IsCocartesianFibration (SSet.uliftFunctor.{u + 1, u}.map q) :=
    isCartesianFibration_uliftFunctor_map hq
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hqL).1
  obtain ⟨χ, hχ⟩ := exists_classifiesCocartesianFibration hqL
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_cocompletion_transformation (𝒦 := smallShapes.{u, u + 1})
    fun C _ ↦ exists_isFreeCocompletion_sameUniverse ∅ fun _ h ↦ False.elim h
  obtain ⟨E, r, y, hy, hr, hyc, hys⟩ := exists_fibration_of_transformation hχ hH₀
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hr.1).1
  refine ⟨E, r, y, hy, hr.1, hyc, fun ⟨s⟩ ↦ ?_, ((range_le_colimitPreservingSubcategory_iff hr _).1
    ?_).2⟩
  · let s' : (SSet.uliftFunctor.{u + 1, u}.obj S) _⦋0⦌ := ULift.up s
    obtain ⟨P, j, hj, hfree⟩ := hH (χ.app (op ⦋0⦌) (ULift.up s'))
    obtain ⟨a, b, ha, hb, hab⟩ := hys s' _ _ j hj
    have := quasicategory_strictFiber (p := SSet.uliftFunctor.{u + 1, u}.map q) s'
    have := quasicategory_strictFiber (p := r) s'
    have := (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up s'))).2
    have := quasicategory_strictFiber (p := q) s
    exact ⟨strictFiber q s, inferInstance,
      areEquivalentFunctors_printedYonedaEmbedding (strictFiberULiftIso q (ULift.up s))
        (isFreeCocompletion_of_equiv hfree ha hb hab (fun _ h ↦ False.elim h)
          fun _ _ _ ↦ iff_of_true (carriesToColimits_empty _) (carriesToColimits_empty _))⟩
  · rintro n _ ⟨x, rfl⟩
    exact hH₁ _ ⟨χ.app n x, rfl⟩

/-- Let `q : X ⟶ S` be a coCartesian fibration, and let `R` be relations on the fibers of `q` that
are stable under transport. Then there is a coCartesian fibration over `S` whose fibers are the free
cocompletions of the fibers of `q` with these relations. Its transport functors preserve the
colimits indexed by `𝒦`. -/
theorem exists_fiberwise_freeCocompletion {X S : SSet.{u}} [S.Quasicategory] {q : X ⟶ S}
    (hq : IsCocartesianFibration q) {𝒦 : ObjectProperty SSet.{u}}
    [ObjectProperty.EssentiallySmall.{u} 𝒦]
    (R : ∀ s : S _⦋0⦌, DiagramCollection (strictFiber q s)) [∀ s, Small.{u} (R s)]
    (hR : ∀ s, ∀ x ∈ R s, 𝒦 x.1)
    (hStab : ∀ (s t : S _⦋0⦌) (e : Edge s t)
      (T : strictFiber q s ⟶ strictFiber q t) (H : strictFiber q s ⊗ Δ[1] ⟶ X),
      IsEdgeTransport q e T H →
      ∀ (E : SSet.{u + 1}) [E.Quasicategory]
        (F : (SSet.uliftFunctor.{u + 1, u}).obj (strictFiber q t) ⟶ E),
        CarriesToColimits (universeLiftDiagrams.{u, u + 1} (R t)) F →
        CarriesToColimits (universeLiftDiagrams.{u, u + 1} (R s))
          ((SSet.uliftFunctor.{u + 1, u}).map T ≫ F)) :
    ∃ (E : SSet.{u}) (r : E ⟶ S) (y : X ⟶ E) (hy : y ≫ r = q), IsCocartesianFibration r ∧
      (∀ e, IsCocartesianEdge q e → IsCocartesianEdge r (e ≫ y)) ∧
      (∀ s, IsFreeCocompletion 𝒦 (R s) (mapOnFibers hy s)) ∧
      ∀ ⦃s t : S _⦋0⦌⦄ (g : Edge s t) ⦃F : strictFiber r s ⟶ strictFiber r t⦄
        ⦃H : strictFiber r s ⊗ Δ[1] ⟶ E⦄, IsEdgeTransport r g F H →
          PreservesColimitsIndexedBy 𝒦 F := by
  have : (SSet.uliftFunctor.{u + 1, u}.obj S).Quasicategory :=
    (quasicategory_ulift_iff S).2 inferInstance
  have hqL : IsCocartesianFibration (SSet.uliftFunctor.{u + 1, u}.map q) :=
    isCartesianFibration_uliftFunctor_map hq
  have hRL (s) : ∀ x ∈ liftedRelations R s, universeLiftShapes.{u, u + 1} 𝒦 x.1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact universeLiftShapes_of_mem (hR _) x hx
  have (s : (SSet.uliftFunctor.{u + 1, u}.obj S) _⦋0⦌) : Small.{u} (liftedRelations R s) := by
    have := small_universeLiftDiagrams (R := R s.down)
    exact small_mapDiagrams _ _
  -- The fiberwise free cocompletion in the next universe.
  obtain ⟨E₀, r₀, y₀, hy₀, hr₀, hyc₀, hyon, hF₀⟩ := exists_fiberwise_presheaves hq
  obtain ⟨E₁, r₁, y₁, hy₁, hr₁, hyc₁, hfree₁, hloc₁, hF₁⟩ := exists_fiberwise_isFreeCocompletion hqL
    hr₀ hy₀ hyc₀ hyon hF₀ universeLiftShapes_le_smallShapes (liftedRelations R) hRL (by
      rintro ⟨s⟩ ⟨t⟩ g T H hT D _ G hG
      let g' : Edge s t :=
        Edge.mk g.edge.down (congrArg ULift.down g.src_eq) (congrArg ULift.down g.tgt_eq)
      obtain ⟨T', H', hT'⟩ := exists_isEdgeTransport hq g'
      obtain ⟨H'', hT''⟩ := hT'.ulift (g' := g) rfl
      refine .of_areHomotopic ((hT''.areHomotopic hqL hT).comp_right G)
        (carriesToColimits_mapDiagrams_iff.2 ?_)
      rw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]
      exact hStab _ _ _ _ _ hT' D _ (carriesToColimits_mapDiagrams_iff.1 hG))
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hr₁).1
  -- Its fibers are small, so that it comes from a fibration in the original universe.
  obtain ⟨χ, hχ⟩ := (exists_classifiesLargeCocartesianFibration_iff hr₁).2 fun v ↦ by
    obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
    rw [SSet.yonedaEquiv_symm_zero]
    obtain ⟨s⟩ := v
    have : Small.{u} ((SSet.uliftFunctor.{u + 1, u}.obj (strictFiber q s)) _⦋0⦌) :=
      Small.mk' Equiv.ulift
    have : Small.{u} ((strictFiber (SSet.uliftFunctor.{u + 1, u}.map q) (ULift.up s)) _⦋0⦌) :=
      small_map ((strictFiberULiftIso q (ULift.up s)).symm.app (op ⦋0⦌)).toEquiv
    exact isEssentiallySmallQuasicategory_of_isFreeCocompletion (hfree₁ _) (hloc₁ _)
  obtain ⟨E, r, hr⟩ := exists_small_classifiesCocartesianFibration χ
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hr.1).1
  have hrL := (classifiesCocartesianFibration_iff_large hr.1 χ).1 hr
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hrL.1).1
  obtain ⟨e, he, hee, hec⟩ :=
    exists_equivalence_over_of_op (hχ.cartesianFibrationsEquivalent_op hrL)
  have hes (s) : categoricalEquivalences (mapOnFibers he s) :=
    categoricalEquivalences_baseChangeMap he hr₁.categoricalFibrations_of_arbitrary_base
      hrL.1.categoricalFibrations_of_arbitrary_base hee _
  obtain ⟨y, hy⟩ := fullyFaithfulSSetULift.map_surjective (y₁ ≫ e)
  have hyr : y ≫ r = q := fullyFaithfulSSetULift.map_injective
    ((congrArg (· ≫ SSet.uliftFunctor.{u + 1, u}.map r) hy).trans (by
      rw [Category.assoc, he, hy₁]))
  have := quasicategory_fiber hq
  have := quasicategory_strictFiber (p := r)
  have := quasicategory_strictFiber (p := r₁)
  have := quasicategory_strictFiber (p := SSet.uliftFunctor.{u + 1, u}.map r)
  have hqL' := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hqL).1
  have := quasicategory_strictFiber (p := SSet.uliftFunctor.{u + 1, u}.map q)
  have (s : S _⦋0⦌) : (SSet.uliftFunctor.{u + 1, u}.obj (strictFiber q s)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have (s : S _⦋0⦌) : (SSet.uliftFunctor.{u + 1, u}.obj (strictFiber r s)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  refine ⟨E, r, y, hyr, hr.1, fun f hf ↦ ?_, fun s ↦ ?_, fun s t g F H hF ↦ ?_⟩
  · refine isCocartesianEdge_ulift_iff.1 ?_
    have h : (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map (f ≫ y) =
        (((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map f) ≫ y₁) ≫ e := by
      rw [Functor.map_comp, hy, Category.assoc, Category.assoc]
    rw [h]
    exact hec _ (hyc₁ _ (isCocartesianEdge_ulift_iff.2 hf))
  · have := quasicategory_strictFiber (p := SSet.uliftFunctor.{u + 1, u}.map q) (ULift.up s)
    have := quasicategory_strictFiber (p := SSet.uliftFunctor.{u + 1, u}.map r) (ULift.up s)
    refine .of_universeLift (hR s) (isFreeCocompletion_of_equiv
      ((hfree₁ (ULift.up s)).comp_categoricalEquivalences (hes (ULift.up s)))
      (a := (strictFiberULiftIso q (ULift.up s)).hom)
      (b := (strictFiberULiftIso r (ULift.up s)).hom)
      (categoricalEquivalences.of_isIso _) (categoricalEquivalences.of_isIso _) ?_
      (universeLiftShapes_of_mem (hR s)) fun D _ f ↦ carriesToColimits_mapDiagrams_iff)
    have h : SSet.uliftFunctor.{u + 1, u}.map (mapOnFibers hyr s) ≫
        (strictFiberULiftIso r (ULift.up s)).hom = (strictFiberULiftIso q (ULift.up s)).hom ≫
          mapOnFibers hy₁ (ULift.up s) ≫ mapOnFibers he (ULift.up s) := by
      apply pullback.hom_ext
      · rw [Category.assoc, strictFiberULiftIso_hom_fst r (ULift.up s), ← Functor.map_comp,
          baseChangeMap_fst, Functor.map_comp, hy, Category.assoc, Category.assoc,
          baseChangeMap_fst, baseChangeMap_fst_assoc,
          reassoc_of% strictFiberULiftIso_hom_fst q (ULift.up s)]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact h ▸ .refl _
  · let g' : Edge (X := SSet.uliftFunctor.{u + 1, u}.obj S) (ULift.up s) (ULift.up t) :=
      Edge.mk (ULift.up g.edge) (congrArg ULift.up g.src_eq) (congrArg ULift.up g.tgt_eq)
    obtain ⟨H', hF'⟩ := hF.ulift (g' := g') rfl
    obtain ⟨G, K, hG⟩ := exists_isEdgeTransport hr₁ g'
    have h₁ := hG.areHomotopic_comp_baseChangeMap hrL.1 he hec hF'
    have h₂ : AreEquivalentFunctors ((strictFiberULiftIso r (ULift.up s)).inv ≫
        SSet.uliftFunctor.{u + 1, u}.map F ≫ (strictFiberULiftIso r (ULift.up t)).hom)
          (SSet.uliftFunctor.{u + 1, u}.map F) :=
      ⟨(strictFiberULiftIso r (ULift.up s)).inv, (strictFiberULiftIso r (ULift.up t)).inv,
        categoricalEquivalences.of_isIso _, categoricalEquivalences.of_isIso _, by
          simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using .refl _⟩
    have h (v : S _⦋0⦌) : (strictFiber r₁ (ULift.up v)).Quasicategory ∧
        (strictFiber (SSet.uliftFunctor.{u + 1, u}.map r) (ULift.up v)).Quasicategory :=
      ⟨quasicategory_strictFiber _, quasicategory_strictFiber _⟩
    have := (h s).1; have := (h t).1; have := (h s).2; have := (h t).2
    exact (preservesColimitsIndexedBy_universeLift_iff _).1
      ((preservesColimitsIndexedBy_iff_of_areEquivalentFunctors
        (.trans ⟨_, _, hes _, hes _, h₁⟩ h₂)).1 (hF₁ g' hG))

end

end HigherAlgebra.Fibrations
