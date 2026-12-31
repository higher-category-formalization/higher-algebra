module

public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.SimplicialQuillenAdjunctionCriterion
import HigherToposTheory.Chapter4.QuillenTheoremA

/-!
# A left adjoint for the bifibrant nerve in HA 2.3.1.8

The adjunction unit followed by the image of a fibrant replacement
defines a universal arrow. We use the simplicial universal-unit criterion
on the coherent nerve of the actual bifibrant subcategory.
-/

open CategoryTheory MonoidalCategory HomotopicalAlgebra HigherToposTheory SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.ModelCategory
noncomputable section

variable {C : Type (u + 1)} [Category.{u} C] [ModelCategory C]
  [EnrichedOrdinaryCategory SSet.{u} C] {F : C ⥤ C} {G : EnrichedFunctor SSet.{u} C C}
  {adj : F ⊣ enrichedUnderlying G} (q : IsQuillenAdjunction adj)
  (cof : ∀ X : C, IsCofibrant X)

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private abbrev cat (A : Type (u + 1)) [Category.{u} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{u} A] := bifibrantSimplicialCategory.{u, u + 1, u, u + 1} A
local notation "B" => cat C

/-- The transpose of a fibrant replacement of the left adjoint is a
universal arrow as measured by the simplicial enrichment. -/
private theorem universal (hC : IsSimplicialModelCategory.{u} C)
    (h : ∀ X Y : C, IsIso (G.map (F.obj X) Y ≫
      eHomWhiskerRight SSet.{u} (adj.unit.app X) (G.obj Y)))
    (X Y Z : C) [IsFibrant Z] (i : F.obj X ⟶ Y) [Cofibration i] [WeakEquivalence i] :
    simplicialGeometricWeakEquivalences
      (G.map Y Z ≫ eHomWhiskerRight SSet.{u}
        (adj.unit.app X ≫ (enrichedUnderlying G).map i) (G.obj Z)) := by
  have hg : eHomWhiskerRight SSet.{u} i Z ≫ G.map (F.obj X) Z =
      G.map Y Z ≫ eHomWhiskerRight SSet.{u} ((enrichedUnderlying G).map i) (G.obj Z) := by
    simp only [eHomWhiskerRight, Category.assoc, G.map_comp, tensorHom_def]
    rw [← comp_whiskerRight_assoc, ← whisker_exchange_assoc]
    simp only [leftUnitor_inv_naturality_assoc, Equiv.apply_symm_apply]
  rw [eHomWhiskerRight_comp, ← Category.assoc, ← hg, Category.assoc]
  obtain ⟨T, hT⟩ := hC
  have hw := T.precomp_rlp_monomorphisms_of_trivialCofibration hT (Z := Z) i
    ((mem_trivialCofibrations_iff _).mpr ⟨inferInstance, inferInstance⟩)
  rw [← trivialKanFibrations_eq_rlp_monomorphisms] at hw
  have := h X Z
  exact MorphismProperty.comp_mem _ _ _
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hw)
    (MorphismProperty.of_isIso _ _)

private def point {X Y : B} (f : X.down.obj ⟶ Y.down.obj) :
    𝟙_ SSet.{u + 1} ⟶ (X ⟶[SSet.{u + 1}] Y) :=
  Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
    SSet.uliftFunctor.{u + 1, u}.map (eHomEquiv SSet.{u} f)

/-- Transport along the universe lift commutes with precomposition. -/
private theorem point_precomp {X Y : B} (f : X.down.obj ⟶ Y.down.obj) (Z : B) :
    eHomWhiskerRight SSet.{u + 1} (ForgetEnrichment.homOf SSet.{u + 1} (point f))
      (ForgetEnrichment.of SSet.{u + 1} Z) =
    SSet.uliftFunctor.{u + 1, u}.map (eHomWhiskerRight SSet.{u} f Z.down.obj) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let w := eHomEquiv SSet.{u} f
  change (λ_ _).inv ≫ (Functor.LaxMonoidal.ε L ≫
      L.map w) ▷ _ ≫ Functor.LaxMonoidal.μ L _ _ ≫
      L.map (eComp SSet.{u} X.down.obj Y.down.obj Z.down.obj) =
    L.map ((λ_ _).inv ≫ w ▷ _ ≫ eComp SSet.{u} X.down.obj Y.down.obj Z.down.obj)
  rw [Functor.map_comp, Functor.map_comp, comp_whiskerRight, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc]

/-- The fibrant replacement of the value of the left adjoint. -/
private abbrev replacement (F : C ⥤ C) (cof : ∀ X : C, IsCofibrant X)
    (X : bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C) :
    bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C :=
  ULift.up ⟨FibrantObject.HoCat.resolutionObj (F.obj X.down.obj), cof _,
    inferInstanceAs (IsFibrant (FibrantObject.HoCat.resolutionObj (F.obj X.down.obj)))⟩

private theorem kan (hC : IsSimplicialModelCategory.{u} C) :
    ∀ X Y : B, (X ⟶[SSet.{u + 1}] Y).KanComplex := by
  obtain ⟨T, hT⟩ := hC
  intro X Y
  have hk : (X.down.obj ⟶[SSet.{u}] Y.down.obj).KanComplex := by
    exact (isFibrant_iff _).mp ((T.enrichedModelTensors hT).hom_isFibrant
      (X := X.down.obj) (Y := Y.down.obj))
  change (SSet.uliftFunctor.{u + 1, u}.obj (X.down.obj ⟶[SSet.{u}] Y.down.obj)).KanComplex
  infer_instance

private def unitAt (X : B) :
    𝟙_ SSet.{u + 1} ⟶ (X ⟶[SSet.{u + 1}]
      (bifibrantRightSimplicialFunctor q cof).obj (replacement F cof X)) :=
  point (X := X) (Y := (bifibrantRightSimplicialFunctor q cof).obj (replacement F cof X))
    (adj.unit.app X.down.obj ≫
      (enrichedUnderlying G).map (FibrantObject.HoCat.iResolutionObj (F.obj X.down.obj)))

private theorem unitAt_weak (hC : IsSimplicialModelCategory.{u} C)
    (h : ∀ X Y : C, IsIso (G.map (F.obj X) Y ≫
      eHomWhiskerRight SSet.{u} (adj.unit.app X) (G.obj Y))) (X Y : B) :
    simplicialGeometricWeakEquivalences
      ((bifibrantRightSimplicialFunctor q cof).map (replacement F cof X) Y ≫
        eHomWhiskerRight SSet.{u + 1}
          (ForgetEnrichment.homOf SSet.{u + 1} (unitAt q cof X))
          (ForgetEnrichment.of SSet.{u + 1} ((bifibrantRightSimplicialFunctor q cof).obj Y))) := by
  unfold unitAt
  rw [point_precomp]
  let i := FibrantObject.HoCat.iResolutionObj (F.obj X.down.obj)
  have h₀ := universal hC h X.down.obj _ Y.down.obj i
  have h₁ := (simplicialGeometricWeakEquivalences_ulift_iff.{u, u + 1} _).2 h₀
  rw [Functor.map_comp] at h₁
  exact h₁

/-- A simplicial Quillen adjunction induces a left adjoint to the
coherent nerve of the restricted right adjoint. We assume all objects
are cofibrant so the right adjoint preserves bifibrant objects. -/
public theorem exists_leftAdjoint_bifibrantRightNerveMap (hC : IsSimplicialModelCategory.{u} C)
    (h : ∀ X Y : C, IsIso (G.map (F.obj X) Y ≫
      eHomWhiskerRight SSet.{u} (adj.unit.app X) (G.obj Y))) :
    ∃ L, IsQuasicategoryLeftAdjoint L (bifibrantRightNerveMap q cof) := by
  have := kan hC
  obtain ⟨L, hL, -⟩ :=
    CocompletionInclusionAdjoint.exists_quasicategoryLeftAdjoint_of_simplicialUniversalUnits
      (bifibrantRightSimplicialFunctor q cof) (replacement F cof) (unitAt q cof)
      (unitAt_weak q cof hC h)
  exact ⟨L, hL⟩

/-- Every such left adjoint sends a bifibrant object to a fibrant replacement
of its image under the model-category left adjoint, up to isomorphism in
the homotopy category of the coherent nerve. -/
public theorem bifibrantLeftAdjoint_objIso (hC : IsSimplicialModelCategory.{u} C)
    (h : ∀ X Y : C, IsIso (G.map (F.obj X) Y ≫
      eHomWhiskerRight SSet.{u} (adj.unit.app X) (G.obj Y)))
    {L} (hL : IsQuasicategoryLeftAdjoint L (bifibrantRightNerveMap q cof))
    (X : bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C) :
    let Y : bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C :=
      ULift.up ⟨FibrantObject.HoCat.resolutionObj (F.obj X.down.obj), cof _,
        inferInstanceAs (IsFibrant (FibrantObject.HoCat.resolutionObj (F.obj X.down.obj)))⟩
    Nonempty (SSet.HomotopyCategory.mk
      (L.app (Opposite.op ⦋0⦌) ((coherentNerveVertexEquiv _).symm X)) ≅
      SSet.HomotopyCategory.mk ((coherentNerveVertexEquiv _).symm Y)) := by
  intro Y
  have := kan hC
  exact CocompletionInclusionAdjoint.quasicategoryLeftAdjoint_objIso_of_simplicialUniversalUnit
    (G := bifibrantRightSimplicialFunctor q cof) hL X (replacement F cof X)
    (unitAt q cof X) (unitAt_weak q cof hC h X)

end
end HigherAlgebra.ModelCategory
