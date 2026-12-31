module

public import HigherAlgebra.MarkedSimplicialSet.MarkedEdgeRestriction
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
import HigherToposTheory.Chapter4.GeometricUniverseLift

/-!
# More marked edges

The simplicial functor `MarkedFibration.restrict` that forgets marked edges has a left adjoint on
nerves. It sends an object to a marked fibration that replaces it.
-/

public section

open CategoryTheory MonoidalClosed HigherAlgebra.SimplicialCategory MonoidalCategory SSet
open HigherToposTheory (IsQuasicategoryLeftAdjoint simplicialEnrichmentULift
  simplicialGeometricWeakEquivalences simplicialNerveFunctor)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

private abbrev L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}

/-- Lift a point of a mapping space to the larger universe. -/
private noncomputable def liftPoint {D : Type (u + 1)} [EnrichedCategory SSet.{u} D] {a b : D}
    (p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) : 𝟙_ SSet.{u + 1} ⟶
      ((show simplicialEnrichmentULift.{u, u + 1} D from a) ⟶[SSet.{u + 1}] b) :=
  Functor.LaxMonoidal.ε L ≫ (L).map p

/-- Precomposition with a lifted point is the lift of precomposition with the point. -/
private theorem eHomWhiskerRight_liftPoint {D : Type (u + 1)} [EnrichedCategory SSet.{u} D]
    {a b : D} (p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) (x : D) :
    eHomWhiskerRight SSet.{u + 1} (ForgetEnrichment.homOf SSet.{u + 1}
      (C := simplicialEnrichmentULift.{u, u + 1} D) (X := a) (Y := b) (liftPoint p))
      (ForgetEnrichment.of SSet.{u + 1} (C := simplicialEnrichmentULift.{u, u + 1} D) x) =
    SSet.uliftFunctor.{u + 1, u}.map
      ((λ_ _).inv ≫ p ▷ (b ⟶[SSet.{u}] x) ≫ eComp SSet.{u} a b x) := by
  let H := (b ⟶[SSet.{u}] x)
  let X := (a ⟶[SSet.{u}] b)
  let m := eComp SSet.{u} a b x
  change (λ_ ((L).obj H)).inv ≫ (Functor.LaxMonoidal.ε L ≫ (L).map p) ▷ (L).obj H ≫
    Functor.LaxMonoidal.μ L X H ≫ (L).map m = (L).map ((λ_ H).inv ≫ (p ▷ H) ≫ m)
  rw [comp_whiskerRight, Category.assoc, Functor.map_comp, Functor.map_comp,
    Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc]

private theorem precomp_aux {A B C H H' K : SSet.{u}} (i : A ⟶ B) {q : 𝟙_ _ ⟶ H}
    {a : H ⟶ (ihom A).obj B} {r : K ⟶ H'} {b : H' ⟶ (ihom B).obj C} {k : K ⟶ (ihom B).obj C}
    (hq : q ≫ a = curry' i) (hr : r ≫ b = k) :
    r ≫ (λ_ _).inv ≫ q ▷ _ ≫ (a ⊗ₘ b) ≫ MonoidalClosed.comp _ _ _ = k ≫ (pre i).app C := by
  rw [leftUnitor_inv_naturality_assoc, whiskerRight_comp_tensorHom_assoc, hq,
    whiskerLeft_comp_tensorHom_assoc, hr, tensorHom_def', Category.assoc, curry'_whiskerRight_comp,
    ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

variable {S : SSet.{u}} {T₀ T₁ : Set ((Δ[1] : SSet.{u}) ⟶ S)}

namespace MarkedFibration

/-- The functor that keeps only the marked edges over `T₀` has a left adjoint. -/
theorem exists_isQuasicategoryLeftAdjoint_restrict (h : T₀ ⊆ T₁)
    (h₀ : ∀ s : S _⦋0⦌, SSet.const s ∈ T₀) :
    ∃ F, IsQuasicategoryLeftAdjoint F (simplicialNerveFunctor.map (restrict h h₀)) := by
  have h₁ (s : S _⦋0⦌) : SSet.const s ∈ T₁ := h (h₀ s)
  have := kanComplex_hom h₀
  have := kanComplex_hom h₁
  choose Z i hZ hi using fun X : MarkedFibration T₀ ↦ exists_replacement h₁ (extendEdges h X.1)
  let p (X : MarkedFibration T₀) : 𝟙_ SSet.{u} ⟶ (X.1 ⟶[SSet.{u}] restrictEdges h₀ (Z X)) :=
    eHomEquiv SSet.{u} (i X) ≫ (extendRestrictIso h h₀ X.1 (Z X)).hom
  open HigherToposTheory.CocompletionInclusionAdjoint in
  refine (exists_quasicategoryLeftAdjoint_of_simplicialUniversalUnits
    (restrict h h₀) (fun X ↦ (⟨Z X, hZ X⟩ : MarkedFibration T₁))
    (fun X ↦ liftPoint (D := MarkedFibration T₀) (a := X)
      (b := restrictObj h h₀ ⟨Z X, hZ X⟩) (p X)) fun X W ↦ ?_).imp fun F hF ↦ hF.1
  · let X' : MarkedFibration T₀ := X
    let W' : MarkedFibration T₁ := W
    have key : restrictMap h h₀ (Z X') W'.1 ≫ (λ_ _).inv ≫ p X' ▷ _ ≫
        eComp SSet.{u} X'.1 (restrictEdges h₀ (Z X')) (restrictEdges h₀ W'.1) =
          precomp (i X') W'.1 ≫ (extendRestrictIso h h₀ X'.1 W'.1).hom := by
      rw [← cancel_mono (homInclusion X'.1 (restrictEdges h₀ W'.1))]
      refine Eq.trans ?_ (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (extendRestrictIso_hom_comp h h₀ _ _)).trans (precomp_comp_homInclusion _ _))).symm)
      refine Eq.trans ?_ (precomp_aux (i X').hom.left.hom (q := p X')
        (a := homInclusion X'.1 (restrictEdges h₀ (Z X')))
        (b := homInclusion (restrictEdges h₀ (Z X')) (restrictEdges h₀ W'.1))
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (extendRestrictIso_hom_comp h h₀ _ _)).trans (eHomEquiv_comp_homInclusion _)))
        (restrictMap_comp_homInclusion h h₀ (Z X') W'.1))
      simp only [Category.assoc]
      rw [eComp_comp_homInclusion]
      rfl
    have h₂ : simplicialGeometricWeakEquivalences
        (precomp (i X') W'.1 ≫ (extendRestrictIso h h₀ X'.1 W'.1).hom) :=
      MorphismProperty.comp_mem _ _ _ ((hi X').2 _ W'.2) (MorphismProperty.of_isIso _ _)
    rw [← key] at h₂
    have h₃ :=
      (HigherToposTheory.simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1} _).2 h₂
    have h₄ := ((L).map_comp (restrictMap h h₀ (Z X') W'.1) _).trans
      (congrArg (_ ≫ ·) (eHomWhiskerRight_liftPoint
      (D := MarkedFibration T₀) (a := X') (b := restrictObj h h₀ ⟨Z X', hZ X'⟩) (p X')
        (restrictObj h h₀ W')).symm)
    exact h₄ ▸ h₃

end MarkedFibration

end HigherAlgebra.MarkedOver
