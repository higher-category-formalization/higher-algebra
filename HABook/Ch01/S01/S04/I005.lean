module

public import HASpec.Ch01.S01.S04.I005
import HigherAlgebra.Fibrations.AssociatedFunctor
import HigherAlgebra.Stable.Sections
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
-- The statement uses `overMappingSpaceVertexEquiv`. The public lemma about it describes the section
-- of `p` that belongs to a vertex through `overMappingSpaceHomEquiv`. The definition of the latter
-- is not exposed.
import all HigherToposTheory.Chapter1.MappingSpaces

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Stable HigherAlgebra.Fibrations HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (sectionSpace)
open scoped Simplicial

universe u

namespace HABook

private theorem left_overMappingSpaceVertexEquiv {X S : SSet.{u}} (p : X ⟶ S)
    (f : (overMappingSpace (Over.mk (𝟙 S)) (Over.mk p)) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk (𝟙 S)) (Over.mk p) f).left = sectionOfVertex p f := by
  obtain ⟨g, rfl⟩ := (overMappingSpaceVertexEquiv (Over.mk (𝟙 S)) (Over.mk p)).symm.surjective f
  rw [Equiv.apply_symm_apply]
  have h := overMappingSpaceVertexEquiv_symm_apply (Over.mk (𝟙 S)) (Over.mk p) g
  refine Eq.symm ((congrArg (CartesianMonoidalCategory.lift (𝟙 S)
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ ·) h).trans ?_)
  simp

private theorem fullSubcategory_eq {X S : SSet.{u}} (p : X ⟶ S) (E : Set (S _⦋1⦌)) :
    HigherToposTheory.fullSubcategory (overMappingSpace (Over.mk (𝟙 S)) (Over.mk p)) (fun f =>
      let g := overMappingSpaceVertexEquiv (Over.mk (𝟙 S)) (Over.mk p)
        (SSet.HomotopyCategory.objEquiv f)
      ∀ e ∈ E, IsCocartesianEdge (pullback.snd p (SSet.yonedaEquiv.symm e))
        (pullback.lift (SSet.yonedaEquiv.symm e ≫ g.left) (𝟙 _)
          (by rw [Category.assoc, Category.id_comp]
              exact congrArg (SSet.yonedaEquiv.symm e ≫ ·) (Over.w g)))) =
      edgeCocartesianSections p {e | SSet.yonedaEquiv e ∈ E} := by
  refine congrArg (HigherToposTheory.fullSubcategory (sectionSpace p (𝟙 S)))
    (funext fun f => propext (SSet.yonedaEquiv.symm.forall_congr fun {e} => ?_))
  refine imp_congr ?_ (iff_of_eq (congrArg _ ?_))
  · change e ∈ E ↔ SSet.yonedaEquiv (SSet.yonedaEquiv.symm e) ∈ E
    rw [Equiv.apply_symm_apply]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, sectionEdge, pullback.lift_fst]
    exact congrArg (SSet.yonedaEquiv.symm e ≫ ·) (left_overMappingSpaceVertexEquiv p _)
  · rw [pullback.lift_snd, sectionEdge, pullback.lift_snd]

private theorem quasicategory_correspondenceFiber {X S : SSet.{u}} (p : X ⟶ S)
    [SSet.InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ S) (i : Fin 2) :
    (correspondenceFiber (pullback.snd p e) i).Quasicategory :=
  have := HigherToposTheory.quasicategory_stdSimplex.{u} 0
  SSet.quasicategory_of_innerFibration (pullback.snd (pullback.snd p e) _)

/-- Higher Algebra, Proposition 1.1.4.5. Let `p` be an inner fibration with stable fibers that is
associated over each edge to an exact functor. Then the sections of `p` form a stable quasicategory,
exactness of functors to it is detected by the evaluations, and the sections that are coCartesian
over a given set of edges form a stable subcategory. -/
theorem stableSections : HASpec.stableSections.{u} := by
  intro X S p _ _ _ _ _ hX hF
  have : SSet.InnerFibration p := inferInstance
  have := HigherToposTheory.quasicategory_stdSimplex.{u} 0
  have (s : S _⦋0⦌) := SSet.quasicategory_of_innerFibration
    (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
  replace hX : ∀ s : S _⦋0⦌, IsStable (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) := hX
  replace hF (e : (Δ[1] : SSet.{u}) ⟶ S) : ∃ F, (strictSectionIntervalCorrespondence
      (pullback.snd p e)).IsAssociatedLeft F ∧ IsExact F := by
    obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
    obtain ⟨s, t, e, rfl⟩ : ∃ (s t : S _⦋0⦌) (e' : SSet.Edge s t), e'.edge = e :=
      ⟨_, _, SSet.Edge.mk' e, rfl⟩
    obtain ⟨-, F, ⟨H, h, h₀, h₁, hH⟩, hF⟩ := hF s t e
    obtain ⟨α, β, hαβ⟩ := exists_isAssociatedLeft e H h h₀ h₁ hH
    have := quasicategory_correspondenceFiber p (SSet.yonedaEquiv.symm e.edge)
    exact ⟨_, hαβ, (IsExact.of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso α.inv)).comp (IsExact.comp hF
        (.of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso β.hom)))⟩
  have hS : (sectionSpace p (𝟙 S)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  have hS' := isStable_sectionSpace hX hF
  have hev := isExact_strictFiberSectionEvaluation hX hF
  have hf {C : SSet.{u}} [C.Quasicategory] (hC : IsStable C) (f : C ⟶ sectionSpace p (𝟙 S)) :=
    (isExact_sectionSpace_iff hX hF hC f).2
  refine ⟨⟨hS, hS'⟩, ⟨fun C _ hC f => hf hC f, hev⟩, fun E => ?_⟩
  let E' : Set ((Δ[1] : SSet.{u}) ⟶ S) := {e | SSet.yonedaEquiv e ∈ E}
  have h := isClosed_cocartesianOnEdges hX hF E'
  have key (Y : (sectionSpace p (𝟙 S)).Subcomplex) (hY : Y = edgeCocartesianSections p E') :
      (∃ z, LeanFormalizations.Quasicategories.IsZero (sectionSpace p (𝟙 S)) z ∧
        z ∈ Y.obj (op ⦋0⦌)) ∧
      (∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ sectionSpace p (𝟙 S), IsFiberSequence σ →
        σ.app (op ⦋0⦌) (squareShapeVertex 1 0) ∈ Y.obj (op ⦋0⦌) →
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) ∈ Y.obj (op ⦋0⦌) →
        σ.app (op ⦋0⦌) (squareShapeVertex 0 0) ∈ Y.obj (op ⦋0⦌)) ∧
      (∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ sectionSpace p (𝟙 S), IsCofiberSequence σ →
        σ.app (op ⦋0⦌) (squareShapeVertex 0 0) ∈ Y.obj (op ⦋0⦌) →
        σ.app (op ⦋0⦌) (squareShapeVertex 1 0) ∈ Y.obj (op ⦋0⦌) →
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) ∈ Y.obj (op ⦋0⦌)) ∧
      (Y : SSet.{u}).Quasicategory ∧ IsStable (Y : SSet.{u}) := by
    subst hY
    simp only [mem_fullSubcategory_obj_zero]
    exact ⟨h.1, h.2.1, h.2.2, fullSubcategory_quasicategory _,
      isStable_edgeCocartesianSections hX hF E'⟩
  exact key _ (fullSubcategory_eq p E)

end HABook
