module

public import HigherAlgebra.MarkedSimplicialSet.MarkedEdgeRestriction
public import HigherAlgebra.AdjointableDiagrams.SubobjectArrows
import HigherToposTheory.Chapter2.JoyalNotRightProper
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Marked fibrations over the interval

We use two sets of edges of the interval, the degenerate edges and all edges. The marked fibrations
for the degenerate edges are the inner fibrations over the interval, that is, the ∞-categories with
a map to the interval. The marked fibrations for all edges are the coCartesian fibrations over the
interval.
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration MarkedSSet MarkedSSetOver
  SmallQuasicategory catInfinitySimplicial)
open HigherAlgebra.SimplicialCategory
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

/-- The degenerate edges of the interval. -/
@[expose]
def degenerateEdges : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1]) := Set.range SSet.const

/-- The constant edges belong to the degenerate edges. -/
theorem const_mem_degenerateEdges (s : (Δ[1] : SSet.{u}) _⦋0⦌) :
    SSet.const s ∈ degenerateEdges.{u} := ⟨s, rfl⟩

/-- The constant edges belong to the set of all edges. -/
theorem const_mem_univ (s : (Δ[1] : SSet.{u}) _⦋0⦌) :
    SSet.const s ∈ (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1])) := trivial

end HigherAlgebra.AdjointableDiagrams

namespace HigherAlgebra.MarkedOver.MarkedFibration

open AdjointableDiagrams

noncomputable section

variable {T : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1])} (hT : ∀ s : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const s ∈ T)

/-- Every map from an ∞-category to the interval is an inner fibration. -/
theorem innerFibration_interval {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ Δ[1]) :
    InnerFibration p :=
  ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges p).1
    (HigherToposTheory.categoricalFibrations_stdSimplex_of_quasicategory p)).1

/-- A map to the interval with its coCartesian edges over `T` marked. -/
@[expose]
def cocartesianMarking {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ Δ[1]) : MarkedOver T :=
  ⟨MarkedSSetOver.mk
    { obj := X
      marked := {e | e ≫ p ∈ T ∧ IsCocartesianEdge p e}
      const_mem x := by
        have := innerFibration_interval p
        exact ⟨(SSet.const_comp x p).symm ▸ hT _,
          (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
            (LeanFormalizations.Quasicategories.isCocartesianEdge_const p x)⟩ } p, fun _ h ↦ h.1⟩

/-- An ∞-category with a map to the interval, as a marked fibration for the degenerate edges. -/
@[expose]
def ofMap {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ Δ[1]) :
    MarkedFibration degenerateEdges.{u} :=
  ⟨cocartesianMarking const_mem_degenerateEdges p, by
    refine ⟨innerFibration_interval p, rfl, ?_⟩
    rintro (x : Δ[0] ⟶ X) _ ⟨s, rfl⟩ h
    refine ⟨SSet.const (SSet.yonedaEquiv x), MarkedSSet.const_mem _ _, ?_, ?_⟩
    · exact (SSet.comp_const _ _).trans ((SSet.yonedaEquiv_symm_zero _).symm.trans
        (SSet.yonedaEquiv.symm_apply_apply x))
    · refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
      have h' := congrArg SSet.yonedaEquiv h
      rw [SSet.comp_const, SSet.yonedaEquiv_const] at h'
      exact (SSet.yonedaEquiv_comp _ _).symm.trans h'.symm⟩

/-- A coCartesian fibration over the interval, as a marked fibration for all edges. -/
@[expose]
def ofCocartesianFibration {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ Δ[1])
    (hp : IsCocartesianFibration p) :
    MarkedFibration (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1])) :=
  ⟨cocartesianMarking const_mem_univ p, by
    obtain ⟨h₁, h₂⟩ :=
      (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp
    refine ⟨h₁, rfl, fun x e _ h ↦ ?_⟩
    obtain ⟨e', h₃, h₄, h₅⟩ := h₂ e x h.symm
    exact ⟨e', ⟨trivial, h₅⟩, h₃, h₄⟩⟩

/-- If all edges of the interval are allowed, then a marked fibration is a coCartesian fibration. -/
theorem isCocartesianFibration (Z : MarkedFibration (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1]))) :
    IsCocartesianFibration Z.1.obj.hom.hom := by
  refine (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge _).2
    ⟨Z.2.1, fun e x h ↦ ?_⟩
  obtain ⟨e', h₃, h₄, h₅⟩ := Z.2.2.2 x e trivial h.symm
  exact ⟨e', h₄, h₅, (Z.2.2.1.le h₃).2⟩

/-- Forgetting the coCartesian edges of a coCartesian fibration gives the underlying map to the
interval. -/
theorem restrictObj_ofCocartesianFibration {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ Δ[1])
    (hp : IsCocartesianFibration p) :
    restrictObj (Set.subset_univ _) const_mem_degenerateEdges (ofCocartesianFibration p hp) =
      ofMap p :=
  ext rfl

/-- A marked fibration for the degenerate edges is determined by its underlying map. -/
theorem ofMap_eq (Z : MarkedFibration degenerateEdges.{u}) :
    have := Z.quasicategory_total; ofMap Z.1.obj.hom.hom = Z :=
  ext rfl

/-- The inclusion of a fiber of a marked fibration over the interval is a categorical fibration. -/
theorem categoricalFibrations_fiberι (s : (Δ[1] : SSet.{u}) _⦋0⦌) (Z : MarkedFibration T) :
    SSet.categoricalFibrations (fiberι s Z.1) :=
  MorphismProperty.pullback_fst _ _
    (HigherToposTheory.categoricalFibrations_stdSimplex_of_quasicategory (n := 1) _)

/-- The simplicial functor that sends an ∞-category over the interval to the inclusion of its fiber
over the vertex `1`. -/
@[expose]
def fiberInclusion : simplicialCategory degenerateEdges.{u} ⟶
    FibrantArrow.category catInfinitySimplicial.{u} :=
  (fiber _ const_mem_degenerateEdges (stdSimplex.obj₀Equiv.symm 1)).arrowFunctor
    (total _ const_mem_degenerateEdges) (fun Z ↦ fiberι (stdSimplex.obj₀Equiv.symm 1) Z.1)
      (fun _ ↦ Category.comp_id _)
    (fun Z ↦ Z.categoricalFibrations_fiberι _)

end

end HigherAlgebra.MarkedOver.MarkedFibration
