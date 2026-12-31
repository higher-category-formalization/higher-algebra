module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.ColimitDiagramRestriction
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter7.ProductFiniteLimits
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.FunctorFilteredColimits
import HigherToposTheory.Chapter7.SmallColimitsLeftExact

/-!
# Colimit functors and their left exactness

Suppose that every diagram of shape `I` in `C` has a colimit. A colimit functor `Fun(I, C) ⟶ C`
comes from a functor that chooses a colimit diagram for every diagram (`IsColimitFunctor`). Colimit
functors exist and any two are homotopic.

Suppose also that `C` has finite limits. Then a colimit functor sends finite limit diagrams to limit
diagrams exactly when colimits of shape `I` commute with finite limits
(`IsColimitFunctor.preservesFiniteLimitDiagrams_iff_commute`). To compare the two conditions we
exchange the two variables in a family of diagrams.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits
  admitsFiniteLimits_iff_exists_isLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {I C : SSet.{u}}

/-- A functor `Fun(I, C) ⟶ C` is a colimit functor if it is the value at the cone point of a functor
that chooses a colimit diagram for every diagram of shape `I`. -/
@[expose] def IsColimitFunctor (L : (ihom I).obj C ⟶ C) : Prop :=
  ∃ s : (ihom I).obj C ⟶ (ihom (simplicialJoin I (Δ[0] : SSet.{u}))).obj C,
    s ≫ (pre (simplicialJoinInl _ _)).app C = 𝟙 _ ∧
    s ≫ (pre (simplicialJoinInr _ _)).app C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C = L ∧
    ∀ x, IsColimitDiagram ((functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) x))

/-- Colimits of shape `I` commute with finite limits: for a finite cone of colimit diagrams that is
a limit cone at every vertex of `I`, the cone of the colimits is a limit cone. -/
@[expose] def ColimitsCommuteWithFiniteLimits (I C : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite]
    (G : simplicialJoin I (Δ[0] : SSet.{u}) ⟶ (ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj C),
    (∀ k, IsColimitDiagram (G ≫ evalAtVertex k C)) →
    (∀ i : I _⦋0⦌, IsLimitDiagram ((functionSpaceVertexEquiv _ C).symm
      ((simplicialJoinInl _ _ ≫ G).app (op ⦋0⦌) i))) →
    IsLimitDiagram ((functionSpaceVertexEquiv _ C).symm
      ((simplicialJoinInr _ _ ≫ G).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))

private theorem pre_inr_evalAtVertex (I C : SSet.{u}) :
    (pre (simplicialJoinInr I (Δ[0] : SSet.{u}))).app C ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C = evalAtVertex (coneApex I) C :=
  SliceClassification.pre_evaluation _ _

/-- A functor is a colimit functor exactly when it is the functor `colimitFunctorFromSection s` of a
section `s` of the restriction from colimit diagrams to diagrams. -/
theorem isColimitFunctor_iff (L : (ihom I).obj C ⟶ C) : IsColimitFunctor L ↔
    ∃ s : functorSimplicialSet I C ⟶ (colimitDiagrams I C : SSet.{u}),
      s ≫ colimitDiagramRestriction I C = 𝟙 _ ∧ colimitFunctorFromSection s = L := by
  constructor
  · rintro ⟨s, h1, rfl, h3⟩
    have hr : Subcomplex.range s ≤ colimitDiagrams I C := by
      rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
      refine (mem_colimitDiagrams _).2 fun i ↦ ?_
      rw [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm]
      have h := h3 (((ihom I).obj C).map i.op x)
      rwa [NatTrans.naturality_apply] at h
    refine ⟨Subcomplex.lift s hr, ?_, ?_⟩
    · rw [colimitDiagramRestriction_eq]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (pre (simplicialJoinInl _ _)).app C) (Subcomplex.lift_ι s hr)).trans h1)
    · exact (colimitFunctor_eq_apex _).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ evalAtVertex (coneApex I) C) (Subcomplex.lift_ι s hr)).trans
          (congrArg (s ≫ ·) (pre_inr_evalAtVertex I C)).symm))
  · rintro ⟨s, h1, rfl⟩
    refine ⟨s ≫ (colimitDiagrams I C).ι, ?_, ?_, fun x ↦ ?_⟩
    · rw [colimitDiagramRestriction_eq] at h1
      exact (Category.assoc _ _ _).trans h1
    · rw [pre_inr_evalAtVertex, colimitFunctor_eq_apex]
      exact Category.assoc _ _ _
    · have h := (mem_colimitDiagrams_vertex _).1 (s.app (op ⦋0⦌) x).property
      rwa [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm] at h

variable [C.Quasicategory]

/-- If all diagrams of shape `I` have colimits, then there is a colimit functor. -/
theorem HasColimitsOfShape.exists_isColimitFunctor (h : HasColimitsOfShape I C) :
    ∃ L : (ihom I).obj C ⟶ C, IsColimitFunctor L := by
  obtain ⟨s, hs⟩ := exists_colimitDiagramSection_of_colimits h
  exact ⟨_, (isColimitFunctor_iff _).2 ⟨s, hs, rfl⟩⟩

/-- Any two colimit functors are homotopic. -/
theorem IsColimitFunctor.areHomotopic {L L' : (ihom I).obj C ⟶ C} (h : IsColimitFunctor L)
    (h' : IsColimitFunctor L') : AreHomotopic L L' := by
  obtain ⟨s, hs, rfl⟩ := (isColimitFunctor_iff L).1 h
  obtain ⟨s', hs', rfl⟩ := (isColimitFunctor_iff L').1 h'
  exact areHomotopic_colimitFunctorFromSection hs' hs

/-- If `C` has finite limits, then a functor `Fun(I, C) ⟶ C` sends finite limit diagrams to limit
diagrams exactly when it is left exact. -/
theorem preservesFiniteLimitDiagrams_iff_isLeftExact (hC : AdmitsFiniteLimits C)
    (L : (ihom I).obj C ⟶ C) :
    PreservesFiniteLimitDiagrams L ↔ IsLeftExact L :=
  have : ((ihom I).obj C).Quasicategory := functorSimplicialSet_quasicategory I C
  (isLeftExact_iff_preservesFiniteLimitDiagrams
    (FilteredDiagonalBaseChange.admitsFiniteColimits_op_ihom I C hC) L).symm

/-- **Left exact colimit functors.** If `C` has finite limits, then a colimit functor sends finite
limit diagrams to limit diagrams exactly when colimits of shape `I` commute with finite limits. -/
theorem IsColimitFunctor.preservesFiniteLimitDiagrams_iff_commute (hC : AdmitsFiniteLimits C)
    {L : (ihom I).obj C ⟶ C} (hL : IsColimitFunctor L) :
    PreservesFiniteLimitDiagrams L ↔ ColimitsCommuteWithFiniteLimits I C := by
  constructor
  · intro h K _ G hG hm
    obtain ⟨s, hs, rfl⟩ := (isColimitFunctor_iff L).1 hL
    let M : LeftExactColimit I C :=
      ⟨s, hs, (preservesFiniteLimitDiagrams_iff_isLeftExact hC _).1 h⟩
    have k := M.isLimitDiagram_comp_of_pointwise_colimitDiagram (K := K) (𝟙 _) G hG
      fun i ↦ (congrArg IsLimitDiagram (Category.id_comp _)).mpr (hm i)
    have k' := (congrArg IsLimitDiagram (Category.id_comp _)).mp k
    exact (congrArg (fun z ↦ IsLimitDiagram ((functionSpaceVertexEquiv _ C).symm z))
      (colimitConeApex_eq_app_coneApex G)).mp k'
  · intro h
    obtain ⟨s, h1, rfl, h3⟩ := hL
    intro K _ q hq
    let G : simplicialJoin I (Δ[0] : SSet.{u}) ⟶
        (ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj C := SliceClassification.swapFamily (q ≫ s)
    have e : SliceClassification.swapFamily G = q ≫ s := SliceClassification.swapFamily_swapFamily _
    have k := h K G (fun k ↦ ?_) fun i ↦ ?_
    · have k' : IsLimitDiagram ((functionSpaceVertexEquiv _ C).symm
          (G.app (op ⦋0⦌) (coneApex I))) := k
      rw [← SliceClassification.swapFamily_evaluation, e, Category.assoc] at k'
      rw [pre_inr_evalAtVertex]
      exact k'
    · rw [SliceClassification.swapFamily_evaluation]
      exact h3 (q.app (op ⦋0⦌) k)
    · rw [← SliceClassification.swapFamily_evaluation, ← SliceClassification.swapFamily_pre, e,
        Category.assoc q s, h1, Category.comp_id]
      exact (isLimitDiagram_functor_iff q fun _ ↦
        (admitsFiniteLimits_iff_exists_isLimitDiagram C).1 hC K _).1 hq i

end HigherAlgebra.Limits
