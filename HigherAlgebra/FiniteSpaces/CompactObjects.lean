module

public import HigherAlgebra.FiniteSpaces.Defs
public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import all HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import all HigherToposTheory.Chapter5.CompactIndIdempotentCompletion

/-!
# Compact spaces as the idempotent completion of finite spaces

The point is compact and compactness is stable under finite colimits.
Conversely every compact space is a retract of the homotopy type of a
finite simplicial set. Such a homotopy type is a finite colimit of
points, even though its Kan replacement need not be finite.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories KanHomotopyCategory
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.FiniteSpaces

/-- A finite simplicial model places the given Kan complex in the
finite-colimit closure of the point. -/
public theorem isFiniteSpace_of_finite_model {K : SSet.{u}} [K.Finite]
    (X : KanCat.{u}) (f : K ⟶ X.obj) (hf : simplicialGeometricWeakEquivalences f) :
    IsFiniteSpace (mk (spaces.ofKan X)) := by
  obtain ⟨q, hb, hq, ha⟩ := exists_isColimitDiagram_constPoint_of_geometric X f hf
  have h := stableUnderColimitsOfShape_colimitClosure (𝒦 := fun L => L.Finite)
    onePointSpaceVertex (finite_uliftFunctor_obj K)
  rw [← ha]
  refine stableUnderColimitsOfShape_iff.mp h q hq ?_
  intro l
  rw [hb]
  exact colimitClosure_app onePointSpaceVertex (stdSimplex.obj₀Equiv.symm 0)

private def Compact : ObjectProperty spaces.{u}.HomotopyCategory :=
  fun X => IsCompactObject.{u+1,u} (HomotopyCategory.objEquiv X)

private instance : Compact.{u}.IsStableUnderRetracts :=
  ⟨fun r hy => IsKappaCompactObject.of_retract r hy⟩

/-- Every finite space is compact with respect to small filtered colimits. -/
public theorem isCompactObject_of_isFiniteSpace {x : spaces.{u} _⦋0⦌}
    (hx : IsFiniteSpace (mk x)) : IsCompactObject.{u+1,u} x := by
  refine hx Compact ?_ ?_
  · intro a
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    exact (isCompactObject_iff_isKappaCompactObject.{u+1,u,u} _).mpr
      isKappaCompactObject_onePointSpace
  · intro K _hK
    refine stableUnderColimitsOfShape_iff.mpr ?_
    intro q hq hk
    refine (isCompactObject_iff_isKappaCompactObject.{u+1,u,u} _).mpr
      (IsKappaCompactObject.of_isColimitDiagram_smallCardinal
        hasSmallKappaFilteredColimits_spaces
        ((hasCardinalLT_aleph0_iff K.N).mpr inferInstance) q hq ?_)
    exact fun k => (isCompactObject_iff_isKappaCompactObject.{u+1,u,u} _).mp (hk k)

/-- Inclusion of full simplicial subsets, with the universe of diagrams
fixed independently of the universe of the cardinal. -/
public theorem finiteSpaces_le_compactObjects :
    finiteSpaces.{u} ≤ kappaCompactObjects.{u+1,0,u} spaces.{u} Cardinal.aleph0 := by
  intro d x hx
  exact (mem_kappaCompactObjects_obj x).mpr fun v =>
    isCompactObject_of_isFiniteSpace ((mem_fullSubcategory_obj IsFiniteSpace x).mp hx v)

-- Realize the retract supplied by HTT Remark 5.4.1.6 inside h(Spaces).
-- Replace the finite source by a Kan complex only after recording its model.
private theorem retractFiniteSpace (X : KanCat.{u})
    (hx : IsCompactObject.{u+1,u} (spaces.ofKan X)) :
    ∃ y : (finiteSpaces.{u} : SSet.{u+1}) _⦋0⦌,
      Nonempty (Retract (mk (spaces.ofKan X)) (mk y.val)) := by
  obtain ⟨K, _hK, ⟨r⟩⟩ := (isCompactObject_spaces_iff X).mp hx
  let Y : KanCat.{u} := ⟨kanReplacement.obj K, kanComplex_kanReplacement _⟩
  have hY := isFiniteSpace_of_finite_model (K := K) Y (kanReplacementUnit.app K)
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (anodyneExtensions_kanReplacementUnit K))
  refine ⟨⟨spaces.ofKan Y, (mem_fullSubcategory_obj_zero _ _).mpr hY⟩, ?_⟩
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  have : IsIso (toKanHomotopyCategory.map (kanReplacementUnit.app K)) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit K)
  obtain ⟨i, p, h⟩ := (nonempty_retract_toKanHomotopyCategory_iff X.obj Y.obj).mp
    ⟨r.trans (Retract.ofIso (asIso (toKanHomotopyCategory.map (kanReplacementUnit.app K))))⟩
  exact nonempty_retract_spaces (A := X) (B := Y) (ObjectProperty.homMk i)
    (ObjectProperty.homMk p) h

/-- The inclusion of the finite spaces into the compact spaces exhibits
the latter as the idempotent completion of the former (HA 1.4.2.7). -/
public theorem isIdempotentCompletion_finiteSpaces :
    IsIdempotentCompletion (Subcomplex.homOfLE finiteSpaces_le_compactObjects.{u}) := by
  refine ⟨?_, isIdempotentComplete_spaces.fullSubcategory Compact, ?_⟩
  · exact AccessibleLocalization.isFullyFaithful_of_comp_right
      (isFullyFaithful_fullSubcategory_ι Compact) (isFullyFaithful_fullSubcategory_ι IsFiniteSpace)
  · intro x
    have hx := (mem_kappaCompactObjects_obj_zero x.val).mp x.property
    rw [← spaces.ofKan_vertexEquiv x.val] at hx
    obtain ⟨y, ⟨hy⟩⟩ := retractFiniteSpace _ hx
    rw [spaces.ofKan_vertexEquiv] at hy
    exact ⟨y, nonempty_retract_of_fullSubcategory Compact hy⟩

end HigherAlgebra.FiniteSpaces
