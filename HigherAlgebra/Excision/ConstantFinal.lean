module

public import HigherAlgebra.Excision.Defs
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.WeakContractibility
public import LeanFormalizations.Quasicategories.RightMappingSpaceFinality
import HigherAlgebra.Pointed.ZeroMorphism
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.RightExactInitialVertices

/-!
# Constant functors at a final object

Maps from a constant functor into a functor `F` are sections of a left fibration.
Restriction to an initial vertex is a trivial Kan fibration. When `F` takes that
vertex to a final object, the mapping space is therefore weakly contractible.
For a pointed source this gives initiality among reduced functors.
-/

public section

open CategoryTheory.Limits (terminal)
open CategoryTheory MorphismProperty MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory (functorSimplicialSet_quasicategory fullSubcategory
  fullSubcategory_quasicategory mem_fullSubcategory_obj_zero
  isIso_rightMappingSpaceMap_fullSubcategory_ι)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {C D : SSet.{u}} [D.Quasicategory]

private theorem contractible_iff_cylinder (x y : D _⦋0⦌) :
    IsWeaklyContractible (rightMappingSpace x y) ↔
      IsWeaklyContractible (cylinderMappingFiber x y) := by
  have := rightMappingSpace_kanComplex x y
  have := cylinderMappingFiber_kanComplex x y
  exact isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map
    (rightMappingSpaceToCylinderFiber x y)
    ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y))

private theorem rlp_source {A B : SSet.{u}} (p : A ⟶ B)
    (hp : (monomorphisms SSet).rlp p)
    (hb : (monomorphisms SSet).rlp (terminal.from B)) :
    (monomorphisms SSet).rlp (terminal.from A) := by
  rw [show terminal.from A = p ≫ terminal.from B
    from terminal.hom_ext _ _]
  exact (monomorphisms SSet).rlp.comp_mem _ _ hp hb

/-- If `F` sends an initial vertex to a final vertex, the space of transformations
from any constant functor to `F` is weakly contractible. -/
theorem isWeaklyContractible_from_const (d : D _⦋0⦌) (F : C ⟶ D) {x : C _⦋0⦌}
    (hx : IsInitial C x) (hF : IsFinal D (F.app (op ⦋0⦌) x)) :
    IsWeaklyContractible (rightMappingSpace (functionSpaceVertexEquiv C D (SSet.const d))
      (functionSpaceVertexEquiv C D F)) := by
  have : ((ihom C).obj D).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory C D
  apply (contractible_iff_cylinder _ _).mpr
  have := cylinderMappingFiber_kanComplex
    (functionSpaceVertexEquiv C D (SSet.const d)) (functionSpaceVertexEquiv C D F)
  apply (isWeaklyContractible_iff_rlp_monomorphisms _).mpr
  -- The section comparison is private in the pinned HTT module.
  apply rlp_source (HigherToposTheory.SmallSetLocality.cylinderMappingFiberConstIso d F).hom
    (rlp_of_isIso _ _)
  apply rlp_source _ (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne _
    (leftFibrations_fixedSourceArrowsTarget d) F _ hx.leftAnodyneExtensions_point)
  apply (congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ D =>
    (monomorphisms SSet).rlp (terminal.from
      (CategoryTheory.Limits.pullback (fixedSourceArrowsTarget d) a)))
    (SSet.const_comp x F)).mpr
  apply rlp_source (fixedSourceTargetFiberIso d _).hom (rlp_of_isIso _ _)
  have := cylinderMappingFiber_kanComplex d (F.app (op ⦋0⦌) x)
  exact (isWeaklyContractible_iff_rlp_monomorphisms _).mp
    ((contractible_iff_cylinder _ _).mp
      (Pointed.isWeaklyContractible_rightMappingSpace_of_isFinal d hF))

omit [D.Quasicategory] in
private theorem const_value (d : D _⦋0⦌) (x : C _⦋0⦌) :
    (SSet.const d : C ⟶ D).app (op ⦋0⦌) x = d := by
  have e := congrArg SSet.yonedaEquiv (SSet.const_comp (X := Δ[0]) x (SSet.const d : C ⟶ D))
  rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
  exact e.symm

/-- A constant functor at a final object is final in the ambient functor category. -/
theorem isFinal_const (C : SSet.{u}) {d : D _⦋0⦌} (hd : IsFinal D d) :
    IsFinal ((ihom C).obj D) (functionSpaceVertexEquiv C D (SSet.const d)) := by
  apply HigherToposTheory.SliceClassification.isFinal_functor_of_pointwise
  intro x
  rw [HigherToposTheory.evalAtVertex_app_functionSpaceVertexEquiv, const_value]
  exact hd

private theorem rlp_full {X : SSet.{u}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory)
    (a b : (fullSubcategory X P : SSet.{u}) _⦋0⦌)
    (h : IsWeaklyContractible (rightMappingSpace a.val b.val)) :
    (monomorphisms SSet).rlp (terminal.from (rightMappingSpace a b)) := by
  have := isIso_rightMappingSpaceMap_fullSubcategory_ι P a b
  have := rightMappingSpace_kanComplex a.val b.val
  exact rlp_source (rightMappingSpaceMap (fullSubcategory X P).ι a b) (rlp_of_isIso _ _)
    ((isWeaklyContractible_iff_rlp_monomorphisms (rightMappingSpace a.val b.val)).mp h)

private theorem zero_in_full (hC : IsPointed C) {d : D _⦋0⦌} (hd : IsFinal D d)
    (P : (C ⟶ D) → Prop) (hp : P (SSet.const d)) (hr : ∀ F, P F → IsReduced F)
    (A : ((ihom C).obj D).Subcomplex)
    (ha : A = fullSubcategory _ fun X => P ((functionSpaceVertexEquiv C D).symm
      (SSet.HomotopyCategory.objEquiv X))) :
    ∃ z : (A : SSet.{u}) _⦋0⦌,
      z.val = functionSpaceVertexEquiv C D (SSet.const d) ∧ IsZero A z := by
  subst A
  have : ((ihom C).obj D).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory C D
  let Q : ObjectProperty ((ihom C).obj D).HomotopyCategory := fun X =>
    P ((functionSpaceVertexEquiv C D).symm (SSet.HomotopyCategory.objEquiv X))
  have hz : Q (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv C D (SSet.const d))) := by
    change P ((functionSpaceVertexEquiv C D).symm (functionSpaceVertexEquiv C D (SSet.const d)))
    rwa [Equiv.symm_apply_apply]
  let z : (fullSubcategory _ Q : SSet.{u}) _⦋0⦌ :=
    ⟨_, (mem_fullSubcategory_obj_zero Q _).mpr hz⟩
  refine ⟨z, rfl, (isInitial_iff_rlp_monomorphisms_rightMappingSpace z).mpr ?_,
    (isFinal_iff_rlp_monomorphisms_rightMappingSpace z).mpr ?_⟩
  · intro y
    apply rlp_full
    obtain ⟨x, hi, hf⟩ := hC
    have hy : P ((functionSpaceVertexEquiv C D).symm y.val) :=
      (mem_fullSubcategory_obj_zero Q _).mp y.property
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv C D).surjective y.val
    rw [← hF, Equiv.symm_apply_apply] at hy
    rw [← hF]
    exact isWeaklyContractible_from_const d F hi (hr F hy x hf)
  · exact fun y => rlp_full _ y z
      (Pointed.isWeaklyContractible_rightMappingSpace_of_isFinal y.val (isFinal_const C hd))

omit [D.Quasicategory] in
private theorem reduced_const {d : D _⦋0⦌} (hd : IsFinal D d) :
    IsReduced (SSet.const d : C ⟶ D) := by
  intro x _
  rwa [const_value]

/-- For a pointed source, the constant functor at a final object is zero among
reduced functors. -/
theorem isZero_const_reduced (hC : IsPointed C) {d : D _⦋0⦌} (hd : IsFinal D d) :
    ∃ z : (reducedFunctors C D : SSet.{u}) _⦋0⦌,
      z.val = functionSpaceVertexEquiv C D (SSet.const d) ∧ IsZero (reducedFunctors C D) z :=
  zero_in_full hC hd IsReduced (reduced_const hd) (fun _ h => h) _ rfl

/-- The same constant functor is zero in the intersection with the excisive functors. -/
theorem isZero_const_reducedExcisive (hC : IsPointed C) {d : D _⦋0⦌} (hd : IsFinal D d) :
    ∃ z : (reducedExcisiveFunctors C D : SSet.{u}) _⦋0⦌,
      z.val = functionSpaceVertexEquiv C D (SSet.const d) ∧
        IsZero (reducedExcisiveFunctors C D) z := by
  refine zero_in_full hC hd (fun F => IsExcisive F ∧ IsReduced F)
    ⟨?_, reduced_const hd⟩ (fun _ h => h.2) _ ?_
  · intro σ _
    rw [HigherToposTheory.IsPullbackSquare, SSet.comp_const, SSet.comp_const]
    exact HigherToposTheory.isLimitDiagram_of_forall_isFinal _ fun x =>
      (congrArg (IsFinal D) (const_value d x)).mpr hd
  · ext n x
    exact forall_and.symm

end HigherAlgebra.Excision
