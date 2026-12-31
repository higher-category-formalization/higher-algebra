module

public import HigherAlgebra.Differentiation.Defs
public import HigherAlgebra.Excision.Differentiable
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Excision.Interchange
import HigherAlgebra.Excision.ReducedExcisiveReflector
import all HigherAlgebra.Excision.StableReducedExcisive
import HigherAlgebra.Spectra.ExcisiveUniversal
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter7.ProductFiniteLimits
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Existence of the derivative of a reduced functor

We follow the one-variable argument of
[HA, Proposition 6.2.1.9](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1074).
We use the finite limits of the source in Definition 6.2.1.1 to obtain stability
of its spectrum objects. The finite colimits needed for the approximation are
those of this stable category.

Postcomposition by evaluation at the zero-sphere gives the equivalence of
Proposition 1.4.2.22. Its inverse lifts the reduced excisive approximation to
spectrum objects. The unit of this composite adjunction gives the comparison
on mapping spaces after including both full subcategories.
-/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra HigherAlgebra.Stable
open HigherToposTheory.LeftExactInfinityCategories
  (AdmitsFiniteLimits admitsFiniteLimits_iff_exists_isLimitDiagram)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  rightMappingSpaceMap_comp toKanHomotopyCategory isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial

universe u

namespace HigherAlgebra.Differentiation

attribute [local instance] LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex

section MappingSpaces

variable {A B V W : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
  [V.Quasicategory] [W.Quasicategory]

private theorem isIso_mappingMap_op {i : A ⟶ V} (hi : SimplicialMap.IsFullyFaithful i)
    (x y : A _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (opFunctor.map i) (opObjEquiv.symm x) (opObjEquiv.symm y))) := by
  have : A.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : V.op.Quasicategory := HigherToposTheory.quasicategory_op
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
      _).1 (SimplicialMap.isFullyFaithful_op hi) _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Including the target takes a universal arrow to a universal arrow. -/
private theorem universal_map {R : A ⟶ B} {j : B ⟶ W} (hj : SimplicialMap.IsFullyFaithful j)
    {x : B _⦋0⦌} {y : A _⦋0⦌} {a : Edge x (R.app (op ⦋0⦌) y)}
    (ha : IsUniversalArrow R x y a) :
    IsUniversalArrow (R ≫ j) (j.app (op ⦋0⦌) x) y (a.map j) := by
  have : B.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : W.op.Quasicategory := HigherToposTheory.quasicategory_op
  intro z
  have h := ha z
  have h' := isIso_mappingMap_op hj (R.app (op ⦋0⦌) z) x
  have eq : opEdge (a.map j) = (opEdge a).map (opFunctor.map j) := Edge.ext rfl
  have nat := rightMappingSpacePostcompose_naturality_in_homotopyCategory
    (opFunctor.map j) (opObjEquiv.symm (R.app (op ⦋0⦌) z)) (opEdge a)
  unfold UniversalMappingMap
  erw [rightMappingSpaceMap_comp (opFunctor.map R) (opFunctor.map j) (opObjEquiv.symm z)
    (opObjEquiv.symm y), eq, toKanHomotopyCategory.map_comp, toKanHomotopyCategory.map_comp,
    Category.assoc, nat, ← Category.assoc, ← toKanHomotopyCategory.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Testing a universal arrow against objects of a full subcategory uses the ambient
mapping spaces between those objects. -/
private theorem universal_test {i : A ⟶ V} (hi : SimplicialMap.IsFullyFaithful i)
    {E : V ⟶ W} {x : W _⦋0⦌} {y : A _⦋0⦌}
    {a : Edge x ((i ≫ E).app (op ⦋0⦌) y)} (ha : IsUniversalArrow (i ≫ E) x y a)
    (z : A _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (UniversalMappingMap E x (i.app (op ⦋0⦌) y) (i.app (op ⦋0⦌) z) a) := by
  have : V.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : W.op.Quasicategory := HigherToposTheory.quasicategory_op
  have h := ha z
  have h' := isIso_mappingMap_op hi z y
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  unfold UniversalMappingMap at h
  erw [rightMappingSpaceMap_comp (opFunctor.map i) (opFunctor.map E) (opObjEquiv.symm z)
    (opObjEquiv.symm y), Category.assoc, Functor.map_comp] at h
  exact (isIso_comp_left_iff _ _).1 h

end MappingSpaces

local notation "Sp" C:arg => (Subcomplex.toSSet (spectrumObjects C))

variable {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]

/-- The adjunction on reduced functors supplies a universal arrow to evaluation
restricted to the reduced excisive spectrum-valued functors. -/
private theorem exists_universalLift {B : SSet.{u + 1}} [B.Quasicategory]
    (hB : IsStable B) (hD : IsDifferentiable D)
    (s : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    (x : (reducedFunctors B D : SSet.{u + 1}) _⦋0⦌) :
    letI := functorSimplicialSet_quasicategory B D
    letI := quasicategory_spectrumObjects D
    letI := quasicategory_reducedExcisiveFunctors B (Sp D)
    let A := reducedExcisiveFunctors B (Sp D)
    let G := A.ι ≫ (ihom B).map (omegaInfinity D s)
    ∃ (y : (A : SSet.{u + 1}) _⦋0⦌) (a : Edge x.val (G.app (op ⦋0⦌) y)),
      IsUniversalArrow G x.val y a := by
  intro A G
  have := functorSimplicialSet_quasicategory B D
  have := quasicategory_spectrumObjects D
  have := quasicategory_reducedExcisiveFunctors B (Sp D)
  let R := reducedFunctors B D
  have : (R : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have := quasicategory_reducedExcisiveFunctors B D
  obtain ⟨z, _, hz⟩ := hB.1
  obtain ⟨P, hP⟩ := exists_leftAdjoint_reducedExcisiveToReduced B D
    hB.admitsFiniteColimits ⟨z, hz⟩ hD
  have hp := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts B).1
    hB.admitsFiniteColimits).2
  obtain ⟨θ, hθ, he⟩ := exists_categoricalEquivalence_reducedExcisive_spectrumObjects
    hB.1 hp (exists_isFinal_of_admitsFiniteColimits_op hD.1)
    (fun p ↦ (admitsFiniteLimits_iff_exists_isLimitDiagram D).1 hD.1 _ p) s.property
  obtain ⟨L, h₁, h₂⟩ :=
    PresheafToposCotensors.exists_homotopyInverse he.categoricalEquivalences
  have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ hP
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁)
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h
  have eq : (θ ≫ reducedExcisiveToReduced B D) ≫ R.ι = G := hθ
  rw [← eq]
  exact ⟨_, (η.component x).map R.ι, universal_map (j := R.ι)
    (isFullyFaithful_fullSubcategory_ι _) (R := θ ≫ reducedExcisiveToReduced B D)
    (a := η.component x) (hη x)⟩

/-- A reduced functor from a quasicategory with finite limits to a differentiable
quasicategory has a unary derivative at any choice of pointed zero-sphere. -/
public theorem exists_exhibitsUnaryDerivative (hC : AdmitsFiniteLimits C)
    (hD : IsDifferentiable D)
    (s : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    (F : C ⟶ D) (hF : IsReduced F) :
    ∃ (f : Sp C ⟶ Sp D)
      (α : Edge (functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ F))
        (((ihom (Sp C)).map (omegaInfinity D s)).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ _ f))), ExhibitsUnaryDerivative s F f α := by
  have := quasicategory_spectrumObjects C
  have := quasicategory_spectrumObjects D
  have := functorSimplicialSet_quasicategory (Sp C) (Sp D)
  have := functorSimplicialSet_quasicategory (Sp C) D
  have := quasicategory_reducedExcisiveFunctors (Sp C) (Sp D)
  have hc := (admitsFiniteLimits_iff_exists_isLimitDiagram C).1 hC
  have hs := isStable_spectrumObjects (exists_isFinal_of_admitsFiniteColimits_op hC)
    (fun p ↦ hc _ p)
  -- Compute limits of spectra pointwise to see that the input is reduced.
  have hΩ : PreservesFiniteLimits (omegaInfinity C s) := by
    intro K _ q hq
    have h := (isLimitDiagram_iff_comp_reducedExcisiveFunctors_ι
      (A := pointedFiniteSpaces.{u}) (hc K) q).1 hq
    exact (isLimitDiagram_functor_iff _ (fun _ ↦ hc K _)).1 h s.val
  have hr := ((reduced_excisive_iff_preservesFiniteLimits hs).2 hΩ).1
  let x : (reducedFunctors (Sp C) D : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ F),
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsReduced ((functionSpaceVertexEquiv _ _).symm
          (functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ F)))
        rw [Equiv.symm_apply_apply]
        exact fun t ht ↦ hF _ (hr t ht))⟩
  obtain ⟨y, a, ha⟩ := exists_universalLift hs hD s x
  let i := (reducedExcisiveFunctors (Sp C) (Sp D)).ι
  let E := (ihom (Sp C)).map (omegaInfinity D s)
  let f := (functionSpaceVertexEquiv (Sp C) (Sp D)).symm y.val
  have hf : PreservesFiniteLimits f := (reduced_excisive_iff_preservesFiniteLimits hs).1
    ⟨(mem_fullSubcategory_obj_zero _ _).1 y.property.2,
     (mem_fullSubcategory_obj_zero _ _).1 y.property.1⟩
  refine ⟨f, ?_⟩
  unfold ExhibitsUnaryDerivative
  change ∃ α : Edge x.val (E.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ f)),
    PreservesFiniteLimits f ∧ ∀ g : Sp C ⟶ Sp D, PreservesFiniteLimits g →
      HasSimplicialHomotopyInverse (UniversalMappingMap E x.val
        (functionSpaceVertexEquiv _ _ f) (functionSpaceVertexEquiv _ _ g) α)
  rw [show functionSpaceVertexEquiv _ _ f = y.val from Equiv.apply_symm_apply _ _]
  refine ⟨a, hf, ?_⟩
  intro g hg
  -- Lift every exact test functor to the full subcategory used by the adjunction.
  obtain ⟨hrg, heg⟩ := (reduced_excisive_iff_preservesFiniteLimits hs).2 hg
  let z : (reducedExcisiveFunctors (Sp C) (Sp D) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ g,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsExcisive ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ g))
        rwa [Equiv.symm_apply_apply]),
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsReduced ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ g))
        rwa [Equiv.symm_apply_apply])⟩
  exact universal_test (i := i) (isFullyFaithful_reducedExcisiveFunctors_ι _ _)
    (E := E) ha z

end HigherAlgebra.Differentiation
