module

public import HigherAlgebra.Differentiation.Defs
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import all HigherAlgebra.Differentiation.UnaryDerivativeExistence
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Excision.Interchange
import all HigherAlgebra.Excision.StableReducedExcisive
import HigherAlgebra.Spectra.ExcisiveUniversal
import HigherAlgebra.Spectra.PointwiseExactness
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.FiniteLimits
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter7.ProductFiniteLimits

/-!
# The derivative of a left exact functor

In [HA, Example 6.2.1.4](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1073),
postcomposition acts on spectrum objects and preserves finite limits pointwise.
Evaluation at the zero-sphere commutes with this action. By Proposition 1.4.2.22,
evaluation induces an equivalence on reduced excisive functors out of the stable
source. Its full faithfulness gives the derivative test for the identity comparison.
-/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra HigherAlgebra.Stable
open HigherToposTheory.LeftExactInfinityCategories
  (AdmitsFiniteLimits admitsFiniteLimits_iff_exists_isLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Differentiation

/-- Along a fully faithful functor, the identity at any image object is universal. -/
private theorem universal_of_eq {A W : SSet.{u}} [A.Quasicategory] [W.Quasicategory]
    {G : A ⟶ W} (hG : SimplicialMap.IsFullyFaithful G)
    {x : W _⦋0⦌} (y : A _⦋0⦌) (h : x = G.app (op ⦋0⦌) y) :
    IsUniversalArrow G x y ((Edge.id x).ofEq rfl h) := by
  subst x
  have : W.op.Quasicategory := HigherToposTheory.quasicategory_op
  change IsUniversalArrow G _ y (Edge.id _)
  intro z
  unfold UniversalMappingMap
  erw [Functor.map_comp, opEdge_id, rightMappingSpacePostcompose_id_in_homotopyCategory,
    Category.comp_id]
  exact isIso_mappingMap_op hG z y

local notation "Sp" C:arg => (Subcomplex.toSSet (spectrumObjects C))

variable {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]

/-- Postcomposition with a left exact functor restricts to spectrum objects.
Each such restriction is exact, and its canonical comparison at any pointed
zero-sphere exhibits it as a unary derivative. -/
public theorem exhibitsUnaryDerivative_of_preservesFiniteLimits
    (hC : AdmitsFiniteLimits C) (hD : AdmitsFiniteLimits D) {F : C ⟶ D}
    (hF : PreservesFiniteLimits F) :
    let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
    let induced (f : Sp C ⟶ Sp D) :=
      f ≫ (spectrumObjects D).ι = (spectrumObjects C).ι ≫ (ihom P).map F
    (∃ f, induced f) ∧ ∀ f, induced f → PreservesFiniteLimits f ∧
      ∀ s : {x : P _⦋0⦌ // IsZeroSphere x},
        let x := functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ F)
        let y := ((ihom _).map (omegaInfinity D s)).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ f)
        ∃ h : x = y, ExhibitsUnaryDerivative s F f ((Edge.id x).ofEq rfl h) := by
  intro P induced
  constructor
  · refine ⟨Subcomplex.lift _ ((range_le_spectrumObjects_iff _).2 fun x ↦ ?_),
      Subcomplex.lift_ι _ _⟩
    have h := ((range_le_spectrumObjects_iff (spectrumObjects C).ι).1 (by simp) x).comp hF
    refine (congrArg IsSpectrumObject ?_).mp h
    rw [Equiv.eq_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    rfl
  intro f hf
  dsimp only [induced] at hf
  have ev (p : P _⦋0⦌) : f ≫ (spectrumObjects D).ι ≫ evalAtVertex p D =
      (spectrumObjects C).ι ≫ evalAtVertex p C ≫ F := by
    rw [← Category.assoc, hf, Category.assoc, ihom_map_comp_evalAtVertex]
  have hc := (admitsFiniteLimits_iff_exists_isLimitDiagram C).1 hC
  have hd := (admitsFiniteLimits_iff_exists_isLimitDiagram D).1 hD
  have hex : PreservesFiniteLimits f := by
    intro K _ q hq
    have h := (isLimitDiagram_iff_comp_reducedExcisiveFunctors_ι (A := P) (hc K) q).1 hq
    refine (isLimitDiagram_iff_comp_reducedExcisiveFunctors_ι (A := P) (hd K) (q ≫ f)).2
      ((isLimitDiagram_functor_iff _ (fun _ ↦ hd K _)).2 fun p ↦ ?_)
    have hp := hF K _ ((isLimitDiagram_functor_iff _ (fun _ ↦ hc K _)).1 h p)
    change IsLimitDiagram (q ≫ f ≫ (spectrumObjects D).ι ≫ evalAtVertex p D)
    rw [ev]
    exact hp
  refine ⟨hex, ?_⟩
  intro s x y
  have hxy : x = y := by
    dsimp only [x, y]
    rw [functionSpaceVertexEquiv_post, omegaInfinity, omegaInfinity, ev, Category.assoc]
  refine ⟨hxy, hex, ?_⟩
  have := quasicategory_spectrumObjects C
  have := quasicategory_spectrumObjects D
  have := functorSimplicialSet_quasicategory (Sp C) (Sp D)
  have := functorSimplicialSet_quasicategory (Sp C) D
  have := quasicategory_reducedExcisiveFunctors (Sp C) (Sp D)
  have hs := isStable_spectrumObjects (exists_isFinal_of_admitsFiniteColimits_op hC)
    (fun p ↦ hc _ p)
  have hp := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts (Sp C)).1
    hs.admitsFiniteColimits).2
  obtain ⟨θ, hθ, he⟩ := exists_categoricalEquivalence_reducedExcisive_spectrumObjects
    hs.1 hp (exists_isFinal_of_admitsFiniteColimits_op hD) (fun p ↦ hd _ p) s.property
  let A := reducedExcisiveFunctors (Sp C) (Sp D)
  let E := (ihom (Sp C)).map (omegaInfinity D s)
  have hff : SimplicialMap.IsFullyFaithful (A.ι ≫ E) := by
    have h := ((SimplicialMap.isGeometricEquivalence_iff θ).1 he).1.comp
      (isFullyFaithful_reducedExcisiveFunctors_ι (Sp C) D)
    rw [hθ] at h
    exact h
  -- Both the candidate and each test functor belong to the full subcategory.
  let lift (g : Sp C ⟶ Sp D) (hg : PreservesFiniteLimits g) : (A : SSet.{u + 1}) _⦋0⦌ := by
    obtain ⟨hr, he⟩ := (reduced_excisive_iff_preservesFiniteLimits hs).2 hg
    exact ⟨functionSpaceVertexEquiv _ _ g,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsExcisive ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ g))
        rwa [Equiv.symm_apply_apply]),
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsReduced ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ g))
        rwa [Equiv.symm_apply_apply])⟩
  intro g hg
  exact universal_test (i := A.ι) (isFullyFaithful_reducedExcisiveFunctors_ι _ _) (E := E)
    (universal_of_eq hff (lift f hex) hxy) (lift g hg)

end HigherAlgebra.Differentiation
