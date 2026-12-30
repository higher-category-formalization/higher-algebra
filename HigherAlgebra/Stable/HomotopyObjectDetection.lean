module

public import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.HeartAbelian
import HigherAlgebra.Stable.HeartExactness
import HigherAlgebra.Stable.HomotopyObjectVanishing
import HigherAlgebra.Stable.Pretriangulated
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.SuspensionUnit
import HigherAlgebra.Stable.TruncationSequence
import HigherAlgebra.Pointed.ZeroEdges
import HigherAlgebra.Triangulated.ShiftOfEquivalence
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Detecting isomorphisms by the homotopy objects

For the Whitehead criterion in [HA 1.4.3.8](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=153),
use the homological functor to the heart. Mathlib identifies maps inverted
by all its shifts with those whose cone belongs to its homological kernel.
Compare the shifts with the given homotopy object functors and apply
nondegeneracy to the cone.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HigherToposTheory HigherAlgebra.Pointed SSet Opposite
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u
namespace HigherAlgebra.Stable
variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- In a stable quasicategory with a nondegenerate t-structure, the homotopy
object functors jointly reflect isomorphisms. Any choices in each integer
degree give the same criterion. -/
public theorem IsTStructure.isIso_iff_isIso_homotopyObjects
    (hC : IsStable C) (h : IsTStructure P Q)
    (hP : ∀ x : C _⦋0⦌, (∀ n, shift P n (mk x)) → LeanFormalizations.Quasicategories.IsZero C x)
    (hQ : ∀ x : C _⦋0⦌, (∀ n, shift Q n (mk x)) → LeanFormalizations.Quasicategories.IsZero C x)
    {π : ℤ → (C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u}))}
    (hπ : ∀ n, IsHomotopyObjectFunctor P Q n (π n))
    {X Y : C.HomotopyCategory} (f : X ⟶ Y) :
    IsIso f ↔ ∀ n, IsIso ((mapHomotopyCategory (π n)).map f) := by
  refine ⟨fun _ _ ↦ by infer_instance, fun hf ↦ ?_⟩
  obtain ⟨σ, τ, π₀, hσ, hτ, h₀, _⟩ := hπ 0
  obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  have : HasZeroObject C.HomotopyCategory := hasZeroObject_of_hasTerminal_object
  have := hC.isEquivalence_mapHomotopyCategory_suspension hσ
  obtain ⟨_, ⟨e⟩⟩ := HigherAlgebra.Triangulated.exists_hasShift_shiftFunctor_one_iso
    (mapHomotopyCategory (suspension σ))
  obtain ⟨_, _, _, H⟩ := hC.exists_isSuspensionTriangulation hσ e
  obtain ⟨_⟩ := h.nonempty_abelian_heart hC
  let : (fullSubcategory C (P ⊓ Q) : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let F := mapHomotopyCategory π₀
  have : F.IsHomological :=
    H.isHomological hC F fun hfg ↦ h₀.exact hC h (𝟭 _) hfg
  let : F.ShiftSequence ℤ := .tautological _ _
  have comparison (n : ℤ) :
      Nonempty (CategoryTheory.shiftFunctor C.HomotopyCategory n ⋙ F ≅
        mapHomotopyCategory (π (-n))) := by
    obtain ⟨i⟩ := hC.nonempty_shiftFunctor_iso hσ hτ e n
    have h' : IsHomotopyObjectFunctor P Q (-n) (shiftFunctor σ τ n ≫ π₀) :=
      ⟨σ, τ, π₀, hσ, hτ, h₀, by rw [neg_neg]⟩
    obtain ⟨j⟩ := (h'.areHomotopic hC (hπ (-n))).nonempty_mapHomotopyCategory_iso
    have comp : mapHomotopyCategory (shiftFunctor σ τ n ≫ π₀) =
        mapHomotopyCategory (shiftFunctor σ τ n) ⋙ F :=
      congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
    exact ⟨Functor.isoWhiskerRight i F ≪≫ (eqToIso comp).symm ≪≫ j⟩
  have hw : F.homologicalKernel.trW f := by
    apply (F.mem_homologicalKernel_trW_iff f).mpr
    intro n
    exact (NatIso.isIso_map_iff (F.isoShift n ≪≫ (comparison n).some) f).mpr (hf _)
  obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle f
  have hz : F.homologicalKernel Z := (F.homologicalKernel.trW_iff_of_distinguished _ hT).mp hw
  apply (Triangle.isZero₃_iff_isIso₁ _ hT).mp
  change IsZero Z
  obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective Z
  refine isZero_homotopyCategory_mk (h.isZero_of_isZero_homotopyObjects hC hP hQ hπ fun n ↦ ?_)
  have hz' : IsZero ((mapHomotopyCategory (π n)).obj (mk z)) := by
    have i := ((comparison (-n)).some.app (mk z)).isZero_iff.mp (hz (-n))
    rwa [neg_neg] at i
  obtain ⟨hi⟩ := (isFullyFaithful_fullSubcategory_ι (P ⊓ Q)).ordinary
  let w := (π n).app (op ⦋0⦌) z
  refine hC.isZero_of_subsingleton ⟨fun p q ↦ ?_⟩
  obtain ⟨p', rfl⟩ := (hi.map_bijective (mk w) (mk w)).2 p
  obtain ⟨q', rfl⟩ := (hi.map_bijective (mk w) (mk w)).2 q
  rw [hz'.eq_of_src p' q']

end HigherAlgebra.Stable
