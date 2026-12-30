module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.Stable.ExactFunctor
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.CofiberSequences
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactLocalizations.TerminalCriterion

/-!
# Reduced excisive functors and exactness

For HA 1.4.2.2, stability on the source side turns excision into preservation
of pullbacks. Stability on the target side turns it into preservation of
pushouts. Pointedness on both sides identifies preservation of final objects
with preservation of initial objects in the second case.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsPointed IsStableQuasicategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}

/-- For a stable source, reduction and excision test preservation of finite limits. -/
theorem reduced_excisive_iff_preservesFiniteLimits (hC : IsStable C) :
    IsReduced F ∧ IsExcisive F ↔ PreservesFiniteLimits F := by
  constructor
  · rintro ⟨hr, he⟩
    have : C.op.Quasicategory := quasicategory_op
    exact (preservesFiniteLimits_iff_isLeftExact hC).2
      (isLeftExact_of_preservesFinalObjects_and_pullbackSquares
        (isStable_op_iff.2 hC).admitsFiniteColimits hr
        (fun σ hσ => he σ ((hC.isPushoutSquare_iff_isPullbackSquare σ).2 hσ)))
  · intro hf
    have hl := (preservesFiniteLimits_iff_isLeftExact hC).1 hf
    refine ⟨fun _ hx => SliceClassification.isFinal_app_of_isLeftExact hl hx, fun σ hσ => ?_⟩
    have h := hf (Λ[2, 2] : SSet.{u}) _ ((hC.isPushoutSquare_iff_isPullbackSquare σ).1 hσ)
    rwa [Category.assoc] at h

/-- For a stable target and a pointed source with finite colimits, reduction
and excision test preservation of finite colimits. -/
theorem reduced_excisive_iff_preservesFiniteColimits
    (hC : IsPointed C) (fin : AdmitsFiniteColimits C) (hD : IsStable D) :
    IsReduced F ∧ IsExcisive F ↔ PreservesFiniteColimits F := by
  rw [preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts fin]
  constructor
  · rintro ⟨hr, he⟩
    obtain ⟨z, hz⟩ := hD.1
    refine ⟨fun x hx => (isZero_of_isFinal hz (hr x (isZero_of_isInitial hC hx).2)).1,
      fun q hq => ?_⟩
    let σ := horn20RightConeIsoSquare.inv ≫ q
    have eq : horn20RightConeIsoSquare.hom ≫ σ = q := Iso.hom_inv_id_assoc _ _
    have hp : IsPushoutSquare σ := by rwa [IsPushoutSquare, eq]
    have him := (hD.isPushoutSquare_iff_isPullbackSquare _).2 (he σ hp)
    rwa [IsPushoutSquare, ← Category.assoc, eq] at him
  · rintro ⟨hi, hp⟩
    obtain ⟨z, hz⟩ := hC
    refine ⟨fun x hx => (isZero_of_isInitial hD.1 (hi x (isZero_of_isFinal hz hx).1)).2,
      fun σ hσ => ?_⟩
    apply (hD.isPushoutSquare_iff_isPullbackSquare _).1
    have h := hp _ hσ
    rwa [Category.assoc] at h

/-- Between stable quasicategories the two tests characterize exact functors. -/
theorem reduced_excisive_iff_isExact (hC : IsStable C) (hD : IsStable D) :
    IsReduced F ∧ IsExcisive F ↔ IsExact F :=
  (reduced_excisive_iff_preservesFiniteLimits hC).trans (preservesFiniteLimits_iff_isExact hC hD)

end HigherAlgebra.Excision
