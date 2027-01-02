module

public import HigherAlgebra.Fibrations.FiberwiseFunctorRestriction
public import HigherAlgebra.RelativeTensor.BarUniversalProperty.TransportStability
import HigherAlgebra.RelativeTensor.BarUniversalProperty.FunctorEquivalence

/-!
# The universal property of two-sided bar constructions

Let `q : X ⟶ N(Δᵒᵖ)` be a coCartesian fibration with actions and a multiplication that preserve
colimits separately in each variable. We collect the two halves of its universal property. There is
a comparison datum for the functors on the fibers that preserve colimits separately in each variable
(`exists_colimitComparisonDatum_of_hasBarActions`), and every such datum represents the functors on
`X` that invert the coCartesian edges and have this property on the fibers
(`restrictsEquivalently_mu`).
-/

public section

open CategoryTheory Limits SSet
open HigherAlgebra.Fibrations HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeTensor.BarUniversalProperty

variable {X M C N : SSet.{u}} {q : X ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ)}
  {m : strictFiber q (deltaVertex 0) ⟶ M} {c : strictFiber q (deltaVertex 1) ⟶ C}
  {k : strictFiber q (deltaVertex 0) ⟶ N} {W : ∀ n : ℕ, ULift.{u} (Fin (n + 2)) → SSet.{u}}

/-- Let `q` be a coCartesian fibration over `N(Δᵒᵖ)` with actions that preserve colimits separately
in each variable, such that every fiber has a decomposition. Then there is a comparison datum for
the functors that preserve colimits separately in each variable. For every such datum `D` and every
quasicategory `E` with the given colimits, the functor `D.mu` restricts equivalently from the
functors to `E` that preserve colimits to the functors on `X` that invert the coCartesian edges and
preserve colimits separately in each variable on the fibers. -/
theorem exists_colimitComparisonDatum_and_restrictsEquivalently_mu [M.Quasicategory]
    [C.Quasicategory] [N.Quasicategory] [∀ n s, (W n s).Quasicategory] {ι : Type u}
    (K : ι → SSet.{u}) (hq : IsCocartesianFibration q)
    (B : HasBarActions q (fun S ↦ ∃ i, S = K i) m c k)
    {P : ∀ n, (∏ᶜ W n ⟶ strictFiber q (deltaVertex n)) → Prop}
    (hP : ∀ n e, P n e → IsBarDecomposition m c k e) (hP' : ∀ n, ∃ e, P n e) :
    (∃ D : ColimitComparisonDatum (fun S ↦ ∃ i, S = K i) q,
      IsColimitComparisonDatum _ q (fun s _ ↦ CarriesToColimits (barDiagrams K P s)) D) ∧
    ∀ D : ColimitComparisonDatum (fun S ↦ ∃ i, S = K i) q,
      IsColimitComparisonDatum _ q (fun s _ ↦ CarriesToColimits (barDiagrams K P s)) D →
      ∀ (E : SSet.{u}) [E.Quasicategory], AdmitsColimitsIndexedBy (fun S ↦ ∃ i, S = K i) E →
        RestrictsEquivalently (E := E) D.mu (PreservesColimitsIndexedBy fun S ↦ ∃ i, S = K i)
          (IsFunctorOnFibers q fun s ↦ CarriesToColimits (barDiagrams K P s)) :=
  ⟨exists_colimitComparisonDatum_of_hasBarActions K hq B hP hP', fun _ hD _ _ hE ↦
    restrictsEquivalently_mu hq hD (fun _ _ _ H hF ↦ hF.of_areHomotopic H) hE⟩

end HigherAlgebra.RelativeTensor.BarUniversalProperty
