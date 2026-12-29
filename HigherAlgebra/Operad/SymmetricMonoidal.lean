module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.FiberProducts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct

/-!
# CoCartesian fibrations over finite pointed sets that are ∞-operads

Let `p : X ⟶ N(Fin∗)` be a coCartesian fibration. We show that `p` is an ∞-operad if and only if,
for each `N`, transport along the morphisms `ρ N i` is an equivalence from the fiber over `N` to the
power of the fiber over `⟨1⟩`. This can be asked for all choices of the transports
(`isInfinityOperad_iff_forall_categoricalEquivalences`) or for one choice for each `N`
(`isInfinityOperad_iff_exists_categoricalEquivalences`). A coCartesian fibration with this property
is a symmetric monoidal ∞-category.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (IsCocartesianFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (ρ)

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

/-- Every object `N` of `Fin∗` is a direct sum of copies of `⟨1⟩`, with the edges `ρ N i`. -/
private theorem isDirectSum_id (N : FinitePointed.{u}) :
    IsDirectSum (𝟙 FinitePointed.nerve.{u}) (fun _ ↦ ComposableArrows.mk₀ (FinitePointed.obj 1))
      (ComposableArrows.mk₀ N) fun i ↦ nerve.edgeMk (ρ N i) := by
  refine ⟨rfl, fun i ↦ ?_⟩
  have lift {M N : FinitePointed.{u}} (f : M ⟶ N) : (𝟭 FinitePointed.{u}).IsHomLift f f :=
    IsHomLift.map (𝟭 _) f
  have : (𝟭 FinitePointed.{u}).IsStronglyCocartesian (ρ N i) (ρ N i) :=
    { toIsHomLift := lift (ρ N i)
      universal_property' := fun g _ _ ↦ ⟨g, ⟨lift g, IsHomLift.eq_of_isHomLift (𝟭 _) _ _⟩,
        fun χ ⟨_, _⟩ ↦ (IsHomLift.eq_of_isHomLift (𝟭 _) g χ).symm⟩ }
  exact isCocartesianLift_nerveMap (F := 𝟭 FinitePointed.{u}) (ρ N i) (ρ N i)

omit [X.Quasicategory] in
/-- Transports along a morphism are transports along the corresponding edge of the nerve. -/
private theorem isFiberTransport_iff {M N : FinitePointed.{u}} {f : M ⟶ N}
    {F : nerveFiber p M ⟶ nerveFiber p N} :
    IsFiberTransport p f F ↔ ∃ H, IsEdgeTransport p (nerve.edgeMk f) F H :=
  exists_congr fun _ ↦ ⟨fun ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩, fun ⟨h₀, h₁, h, hc⟩ ↦
    ⟨h₀, h₁, h, hc⟩⟩

/-- Let `p` be a coCartesian fibration over the nerve of `Fin∗`. If for each `N` some transports
along the morphisms `ρ N i` form an equivalence from the fiber over `N` to the power of the fiber
over `⟨1⟩`, then `p` is an ∞-operad. -/
private theorem isInfinityOperad_of_exists (hp : IsCocartesianFibration p)
    (h : ∀ N : FinitePointed.{u},
      ∃ F : ULift.{u} (Fin N.arity) → (nerveFiber p N ⟶ nerveFiber p (FinitePointed.obj 1)),
        (∀ i, IsFiberTransport p (ρ N i) (F i)) ∧ categoricalEquivalences (Pi.lift F)) :
    IsInfinityOperad p := by
  rw [← Category.comp_id p]
  refine isInfinityOperad_id.comp_of_categoricalEquivalences hp fun N T hT ↦ ?_
  obtain rfl : T = ComposableArrows.mk₀ N := hT
  obtain ⟨F, hF, hF'⟩ := h N
  exact ⟨_, _, F, isDirectSum_id N, fun i ↦ isFiberTransport_iff.1 (hF i), hF'⟩

/-- A coCartesian fibration `p` over the nerve of `Fin∗` is an ∞-operad if and only if, for all
transports along the morphisms `ρ N i`, the map from the fiber over `N` to the power of the fiber
over `⟨1⟩` is an equivalence. -/
theorem isInfinityOperad_iff_forall_categoricalEquivalences (hp : IsCocartesianFibration p) :
    IsInfinityOperad p ↔ ∀ (N : FinitePointed.{u})
      (F : ULift.{u} (Fin N.arity) → (nerveFiber p N ⟶ nerveFiber p (FinitePointed.obj 1))),
        (∀ i, IsFiberTransport p (ρ N i) (F i)) → categoricalEquivalences (Pi.lift F) := by
  refine ⟨fun h N F hF ↦ ?_, fun h ↦ isInfinityOperad_of_exists hp fun N ↦ ?_⟩
  · exact isInfinityOperad_id.categoricalEquivalences_lift hp (by rwa [Category.comp_id])
      (isDirectSum_id N) fun i ↦ isFiberTransport_iff.1 (hF i)
  · choose F hF using fun i ↦ exists_isEdgeTransport hp (nerve.edgeMk (ρ N i))
    exact ⟨F, fun i ↦ isFiberTransport_iff.2 (hF i), h N F fun i ↦ isFiberTransport_iff.2 (hF i)⟩

/-- A coCartesian fibration `p` over the nerve of `Fin∗` is an ∞-operad if and only if, for each
`N`, there are transports along the morphisms `ρ N i` for which the map from the fiber over `N` to
the power of the fiber over `⟨1⟩` is an equivalence. -/
theorem isInfinityOperad_iff_exists_categoricalEquivalences (hp : IsCocartesianFibration p) :
    IsInfinityOperad p ↔ ∀ N : FinitePointed.{u},
      ∃ F : ULift.{u} (Fin N.arity) → (nerveFiber p N ⟶ nerveFiber p (FinitePointed.obj 1)),
        (∀ i, IsFiberTransport p (ρ N i) (F i)) ∧ categoricalEquivalences (Pi.lift F) := by
  refine ⟨fun h N ↦ ?_, isInfinityOperad_of_exists hp⟩
  choose F hF using fun i ↦ exists_isEdgeTransport hp (nerve.edgeMk (ρ N i))
  have hF' (i) := isFiberTransport_iff.2 (hF i)
  exact ⟨F, hF', (isInfinityOperad_iff_forall_categoricalEquivalences hp).1 h N F hF'⟩

end HigherAlgebra.Operad
