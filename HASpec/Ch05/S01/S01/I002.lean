module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open TopologicalSpace

universe u v

namespace HASpec

/-- Higher Algebra, Definition 5.1.1.2. Let `I` be a finite set and let `M` be a topological
manifold. The configuration space `Conf(I; M)` is the space of all injective maps `I → M`,
endowed with the subspace topology inherited from `M^I`.

The source makes no explicit theorem claim in the definition. Following the specification
conventions for definitions, the proposition records the basic structural properties of
`Conf(I; M)` for any Hausdorff topological `d`-manifold `M` (`ChartedSpace (Fin d → ℝ) M`):
* `{f : I → M | Function.Injective f}` is open in `I → M`;
* precomposition along an injection `p : J → I` is continuous, and along a bijection `e : J ≃ I`
  it is a homeomorphism `Conf(I; M) ≃ₜ Conf(J; M)`;
* for empty `I`, `Conf(I; M)` is a one-point space, and for a singleton `I`, evaluation at the
  unique element gives a homeomorphism `Conf(I; M) ≃ₜ M`;
* for finite `I` and `J` and `p ∈ Conf(J; M)`, the fiber of the restriction map
  `Conf(I ⊕ J; M) → Conf(J; M)` over `p` is homeomorphic via restriction to `I` to
  `Conf(I; M \ p(J))`. -/
def configurationSpace : Prop :=
  let Conf (I : Type u) (M : Type v) [TopologicalSpace M] : Type (max u v) :=
    { f : I → M // Function.Injective f }
  ∀ (d : ℕ) (M : Type v) [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin d → ℝ) M],
    (∀ (I : Type u) [Finite I], IsOpen { f : I → M | Function.Injective f }) ∧
    (∀ (I J : Type u) [Finite I] [Finite J] (p : J → I) (hp : Function.Injective p),
      Continuous (fun f : Conf I M ↦ (⟨f.1 ∘ p, f.2.comp hp⟩ : Conf J M))) ∧
    (∀ (I J : Type u) [Finite I] [Finite J] (e : J ≃ I),
      ∃ h : Conf I M ≃ₜ Conf J M, ∀ f : Conf I M, (h f).1 = f.1 ∘ e) ∧
    (∀ (I : Type u) [IsEmpty I], Nonempty (Conf I M ≃ₜ PUnit.{max u v + 1})) ∧
    (∀ (I : Type u) [Unique I], ∃ h : Conf I M ≃ₜ M, ∀ f : Conf I M, h f = f.1 default) ∧
    ∀ (I J : Type u) [Finite I] [Finite J] (p : Conf J M),
      ∃ h : { f : Conf (I ⊕ J) M // ∀ j : J, f.1 (Sum.inr j) = p.1 j } ≃ₜ
          Conf I { x : M // x ∉ Set.range p.1 },
        ∀ f (i : I), ((h f).1 i).1 = f.1.1 (Sum.inl i)

end HASpec
