module

public import HigherAlgebra.FinitePointed.Fiber
public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.CocartesianFamilyExtension
public import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.Operad.SymmetricMonoidal
import HigherAlgebra.Quasicategory.TransportFamilies

/-!
# Tensor products of families of objects

Let `p : X ⟶ N(Fin∗)` be a coCartesian fibration that is an ∞-operad, that is, a symmetric monoidal
∞-category. Let `C` be its fiber over `⟨1⟩`. A tensor product of `n` maps `x i : A ⟶ C` is computed
as follows. Choose a map from `A` to the fiber over `⟨n⟩` with families of coCartesian edges to the
maps `x i` over the morphisms `ρ i`. Then choose a family of coCartesian edges with the same start
over the active map `⟨n⟩ ⟶ ⟨1⟩`. Its end is the tensor product. The predicate `IsTensorChoice`
describes such data.

The choice is unique up to a contractible space: choices for maps on `B` extend along each
monomorphism `A ⟶ B` (`IsTensorChoice.exists_extension`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (toOne ρ)

variable {X A B : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}

variable (p) in
/-- The data that compute the tensor product of the maps `x i` from `A` to the fiber over `⟨1⟩`:
families `K i` of coCartesian edges over the morphisms `ρ N i` that end at the maps `x i`, and a
family `H` of coCartesian edges over the active map `N ⟶ ⟨1⟩`. All have the same start. The tensor
product is the end of `H`. -/
structure IsTensorChoice (N : FinitePointed.{u})
    (x : ULift.{u} (Fin N.arity) → (A ⟶ nerveFiber p (FinitePointed.obj 1)))
    (K : ULift.{u} (Fin N.arity) → (A ⊗ Δ[1] ⟶ X)) (H : A ⊗ Δ[1] ⟶ X) : Prop where
  isCocartesianFamily_ρ (i : ULift.{u} (Fin N.arity)) :
    IsCocartesianFamily p (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (ρ N i))) (K i)
  ι₀_comp (i : ULift.{u} (Fin N.arity)) : ι₀ ≫ K i = ι₀ ≫ H
  ι₁_comp (i : ULift.{u} (Fin N.arity)) : ι₁ ≫ K i = x i ≫ nerveFiberι p _
  isCocartesianFamily :
    IsCocartesianFamily p (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (toOne N))) H

/-- In a symmetric monoidal ∞-category, the data that compute the tensor product of maps `x i` on
`B` can be extended from `A` along each monomorphism `A ⟶ B`. For empty `A` this shows that such
data exist. For the inclusions `B ⊗ ∂Δ[n] ⟶ B ⊗ Δ[n]` it shows that their space is contractible. -/
theorem IsTensorChoice.exists_extension [X.Quasicategory] (hp : IsCocartesianFibration p)
    (h : IsInfinityOperad p) {N : FinitePointed.{u}} (j : A ⟶ B) [Mono j]
    (x : ULift.{u} (Fin N.arity) → (B ⟶ nerveFiber p (FinitePointed.obj 1)))
    {K : ULift.{u} (Fin N.arity) → (A ⊗ Δ[1] ⟶ X)} {H : A ⊗ Δ[1] ⟶ X}
    (hH : IsTensorChoice p N (fun i ↦ j ≫ x i) K H) :
    ∃ (K' : ULift.{u} (Fin N.arity) → (B ⊗ Δ[1] ⟶ X)) (H' : B ⊗ Δ[1] ⟶ X),
      IsTensorChoice p N x K' H' ∧ (∀ i, j ▷ Δ[1] ≫ K' i = K i) ∧ j ▷ Δ[1] ≫ H' = H := by
  choose F G hG using fun i ↦ exists_isEdgeTransport hp (nerve.edgeMk (ρ N i))
  have hF' := (isInfinityOperad_iff_forall_categoricalEquivalences hp).1 h N F fun i ↦
    ⟨G i, (hG i).ι₀_comp, (hG i).ι₁_comp, (hG i).comp_eq, (hG i).isCocartesianEdge⟩
  have ha : (ι₀ ≫ H) ≫ p = SSet.const (ComposableArrows.mk₀ N) := by
    rw [Category.assoc, hH.isCocartesianFamily.comp_eq, ← Category.assoc, ι₀_snd]
    exact const_zero_comp_edge (nerve.edgeMk (toOne N)) A
  obtain ⟨b, L, hb, hb', hL⟩ := exists_extension_of_categoricalEquivalences hp hG hF' j x ha
    hH.isCocartesianFamily_ρ hH.ι₀_comp hH.ι₁_comp
  obtain ⟨H', h₁, h₂, h₃⟩ := hH.isCocartesianFamily.exists_extension hp j
    (hb.trans (const_zero_comp_edge (nerve.edgeMk (toOne N)) B).symm) hb'.symm
  exact ⟨L, H', ⟨fun i ↦ (hL i).1, fun i ↦ (hL i).2.1.trans h₂.symm, fun i ↦ (hL i).2.2.1, h₁⟩,
    fun i ↦ (hL i).2.2.2, h₃⟩

end HigherAlgebra.Operad
