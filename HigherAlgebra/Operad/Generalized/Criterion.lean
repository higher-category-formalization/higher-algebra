module

public import HigherAlgebra.Operad.Generalized.InertProducts
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.MappingSpaceComponents

/-!
# Recognizing ∞-operads by gluing

Let `q : X ⟶ N(Fin∗)` be a map from a quasicategory such that inert morphisms have coCartesian
lifts. The mapping spaces of `X` decompose along the morphisms `ρ N i` if and only if every object
is a product relative to `q` along its edges over these morphisms
(`hasInertProducts_iff_hasSegalMappingSpaces`).

If in addition there is an object over `⟨0⟩`, and an object over `⟨n⟩` and an object over `⟨1⟩`
always come from one object over `⟨n + 1⟩`, then `q` is an ∞-operad
(`isInfinityOperad_of_hasInertGluing`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (ρ dropLast last)

variable {X : SSet.{u}} {q : X ⟶ FinitePointed.nerve.{u}}

variable (q) in
/-- An object over `⟨n⟩` and an object over `⟨1⟩` are the targets of coCartesian edges with a common
source over `⟨n + 1⟩`. The edges lie over the morphisms `dropLast n : ⟨n + 1⟩ ⟶ ⟨n⟩`, which sends
the last element to the base point, and `ρ (last n) : ⟨n + 1⟩ ⟶ ⟨1⟩`, which keeps only the last
element. -/
def HasInertGluing : Prop :=
  ∀ (n : ℕ) (y y' : X _⦋0⦌), q.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj n) →
    q.app (op ⦋0⦌) y' = ComposableArrows.mk₀ (FinitePointed.obj 1) →
    ∃ (x : X _⦋0⦌) (a : Edge x y) (b : Edge x y'), IsCocartesianLift q a (dropLast n) ∧
      IsCocartesianLift q b (ρ (FinitePointed.obj (n + 1)) (last n))

variable [X.Quasicategory]

/-- Mapping spaces decompose along the morphisms `ρ N i` if and only if every object is a product
relative to `q` along its edges over these morphisms. -/
theorem hasInertProducts_iff_hasSegalMappingSpaces :
    HasInertProducts q q ↔ HasSegalMappingSpaces q := by
  have key {N : FinitePointed.{u}} {y : X _⦋0⦌} (hy : q.app (op ⦋0⦌) y = ComposableArrows.mk₀ N)
      {z : ULift.{u} (Fin N.arity) → X _⦋0⦌} {e : ∀ i, Edge y (z i)}
      (he : ∀ i, IsCocartesianLift q (e i) (ρ N i)) :
      IsRelativeProduct q y (fun i ↦ SSet.yonedaEquiv.symm (e i).edge) ↔
        ∀ (x : X _⦋0⦌) (M : FinitePointed.{u}) (f : M ⟶ N),
          q.app (op ⦋0⦌) x = ComposableArrows.mk₀ M → IsMappingSpaceProduct q (ρ N) f x y z e := by
    obtain ⟨c, ⟨hc, hc'⟩, -⟩ := existsUnique_discreteCone y
      (fun i ↦ SSet.yonedaEquiv.symm (e i).edge) fun i ↦ by
        rw [(e i).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    exact (isRelativeProduct_iff hc hc').trans
      (isRelativeLimitDiagram_iff_isMappingSpaceProduct hc hc' (fun i ↦ (he i).1) hy)
  exact ⟨fun h M N f x y hx hy z e he ↦ (key hy he).1 (h N y hy z e he) x M f hx,
    fun h N y hy z e he ↦ (key hy he).2 fun x M f hx ↦ h M N f x y hx hy z e he⟩

/-- **Recognition of ∞-operads.** Suppose that inert morphisms have coCartesian lifts, that every
object is a product relative to `q` along its edges over the morphisms `ρ N i`, that there is an
object over `⟨0⟩`, and that objects over `⟨n⟩` and `⟨1⟩` can be glued. Then `q` is an ∞-operad. -/
theorem isInfinityOperad_of_hasInertGluing (h₁ : HasInertLifts q) (h₂ : HasInertProducts q q)
    (h₀ : ∃ x, q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0))
    (h₃ : HasInertGluing q) : IsInfinityOperad q := by
  have ip : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  refine ⟨h₁, hasInertProducts_iff_hasSegalMappingSpaces.1 h₂, ?_⟩
  rintro ⟨n⟩
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := h₀
    exact fun z _ ↦ ⟨x, fun i ↦ i.down.elim0, hx, fun i ↦ i.down.elim0⟩
  | succ n ih =>
    intro z hz
    obtain ⟨y, e, hy, he⟩ := ih (fun i ↦ z ⟨i.down.castSucc⟩) fun i ↦ hz _
    obtain ⟨x, a, b, ha, hb⟩ := h₃ n y (z (last n)) hy (hz _)
    choose c τ using fun i ↦ exists_compStruct a (e i)
    have hc (i) : IsCocartesianLift q (c i)
        (ρ (FinitePointed.obj (n + 1)) ⟨i.down.castSucc⟩) := by
      rw [← comp_ρ_eq (FinitePointed.isInert_dropLast n)
        ((FinitePointed.dropLast_toFun_eq_some_iff i _).2 rfl)]
      exact ⟨ha.1.comp (τ i).some (he i).1,
        (isCocartesianEdge_iff_of_compStruct (τ i).some ha.2).1 (he i).2⟩
    have key (i : ULift.{u} (Fin (FinitePointed.obj.{u} (n + 1)).arity)) :
        ∃ d : Edge x (z i), IsCocartesianLift q d (ρ (FinitePointed.obj (n + 1)) i) := by
      obtain ⟨i⟩ := i
      refine Fin.lastCases ⟨b, hb⟩ (fun j ↦ ⟨c ⟨j⟩, hc ⟨j⟩⟩) i
    choose d hd using key
    exact ⟨x, d, ha.1.source, hd⟩

end HigherAlgebra.Operad
