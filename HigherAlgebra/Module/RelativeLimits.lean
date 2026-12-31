module

public import HigherAlgebra.Module.LeftModuleObjects
import HigherAlgebra.Module.LeftModuleReflection
import HigherAlgebra.Quasicategory.RelativeLimitFamilies
import HigherAlgebra.Quasicategory.RelativeLimitFiber

/-!
# Limits of left modules relative to the algebra

Let `q : X ⟶ nerve LeftModuleOperators` be a coCartesian fibration of ∞-operads. We show that
limits of left modules relative to the algebra that acts on them are limits of the underlying
modules:

* a cone of left modules is a relative limit if the underlying cone of modules is a limit
  (`isRelativeLimitDiagram_forgetModule_of_isLimitDiagram`);
* if the underlying diagram of modules has a limit, then a diagram of left modules has a relative
  limit with any given image in the ∞-category of algebras
  (`exists_isRelativeLimitDiagram_forgetModule`), and all its relative limits come from limits of
  the underlying modules (`isRelativeLimitDiagram_forgetModule_iff`).
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (AreHomotopic IsCocartesianFibration IsLimitDiagram evalAtVertex
  simplicialLeftCone simplicialLeftConeDiagram)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra

variable {X K : SSet.{u}} [X.Quasicategory] {q : X ⟶ nerve LeftModuleOperators.{u}}

/-- A cone in the fiber over the color `m` is a limit if and only if it is a limit relative to
`q`. -/
theorem isLimitDiagram_moduleFiber_iff (hq : IsCocartesianFibration q)
    (c : simplicialLeftCone K ⟶ ModuleFiber q) :
    IsLimitDiagram c ↔ IsRelativeLimitDiagram q (c ≫ pullback.fst q (SSet.const moduleVertex)) :=
  isLimitDiagram_fiber_iff_isRelativeLimitDiagram hq moduleVertex (.of_hasPullback q _) c

/-- A cone of left modules is a limit relative to the algebras if the underlying cone of modules is
a limit. -/
theorem isRelativeLimitDiagram_forgetModule_of_isLimitDiagram (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) (g : simplicialLeftCone K ⟶ LeftModules q)
    (h : IsLimitDiagram (g ≫ underlyingModule q)) :
    IsRelativeLimitDiagram (forgetModule q) g := by
  obtain ⟨R, H, hm⟩ := LeftModuleOperators.exists_isOperadicReflection.{u}
  refine H.isRelativeLimitDiagram_restriction isInfinityOperad_leftModule
    (isOperadFibration_leftModule hq) hX (forgetModule_comp_inclusion q) g fun x h₁ h₀ ↦ ?_
  obtain rfl := (hm x h₁).1 h₀
  rw [← underlyingModule_fst, ← Category.assoc]
  exact (isLimitDiagram_moduleFiber_iff hq _).1 h

/-- Consider a diagram of left modules and a cone on the underlying diagram of algebras. If the
underlying diagram of modules has a limit, then the diagram has a limit relative to the algebras
with the given image, and the underlying cone of modules is a limit. -/
theorem exists_isRelativeLimitDiagram_forgetModule (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) (d : K ⟶ LeftModules q)
    (b : simplicialLeftCone K ⟶ LeftModuleAlgebras q)
    (hb : simplicialLeftConeDiagram.app K ≫ b = d ≫ forgetModule q)
    (hd : ∃ c : simplicialLeftCone K ⟶ ModuleFiber q,
      simplicialLeftConeDiagram.app K ≫ c = d ≫ underlyingModule q ∧ IsLimitDiagram c) :
    ∃ g : simplicialLeftCone K ⟶ LeftModules q, simplicialLeftConeDiagram.app K ≫ g = d ∧
      g ≫ forgetModule q = b ∧ IsRelativeLimitDiagram (forgetModule q) g ∧
        IsLimitDiagram (g ≫ underlyingModule q) := by
  obtain ⟨R, H, hm⟩ := LeftModuleOperators.exists_isOperadicReflection.{u}
  obtain ⟨c, hc, hc'⟩ := hd
  obtain ⟨g, hg, hg', hg'', hx⟩ := H.exists_isRelativeLimitDiagram_restriction
    isInfinityOperad_leftModule (isOperadFibration_leftModule hq) hX (forgetModule_comp_inclusion q)
    d b hb fun x h₁ h₀ ↦ by
      obtain rfl := (hm x h₁).1 h₀
      refine ⟨c ≫ pullback.fst _ _, ?_, ?_, (isLimitDiagram_moduleFiber_iff hq _).1 hc'⟩
      · rw [← underlyingModule_fst, ← Category.assoc, hc, Category.assoc]
      · rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
  refine ⟨g, hg, hg', hg'', (isLimitDiagram_moduleFiber_iff hq _).2 ?_⟩
  refine (congrArg (IsRelativeLimitDiagram q) ((Category.assoc _ _ _).trans
    (congrArg (g ≫ ·) (underlyingModule_fst q)))).mpr ?_
  exact hx moduleVertex rfl ((hm _ rfl).2 rfl)

/-- Suppose that the underlying diagram of modules has a limit. Then a cone of left modules is a
limit relative to the algebras if and only if the underlying cone of modules is a limit. -/
theorem isRelativeLimitDiagram_forgetModule_iff (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) (g : simplicialLeftCone K ⟶ LeftModules q)
    (hg : ∃ c : simplicialLeftCone K ⟶ ModuleFiber q,
      simplicialLeftConeDiagram.app K ≫ c =
        (simplicialLeftConeDiagram.app K ≫ g) ≫ underlyingModule q ∧ IsLimitDiagram c) :
    IsRelativeLimitDiagram (forgetModule q) g ↔ IsLimitDiagram (g ≫ underlyingModule q) := by
  refine ⟨fun h ↦ ?_, isRelativeLimitDiagram_forgetModule_of_isLimitDiagram hq hX g⟩
  obtain ⟨g', h₁, h₂, h₃, h₄⟩ := exists_isRelativeLimitDiagram_forgetModule hq hX
    (simplicialLeftConeDiagram.app K ≫ g) (g ≫ forgetModule q) (Category.assoc _ _ _).symm hg
  have := quasicategory_leftModules hq
  have := quasicategory_moduleFiber hq
  have := innerFibration_forgetModule hq
  exact (HigherToposTheory.isLimitDiagram_iff_of_areHomotopic
    ((areHomotopic_of_isRelativeLimitDiagram (forgetModule q) h₃ h h₁ h₂).comp_right
      _)).1 h₄

end HigherAlgebra
