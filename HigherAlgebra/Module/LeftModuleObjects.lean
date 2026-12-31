module

public import HigherAlgebra.Module.LeftModuleOperad
public import HigherAlgebra.Operad.AlgebraLimits.Restriction
import HigherAlgebra.Module.LeftModuleReflection
import HigherAlgebra.Operad.BaseChange
import HigherToposTheory.Chapter1.ReedyStage.Filtration

/-!
# Left modules in a coCartesian fibration of operads

Let `q : X ⟶ nerve LeftModuleOperators` be a map. A left module in `X` consists of an algebra and a
module over it: it is a map of ∞-operads to `X` over the left module operad. We define

* `LeftModules q`, the simplicial set of left modules;
* `LeftModuleAlgebras q`, the simplicial set of algebras;
* `forgetModule q : LeftModules q ⟶ LeftModuleAlgebras q`, which takes a module to the algebra that
  acts on it;
* `underlyingModule q`, which takes a module to its value at the color `m`, an object of the fiber
  `ModuleFiber q`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (IsCocartesianFibration evalAtVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra

open LeftModuleOperators (projection ofAssociative moduleColor)

/-- The ∞-operad of left modules, with its map to the nerve of finite pointed sets. -/
abbrev leftModuleOperad : nerve LeftModuleOperators.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap.{u, u} projection

/-- The inclusion of the associative ∞-operad into the ∞-operad of left modules. -/
abbrev associativeInclusion : nerve FiberOrderedOperators.{u} ⟶ nerve LeftModuleOperators.{u} :=
  nerveMap.{u, u} ofAssociative

/-- The inclusion of the associative ∞-operad is a monomorphism. -/
instance : Mono associativeInclusion.{u} :=
  HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ fun _ _ h ↦ congrArg Sigma.fst h

/-- The color `m` as a vertex of the ∞-operad of left modules. -/
abbrev moduleVertex : (nerve LeftModuleOperators.{u}) _⦋0⦌ := ComposableArrows.mk₀ moduleColor

variable {X : SSet.{u}} (q : X ⟶ nerve LeftModuleOperators.{u})

/-- The simplicial set of left modules in `X`. -/
noncomputable abbrev LeftModules : SSet.{u} := relativeAlgebraSubcomplex leftModuleOperad (𝟙 _) q

/-- The simplicial set of algebras that act on left modules in `X`. -/
noncomputable abbrev LeftModuleAlgebras : SSet.{u} :=
  relativeAlgebraSubcomplex leftModuleOperad associativeInclusion q

/-- The fiber of `X` over the color `m`. -/
noncomputable abbrev ModuleFiber : SSet.{u} :=
  pullback q (SSet.const moduleVertex : (Δ[0] : SSet.{u}) ⟶ _)

private theorem exists_forgetModule : ∃ θ : LeftModules q ⟶ LeftModuleAlgebras q,
    θ ≫ relativeAlgebraInclusion leftModuleOperad associativeInclusion q =
      relativeAlgebraInclusion leftModuleOperad (𝟙 _) q ≫ (pre associativeInclusion).app X :=
  have ⟨_, H, _⟩ := LeftModuleOperators.exists_isOperadicReflection
  exists_restriction_relativeAlgebra q H.isOperadMap

/-- The map that takes a left module to the algebra that acts on it. -/
@[no_expose] noncomputable def forgetModule : LeftModules q ⟶ LeftModuleAlgebras q :=
  (exists_forgetModule q).choose

/-- The algebra that acts on a module is its restriction to the associative ∞-operad. -/
theorem forgetModule_comp_inclusion :
    forgetModule q ≫ relativeAlgebraInclusion leftModuleOperad associativeInclusion q =
      relativeAlgebraInclusion leftModuleOperad (𝟙 _) q ≫ (pre associativeInclusion).app X :=
  (exists_forgetModule q).choose_spec

/-- The map that takes a left module to its value at the color `m`. -/
noncomputable def underlyingModule : LeftModules q ⟶ ModuleFiber q :=
  pullback.lift (relativeAlgebraInclusion leftModuleOperad (𝟙 _) q ≫ evalAtVertex moduleVertex X)
    (stdSimplex.isTerminalObj₀.from _)
    ((relativeAlgebraInclusion_evalAtVertex_comp _ _ _ _).trans (SSet.comp_const _ _).symm)

/-- The underlying module as an object of `X` is the value at the color `m`. -/
theorem underlyingModule_fst :
    underlyingModule q ≫ pullback.fst q (SSet.const moduleVertex) =
      relativeAlgebraInclusion leftModuleOperad (𝟙 _) q ≫ evalAtVertex moduleVertex X :=
  pullback.lift_fst _ _ _

variable {q}

/-- A coCartesian fibration over the ∞-operad of left modules is a fibration of ∞-operads. -/
theorem isOperadFibration_leftModule [X.Quasicategory] (hq : IsCocartesianFibration q) :
    IsOperadFibration (q ≫ leftModuleOperad) leftModuleOperad q :=
  isInfinityOperad_leftModule.1.isOperadFibration_of_isCocartesianFibration hq

private theorem innerFibration_of_isCocartesianFibration [X.Quasicategory]
    (hq : IsCocartesianFibration q) : InnerFibration q :=
  HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
    (isOperadFibration_leftModule hq).2

/-- The left modules in a coCartesian fibration form an ∞-category. -/
theorem quasicategory_leftModules [X.Quasicategory] (hq : IsCocartesianFibration q) :
    (LeftModules q).Quasicategory :=
  (isOperadFibration_leftModule hq).quasicategory_relativeAlgebraSubcomplex

/-- The algebras in a coCartesian fibration form an ∞-category. -/
theorem quasicategory_leftModuleAlgebras [X.Quasicategory] (hq : IsCocartesianFibration q) :
    (LeftModuleAlgebras q).Quasicategory :=
  (isOperadFibration_leftModule hq).quasicategory_relativeAlgebraSubcomplex

/-- The fiber over the color `m` is an ∞-category. -/
theorem quasicategory_moduleFiber [X.Quasicategory] (hq : IsCocartesianFibration q) :
    (ModuleFiber q).Quasicategory := by
  have := innerFibration_of_isCocartesianFibration hq
  exact quasicategory_of_innerFibration (pullback.snd q (SSet.const moduleVertex))

/-- The map from left modules to algebras is an inner fibration. -/
theorem innerFibration_forgetModule [X.Quasicategory] (hq : IsCocartesianFibration q) :
    InnerFibration (forgetModule q) :=
  innerFibration_restriction (isOperadFibration_leftModule hq) (forgetModule_comp_inclusion q)

end HigherAlgebra
