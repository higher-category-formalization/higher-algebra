module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Quasicategory.MapsOverSubcategory

/-!
# Algebras over a base ∞-operad

Let `r : O ⟶ N(Fin∗)` be an ∞-operad, let `p : X ⟶ O` be a fibration of ∞-operads and let
`α : P ⟶ O` be a map of ∞-operads. The simplicial set `relativeAlgebraSubcomplex r α p` is the full
simplicial subset of the maps from `P` to `X` over `O` whose vertices are maps of ∞-operads.

Composition with `p` goes from the ∞-operad maps `P ⟶ X` to the ∞-operad maps `P ⟶ O`. It is a
categorical fibration, and its fiber over `α` is `relativeAlgebraSubcomplex r α p`. This is the
general statement on full simplicial subsets of maps over a base, because the condition to be a map
of ∞-operads is invariant under equivalence and stable under composition.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {O P X : SSet.{u}}

/-- The full simplicial subset of the maps from `P` to `X` over `O` whose vertices are maps of
∞-operads. -/
noncomputable def relativeAlgebraSubcomplex (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O)
    (p : X ⟶ O) : (overMappingSpace (Over.mk α) (Over.mk p)).Subcomplex :=
  mapsOverSubcomplex α p (IsOperadMap (α ≫ r) (p ≫ r))

/-- Over the commutative ∞-operad, which is the identity of the nerve of the category of finite
pointed sets, relative algebras are the same as algebras. -/
theorem relativeAlgebraSubcomplex_id (s : P ⟶ FinitePointed.nerve.{u})
    (q : X ⟶ FinitePointed.nerve.{u}) :
    relativeAlgebraSubcomplex (𝟙 _) s q = algebraSubcomplex s q := by
  simp only [relativeAlgebraSubcomplex, Category.comp_id]
  rfl

variable {r : O ⟶ FinitePointed.nerve.{u}} {α : P ⟶ O} {p : X ⟶ O}

/-- If `p : X ⟶ O` is a fibration of ∞-operads, the maps of ∞-operads from `P` to `X` over `O` form
a quasicategory. -/
theorem IsOperadFibration.quasicategory_relativeAlgebraSubcomplex
    (hp : IsOperadFibration (p ≫ r) r p) :
    (relativeAlgebraSubcomplex r α p : SSet.{u}).Quasicategory :=
  have : InnerFibration p :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  quasicategory_mapsOverSubcomplex α p _

/-- Composition with a fibration of ∞-operads `p : X ⟶ O` is a categorical fibration from the
algebras with values in `X` to the algebras with values in `O`. Its fiber over a map of ∞-operads
`α : P ⟶ O` consists of the maps of ∞-operads from `P` to `X` over `O`. -/
theorem IsOperadFibration.exists_isCategoricalFibration_isPullback [O.Quasicategory]
    [X.Quasicategory] (hp : IsOperadFibration (p ≫ r) r p) (hα : IsOperadMap (α ≫ r) r α) :
    ∃ π : (algebraSubcomplex (α ≫ r) (p ≫ r) : SSet.{u}) ⟶
        (algebraSubcomplex (α ≫ r) r : SSet.{u}),
      π ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (ihom P).map p ∧
      IsCategoricalFibration π ∧
        ∃ a : (algebraSubcomplex (α ≫ r) r : SSet.{u}) _⦋0⦌,
          (overMappingSpaceVertexEquiv (Over.mk (α ≫ r)) (Over.mk r) a.1).left = α ∧
            ∃ j : (relativeAlgebraSubcomplex r α p : SSet.{u}) ⟶
                (algebraSubcomplex (α ≫ r) (p ≫ r) : SSet.{u}),
              j ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ∧
                IsPullback j (stdSimplex.isTerminalObj₀.from _) π (SSet.const a) := by
  obtain ⟨π, hπ⟩ := exists_comp_mapsOverInclusion_eq_comp_map p r
    (Q := IsOperadMap (α ≫ r) (p ≫ r)) (Q' := IsOperadMap (α ≫ r) r) (α ≫ r)
    fun _ hF ↦ hF.comp hp.1
  have : ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk (α ≫ r)) (Over.mk (p ≫ r))).HomotopyCategory ↦
        IsOperadMap (α ≫ r) (p ≫ r)
          (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left :=
    isClosedUnderIsomorphisms_operadMapProperty
  exact ⟨π, hπ, isCategoricalFibration_mapsOverSubcomplex hp.2 hπ,
    exists_isPullback_mapsOverSubcomplex hπ hα⟩

end HigherAlgebra.Operad
