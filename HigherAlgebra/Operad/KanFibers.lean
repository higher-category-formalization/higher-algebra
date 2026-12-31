module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter2.RelativeOvercategories
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Quasicategory.KanFiberRestriction
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Operads with Kan unary fiber

In an ∞-operad the Segal equivalences identify each arity fiber with a
power of the unary fiber. If the latter is Kan, we can therefore restrict
a slice of the operad to any Kan complex in the arity slice. This includes
the groupoid of tuples in Higher Algebra, Remark 2.3.3.15.
-/

public section

open CategoryTheory Limits SSet HigherToposTheory HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (kanComplex_pi categoricalEquivalences_iff_kanComplex_and_isIso)

universe u

namespace HigherAlgebra.Operad

variable {O : SSet.{u}} [O.Quasicategory] {p : O ⟶ FinitePointed.nerve.{u}}

/-- The unary Kan hypothesis gives Kan fibers in every arity, including zero. -/
theorem IsInfinityOperad.kanComplex_nerveFiber (hp : IsInfinityOperad p)
    (h : (nerveFiber p (FinitePointed.obj 1)).KanComplex) (N : FinitePointed.{u}) :
    (nerveFiber p N).KanComplex := by
  obtain ⟨F, _, hF⟩ :=
    (hasSegalObjects_iff_exists_categoricalEquivalences hp.1 hp.2.1).1 hp.2.2 N
  have : (∏ᶜ fun _ : ULift.{u} (Fin N.arity) ↦ nerveFiber p (FinitePointed.obj 1)).KanComplex :=
    kanComplex_pi _ fun _ ↦ h
  exact ((categoricalEquivalences_iff_kanComplex_and_isIso (Pi.lift F)).1 hF).1

/-- The target slice restricted to a Kan complex over the arity slice is Kan.
In the tuple application, the diagram is the object at the tip of the slice. -/
theorem IsInfinityOperad.kanComplex_overcategoryPullback (hp : IsInfinityOperad p)
    (h : (nerveFiber p (FinitePointed.obj 1)).KanComplex) {I K : SSet.{u}} [K.KanComplex]
    (d : I ⟶ O) (t : K ⟶ simplicialOvercategory (d ≫ p)) :
    (pullback (simplicialOvercategoryPostcomp d p) t).KanComplex := by
  refine kanComplex_overcategoryPullback_of_kanFibers hp.categoricalFibrations ?_ d t
  intro s
  obtain ⟨N, rfl⟩ := ComposableArrows.mk₀_surjective s
  exact hp.kanComplex_nerveFiber h N

end HigherAlgebra.Operad
