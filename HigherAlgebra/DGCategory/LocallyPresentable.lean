module

public import HigherAlgebra.DGCategory.Colimits
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import HigherAlgebra.DGCategory.FilteredColimits
import HigherAlgebra.DGCategory.Presentation
import HigherAlgebra.Presentable.CorepresentableFunctors

/-!
# The category of differential graded categories is locally presentable

The functor of arrows of degree `n` is corepresented by the free differential graded category on an
arrow of degree `n`. It preserves filtered colimits, and the functors of arrows of all degrees are
jointly faithful and jointly reflect isomorphisms. So the category of small differential graded
categories over a small ring is locally finitely presentable.
-/

public section

open CategoryTheory Limits

universe u

namespace HigherAlgebra.DGCat

variable {k : Type u} [CommRing k]

private inductive ArrowGen (n : ℤ) : ULift.{u} Bool → ULift.{u} Bool → ℤ → Type u
  | mk : ArrowGen n ⟨false⟩ ⟨true⟩ n

/-- The functor of arrows of degree `n` is corepresentable. -/
instance (n : ℤ) : (arrows.{u, u} k n).IsCorepresentable := by
  refine isCorepresentable_of_labelling (G := ArrowGen n) (arrows k n)
    (fun E (f : E.Arrow n) => ⟨fun b => bif b.1 then f.tgt else f.src, fun | .mk => f.hom⟩)
    (fun E (f g : E.Arrow n) h => congrArg (fun φ => φ.arrow .mk) h)
    (fun F f => Labelling.ext_of_arrow (fun ⟨b⟩ => by cases b <;> rfl) fun | .mk => rfl)
    fun E φ _ => ⟨φ.arrow .mk, Labelling.ext_of_arrow (fun ⟨b⟩ => by cases b <;> rfl)
      fun | .mk => rfl⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The category of small differential graded categories is locally finitely presentable. -/
instance isCardinalLocallyPresentable_aleph0 :
    IsCardinalLocallyPresentable (DGCat.{u, u} k) Cardinal.aleph0.{u} := by
  have (n : ℤ) : (arrows.{u, u} k n).IsCardinalAccessible Cardinal.aleph0.{u} :=
    ⟨fun J _ hJ => by
      have : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
      infer_instance⟩
  exact isCardinalLocallyPresentable_of_isCorepresentable _ (arrows.{u, u} k)
    (fun _ _ h => hom_ext h) isIso_of_bijective

/-- The category of small differential graded categories is locally presentable. -/
instance : IsLocallyPresentable.{u} (DGCat.{u, u} k) :=
  ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

end HigherAlgebra.DGCat
