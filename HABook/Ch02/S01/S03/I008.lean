module

public import HASpec.Ch02.S01.S03.I008
import HigherAlgebra.Operad.MonoidalFunctorEquivalence
import HigherAlgebra.Operad.OfColoredOperad
import HigherAlgebra.Operad.PointedPreorder
import Mathlib.Order.ULift

public section

open CategoryTheory HigherAlgebra HigherAlgebra.ColoredOperad
  HigherAlgebra.ColoredOperad.PointedPreorder HigherAlgebra.Operad SSet

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.3.8. The example uses the ordered set of truth values, with the
chosen object true for the source and false for the target. -/
theorem monoidalFunctorEquivalence : HASpec.monoidalFunctorEquivalence.{u} := by
  refine ⟨fun O X Y _ _ _ r p q hr hp hq F h _ hF ↦
    IsInfinityOperad.categoricalEquivalences_tfae hr hp.1 hp.2 hq.1 hq.2 h
      (by rw [← Category.assoc, h]) hF, ?_⟩
  let a : ULift.{u} Prop := ⟨False⟩
  let b : ULift.{u} Prop := ⟨True⟩
  have h : a ≤ b := fun h ↦ h.elim
  let r := (ofArities.{u, u, u} IsOperadicArity.le_one).projection
  refine ⟨nerve PointedOperators.{u}, nerve (Operators b), nerve (Operators a), inferInstance,
    inferInstance, inferInstance, nerveMap.{u, u} r, nerveMap.{u, u} (forget b),
    nerveMap.{u, u} (forget a), isInfinityOperad_nerveMap_projection.{u, u, u} _,
    ⟨isCocartesianFibration_nerveMap_forget b, isInfinityOperad_nerveMap_projection.{u, u, u} _⟩,
    ⟨isCocartesianFibration_nerveMap_forget a, isInfinityOperad_nerveMap_projection.{u, u, u} _⟩,
    nerveMap.{u, u} (changePoint h), rfl, isOperadMap_nerveMap_changePoint h,
    fun hF ↦ le_of_categoricalEquivalences_changePoint h hF trivial, ?_, fun T _ ↦ ?_⟩
  · exact @categoricalEquivalences.of_isIso _ _ _ _ _ _ _
      (isIso_baseChangeMap_changePoint h (ofPointedPreorder a).projection (𝟭 _) rfl rfl
        (ComposableArrows.mk₀ (FinitePointed.obj 1)))
  · exact @categoricalEquivalences.of_isIso _ _ _ _ _ _ _
      (isIso_baseChangeMap_changePoint h (forget a) r rfl rfl T)

end HABook
