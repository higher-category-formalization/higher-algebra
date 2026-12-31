module

public import HigherAlgebra.Quasicategories.TransformationComponents
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import HigherToposTheory.Chapter5.FactorizationHelpers

/-!
# Homotopies whose classes are isomorphisms

Let `H` be a homotopy between maps `f` and `g` from `K` to a quasicategory `C`, that is, a map
`K ⊗ Δ[1] ⟶ C`. The component of its class at a vertex `x` of `K` is an isomorphism exactly when the
restriction of `H` to `x` is an equivalence. The class of `H` is an isomorphism exactly when `H`, as
an edge of the functor quasicategory, is an equivalence.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.ColimitPreservingBifunctors (sliceRight)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {K C : SSet.{u}} [C.Quasicategory] {f g : K ⟶ C}

/-- The component at `x` of the class of a homotopy is an isomorphism if and only if the restriction
of the homotopy to `x` is an equivalence. -/
theorem isIso_natTransComponent_natTransHom_iff (H : SSet.Homotopy f g) (x : K _⦋0⦌) :
    IsIso (natTransComponent (natTransHom H) x) ↔ IsEquivalenceEdge (sliceRight H.h x) := by
  rw [natTransComponent_natTransHom, IsEquivalenceEdge]
  have h := SSet.yonedaEquiv.symm_apply_eq.1 (homEdge_yoneda H x)
  exact ⟨isIso_homMk_of_edge_eq _ _ h, isIso_homMk_of_edge_eq _ _ h.symm⟩

/-- The class of a homotopy is an isomorphism if and only if the corresponding edge of the functor
quasicategory is an equivalence. -/
theorem isIso_natTransHom_iff (H : SSet.Homotopy f g) :
    IsIso (natTransHom H) ↔ IsEquivalenceEdge (curry H.h) := by
  rw [isIso_iff_isIso_natTransComponent, isEquivalenceEdge_iff_pointwise, uncurry_curry]
  exact forall_congr' fun x ↦ isIso_natTransComponent_natTransHom_iff H x

end HigherAlgebra.Quasicategories
