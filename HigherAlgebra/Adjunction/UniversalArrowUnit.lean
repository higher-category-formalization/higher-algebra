module

public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
import HigherAlgebra.Adjunction.FiberUniversalArrow
import HigherAlgebra.Adjunction.UniversalArrowRestriction
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Properties of the unit of an adjunction

Let `g : D ⟶ C` be a functor of quasicategories, and let `P` be a property of arrows `x ⟶ g y` that
is stable under composition with equivalences `y ⟶ y'`. If every object `x` of `C` has a universal
arrow with the property `P`, then `g` has a left adjoint with a unit all of whose components have
the property `P` (`exists_leftAdjoint_unit_of_universalArrows`).
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory (AdjunctionUnitTransformation IsQuasicategoryLeftAdjoint IsUniversalArrow)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Adjunction

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- If every object has a universal arrow with a property `P` that is stable under equivalences of
the target, then there is a left adjoint with a unit whose components have the property `P`. -/
theorem exists_leftAdjoint_unit_of_universalArrows (g : D ⟶ C)
    (P : ∀ ⦃x : C _⦋0⦌⦄ ⦃y : D _⦋0⦌⦄, Edge x (g.app (op ⦋0⦌) y) → Prop)
    (hP : ∀ ⦃x : C _⦋0⦌⦄ ⦃y y' : D _⦋0⦌⦄ {u : Edge x (g.app (op ⦋0⦌) y)} {f : Edge y y'}
      {u' : Edge x (g.app (op ⦋0⦌) y')}, IsIso (homMk f) → Edge.CompStruct u (f.map g) u' →
        P u → P u')
    (h : ∀ x : C _⦋0⦌, ∃ (y : D _⦋0⦌) (u : Edge x (g.app (op ⦋0⦌) y)),
      IsUniversalArrow g x y u ∧ P u) :
    ∃ (F : C ⟶ D) (η : AdjunctionUnitTransformation F g),
      IsQuasicategoryLeftAdjoint F g ∧ η.IsUnit ∧ ∀ x, P (η.component x) := by
  have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨F, hF⟩ := HigherToposTheory.exists_quasicategoryLeftAdjoint_of_universalArrows g
    fun x ↦ (h x).imp fun _ ↦ Exists.imp fun _ ↦ And.left
  obtain ⟨η, hη⟩ :=
    (HigherToposTheory.isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hF
  refine ⟨F, η, hF, hη, fun x ↦ ?_⟩
  obtain ⟨y, u, hu, hPu⟩ := h x
  obtain ⟨⟨f, ⟨τ⟩, hf⟩, -⟩ := exists_unique_equivalence_of_universalArrows g u (η.component x)
    ((isUniversalArrow_iff_op _ _ _).1 hu) ((isUniversalArrow_iff_op _ _ _).1 (hη x))
  exact hP ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff f).1 hf) τ hPu

end HigherAlgebra.Adjunction
