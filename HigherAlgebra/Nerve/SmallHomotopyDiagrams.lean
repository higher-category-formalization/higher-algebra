module

public import HigherAlgebra.Nerve.ArrowValues
public import HigherAlgebra.Nerve.DiagramArrows
public import HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# Diagrams in the homotopy category indexed by small categories

Let `J` be a category in the lowest universe. A diagram `F` on `smallNerve J` with values in a
quasicategory `C` gives a functor `homotopyDiagram F` from `J` to the homotopy category of `C`. It
sends an arrow to the value of `F` at this arrow. A homotopy of diagrams gives a natural
transformation (`homotopyDiagramMap`). The functor of a restricted diagram is the restricted
functor (`homotopyDiagram_smallNerveMap`).
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherToposTheory.SliceClassification (homEdge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {J J' : Type} [SmallCategory J] [SmallCategory J'] {C : SSet.{u}}

/-- The functor to the homotopy category given by a diagram on the nerve of `J`. -/
noncomputable abbrev homotopyDiagram [C.Quasicategory] (F : smallNerve.{u} J ⟶ C) :
    J ⥤ C.HomotopyCategory :=
  AsSmall.up ⋙ homotopyCategoryFunctor F

variable [C.Quasicategory]

/-- The functor sends an arrow to the value of the diagram. -/
theorem isValue_homotopyDiagram (F : smallNerve.{u} J ⟶ C) {a b : J} (f : a ⟶ b) :
    IsValue F f ((homotopyDiagram F).map f) :=
  isValue_smallHom F f

/-- The transformation of diagrams in the homotopy category given by a homotopy of diagrams. -/
@[expose] noncomputable def homotopyDiagramMap {F G : smallNerve.{u} J ⟶ C}
    (H : SSet.Homotopy F G) : homotopyDiagram F ⟶ homotopyDiagram G :=
  Functor.whiskerLeft AsSmall.up (homotopyCategoryFunctorMap H)

/-- The component at `a` is the class of the edge given by the homotopy. -/
theorem homotopyDiagramMap_app {F G : smallNerve.{u} J ⟶ C} (H : SSet.Homotopy F G) (a : J) :
    (homotopyDiagramMap H).app a = homMk (homEdge H (nerveEquiv.symm (AsSmall.up.obj a))) := rfl

/-- The functor to the homotopy category given by a restriction. -/
theorem homotopyDiagram_smallNerveMap (r : J ⥤ J') (W : smallNerve.{u} J' ⟶ C) :
    homotopyDiagram (smallNerveMap r ≫ W) = r ⋙ homotopyDiagram W := by
  refine CategoryTheory.Functor.ext (fun a ↦ congrArg mk (app_smallNerveMap_comp r W rfl))
    fun a b f ↦ ?_
  have h₁ := (isValue_comp_iff r W f _).1 (isValue_homotopyDiagram (smallNerveMap r ≫ W) f)
  have h := h₁.comp_eqToHom (isValue_homotopyDiagram W (r.map f))
    (congrArg mk (app_smallNerveMap_comp r W rfl)) (congrArg mk (app_smallNerveMap_comp r W rfl))
  refine Eq.trans ?_ ((congrArg (· ≫ eqToHom _) h).trans (Category.assoc _ _ _))
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _).symm).trans
    (Category.assoc _ _ _).symm)

end HigherAlgebra.Nerve
