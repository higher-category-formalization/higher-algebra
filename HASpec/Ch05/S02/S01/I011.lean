module

public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
public import HigherToposTheory.Chapter5.PrintedYonedaMapping
public import LeanFormalizations.Quasicategories.TwistedArrow

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (twistedArrowProjection)
open MonoidalClosed (curry)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 5.2.1.11 (p. 810). Let `X` be an ∞-category and let `χ` be a functor
from `Xᵒᵖ × X` to spaces which classifies the right fibration from the twisted arrows of `X` to
`X × Xᵒᵖ`. Then the functor from `X` to presheaves on `X` given by `χ` is homotopic to the Yoneda
embedding.

The simplicial set `spaces` of small spaces lives in the next universe, so `X.op ⊗ X` is lifted by
`L`. The functor `swap` is the canonical isomorphism from `(X × Xᵒᵖ)ᵒᵖ` to `Xᵒᵖ × X`. It keeps the
order of the two factors and identifies `Xᵒᵖᵒᵖ` with `X`.

`Classifies χ` is the notion of Higher Topos Theory. A right fibration over `S` is classified by a
functor from `Sᵒᵖ` to spaces. Its opposite is a left fibration over `Sᵒᵖ`, and this has to be
equivalent to the pullback of the universal left fibration, the projection from pointed spaces to
spaces. The relation `LeftFibrationCovariantZigzag` says that two left fibrations over the same base
are joined by a chain of equivalences over the base.

The curried form of `χ` goes from `X` to the functors from `Xᵒᵖ` to spaces and sends `y` to
`χ (-, y)`. Here `μ` identifies the product of the lifts with the lift of the product. The map
`printedYonedaEmbedding X` is the Yoneda embedding of Higher Topos Theory, section 5.1.3. It is
built from the mapping spaces of a fibrant simplicial category equivalent to `X`. `AreHomotopic` says that
two functors are isomorphic in the homotopy category of the functor ∞-category.

The printed claim is the implication from left to right. The converse is an addition. It shows that
a classifying functor `χ` exists. -/
@[expose] public def HASpec.twistedArrowsYoneda : Prop :=
  let L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}
  let swap (X : SSet.{u}) : (X ⨯ X.op).op ⟶ X.op ⊗ X :=
    lift (SSet.opFunctor.map (prod.fst : X ⨯ X.op ⟶ X))
      (SSet.opFunctor.map (prod.snd : X ⨯ X.op ⟶ X.op) ≫
        (SSet.opFunctorCompOpFunctorIso.app X).hom)
  let Classifies {X : SSet.{u}} (χ : L.obj (X.op ⊗ X) ⟶ spaces.{u}) : Prop :=
    LeftFibrationCovariantZigzag
      (Over.mk (L.map (SSet.opFunctor.map (twistedArrowProjection X))))
      (Over.mk (pullback.snd pointedSpacesProjection (L.map (swap X) ≫ χ)))
  ∀ (X : SSet.{u}) [X.Quasicategory] (χ : L.obj (X.op ⊗ X) ⟶ spaces.{u}),
    Classifies χ ↔
      AreHomotopic (curry (Functor.LaxMonoidal.μ L X.op X ≫ χ)) (printedYonedaEmbedding X)
