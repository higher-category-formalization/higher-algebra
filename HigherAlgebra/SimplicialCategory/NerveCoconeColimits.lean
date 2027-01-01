module

public import HigherToposTheory.Chapter1.HomotopyColimitOpposite
public import HigherToposTheory.Chapter4.OrdinaryEnrichedCoconeRecognition
public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter4.DiscreteHomReplacement
import HigherToposTheory.Chapter4.PushoutPasting
-- The definitions of `strictCoconeNerve` and `coconeJoinExtension` are not exposed, and the
-- isomorphism in the former and the lemma `cone_ext` are private.
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.StrictFilteredRightCones
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import all HigherToposTheory.Chapter4.OrdinaryEnrichedCoconeRecognition

/-!
# Ordinary cocones and colimits in a simplicial nerve

Let `D` be a simplicial category whose mapping spaces are Kan complexes. A cocone `s` in the
underlying category of `D` gives a cocone in the simplicial nerve of `D`: the nerve of `s`, followed
by the map from the ordinary nerve to the simplicial nerve. We show that this is a colimit diagram
if and only if the mapping spaces to each object of `D` carry `s` to a homotopy limit
(`isColimitDiagram_nerveCoconeDiagram_iff`).

The criterion is known for the nerve of `s` as a strict enriched cocone, whose index is a universe
lift of the nerve. Both cocones come from the same functor on the ordinary right cone. So it is
enough to compare the two maps from the simplicial right cone to the nerve of the ordinary right
cone. They agree because the point of the ordinary right cone is a terminal object.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite
open HigherToposTheory HigherToposTheory.DiscreteIndex
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Join

attribute [local instance] kanQuillenModelCategory

universe u

namespace HigherAlgebra.SimplicialCategory

/-- The universe lift from a universe to itself is isomorphic to the identity. -/
private def selfLiftIso (X : SSet.{u}) : X ≅ (SSet.uliftFunctor.{u, u}).obj X :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.symm.toIso) fun _ ↦ rfl

/-- A bracketing of a composite of five maps. -/
private theorem comp_five {A : Type*} [Category* A] {x₀ x₁ x₂ x₃ x₄ x₅ : A} (a : x₀ ⟶ x₁)
    (b : x₁ ⟶ x₂) (c : x₂ ⟶ x₃) (d : x₃ ⟶ x₄) (e : x₄ ⟶ x₅) :
    a ≫ b ≫ c ≫ d ≫ e = ((a ≫ b ≫ c) ≫ d) ≫ e := by
  simp only [Category.assoc]

/-- The two maps from the right cone of the nerve to the nerve of the right cone agree. -/
private theorem map_liftedRightConeIso_inv (J : Type u) [SmallCategory J] :
    simplicialRightConeFunctor.map (selfLiftIso (nerve J)).hom ≫
        (liftedRightConeIso.{u, u} J).inv ≫ (selfLiftIso (nerve (OrdinaryRightCone J))).inv =
      (OrdinaryRightCone.nerveIso J).inv := by
  refine cone_ext (OrdinaryRightCone.apexIsTerminal J) _ _ ?_ ?_ ?_
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (simplicialRightConeDiagram.naturality (selfLiftIso (nerve J)).hom).symm)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (OrdinaryRightCone.nerveIso_inv_base J).symm
    refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (liftedRightConeIso_base.{u, u} J).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _))))).trans ?_
    rfl
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (simplicialRightConePoint.naturality (selfLiftIso (nerve J)).hom).symm)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (liftedRightConeIso_apex.{u, u} J)))).trans ?_
    rfl
  · refine (OrdinaryRightCone.nerveIso_inv_apex J).trans ?_
    rfl

variable {J D : Type u} [SmallCategory J] [SmallCategory D] [SimplicialCategory D] {F : J ⥤ D}

/-- The nerve of the strict enriched cocone is the nerve of the ordinary cocone. -/
private theorem map_strictCoconeNerve (s : Cocone F) :
    simplicialRightConeFunctor.map (selfLiftIso (nerve J)).hom ≫ strictCoconeNerve.{u, u} s =
      nerveCoconeDiagram s ≫ ordinaryToSimplicialNerve D := by
  have h : liftedStrictDiagramNerve.{u, u} (ordinaryRightConeExtension s) =
      (selfLiftIso _).inv ≫ nerveMap (coconeJoinExtension ((Functor.const _).obj s)) ≫
        ordinaryToSimplicialNerve D := by
    have h' : coconeJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj s) =
        ordinaryRightConeExtension s := by
      refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) (fun x y f ↦ ?_)
      cases f <;> exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [h']
    rfl
  rw [WeakExponentialLimit.nerveCoconeDiagram_eq_coconeChart, strictCoconeNerve, h]
  have h' : simplicialRightConeFunctor.map (selfLiftIso (nerve J)).hom ≫
      (liftedRightConeIso.{u, u} J).inv ≫ (selfLiftIso (nerve (OrdinaryRightCone J))).inv =
        WeakExponentialLimit.coconeChart J := map_liftedRightConeIso_inv J
  rw [← h']
  exact comp_five _ _ _ _ _

/-- A cocone in the underlying category of a simplicial category with Kan mapping spaces gives a
colimit diagram in the simplicial nerve if and only if the mapping spaces to each object carry it to
a homotopy limit. -/
theorem isColimitDiagram_nerveCoconeDiagram_iff
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) (s : Cocone F) :
    IsColimitDiagram (nerveCoconeDiagram s ≫ ordinaryToSimplicialNerve D) ↔
      ∀ y : D, IsHomotopyLimit (((eHomFunctor SSet.{u} D).flip.obj y).mapCone
        (s.whisker (AsSmall.down.{u, u, u} (C := J))).op) := by
  let := hasTerminal_nativePresheaves (EnrichedCat.of SSet.{u}
      (ForgetEnrichment SSet.{u} (discreteSimplicialCategory (Cat.of (AsSmall.{u} J)))))
  rw [← map_strictCoconeNerve]
  refine (isColimitDiagram_iff_of_iso (selfLiftIso (nerve J)) _).symm.trans ?_
  refine (isColimitDiagram_strictCoconeNerve_iff.{u, u} hD s).trans ?_
  exact exhibitsHomotopyColimit_iff (s.whisker AsSmall.down)

end HigherAlgebra.SimplicialCategory
