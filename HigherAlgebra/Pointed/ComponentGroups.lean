module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter7.YonedaPathComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Components of a diagram of spaces with a commutative group structure

A commutative group object in the homotopy category of diagrams of spaces gives a functor
to abelian groups on the homotopy category of the indexing simplicial set. Evaluation and
passage to components preserve finite products. An edge induces a natural transformation
between evaluations, so its action on components respects the group structures.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed
noncomputable section

variable {Z : SSet.{u + 1}}

private theorem preservesFiniteProducts_evalComponents (z : Z _⦋0⦌) :
    PreservesFiniteProducts (mapHomotopyCategory (evalAtVertex z spaces.{u}) ⋙ spacesπ₀) := by
  have : ((ihom Z).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : PreservesFiniteProducts (mapHomotopyCategory (evalAtVertex z spaces.{u})) := by
    refine preservesFiniteProducts_mapHomotopyCategory _ fun J _ d ↦ ?_
    have : (nerve (Discrete J)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct J).symm
    have : FunctorToTypes.Small.{u} (nerve (Discrete J)) := fun _ ↦ inferInstance
    obtain ⟨q, hq, hlim, h⟩ := exists_pointwiseLimitDiagram d fun y ↦
      (exists_limitDiagram_spaces (d ≫ evalAtVertex y spaces.{u})).imp fun _ t ↦ ⟨t.1, t.2.2⟩
    exact ⟨q, hq, hlim, h z⟩
  have := spacesπ₀CorepresentableBy.{u}.isCorepresentable
  exact Limits.comp_preservesFiniteProducts _ _

variable [CartesianMonoidalCategory ((ihom Z).obj spaces.{u}).HomotopyCategory]
  [BraidedCategory ((ihom Z).obj spaces.{u}).HomotopyCategory]
  (A : CommGrp ((ihom Z).obj spaces.{u}).HomotopyCategory)

/-- The abelian group obtained by evaluating a commutative group object at a vertex and
taking path components. -/
@[expose] public def evaluatedComponentGroup (z : Z _⦋0⦌) : AddCommGrpCat.{u} :=
  let E := mapHomotopyCategory (evalAtVertex z spaces.{u}) ⋙ spacesπ₀
  have : PreservesFiniteProducts E := by exact preservesFiniteProducts_evalComponents z
  letI : E.Braided := .ofChosenFiniteProducts _
  (E.mapCommGrp ⋙ CommGrpTypeEquivalenceCommGrp.functor ⋙ CommGrpCat.toAddCommGrp).obj A

variable (m : Z ⟶ spaces.{u}) (hm : A.X ≅ mk (functionSpaceVertexEquiv Z spaces.{u} m))

/-- The underlying set of the group at a vertex is the set of components of the value
of the given diagram there. -/
@[expose] public def evalComponentIso (z : Z _⦋0⦌) :
    (forget AddCommGrpCat).obj (evaluatedComponentGroup A z) ≅
      (mapHomotopyCategory m ⋙ spacesπ₀).obj (mk z) :=
  spacesπ₀.mapIso ((mapHomotopyCategory (evalAtVertex z spaces.{u})).mapIso hm ≪≫
    eqToIso (congrArg mk (evalAtVertex_app_functionSpaceVertexEquiv m z)))

private theorem exists_evaluatedComponentMap {z w : Z _⦋0⦌} (f : Edge z w) :
    ∃ g : evaluatedComponentGroup A z ⟶ evaluatedComponentGroup A w,
      (forget AddCommGrpCat).map g ≫ (evalComponentIso A m hm w).hom =
        (evalComponentIso A m hm z).hom ≫ (mapHomotopyCategory m ⋙ spacesπ₀).map (homMk f) := by
  let E (x : Z _⦋0⦌) := mapHomotopyCategory (evalAtVertex x spaces.{u}) ⋙ spacesπ₀
  have (x : Z _⦋0⦌) : PreservesFiniteProducts (E x) := preservesFiniteProducts_evalComponents x
  let (x : Z _⦋0⦌) : (E x).Braided := .ofChosenFiniteProducts _
  obtain ⟨σ, hσ⟩ := exists_natTrans_evalAtVertex (C := spaces.{u}) f
  let τ : E z ⟶ E w := Functor.whiskerRight σ spacesπ₀
  let B := CommGrpTypeEquivalenceCommGrp.functor.{u} ⋙ CommGrpCat.toAddCommGrp
  refine ⟨B.map ((Functor.mapCommGrpNatTrans τ).app A), ?_⟩
  let p (x : Z _⦋0⦌) : (mapHomotopyCategory (evalAtVertex x spaces.{u})).obj
      (mk (functionSpaceVertexEquiv Z spaces.{u} m)) = (mapHomotopyCategory m).obj (mk x) :=
    congrArg mk (evalAtVertex_app_functionSpaceVertexEquiv m x)
  have he : σ.app (mk (functionSpaceVertexEquiv Z spaces.{u} m)) =
      eqToHom (p z) ≫ (mapHomotopyCategory m).map (homMk f) ≫ eqToHom (p w).symm := by
    rw [mapHomotopyCategory_map_homMk]
    exact hσ m _ rfl
  change spacesπ₀.map (σ.app A.X) ≫ spacesπ₀.map
      ((mapHomotopyCategory (evalAtVertex w spaces.{u})).map hm.hom ≫ eqToHom (p w)) =
    spacesπ₀.map ((mapHomotopyCategory (evalAtVertex z spaces.{u})).map hm.hom ≫ eqToHom (p z)) ≫
      spacesπ₀.map ((mapHomotopyCategory m).map (homMk f))
  rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, ← σ.naturality hm.hom, he]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem liftComponentDiagram {D : Type*} [Category* D] (Q : D ⥤ Type u)
    (B : D → AddCommGrpCat.{u}) (a : ∀ x, (forget AddCommGrpCat).obj (B x) ≅ Q.obj x)
    (h : ∀ (x y : D) (f : x ⟶ y), ∃ g : B x ⟶ B y,
      (forget AddCommGrpCat).map g ≫ (a y).hom = (a x).hom ≫ Q.map f) :
    ∃ (F : D ⥤ AddCommGrpCat.{u}) (e : F ⋙ forget AddCommGrpCat ≅ Q),
      ∀ x, ∃ i : F.obj x ≅ B x, (forget AddCommGrpCat).mapIso i ≪≫ a x = e.app x := by
  choose g hg using h
  let U := forget AddCommGrpCat.{u}
  let F : D ⥤ AddCommGrpCat.{u} :=
    { obj := B
      map := fun {x y} f ↦ g x y f
      map_id := fun x ↦ U.map_injective ((cancel_mono (a x).hom).mp (by
        rw [U.map_id, Category.id_comp]
        simpa using hg x x (𝟙 x)))
      map_comp := fun {x y z} f k ↦ U.map_injective ((cancel_mono (a z).hom).mp (by
        rw [U.map_comp, Category.assoc, hg y z k, ← Category.assoc, hg x y f, hg x z (f ≫ k),
          Q.map_comp, Category.assoc])) }
  refine ⟨F, NatIso.ofComponents a (fun {x y} f ↦ hg x y f), fun x ↦ ⟨Iso.refl _, ?_⟩⟩
  apply Iso.ext
  change U.map (𝟙 (B x)) ≫ (a x).hom = (a x).hom
  rw [U.map_id, Category.id_comp]

/-- If a diagram of spaces underlies a commutative group object in the homotopy category,
its path components form a functor to abelian groups. The comparison at each vertex is
induced by the specified isomorphism of diagrams. -/
public theorem exists_componentGroups [Z.Quasicategory] :
    ∃ (F : Z.HomotopyCategory ⥤ AddCommGrpCat.{u})
      (e : F ⋙ forget AddCommGrpCat ≅ mapHomotopyCategory m ⋙ spacesπ₀),
      ∀ z : Z _⦋0⦌, ∃ i : F.obj (mk z) ≅ evaluatedComponentGroup A z,
        (forget AddCommGrpCat).mapIso i ≪≫ evalComponentIso A m hm z = e.app (mk z) := by
  let B (x : Z.HomotopyCategory) := evaluatedComponentGroup A (HomotopyCategory.objEquiv x)
  let a (x : Z.HomotopyCategory) := evalComponentIso A m hm (HomotopyCategory.objEquiv x)
  obtain ⟨F, e, he⟩ := liftComponentDiagram (mapHomotopyCategory m ⋙ spacesπ₀) B a (by
    intro x y f
    induction x using HomotopyCategory.rec with | mk z => ?_
    induction y using HomotopyCategory.rec with | mk w => ?_
    obtain ⟨f, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
    exact exists_evaluatedComponentMap A m hm f)
  exact ⟨F, e, fun z ↦ he (mk z)⟩

end
end HigherAlgebra.Pointed
