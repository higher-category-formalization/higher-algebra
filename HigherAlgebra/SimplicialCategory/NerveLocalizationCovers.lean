module

public import HigherAlgebra.SimplicialCategory.NerveLocalization
-- The comparison of the elements of the mapping spaces with the overcategory is private there.
import all HigherAlgebra.SimplicialCategory.NerveLocalization

/-!
# Localizations to simplicial nerves from covers of the mapping spaces

Let `φ` be a functor from a small category `C₀` to a simplicial category `C` whose mapping spaces
are Kan complexes. We give a criterion for the map from the nerve of `C₀` to the simplicial nerve
of `C` to be a localization (`isLocalizationAt_toSimplicialNerve_of_cover`).

The criterion asks for a simplicial presheaf on `C₀` with a weak equivalence to the presheaf of
mapping spaces to the image of an object `y`. In every degree this presheaf is represented by an
object that receives an inverted morphism from `y`. So the categories of elements of the presheaf
have terminal objects, and the map from `y` to them becomes an equivalence after inverting the
chosen morphisms. The geometric realization of these categories of elements is the overcategory of
the simplicial nerve, and this gives the criterion on overcategories for a localization.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory
open HigherToposTheory.BisimplicialDiagonal
open HigherAlgebra.Localization HigherAlgebra.Overcategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialCategory

section Elements

variable {C₀ : Type u} [SmallCategory C₀] {P Q : C₀ᵒᵖ ⥤ SSet.{u}} {y : C₀}

/-- A vertex of a simplicial presheaf at `y`, as an element in each degree. -/
private noncomputable def elementMap (Q : C₀ᵒᵖ ⥤ SSet.{u}) (q : (Q.obj (op y)) _⦋0⦌) :
    (Functor.const SimplexCategoryᵒᵖ).obj
      (Over.mk (SSet.const (nerveEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ nerve C₀)) ⟶
        elementsOver Q where
  app n := PresheafElements.vertexOver (op (Functor.elementsMk
    (Q ⋙ (evaluation _ _).obj (op ⦋0⦌)) (op y) q)) ≫
      (elementsOver Q).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
  naturality n l α := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) ((elementsOver Q).map_comp (SimplexCategory.const n.unop ⦋0⦌ 0).op α)

private theorem elementMap_comp (η : Q ⟶ P) (q : (Q.obj (op y)) _⦋0⦌) :
    elementMap Q q ≫ elementsOverMap η = elementMap P ((η.app (op y)).app (op ⦋0⦌) q) := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((elementsOverMap η).naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
  refine Over.OverMorphism.ext (SSet.yonedaEquiv.injective ?_)
  exact ComposableArrows.ext₀ rfl

end Elements

variable {C₀ C : Type u} [SmallCategory C₀] [SmallCategory C] [SimplicialCategory C]

/-- Let `φ` be a functor from a small category `C₀` to a simplicial category `C` whose mapping
spaces are Kan complexes. Suppose that `φ` is surjective on objects and sends the morphisms in `W`
to equivalences. Suppose that, for every object `y` of `C₀`, there is a weak equivalence to the
presheaf of mapping spaces to the image of `y` from a simplicial presheaf that is represented in
every degree by the target of a morphism `y ⟶ z` in `W`, and that these morphisms come from one
element over the identity of `y`. Then the map from the nerve of `C₀` to the simplicial nerve of
`C` is the localization at `W`. -/
theorem isLocalizationAt_toSimplicialNerve_of_cover (φ : C₀ ⥤ C) [(SimplicialNerve C).Quasicategory]
    (hC : ∀ x y : C₀, (φ.obj x ⟶[SSet.{u}] φ.obj y).KanComplex) (hφ : Function.Surjective φ.obj)
    {W : Set ((Δ[1] : SSet.{u}) ⟶ nerve C₀)}
    (hW : ∀ w ∈ W, IsEquivalenceEdge (w ≫ toSimplicialNerve φ))
    (h : ∀ y : C₀, ∃ (Q : C₀ᵒᵖ ⥤ SSet.{u}) (η : Q ⟶ mapPresheaf φ (φ.obj y))
      (q : (Q.obj (op y)) _⦋0⦌), (∀ x, simplicialGeometricWeakEquivalences (η.app x)) ∧
      (η.app (op y)).app (op ⦋0⦌) q = eHomVertexEquiv _ _ (𝟙 (φ.obj y)) ∧
      ∀ n : ℕ, ∃ (t : (Q ⋙ (evaluation _ _).obj (op ⦋n⦌)).Elementsᵒᵖ) (_ : IsTerminal t)
        (f : y ⟶ t.unop.obj.unop), (Q.map f.op).app (op ⦋n⦌) t.unop.val =
          (Q.obj (op y)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op q ∧
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∈ W) :
    IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W) (toSimplicialNerve φ) := by
  refine isLocalizationAt_of_isEquivalenceAfterInverting hW (fun m ↦ ?_) fun y ↦ ?_
  · obtain ⟨y, hy⟩ := hφ (simplicialNerveVertexEquiv C m)
    exact ⟨base y, (vertexAt_eq φ y).trans ((Equiv.symm_apply_eq _).2 hy)⟩
  · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨Q, η, q, hη, hq, hQ⟩ := h y
    change IsEquivalenceAfterInverting W (toOvercategoryBaseChange (toSimplicialNerve φ) (base y))
    rw [← toDiagonalOver_comparison]
    refine IsEquivalenceAfterInverting.comp ?_
      (isEquivalenceAfterInverting_comparison φ y (fun x ↦ hC x y) W)
    have hu : toDiagonalOver (unitMap φ y) =
        toDiagonalOver (elementMap Q q) ≫ diagonalOverMap (elementsOverMap η) :=
      (congrArg toDiagonalOver ((elementMap_comp η q).trans
        (congrArg (elementMap _) hq))).symm
    rw [hu]
    refine IsEquivalenceAfterInverting.comp ?_
      (isEquivalenceAfterInverting_diagonalOverMap_elementsOverMap η hη W)
    refine isEquivalenceAfterInverting_toDiagonalOver _ fun n ↦ ?_
    induction n using Opposite.rec with | op n =>
    induction n using SimplexCategory.rec with | _ n =>
    obtain ⟨t, ht, f, hf, hW'⟩ := hQ n
    let G := Q ⋙ (evaluation _ _).obj (op ⦋n⦌)
    let s : G.Elementsᵒᵖ := op (Functor.elementsMk G (op y)
      ((Q.obj (op y)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op q))
    let g : s ⟶ t := (Functor.Elements.homMk f.op hf).op
    exact PresheafElements.isEquivalenceAfterInverting_vertexOver_of_hom g hW'
      (PresheafElements.isEquivalenceAfterInverting_vertexOver ht W)

end HigherAlgebra.SimplicialCategory
