module

public import HigherAlgebra.Localization.FiberwiseEquivalences
public import Mathlib.CategoryTheory.Elements
import HigherToposTheory.Chapter2.NerveCategoryOfElements
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter7.GerbeCohomologyClassification

/-!
# Elements of presheaves and of simplicial presheaves

Let `F` be a presheaf of sets on a small category `C`. The objects of the category `F.Elementsᵒᵖ`
are the pairs of an object `X` of `C` and an element of `F` at `X`. A morphism is a morphism of `C`
such that the restriction of the second element is the first one. The nerve of the projection to `C`
is a right fibration. A chain in `F.Elementsᵒᵖ` is the same as a chain in `C` with an element at its
last object.

A simplicial presheaf `F` gives the simplicial object `elementsOver F` in the category of right
fibrations over the nerve of `C`.
-/

@[expose] public section

open CategoryTheory Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra

variable {C : Type u} [SmallCategory C]

namespace PresheafElements

variable {F : Cᵒᵖ ⥤ Type u}

/-- The nerve of the projection from the elements of a presheaf is a right fibration. -/
theorem rightFibrations_nerveMap_leftOp_π (F : Cᵒᵖ ⥤ Type u) :
    rightFibrations (nerveMap (Functor.Elements.π F).leftOp) := by
  rw [← isRightFibration_iff_rightFibrations, ←
    GerbeCohomologyClassification.fiberedInGroupoids_iff_isRightFibration_nerveMap,
    GerbeCohomologyClassification.FiberedInGroupoids,
    cofiberedInGroupoids_iff_isLeftFibration_nerveMap, isLeftFibration_iff_leftFibrations]
  have : IsIso (nerveMap (unopUnop F.Elements)) := ⟨nerveMap (opOp F.Elements), rfl, rfl⟩
  exact (leftFibrations.cancel_left_of_respectsIso (nerveMap (unopUnop F.Elements)) _).2
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_nerveMap_elementsπ F))

/-- The chain of elements that belongs to a chain in `C` and an element at its last object. -/
def chain {n : ℕ} (τ : ComposableArrows C n) (x : F.obj (op (τ.obj (Fin.last n)))) :
    ComposableArrows F.Elementsᵒᵖ n where
  obj i := op (F.elementsMk (op (τ.obj i)) (F.map (τ.map (homOfLE (Fin.le_last i))).op x))
  map {i j} f := (Functor.Elements.homMk (τ.map f).op (by
    rw [← CategoryTheory.comp_apply, ← F.map_comp, ← op_comp, ← τ.map_comp]; rfl)).op
  map_id i := congrArg Quiver.Hom.op
    (Functor.Elements.hom_ext (congrArg Quiver.Hom.op (τ.map_id i)))
  map_comp f g := congrArg Quiver.Hom.op
    (Functor.Elements.hom_ext (congrArg Quiver.Hom.op (τ.map_comp f g)))

/-- The element at the last object of `chain τ x`. -/
theorem chain_last {n : ℕ} (τ : ComposableArrows C n) (x : F.obj (op (τ.obj (Fin.last n)))) :
    ((chain τ x).obj (Fin.last n)).unop.val = x := by
  change F.map (τ.map (𝟙 _)).op x = x
  rw [τ.map_id, op_id, F.map_id]
  rfl

/-- Every chain of elements comes from its image in `C` and its last element. -/
theorem chain_eq {n : ℕ} (c : ComposableArrows F.Elementsᵒᵖ n) :
    chain (c ⋙ (Functor.Elements.π F).leftOp) (c.obj (Fin.last n)).unop.val = c := by
  have ho (i : Fin (n + 1)) :
      (chain (c ⋙ (Functor.Elements.π F).leftOp) (c.obj (Fin.last n)).unop.val).obj i = c.obj i :=
    congrArg (fun a => op (F.elementsMk (c.obj i).unop.obj a))
      (c.map (homOfLE (Fin.le_last i))).unop.map_val
  have key {x x' y y' : F.Elementsᵒᵖ} (hx : x = x') (hy : y = y') (f : x ⟶ y) (g : x' ⟶ y')
      (h : HEq f.unop.hom g.unop.hom) : HEq f g := by
    subst hx hy
    exact heq_of_eq (Quiver.Hom.unop_inj (Functor.Elements.hom_ext (eq_of_heq h)))
  exact Functor.hext ho fun i j f => key (ho i) (ho j) _ _ HEq.rfl

/-- The inclusion of an element in the nerve of the category of elements, over the nerve of `C`. -/
def vertexOver (t : F.Elementsᵒᵖ) :
    Over.mk (SSet.const (nerveEquiv.symm t.unop.obj.unop) : (Δ[0] : SSet.{u}) ⟶ nerve C) ⟶
      Over.mk (nerveMap (Functor.Elements.π F).leftOp) :=
  Over.homMk (SSet.const (nerveEquiv.symm t)) (SSet.const_comp _ _)

open HigherAlgebra.Localization in
/-- The inclusion of a terminal object of the category of elements is an equivalence after inverting
any set of morphisms of `C`. -/
theorem isEquivalenceAfterInverting_vertexOver {t : F.Elementsᵒᵖ} (ht : IsTerminal t)
    (W : Set ((Δ[1] : SSet.{u}) ⟶ nerve C)) : IsEquivalenceAfterInverting W (vertexOver t) :=
  isEquivalenceAfterInverting_of_rightAnodyneExtensions _
    (ElementaryToposCartesianClosed.isFinal_nerve_of_isTerminal ht).rightAnodyneExtensions_point

end PresheafElements

/-- The simplicial object in simplicial sets over the nerve of `C` that belongs to a simplicial
presheaf. -/
def elementsOver (F : Cᵒᵖ ⥤ SSet.{u}) : SimplexCategoryᵒᵖ ⥤ Over (nerve C) where
  obj q := Over.mk (nerveMap (Functor.Elements.π (F ⋙ (evaluation _ _).obj q)).leftOp)
  map {p q} α := Over.homMk
    (nerveMap (NatTrans.mapElements (Functor.whiskerLeft F ((evaluation _ _).map α))).op) rfl
  map_id q := by
    ext1
    exact congrArg (fun α => nerveMap (NatTrans.mapElements α).op)
      ((congrArg (Functor.whiskerLeft F) ((evaluation _ _).map_id q)).trans
        (Functor.whiskerLeft_id' _))
  map_comp f g := by
    ext1
    exact congrArg (fun α => nerveMap (NatTrans.mapElements α).op)
      ((congrArg (Functor.whiskerLeft F) ((evaluation _ _).map_comp f g)).trans
        (Functor.whiskerLeft_comp _ _ _))

/-- The values of `elementsOver F` are right fibrations. -/
theorem rightFibrations_elementsOver_hom (F : Cᵒᵖ ⥤ SSet.{u}) (q : SimplexCategoryᵒᵖ) :
    rightFibrations ((elementsOver F).obj q).hom :=
  PresheafElements.rightFibrations_nerveMap_leftOp_π _

end HigherAlgebra
