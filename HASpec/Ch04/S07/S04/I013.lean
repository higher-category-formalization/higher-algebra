module

public import HigherToposTheory.Chapter5.AdjunctionUnitExchange
public import HigherToposTheory.Chapter7.LeftAdjointableSquares

open CategoryTheory HigherToposTheory SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 4.7.4.13 (pp. 697–698). A square of ∞-categories that commutes up to
a specified equivalence `α : V ∘ G ≃ G' ∘ U` is left adjointable if `G` and `G'` have left adjoints
`F` and `F'` and the composite `F' V ⟶ F' V G F ≃ F' G' U F ⟶ U F` is an equivalence. It is right
adjointable if `G` and `G'` have right adjoints `H` and `H'` and the composite
`U H ⟶ H' G' U H ≃ H' V G H ⟶ H' V` is an equivalence. The second one uses `α⁻¹`.

A square has the functors `G : C ⟶ D`, `U : C ⟶ C'`, `V : D ⟶ D'` and `G' : C' ⟶ D'`. In Lean
`G ≫ V` is the composite written `V ∘ G` in the book.
The equivalence `α` is an isomorphism in the homotopy category of the functor ∞-category
`Fun(C, D')`. The square does not have to commute strictly. An adjunction is given by a unit
transformation `η` with the universal property `η.IsUnit` of Higher Topos Theory 5.2.2.7, and
`counit` is its counit. `leftMate` and `rightMate` are the two printed composites, as morphisms in
the homotopy categories of `Fun(D, C')`. The first arrow is the unit, the second is `α` or `α⁻¹`,
and the third is the counit. `LeftAdjointable` and `RightAdjointable` are the printed definitions.

The four clauses hold for every square and for every homotopy `h` that represents `α`:
(1) the square is left adjointable if and only if `G` and `G'` have left adjoints of ∞-categories
and the square of homotopy categories is left adjointable, which is the library notion of Higher
Topos Theory 7.3.1.2;
(2) the condition does not depend on the choice of the left adjoints and their units;
(3) the square is right adjointable if and only if `G` and `G'` have right adjoints of
∞-categories and the mate of `α⁻¹` between the homotopy categories, in the sense of Mathlib, is an
isomorphism;
(4) the condition does not depend on the choice of the right adjoints and their units.
The library notion in (1) only asks for left adjoints between the homotopy categories. So the
existence of left adjoints of ∞-categories is a separate condition there. The same holds in (3). -/
@[expose] public def HASpec.adjointableSquares : Prop :=
  let leftMate {C D C' D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory]
      [D'.Quasicategory] {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'} {G' : C' ⟶ D'}
      {F : D ⟶ C} {F' : D' ⟶ C'} (η : AdjunctionUnitTransformation F G)
      {η' : AdjunctionUnitTransformation F' G'} (hη' : η'.IsUnit)
      (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) :
      functorHomotopyObj (V ≫ F') ⟶ functorHomotopyObj (F ≫ U) :=
    natTransWhiskerRight (V ≫ F') (Category.id_comp _) (Category.assoc F G (V ≫ F'))
        (natTransHom η) ≫
      natTransWhiskerLeft F (congrArg (F ≫ ·) (Category.assoc G V F'))
        (congrArg (F ≫ ·) (Category.assoc U G' F')) (natTransWhiskerRight F' rfl rfl α.hom) ≫
      natTransWhiskerLeft (F ≫ U) (Category.assoc F U (G' ≫ F')) (Category.comp_id _) hη'.counit
  let rightMate {C D C' D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory]
      [D'.Quasicategory] {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'} {G' : C' ⟶ D'}
      {H : D ⟶ C} {H' : D' ⟶ C'} {η : AdjunctionUnitTransformation G H} (hη : η.IsUnit)
      (η' : AdjunctionUnitTransformation G' H')
      (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) :
      functorHomotopyObj (H ≫ U) ⟶ functorHomotopyObj (V ≫ H') :=
    natTransWhiskerLeft (H ≫ U) (Category.comp_id _) (Category.assoc H U (G' ≫ H'))
        (natTransHom η') ≫
      natTransWhiskerLeft H (congrArg (H ≫ ·) (Category.assoc U G' H'))
        (congrArg (H ≫ ·) (Category.assoc G V H')) (natTransWhiskerRight H' rfl rfl α.inv) ≫
      natTransWhiskerRight (V ≫ H') (Category.assoc H G (V ≫ H')) (Category.id_comp _) hη.counit
  let LeftAdjointable {C D C' D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
      [C'.Quasicategory] [D'.Quasicategory] {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'} {G' : C' ⟶ D'}
      (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) : Prop :=
    ∃ (F : D ⟶ C) (F' : D' ⟶ C') (η : AdjunctionUnitTransformation F G)
      (η' : AdjunctionUnitTransformation F' G') (_ : η.IsUnit) (hη' : η'.IsUnit),
      IsIso (leftMate η hη' α)
  let RightAdjointable {C D C' D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
      [C'.Quasicategory] [D'.Quasicategory] {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'} {G' : C' ⟶ D'}
      (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) : Prop :=
    ∃ (H : D ⟶ C) (H' : D' ⟶ C') (η : AdjunctionUnitTransformation G H)
      (η' : AdjunctionUnitTransformation G' H') (hη : η.IsUnit) (_ : η'.IsUnit),
      IsIso (rightMate hη η' α)
  ∀ (C D C' D' : SSet.{u}) [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory]
    [D'.Quasicategory] (G : C ⟶ D) (U : C ⟶ C') (V : D ⟶ D') (G' : C' ⟶ D')
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G'))
    (h : SSet.Homotopy (G ≫ V) (U ≫ G')), natTransHom h = α.hom →
    (LeftAdjointable α ↔
      (∃ F : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ∧
      (∃ F' : D' ⟶ C', IsQuasicategoryLeftAdjoint F' G') ∧
      ∃ hh, IsLeftAdjointableHomotopySquare h hh) ∧
    (∀ (F : D ⟶ C) (F' : D' ⟶ C') (η : AdjunctionUnitTransformation F G)
      (η' : AdjunctionUnitTransformation F' G') (_ : η.IsUnit) (hη' : η'.IsUnit),
      LeftAdjointable α ↔ IsIso (leftMate η hη' α)) ∧
    (RightAdjointable α ↔
      (∃ H : D ⟶ C, IsQuasicategoryLeftAdjoint G H) ∧
      (∃ H' : D' ⟶ C', IsQuasicategoryLeftAdjoint G' H') ∧
      ∃ (hh : ∀ x : C _⦋0⦌, IsIso (homMk
          (Edge.ofSimplicialObjectHomotopy h.toSimplicialObjectHomotopy x)))
        (R : D.HomotopyCategory ⥤ C.HomotopyCategory)
        (R' : D'.HomotopyCategory ⥤ C'.HomotopyCategory)
        (adj : mapHomotopyCategory G ⊣ R) (adj' : mapHomotopyCategory G' ⊣ R'),
        IsIso (show R ⋙ mapHomotopyCategory U ⟶ mapHomotopyCategory V ⋙ R' from
          mateEquiv adj adj'
            (eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp G V)).symm ≪≫
              homotopyNatIsoOfHomotopy h hh ≪≫
              eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp U G'))).inv)) ∧
    ∀ (H : D ⟶ C) (H' : D' ⟶ C') (η : AdjunctionUnitTransformation G H)
      (η' : AdjunctionUnitTransformation G' H') (hη : η.IsUnit) (_ : η'.IsUnit),
      RightAdjointable α ↔ IsIso (rightMate hη η' α)
