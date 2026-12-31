module

public import HigherToposTheory.Chapter5.AdjunctionUnitExchange

open CategoryTheory HigherToposTheory SSet

universe u

/-- Higher Algebra, Remark 4.7.4.14 (p. 698). Let a square of ∞-categories be given such that `G`
and `G'` have left adjoints, and `U` and `V` have right adjoints. Then the square is left adjointable if
and only if the transposed square is right adjointable.

A square has the functors `G : C ⟶ D`, `U : C ⟶ C'`, `V : D ⟶ D'` and `G' : C' ⟶ D'`. In Lean
`G ≫ V` is the composite written `V ∘ G` in the book.
The square commutes up to an equivalence `α : V ∘ G ≃ G' ∘ U`, an isomorphism in the homotopy
category of `Fun(C, D')`. In the transposed square `U` and `V` are the horizontal functors, `G` and
`G'` are the vertical functors, and the equivalence is `α⁻¹ : G' ∘ U ≃ V ∘ G`.

`leftMate` and `rightMate` are the two composites of Definition 4.7.4.13, built from the unit, the
given equivalence and the counit. `LeftAdjointable` and `RightAdjointable` are the conditions of
that definition. The predicate `IsQuasicategoryLeftAdjoint F G` says that `F` is left adjoint to
`G`, in the sense of Higher Topos Theory 5.2.2.1. -/
@[expose] public def HASpec.leftRightAdjointable : Prop :=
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
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
    (∃ F : D ⟶ C, IsQuasicategoryLeftAdjoint F G) →
    (∃ F' : D' ⟶ C', IsQuasicategoryLeftAdjoint F' G') →
    (∃ H : C' ⟶ C, IsQuasicategoryLeftAdjoint U H) →
    (∃ H' : D' ⟶ D, IsQuasicategoryLeftAdjoint V H') →
    (LeftAdjointable α ↔ RightAdjointable α.symm)
