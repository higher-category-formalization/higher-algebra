module

public import HigherToposTheory.Chapter3.CatInfinityTriangles
public import HigherToposTheory.Chapter5.AdjunctionUnitExchange
public import HigherToposTheory.Chapter5.PresentableSubcategories

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 4.7.4.19 (p. 700). Let `S` and `T` be small simplicial sets and let
`χ : S × T ⟶ Pr^L` be a diagram whose squares, for all edges of `S` and of `T`, are right
adjointable. Then `χ` extends to a diagram on `S^▷ × T^◁` that is a colimit diagram for every vertex
of `T^◁`, a limit diagram for every vertex of `S^▷`, and whose squares are again right adjointable.

The simplicial set `prL.{u}` is the subcategory of the ∞-category `catInfinity.{u + 1}` of large
∞-categories. Its objects are the presentable ∞-categories and its morphisms are the functors that
preserve small colimits. The simplicial sets `S` and `T` are `u`-small, which is the convention for
the diagrams in this section.

The proposition `Triangle τ f g k h` says that the 2-simplex `τ` of `catInfinity` has the edges `f`,
`g` and `k`, and that its interior is the homotopy `h` from `k` to the composite of `f` and `g`. The
proposition `Represents σ α` says that the square `σ` consists of functors `G`, `U`, `V`, `G'` and
of the equivalence `α : V ∘ G ≃ G' ∘ U`. The first coordinate, which belongs to `S`, is horizontal.
`rightMate` and `RightAdjointable` are as in Definition 4.7.4.13. `RightSquares` is the condition on
all squares, for `χ` and for its extension.

The first clause is the printed statement. The extension restricts to `χ` strictly, as the source
means by its notation. The second clause is the informal claim after (c), that the canonical map
from the colimit over `S` of the limits over `T` to the limit over `T` of the colimits over `S` is
an equivalence in `Pr^L`. For this, let `ψ` be an extension of `χ` that is a limit diagram for the
vertices of `S` and a colimit diagram for all vertices of `T^◁`. Its value at the pair of cone
points is the colimit of the limits. The canonical map is an equivalence if and only if `ψ` is also
a limit diagram at the cone point of `S^▷`. The squares of `ψ` need not be assumed to be right
adjointable, since `ψ` is determined up to equivalence by `χ`. -/
@[expose] public def HASpec.adjointableDiagramsInPresentable : Prop :=
  haveI (C : SmallQuasicategory.{u + 1}) : C.1.Quasicategory := C.2
  let rightMate {C D C' D' : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory]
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
  let RightAdjointable {C D C' D' : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
      [C'.Quasicategory] [D'.Quasicategory] {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'} {G' : C' ⟶ D'}
      (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) : Prop :=
    ∃ (H : D ⟶ C) (H' : D' ⟶ C') (η : AdjunctionUnitTransformation G H)
      (η' : AdjunctionUnitTransformation G' H') (hη : η.IsUnit) (_ : η'.IsUnit),
      IsIso (rightMate hη η' α)
  let Triangle {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
      (τ : (Δ[2] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}) (f : C₀.1 ⟶ C₁.1) (g : C₁.1 ⟶ C₂.1)
      (k : C₀.1 ⟶ C₂.1) (h : SSet.Homotopy k (f ≫ g)) : Prop :=
    ∃ (hf : boundary.ι 2 ≫ (boundary 2).ι ≫ τ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val)
      (hg : boundary.ι 0 ≫ (boundary 2).ι ≫ τ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val)
      (hk : boundary.ι 1 ≫ (boundary 2).ι ≫ τ = ((catInfinity.edgeEquiv C₀ C₂).symm k).val),
      (catInfinity.homInclusion C₀ C₂).app (op ⦋1⦌)
          (catInfinity.twoSimplexEquiv _ hf hg hk ⟨τ, rfl⟩).edge =
        (simplicialULiftExpComparison.{u + 1, u + 2} C₀.1 C₂.1).app (op ⦋1⦌)
          (ULift.up (SSet.yonedaEquiv (curry h.h)))
  let Represents {C D C' D' : SmallQuasicategory.{u + 1}}
      (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ catInfinity.{u + 1}) {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1}
      {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1}
      (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) : Prop :=
    ∃ (k : C.1 ⟶ D'.1) (h₁ : SSet.Homotopy k (G ≫ V)) (h₂ : SSet.Homotopy k (U ≫ G')),
      Triangle (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ σ) G V k h₁ ∧
      Triangle (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ σ) U G' k h₂ ∧
      natTransHom h₁ ≫ α.hom = natTransHom h₂
  let RightSquares {S T : SSet.{u + 2}} (χ : S ⊗ T ⟶ (prL.{u} : SSet.{u + 2})) : Prop :=
    ∀ (e : (Δ[1] : SSet.{u + 2}) ⟶ S) (e' : (Δ[1] : SSet.{u + 2}) ⟶ T),
      ∃ (C D C' D' : SmallQuasicategory.{u + 1}) (G : C.1 ⟶ D.1)
        (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1) (G' : C'.1 ⟶ D'.1)
        (β : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
        Represents ((e ⊗ₘ e') ≫ χ ≫ prL.{u}.ι) β ∧ RightAdjointable β
  ∀ (S T : SSet.{u + 2}) [FunctorToTypes.Small.{u} S] [FunctorToTypes.Small.{u} T]
    (χ : S ⊗ T ⟶ (prL.{u} : SSet.{u + 2})), RightSquares χ →
    let Extends (ψ : simplicialRightCone S ⊗ simplicialLeftCone T ⟶ (prL.{u} : SSet.{u + 2})) :
        Prop :=
      (simplicialRightConeDiagram.app S ⊗ₘ simplicialLeftConeDiagram.app T) ≫ ψ = χ
    let ColimitAt (ψ : simplicialRightCone S ⊗ simplicialLeftCone T ⟶ (prL.{u} : SSet.{u + 2}))
        (t : (simplicialLeftCone T) _⦋0⦌) : Prop :=
      IsColimitDiagram (lift (𝟙 (simplicialRightCone S)) (SSet.const t) ≫ ψ)
    let LimitAt (ψ : simplicialRightCone S ⊗ simplicialLeftCone T ⟶ (prL.{u} : SSet.{u + 2}))
        (s : (simplicialRightCone S) _⦋0⦌) : Prop :=
      IsLimitDiagram (lift (SSet.const s) (𝟙 (simplicialLeftCone T)) ≫ ψ)
    (∃ χ' : simplicialRightCone S ⊗ simplicialLeftCone T ⟶ (prL.{u} : SSet.{u + 2}),
      Extends χ' ∧ (∀ t, ColimitAt χ' t) ∧ (∀ s, LimitAt χ' s) ∧ RightSquares χ') ∧
    ∀ ψ : simplicialRightCone S ⊗ simplicialLeftCone T ⟶ (prL.{u} : SSet.{u + 2}),
      Extends ψ → (∀ t, ColimitAt ψ t) →
      (∀ s : S _⦋0⦌, LimitAt ψ ((simplicialRightConeDiagram.app S).app (op ⦋0⦌) s)) →
      LimitAt ψ (simplicialRightConeVertex S)
