module

public import HigherToposTheory.Chapter3.CatInfinityTriangles
public import HigherToposTheory.Chapter5.AdjunctionUnitExchange
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 4.7.4.16 (pp. 698–699). For a simplicial set `S` there are
subcategories `Fun^LAd(S, Cat∞)` and `Fun^RAd(S, Cat∞)` of `Fun(S, Cat∞)`. An object `F` belongs to
the first (second) one if and only if `F(s) ⟶ F(s')` has a left (right) adjoint for every edge
`s ⟶ s'` of `S`. A morphism `F ⟶ F'` between such objects belongs to it if and only if, for every
edge of `S`, the square with horizontal functors `F(s) ⟶ F(s')` and `F'(s) ⟶ F'(s')` is left
(right) adjointable.

The simplicial set `catInfinity.{u}` is the ∞-category of small ∞-categories. Its vertices are the
quasicategories in `SSet.{u}`, and its edges from `C` to `D` are the maps `C ⟶ D`. The proposition
`Triangle τ f g k h` says that the 2-simplex `τ` has the edges `f`, `g` and `k`, and that its
interior is the homotopy `h` from `k` to the composite of `f` and `g`. The proposition
`Represents σ α` says that the square `σ` in `catInfinity` consists of functors `G`, `U`, `V`, `G'`
and of the equivalence `α : V ∘ G ≃ G' ∘ U`. Here the first coordinate of `Δ[1] ⊗ Δ[1]` is
horizontal, and `α` is obtained from the two triangles of `σ` by passing through the diagonal.

`leftMate`, `rightMate`, `LeftAdjointable` and `RightAdjointable` are as in Definition 4.7.4.13.
`LeftEdge F` and `RightEdge F` are condition (1) for objects. `LeftSquare α` and `RightSquare α` are
the condition on squares in (2) for a morphism `α`, which is a map `S ⊗ Δ[1] ⟶ catInfinity`.

A subcategory of an ∞-category is a simplicial subset that contains a simplex if and only if it
contains all its edges, and whose edges are closed under composition (Higher Topos Theory 1.2.11).
The closure under composition includes the invariance under homotopy of edges. The statement says
that there is exactly one subcategory with the printed objects and morphisms, for each of the two
notions. The source calls the result a subcategory without proof. The simplicial set `S` is an
arbitrary one in the universe of `catInfinity.{u}`. This includes all small simplicial sets. -/
@[expose] public def HASpec.adjointableDiagrams : Prop :=
  haveI (C : SmallQuasicategory.{u}) : C.1.Quasicategory := C.2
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
  let Triangle {C₀ C₁ C₂ : SmallQuasicategory.{u}} (τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
      (f : C₀.1 ⟶ C₁.1) (g : C₁.1 ⟶ C₂.1) (k : C₀.1 ⟶ C₂.1) (h : SSet.Homotopy k (f ≫ g)) : Prop :=
    ∃ (hf : boundary.ι 2 ≫ (boundary 2).ι ≫ τ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val)
      (hg : boundary.ι 0 ≫ (boundary 2).ι ≫ τ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val)
      (hk : boundary.ι 1 ≫ (boundary 2).ι ≫ τ = ((catInfinity.edgeEquiv C₀ C₂).symm k).val),
      (catInfinity.homInclusion C₀ C₂).app (op ⦋1⦌)
          (catInfinity.twoSimplexEquiv _ hf hg hk ⟨τ, rfl⟩).edge =
        (simplicialULiftExpComparison.{u, u + 1} C₀.1 C₂.1).app (op ⦋1⦌)
          (ULift.up (SSet.yonedaEquiv (curry h.h)))
  let Represents {C D C' D' : SmallQuasicategory.{u}}
      (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}) {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1}
      {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1}
      (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) : Prop :=
    ∃ (k : C.1 ⟶ D'.1) (h₁ : SSet.Homotopy k (G ≫ V)) (h₂ : SSet.Homotopy k (U ≫ G')),
      Triangle (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ σ) G V k h₁ ∧
      Triangle (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ σ) U G' k h₂ ∧
      natTransHom h₁ ≫ α.hom = natTransHom h₂
  let LeftEdge {S : SSet.{u + 1}} (F : S ⟶ catInfinity.{u}) : Prop :=
    ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S, catInfinity.EdgeSatisfies
      (fun C D G ↦ ∃ F' : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F' G) (e ≫ F)
  let LeftSquare {S : SSet.{u + 1}} (α : S ⊗ (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) : Prop :=
    ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S, ∃ (C D C' D' : SmallQuasicategory.{u}) (G : C.1 ⟶ D.1)
      (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1) (G' : C'.1 ⟶ D'.1)
      (β : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
      Represents (e ▷ (Δ[1] : SSet.{u + 1}) ≫ α) β ∧ LeftAdjointable β
  let RightEdge {S : SSet.{u + 1}} (F : S ⟶ catInfinity.{u}) : Prop :=
    ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S, catInfinity.EdgeSatisfies
      (fun C D G ↦ ∃ F' : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint G F') (e ≫ F)
  let RightSquare {S : SSet.{u + 1}} (α : S ⊗ (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) : Prop :=
    ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S, ∃ (C D C' D' : SmallQuasicategory.{u}) (G : C.1 ⟶ D.1)
      (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1) (G' : C'.1 ⟶ D'.1)
      (β : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
      Represents (e ▷ (Δ[1] : SSet.{u + 1}) ≫ α) β ∧ RightAdjointable β
  let IsSubcategory {X : SSet.{u + 1}} (A : X.Subcomplex) : Prop :=
    (∀ (n : SimplexCategoryᵒᵖ) (σ : X.obj n),
      σ ∈ A.obj n ↔ ∀ θ : ⦋1⦌ ⟶ n.unop, X.map θ.op σ ∈ A.obj (op ⦋1⦌)) ∧
    ∀ τ : X _⦋2⦌, X.δ 2 τ ∈ A.obj (op ⦋1⦌) → X.δ 0 τ ∈ A.obj (op ⦋1⦌) →
      X.δ 1 τ ∈ A.obj (op ⦋1⦌)
  ∀ S : SSet.{u + 1},
    (∃! A : ((ihom S).obj catInfinity.{u}).Subcomplex, IsSubcategory A ∧
      (∀ F : S ⟶ catInfinity.{u},
        SSet.functionSpaceVertexEquiv S catInfinity.{u} F ∈ A.obj (op ⦋0⦌) ↔
          LeftEdge F) ∧
      ∀ α : S ⊗ (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u},
        SSet.yonedaEquiv (curry α) ∈ A.obj (op ⦋1⦌) ↔
          LeftEdge (SSet.ι₀ ≫ α) ∧ LeftEdge (SSet.ι₁ ≫ α) ∧ LeftSquare α) ∧
    ∃! A : ((ihom S).obj catInfinity.{u}).Subcomplex, IsSubcategory A ∧
      (∀ F : S ⟶ catInfinity.{u},
        SSet.functionSpaceVertexEquiv S catInfinity.{u} F ∈ A.obj (op ⦋0⦌) ↔
          RightEdge F) ∧
      ∀ α : S ⊗ (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u},
        SSet.yonedaEquiv (curry α) ∈ A.obj (op ⦋1⦌) ↔
          RightEdge (SSet.ι₀ ≫ α) ∧ RightEdge (SSet.ι₁ ≫ α) ∧ RightSquare α
