module

public import HigherToposTheory.Chapter3.CatInfinityTriangles
public import HigherToposTheory.Chapter5.AdjunctionUnitExchange
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter6.SlicePresentability

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 4.7.4.18 (p. 699). Let `S` be a small simplicial set. Then
`Fun^LAd(S, Cat∞)` and `Fun^RAd(S, Cat∞)` are presentable, and they have small limits. Their
inclusions into `Fun(S, Cat∞)` have left adjoints and preserve small limits. There is a canonical
equivalence `Fun^LAd(S^op, Cat∞) ≃ Fun^RAd(S, Cat∞)`.

The simplicial set `catInfinity.{u}` is the ∞-category of small ∞-categories. Its vertices are the
quasicategories in `SSet.{u}`, and its edges from `C` to `D` are the maps `C ⟶ D`. The proposition
`Triangle τ f g k h` says that the 2-simplex `τ` has the edges `f`, `g` and `k`, and that its
interior is the homotopy `h` from `k` to the composite of `f` and `g`. The proposition
`Represents σ α` says that the square `σ` in `catInfinity` consists of functors `G`, `U`, `V`, `G'`
and of the equivalence `α : V ∘ G ≃ G' ∘ U`. Here the first coordinate of `Δ[1] ⊗ Δ[1]` is
horizontal, and `α` is obtained from the two triangles of `σ` by passing through the diagonal.

`leftMate`, `rightMate`, `LeftAdjointable` and `RightAdjointable` are as in Definition 4.7.4.13.
`FunLAd S` and `FunRAd S` are the subcategories of Definition 4.7.4.16. They consist of the
simplices all of whose edges satisfy `LeftMor` or `RightMor`, and these are the conditions on the
two ends and on the squares.

`Reflective` contains the clauses of (1) and (2) for one subcategory. The clause for (3) gives maps
`Φ S : Fun^LAd(S^op, Cat∞) ⟶ Fun^RAd(S, Cat∞)`. The source constructs its equivalence from
fibrations over `S` that are both Cartesian and coCartesian. The following properties express that `Φ` is this
equivalence:
(a) `Φ S` is an equivalence of ∞-categories for every small `S`;
(b) `Φ S` does not change the values at the vertices of `S`, also not on morphisms and higher
simplices;
(c) for every edge `e : s ⟶ s'` of `S`, the functor of `Φ(F)` at `e` is left adjoint to the functor
`F(s') ⟶ F(s)` of `F`. One unit is chosen for every `F`, and for every morphism `F ⟶ F'` the
equivalence in the square of its image is the inverse of the mate of the original one with respect
to these units;
(d) `Φ` is natural in `S`: it commutes with restriction along every map `S ⟶ T`.
In (b) and (d) the equations are strict. This is a strengthening of the printed text, which only
speaks of a canonical equivalence. It can be arranged as follows. Both sides turn colimits in `S`
into limits, so it is enough to construct `Φ` for the simplices, naturally in the simplex. There the
right side is Reedy fibrant over the values at the vertices, since the restriction to the boundary
of a simplex is an isofibration, and every simplicial object in simplicial sets is Reedy cofibrant.
So the natural equivalence that comes from the fibrations has a strict representative.

Nothing is said about `Φ S` if `S` is not small, and `Φ` is not claimed to be unique. -/
@[expose] public def HASpec.adjointableDiagramsPresentable : Prop :=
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
  let LeftMor {S : SSet.{u + 1}} (α : S ⊗ (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) : Prop :=
    LeftEdge (SSet.ι₀ ≫ α) ∧ LeftEdge (SSet.ι₁ ≫ α) ∧ LeftSquare α
  let RightMor {S : SSet.{u + 1}} (α : S ⊗ (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) : Prop :=
    RightEdge (SSet.ι₀ ≫ α) ∧ RightEdge (SSet.ι₁ ≫ α) ∧ RightSquare α
  let FunLAd (S : SSet.{u + 1}) : ((ihom S).obj catInfinity.{u}).Subcomplex :=
    { obj n := { σ | ∀ θ : ⦋1⦌ ⟶ n.unop, LeftMor
        (uncurry (SSet.yonedaEquiv.symm (((ihom S).obj catInfinity.{u}).map θ.op σ))) }
      map := fun {n m} f σ hσ θ ↦ by
        have h := hσ (θ ≫ f.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp] at h }
  let FunRAd (S : SSet.{u + 1}) : ((ihom S).obj catInfinity.{u}).Subcomplex :=
    { obj n := { σ | ∀ θ : ⦋1⦌ ⟶ n.unop, RightMor
        (uncurry (SSet.yonedaEquiv.symm (((ihom S).obj catInfinity.{u}).map θ.op σ))) }
      map := fun {n m} f σ hσ θ ↦ by
        have h := hσ (θ ≫ f.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp] at h }
  let Reflective {S : SSet.{u + 1}} (A : ((ihom S).obj catInfinity.{u}).Subcomplex) : Prop :=
    IsPresentableQuasicategory.{u, u + 1} (A : SSet.{u + 1}) ∧
    (∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (p : K ⟶ (A : SSet.{u + 1})),
      ∃ c : simplicialLeftCone K ⟶ (A : SSet.{u + 1}),
        simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c) ∧
    (∃ L : (ihom S).obj catInfinity.{u} ⟶ (A : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L A.ι) ∧
    ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
      (c : simplicialLeftCone K ⟶ (A : SSet.{u + 1})), IsLimitDiagram c → IsLimitDiagram (c ≫ A.ι)
  let Adjunctions : Type (u + 1) :=
    Σ (C D : SmallQuasicategory.{u}) (P : C.1 ⟶ D.1) (G : D.1 ⟶ C.1),
      { η : AdjunctionUnitTransformation P G // η.IsUnit }
  (∀ (S : SSet.{u + 1}) [FunctorToTypes.Small.{u} S],
    Reflective (FunLAd S) ∧ Reflective (FunRAd S)) ∧
  ∃ Φ : ∀ S : SSet.{u + 1}, (FunLAd S.op : SSet.{u + 1}) ⟶ (FunRAd S : SSet.{u + 1}),
    (∀ (S : SSet.{u + 1}) [FunctorToTypes.Small.{u} S],
      SSet.categoricalEquivalences (Φ S) ∧
      (∀ s : S _⦋0⦌, Φ S ≫ (FunRAd S).ι ≫ evalAtVertex s catInfinity.{u} =
        (FunLAd S.op).ι ≫ evalAtVertex (opObjEquiv.symm s) catInfinity.{u}) ∧
      ∀ e : S _⦋1⦌, ∃ adj : (FunLAd S.op : SSet.{u + 1}) _⦋0⦌ → Adjunctions,
        ∀ a : (Δ[1] : SSet.{u + 1}) ⟶ (FunLAd S.op : SSet.{u + 1}),
          let x := adj (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ a))
          let y := adj (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ a))
          ∃ (U : x.2.1.1 ⟶ y.2.1.1) (V : x.1.1 ⟶ y.1.1)
            (α : functorHomotopyObj (x.2.2.2.1 ≫ V) ≅ functorHomotopyObj (U ≫ y.2.2.2.1))
            (β : functorHomotopyObj (x.2.2.1 ≫ U) ≅ functorHomotopyObj (V ≫ y.2.2.1)),
            Represents (SSet.yonedaEquiv.symm (opObjEquiv.symm e) ▷ (Δ[1] : SSet.{u + 1}) ≫
              uncurry (a ≫ (FunLAd S.op).ι)) α ∧
            Represents (SSet.yonedaEquiv.symm e ▷ (Δ[1] : SSet.{u + 1}) ≫
              uncurry (a ≫ Φ S ≫ (FunRAd S).ι)) β ∧
            β.inv = leftMate x.2.2.2.2.1 y.2.2.2.2.2 α) ∧
    ∀ (S T : SSet.{u + 1}) [FunctorToTypes.Small.{u} S] [FunctorToTypes.Small.{u} T] (g : S ⟶ T)
      (K : SSet.{u + 1}) (x : K ⟶ (FunLAd T.op : SSet.{u + 1}))
      (y : K ⟶ (FunLAd S.op : SSet.{u + 1})),
      y ≫ (FunLAd S.op).ι = x ≫ (FunLAd T.op).ι ≫ (pre (opFunctor.map g)).app catInfinity.{u} →
      y ≫ Φ S ≫ (FunRAd S).ι = x ≫ Φ T ≫ (FunRAd T).ι ≫ (pre g).app catInfinity.{u}
