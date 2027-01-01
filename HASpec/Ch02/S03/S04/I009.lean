module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory (AdjunctionUnitTransformation IsCocartesianEdge IsCocartesianFibration
  IsEquivalenceEdge IsQuasicategoryLeftAdjoint fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoin simplicialJoinBifunctor
  simplicialJoinInl simplicialJoinStdIso)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.3.4.9 (September 2017, p. 279). Let `S` be a Kan complex, let
`p : O ⟶ S ⊗ N(Fin∗)` be an `S`-family of ∞-operads (Definition 2.3.2.10), and let
`q : C ⟶ N(Fin∗)` be a symmetric monoidal ∞-category. Suppose that for each vertex `s ∈ S`, the
restriction functor `θ_s : Alg_{O_s}(C) ⟶ Fun(O_s, C)` admits a left adjoint `F_s`. Then:
* (1) The restriction functor `θ : Alg_O(C) ⟶ Fun(O, C)` admits a left adjoint `F` (with a unit
  `η : 𝟙 ⟶ F ≫ θ`).
* (2) Let `A ∈ Alg_O(C)`, `B ∈ Fun(O, C)`, and `α : B ⟶ θ(A)` be a morphism in `Fun(O, C)`. Then
  the adjoint morphism `F(B) ⟶ A` in `Alg_O(C)` is an equivalence if and only if, for each `s ∈ S`,
  the adjoint morphism `F_s(B|_{O_s}) ⟶ A|_{O_s}` in `Alg_{O_s}(C)` is an equivalence.

An `S`-family of ∞-operads `p : O ⟶ S ⊗ N(Fin∗)` follows Definition 2.3.2.10 directly: `p` is a
categorical fibration, inert morphisms in `N(Fin∗)` admit `p`-coCartesian lifts inside each fiber
`O_s`, the inert lifts covering `ρ^i : ⟨n⟩ ⟶ ⟨1⟩` form a `p`-limit diagram, and each fiber
`O_s ⟶ N(Fin∗)` is an ∞-operad. The restriction maps `Alg_O(C) ⟶ Alg_{O_s}(C)` and
`Fun(O, C) ⟶ Fun(O_s, C)` are characterized by their compatibility with the inclusions into
`overMappingSpace` and `(ihom _).obj _`, and adjoint morphisms `g : F(B) ⟶ A` to `α : B ⟶ θ(A)`
are characterized by the composition 2-simplex `η_B ≫ θ(g) ≃ α`. -/
def familyFreeAlgebras : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let fiber {X T : SSet.{u}} (p : X ⟶ T) (t : T _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T)
  let mapOver {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
      (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
      (rightMappingSpace x y).Subcomplex :=
    { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
        p.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)).edge =
          ComposableArrows.mk₁ f}
      map g s hs v := by simpa using hs (v ≫ g.unop) }
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver p x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver p x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver p x (z i) (f ≫ ρ N i)).ι =
          (mapOver p x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let c1 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let c2 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let c3 : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    c1 ∧ c2 ∧ c3
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let Alg {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) : (overMappingSpace (Over.mk p) (Over.mk q)).Subcomplex :=
    fullSubcategory (overMappingSpace (Over.mk p) (Over.mk q)) fun F ↦
      isOperadMap p q
        (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) (HomotopyCategory.objEquiv F)).left
  let forgetOne {X C : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : C ⟶ FinitePointed.nerve.{u}) :
      (Alg p q : SSet.{u}) ⟶ (ihom (fiber p one)).obj (fiber q one) :=
    curry (pullback.lift
      ((pullback.fst p (SSet.const one)) ▷ (Alg p q : SSet.{u}) ≫
        (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) (Alg p q : SSet.{u}) (Alg p q).ι).val)
      (fst (fiber p one) (Alg p q : SSet.{u}) ≫ pullback.snd p (SSet.const one))
      (by
        have h := (overMappingSpaceHomEquiv (Over.mk p) (Over.mk q) (Alg p q : SSet.{u})
          (Alg p q).ι).property
        change _ ≫ q = fst _ _ ≫ p at h
        rw [Category.assoc, h, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          Category.assoc, pullback.condition, Category.assoc]))
  let isFamilyOfOperads {S O : SSet.{u}} (p : O ⟶ S ⊗ FinitePointed.nerve.{u}) : Prop :=
    let fiberS (s : S _⦋0⦌) : SSet.{u} := fiber (p ≫ fst S FinitePointed.nerve.{u}) s
    let pS (s : S _⦋0⦌) : fiberS s ⟶ FinitePointed.nerve.{u} :=
      pullback.fst _ _ ≫ p ≫ snd S FinitePointed.nerve.{u}
    IsCategoricalFibration p ∧
    -- (a) p-coCartesian lifts of inert morphisms inside each fiber O_s
    (∀ (s : S _⦋0⦌) (M N : FinitePointed.{u}) (α : M ⟶ N), inert α →
      ∀ x : O _⦋0⦌, p.app (op ⦋0⦌) x = (s, ComposableArrows.mk₀ M) →
        ∃ (y : O _⦋0⦌) (e : Edge x y),
          p.app (op ⦋1⦌) e.edge = ((Edge.id s).edge, ComposableArrows.mk₁ α) ∧
          IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)) ∧
    -- (b) inert lifts of ρ^i inside O_s form a p-limit diagram
    (∀ (s : S _⦋0⦌) (N : FinitePointed.{u}) (x : O _⦋0⦌),
      p.app (op ⦋0⦌) x = (s, ComposableArrows.mk₀ N) →
      ∀ (z : ULift.{u} (Fin N.arity) → O _⦋0⦌) (e : ∀ i, Edge x (z i)),
        (∀ i, p.app (op ⦋1⦌) (e i).edge = ((Edge.id s).edge, ComposableArrows.mk₁ (ρ N i)) ∧
          IsCocartesianEdge p (SSet.yonedaEquiv.symm (e i).edge)) →
        let D : SSet.{u} := ∐ fun _ : ULift.{u} (Fin N.arity) ↦ (Δ[0] : SSet.{u})
        ∀ c : simplicialJoin (Δ[0] : SSet.{u}) D ⟶ O,
          simplicialJoinInl (Δ[0] : SSet.{u}) D ≫ c = SSet.const x →
          (∀ i, simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ Sigma.ι _ i) ≫ c =
            (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (e i).edge) →
          IsRelativeLimitDiagram p c) ∧
    -- (c) each fiber O_s ⟶ N(Fin∗) is an ∞-operad
    ∀ s : S _⦋0⦌, ∃ _ : (fiberS s).Quasicategory, isInfinityOperad (fiberS s) (pS s)
  ∀ (S O C : SSet.{u}) [S.KanComplex] [O.Quasicategory] [C.Quasicategory]
    (p : O ⟶ S ⊗ FinitePointed.nerve.{u}) (q : C ⟶ FinitePointed.nerve.{u}),
    isFamilyOfOperads p → IsCocartesianFibration q → isInfinityOperad C q →
      let pN : O ⟶ FinitePointed.nerve.{u} := p ≫ snd S FinitePointed.nerve.{u}
      let fiberS (s : S _⦋0⦌) : SSet.{u} := fiber (p ≫ fst S FinitePointed.nerve.{u}) s
      let incS (s : S _⦋0⦌) : fiberS s ⟶ O := pullback.fst _ _
      let pS (s : S _⦋0⦌) : fiberS s ⟶ FinitePointed.nerve.{u} := incS s ≫ pN
      let AlgO : SSet.{u} := (Alg pN q : SSet.{u})
      let FunO : SSet.{u} := (ihom (fiber pN one)).obj (fiber q one)
      let θ : AlgO ⟶ FunO := forgetOne pN q
      let AlgS (s : S _⦋0⦌) : SSet.{u} := (Alg (pS s) q : SSet.{u})
      let FunS (s : S _⦋0⦌) : SSet.{u} := (ihom (fiber (pS s) one)).obj (fiber q one)
      let θS (s : S _⦋0⦌) : AlgS s ⟶ FunS s := forgetOne (pS s) q
      let incSOne (s : S _⦋0⦌) : fiber (pS s) one ⟶ fiber pN one :=
        pullback.lift (pullback.fst _ _ ≫ incS s) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])
      let resFun (s : S _⦋0⦌) : FunO ⟶ FunS s := (pre (incSOne s)).app (fiber q one)
      let resAll (s : S _⦋0⦌) :
          overMappingSpace (Over.mk pN) (Over.mk q) ⟶
            overMappingSpace (Over.mk (pS s)) (Over.mk q) :=
        (overMappingSpaceHomEquiv (Over.mk (pS s)) (Over.mk q) _).symm
          ⟨incS s ▷ _ ≫ (overMappingSpaceHomEquiv (Over.mk pN) (Over.mk q) _ (𝟙 _)).val, by
            rw [Category.assoc, (overMappingSpaceHomEquiv _ _ _ _).property, ← Category.assoc,
              CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
            rfl⟩
      (∀ s : S _⦋0⦌, ∃ Fs : FunS s ⟶ AlgS s, IsQuasicategoryLeftAdjoint Fs (θS s)) →
        (∃ (_ : FunO.Quasicategory) (F : FunO ⟶ AlgO) (η : AdjunctionUnitTransformation F θ),
          IsQuasicategoryLeftAdjoint F θ ∧ η.IsUnit) ∧
        ∀ [FunO.Quasicategory] [∀ s, (FunS s).Quasicategory]
          (F : FunO ⟶ AlgO) (η : AdjunctionUnitTransformation F θ),
          IsQuasicategoryLeftAdjoint F θ → η.IsUnit →
          ∀ (Fs : ∀ s : S _⦋0⦌, FunS s ⟶ AlgS s)
            (ηs : ∀ s : S _⦋0⦌, AdjunctionUnitTransformation (Fs s) (θS s)),
            (∀ s, IsQuasicategoryLeftAdjoint (Fs s) (θS s) ∧ (ηs s).IsUnit) →
            ∀ (resAlg : ∀ s : S _⦋0⦌, AlgO ⟶ AlgS s),
              (∀ s, resAlg s ≫ (Alg (pS s) q).ι = (Alg pN q).ι ≫ resAll s) →
              ∀ (A : AlgO _⦋0⦌) (B : FunO _⦋0⦌) (α : Edge B (θ.app (op ⦋0⦌) A))
                (g : Edge (F.app (op ⦋0⦌) B) A)
                (gs : ∀ s : S _⦋0⦌,
                  Edge ((Fs s).app (op ⦋0⦌) ((resFun s).app (op ⦋0⦌) B))
                    ((resAlg s).app (op ⦋0⦌) A)),
                Nonempty (Edge.CompStruct (η.component B) (g.map θ) α) →
                (∀ s : S _⦋0⦌, ∃ h : (resFun s).app (op ⦋0⦌) (θ.app (op ⦋0⦌) A) =
                    (θS s).app (op ⦋0⦌) ((resAlg s).app (op ⦋0⦌) A),
                  Nonempty (Edge.CompStruct ((ηs s).component ((resFun s).app (op ⦋0⦌) B))
                    ((gs s).map (θS s))
                    (Eq.ndrec (motive := fun y ↦ Edge _ y) (α.map (resFun s)) h))) →
                  (IsEquivalenceEdge (SSet.yonedaEquiv.symm g.edge) ↔
                    ∀ s : S _⦋0⦌, IsEquivalenceEdge (SSet.yonedaEquiv.symm (gs s).edge))

end HASpec
