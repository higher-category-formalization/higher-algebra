module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.SimplicialJoin

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AdmitsFiniteProducts IsCocartesianEdge IsCocartesianFibration
  IsEquivalenceEdge IsProductDiagram PreservesFiniteProductDiagrams fullSubcategory nerveEdge
  simplicialLeftConeFunctor)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv
  simplicialJoin simplicialJoinInl simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.4.1.6 (p. 285). Let `p : X ⟶ N(Fin∗)` be a Cartesian symmetric
monoidal ∞-category with underlying ∞-category `C = X_{⟨1⟩}` (Definition 2.4.0.1), and let `D` be
an ∞-category which admits finite products (`AdmitsFiniteProducts D`).

Let `FunWeakCart ⊆ Fun(X, D)` be the full subcategory spanned by the weak Cartesian structures
(Definition 2.4.1.1), and let `FunProd ⊆ Fun(C, D)` be the full subcategory spanned by the functors
which preserve finite products (`PreservesFiniteProductDiagrams`). Then restriction along the fiber
inclusion `j : C ⟶ X` factors through `FunWeakCart ⟶ FunProd` and induces an equivalence of
∞-categories. -/
def weakCartesianRestriction : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let isSymmetricMonoidal (X : SSet.{u}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X p
  let discreteVertex {J : Type u} (j : J) : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete J) :=
    SSet.const (ComposableArrows.mk₀ (Discrete.mk j))
  let discreteConeLeg {J : Type u} (j : J) :
      (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete J)) :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialLeftConeFunctor.map (discreteVertex j)
  let isProductCone {D : SSet.{u}} {J : Type u} (x : D _⦋0⦌)
      (e : J → ((Δ[1] : SSet.{u}) ⟶ D)) : Prop :=
    ∃ g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete J)) ⟶ D,
      simplicialJoinInl _ _ ≫ g = SSet.const x ∧
      (∀ j : J, discreteConeLeg j ≫ g = e j) ∧
      IsProductDiagram g
  let isLaxCartesian {X D : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (π : X ⟶ D) : Prop :=
    ∀ (n : ℕ) (c : X _⦋0⦌), p.app (op ⦋0⦌) c = ComposableArrows.mk₀ (FinitePointed.obj n) →
      ∀ e : ULift.{u} (Fin n) → ((Δ[1] : SSet.{u}) ⟶ X),
        (∀ i, stdSimplex.δ 1 ≫ e i = SSet.const c ∧
          e i ≫ p = nerveEdge (ρ (FinitePointed.obj n) i) ∧ IsCocartesianEdge p (e i)) →
        isProductCone (π.app (op ⦋0⦌) c) (fun i ↦ e i ≫ π)
  let isWeakCartesian {X D : SSet.{u}} [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) (π : X ⟶ D) : Prop :=
    isLaxCartesian p π ∧ isSymmetricMonoidal X p ∧
    ∀ (n : ℕ) (α : FinitePointed.obj n ⟶ FinitePointed.obj 1), active α →
      ∀ f : (Δ[1] : SSet.{u}) ⟶ X, f ≫ p = nerveEdge α → IsCocartesianEdge p f →
        IsEquivalenceEdge (f ≫ π)
  let fiber {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (M : FinitePointed.{u}) : SSet.{u} :=
    pullback p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
  let isCartesianSymmetricMonoidal (X : SSet.{u}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let C : SSet.{u} := fiber p (FinitePointed.obj 1)
    let transport {A : SSet.{u}} {M N : FinitePointed.{u}} (f : M ⟶ N) (H : A ⊗ Δ[1] ⟶ X) : Prop :=
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
        ∀ a : A _⦋0⦌, IsCocartesianEdge p (lift (SSet.const a) (𝟙 _) ≫ H)
    let choice (N : FinitePointed.{u}) {A : SSet.{u}} (x : ULift.{u} (Fin N.arity) → (A ⟶ C))
        (K : ULift.{u} (Fin N.arity) → (A ⊗ Δ[1] ⟶ X)) (H : A ⊗ Δ[1] ⟶ X) : Prop :=
      (∀ i, transport (ρ N i) (K i) ∧ ι₀ ≫ K i = ι₀ ≫ H ∧ ι₁ ≫ K i = x i ≫ pullback.fst _ _) ∧
        transport (β N) H
    isSymmetricMonoidal X p ∧
    ∀ (e : (Δ[0] : SSet.{u}) ⟶ C) (T : C ⊗ C ⟶ C) K₀ H₀ K H,
      choice (FinitePointed.obj 0) (fun i ↦ i.down.elim0) K₀ H₀ → ι₁ ≫ H₀ = e ≫ pullback.fst _ _ →
      choice (FinitePointed.obj 2) (fun i ↦ ![fst C C, snd C C] i.down) K H →
      ι₁ ≫ H = T ≫ pullback.fst _ _ →
        IsFinal C (SSet.yonedaEquiv e) ∧
        ∀ (c d : C _⦋0⦌) (t_c t_d : (Δ[1] : SSet.{u}) ⟶ C),
          stdSimplex.δ 1 ≫ t_c = SSet.const c → stdSimplex.δ 0 ≫ t_c = e →
          stdSimplex.δ 1 ≫ t_d = SSet.const d → stdSimplex.δ 0 ≫ t_d = e →
            isProductCone (T.app (op ⦋0⦌) (c, d)) fun i : ULift.{u} (Fin 2) ↦
              if i.down = 0 then lift (SSet.const c) t_d ≫ T else lift t_c (SSet.const d) ≫ T
  ∀ (X D : SSet.{u}) [X.Quasicategory] [D.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    isCartesianSymmetricMonoidal X p → AdmitsFiniteProducts D →
      let C : SSet.{u} := fiber p (FinitePointed.obj 1)
      let j : C ⟶ X := pullback.fst _ _
      let FunWeakCart : ((ihom X).obj D).Subcomplex :=
        fullSubcategory ((ihom X).obj D) fun F ↦
          isWeakCartesian p ((SSet.functionSpaceVertexEquiv X D).symm (HomotopyCategory.objEquiv F))
      let FunProd : ((ihom C).obj D).Subcomplex :=
        fullSubcategory ((ihom C).obj D) fun F ↦
          PreservesFiniteProductDiagrams
            ((SSet.functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv F))
      ∃ r : (FunWeakCart : SSet.{u}) ⟶ (FunProd : SSet.{u}),
        r ≫ FunProd.ι = FunWeakCart.ι ≫ (pre j).app D ∧ categoricalEquivalences r

end HASpec
