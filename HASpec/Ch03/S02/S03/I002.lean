module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.SiftedSimplicialSets
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift lift_fst snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  IsSifted fullSubcategory nerveEdge overMappingSpace overMappingSpaceHomEquiv
  overMappingSpaceVertexEquiv simplicialRightCone simplicialRightConeDiagram)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 3.2.3.2 (p. 365). Let `C` be a symmetric monoidal ∞-category, and let
`K` be a sifted simplicial set such that the symmetric monoidal structure on `C` is compatible with
`K`-indexed colimits. Then:
(1) The ∞-category `CAlg(C)` admits `K`-indexed colimits.
(2) The forgetful functor `θ : CAlg(C) ⟶ C` detects `K`-indexed colimits: a map
    `q̄ : K▷ ⟶ CAlg(C)` is a colimit diagram if and only if `θ ∘ q̄` is a colimit diagram.

A symmetric monoidal ∞-category is a coCartesian fibration of ∞-operads `p : C^⊗ ⟶ N(Fin∗)`
(Example 2.1.2.18), with underlying ∞-category `C = fiber (mk₀ ⟨1⟩)` and commutative algebra
category `CAlg(C) = Alg_{/N(Fin∗)}(C^⊗)` (Definition 2.1.3.1). Compatibility with `K`-indexed
colimits follows Definition 3.1.1.18 specialized to `O^⊗ = N(Fin∗)`. `θ` is evaluation at `⟨1⟩`. -/
def siftedColimitsOfCommutativeAlgebras : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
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
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let AdmitsColimitsOfShape (K A : SSet.{u}) : Prop :=
    ∀ d : K ⟶ A, ∃ c : simplicialRightCone K ⟶ A,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c
  let PreservesColimitsOfShape (K : SSet.{u}) {A B : SSet.{u}} (F : A ⟶ B) : Prop :=
    ∀ c : simplicialRightCone K ⟶ A, IsColimitDiagram c → IsColimitDiagram (c ≫ F)
  ∀ (K C : SSet.{u}) [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}),
    IsSifted K → isOperadCocartesianFibration (𝟙 _) p →
      let fiber (M : FinitePointed.{u}) : SSet.{u} :=
        pullback p (SSet.const (ComposableArrows.mk₀ M) :
          (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
      let induced {M N : FinitePointed.{u}} (f : M ⟶ N) (F : fiber M ⟶ fiber N) : Prop :=
        ∃ H : fiber M ⊗ Δ[1] ⟶ C,
          ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
          H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
          ∀ c : (fiber M) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
      let isTensor (N : FinitePointed.{u})
          (G : (∏ᶜ fun _ : ULift.{u} (Fin N.arity) ↦ fiber (FinitePointed.obj 1)) ⟶
            fiber (FinitePointed.obj 1)) : Prop :=
        ∃ (F : ULift.{u} (Fin N.arity) → (fiber N ⟶ fiber (FinitePointed.obj 1)))
          (L : fiber N ⟶ fiber (FinitePointed.obj 1)),
          (∀ i, induced (ρ N i) (F i)) ∧ induced (β N) L ∧ AreHomotopic (Pi.lift F ≫ G) L
      let sliceMap (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity))
          (x : ULift.{u} (Fin N.arity) → (fiber (FinitePointed.obj 1)) _⦋0⦌) :
          fiber (FinitePointed.obj 1) ⟶
            (∏ᶜ fun _ : ULift.{u} (Fin N.arity) ↦ fiber (FinitePointed.obj 1)) :=
        Pi.lift fun j ↦ if j = i then 𝟙 _ else SSet.const (x j)
      let CompatibleWithColimits : Prop :=
        AdmitsColimitsOfShape K (fiber (FinitePointed.obj 1)) ∧
        ∀ (N : FinitePointed.{u})
          (G : (∏ᶜ fun _ : ULift.{u} (Fin N.arity) ↦ fiber (FinitePointed.obj 1)) ⟶
            fiber (FinitePointed.obj 1)),
          isTensor N G →
            ∀ (i : ULift.{u} (Fin N.arity))
              (x : ULift.{u} (Fin N.arity) → (fiber (FinitePointed.obj 1)) _⦋0⦌),
              PreservesColimitsOfShape K (sliceMap N i x ≫ G)
      let FunComm : SSet.{u} :=
        overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)
      let secMap (F : FunComm _⦋0⦌) : FinitePointed.nerve.{u} ⟶ C :=
        (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) F).left
      let CAlgC : FunComm.Subcomplex :=
        fullSubcategory FunComm fun F ↦
          isOperadMap (𝟙 _) p (secMap (HomotopyCategory.objEquiv F))
      let evalOne : FunComm ⟶ fiber (FinitePointed.obj 1) :=
        let U := overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)
          FunComm (𝟙 FunComm)
        pullback.lift
          (lift (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) (𝟙 FunComm) ≫ U.1)
          (stdSimplex.isTerminalObj₀.from FunComm)
          (by
            have hU : U.1 ≫ p = CartesianMonoidalCategory.fst FinitePointed.nerve.{u} FunComm ≫
                𝟙 FinitePointed.nerve.{u} := U.2
            rw [Category.assoc, hU, Category.comp_id, lift_fst]; ext d s; rfl)
      let θ : (CAlgC : SSet.{u}) ⟶ fiber (FinitePointed.obj 1) := CAlgC.ι ≫ evalOne
      CompatibleWithColimits →
        AdmitsColimitsOfShape K (CAlgC : SSet.{u}) ∧
        ∀ qbar : simplicialRightCone K ⟶ (CAlgC : SSet.{u}),
          IsColimitDiagram qbar ↔ IsColimitDiagram (qbar ≫ θ)

end HASpec
