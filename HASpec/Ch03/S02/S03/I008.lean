module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift lift_fst snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  IsWeaklyContractible fullSubcategory nerveEdge overMappingSpace overMappingSpaceHomEquiv
  overMappingSpaceVertexEquiv simplicialRightCone simplicialRightConeDiagram)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 3.2.3.8 (pp. 368–369). Let `K` be a weakly contractible simplicial
set and let `p : C^⊗ ⟶ O^⊗` be a coCartesian fibration of ∞-operads (the source prints "of
∞-categories", a slip for "of ∞-operads", as shown by clauses (3)–(4) and the proof). Assume that
the structure map `r : O^⊗ ⟶ N(Fin∗)` factors through the subcategory `E₀^⊗ ⊆ N(Fin∗)` of Example
2.1.1.19, that each fiber `C_X` (`X ∈ O`) admits `K`-indexed colimits, and that each morphism
`α : X ⟶ Y` in `O` (i.e., edge of `O^⊗` over `𝟙 ⟨1⟩`) induces a functor `α_! : C_X ⟶ C_Y` which
preserves `K`-indexed colimits. Then:
(1) The ∞-category `Fun_{O^⊗}(O^⊗, C^⊗)` of sections of `p` admits `K`-indexed colimits.
(2) A map `f̄ : K▷ ⟶ Fun_{O^⊗}(O^⊗, C^⊗)` is a colimit diagram if and only if, for each
    `X ∈ O^⊗`, the induced diagram `f̄_X : K▷ ⟶ C^⊗_X` is a colimit diagram.
(3) The full subcategories `Fun⊗_O(O, C) ⊆ Alg_{/O}(C) ⊆ Fun_{O^⊗}(O^⊗, C^⊗)` are stable under
    `K`-indexed colimits.
(4) A map `f̄ : K▷ ⟶ Alg_{/O}(C)` is a colimit diagram if and only if, for each `X ∈ O`, the
    induced diagram `f̄_X : K▷ ⟶ C_X` is a colimit diagram.

Weak contractibility is `HigherToposTheory.IsWeaklyContractible`. The subcategory `E₀^⊗ ⊆ N(Fin∗)`
is the nerve of `WideSubcategory W` where `W` consists of the maps in `Fin∗` with at most one
preimage for each ordinary element, as in Example 2.1.1.19 (`HASpec.e0Operad`). -/
def weaklyContractibleColimitsOfE0Algebras : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let W : MorphismProperty FinitePointed.{u} := fun M N f ↦
    ∀ (i : ULift.{u} (Fin N.arity)) (x y : Option (ULift.{u} (Fin M.arity))),
      f.toFun x = some i → f.toFun y = some i → x = y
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
  ∀ (K O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O),
    IsWeaklyContractible K → isInfinityOperad O r → isOperadCocartesianFibration r p →
    (∃ (_ : W.IsMultiplicative) (r' : O ⟶ nerve (WideSubcategory W)),
      r' ≫ nerveMap (wideSubcategoryInclusion W) = r) →
      let fiber (X : O _⦋0⦌) : SSet.{u} := pullback p (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)
      let induced {T T' : O _⦋0⦌} (g : Edge T T') (F : fiber T ⟶ fiber T') : Prop :=
        ∃ H : fiber T ⊗ Δ[1] ⟶ C,
          ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
          H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
          ∀ c : (fiber T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
      let FunO : SSet.{u} := overMappingSpace (Over.mk (𝟙 O)) (Over.mk p)
      let secMap (F : FunO _⦋0⦌) : O ⟶ C :=
        (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk p) F).left
      let AlgProp : ObjectProperty FunO.HomotopyCategory :=
        fun F ↦ isOperadMap r (p ≫ r) (secMap (HomotopyCategory.objEquiv F))
      let MonProp : ObjectProperty FunO.HomotopyCategory :=
        fun F ↦ isOperadMap r (p ≫ r) (secMap (HomotopyCategory.objEquiv F)) ∧
          ∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsCocartesianEdge (𝟙 O) e →
            IsCocartesianEdge p (e ≫ secMap (HomotopyCategory.objEquiv F))
      let AlgO : FunO.Subcomplex := fullSubcategory FunO AlgProp
      let MonO : FunO.Subcomplex := fullSubcategory FunO MonProp
      let evalAt (X : O _⦋0⦌) : FunO ⟶ fiber X :=
        let U := overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk p) FunO (𝟙 FunO)
        pullback.lift (lift (SSet.const X) (𝟙 FunO) ≫ U.1) (stdSimplex.isTerminalObj₀.from FunO)
          (by
            have hU : U.1 ≫ p = CartesianMonoidalCategory.fst O FunO ≫ 𝟙 O := U.2
            rw [Category.assoc, hU, Category.comp_id, lift_fst]; ext d s; rfl)
      let StableUnder (P : ObjectProperty FunO.HomotopyCategory) : Prop :=
        let S : FunO.Subcomplex := fullSubcategory FunO P
        ∀ (d : K ⟶ (S : SSet.{u})) (c : simplicialRightCone K ⟶ FunO),
          simplicialRightConeDiagram.app K ≫ c = d ≫ S.ι → IsColimitDiagram c →
          ∃ c' : simplicialRightCone K ⟶ (S : SSet.{u}),
            simplicialRightConeDiagram.app K ≫ c' = d ∧ c' ≫ S.ι = c
      (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        AdmitsColimitsOfShape K (fiber X)) →
      (∀ (X Y : O _⦋0⦌) (α : Edge X Y),
        r.app (op ⦋1⦌) α.edge = ComposableArrows.mk₁ (𝟙 (FinitePointed.obj 1)) →
        ∀ F : fiber X ⟶ fiber Y, induced α F → PreservesColimitsOfShape K F) →
        AdmitsColimitsOfShape K FunO ∧
        (∀ fbar : simplicialRightCone K ⟶ FunO,
          IsColimitDiagram fbar ↔ ∀ X : O _⦋0⦌, IsColimitDiagram (fbar ≫ evalAt X)) ∧
        (MonO ≤ AlgO ∧ StableUnder MonProp ∧ StableUnder AlgProp) ∧
        ∀ fbar : simplicialRightCone K ⟶ (AlgO : SSet.{u}),
          IsColimitDiagram fbar ↔
            ∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
              IsColimitDiagram (fbar ≫ AlgO.ι ≫ evalAt X)

end HASpec
