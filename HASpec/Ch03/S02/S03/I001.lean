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

/-- Higher Algebra, Proposition 3.2.3.1 (p. 365). Let `K` be a sifted simplicial set and let
`p : C^⊗ ⟶ O^⊗` be a coCartesian fibration of ∞-operads which is compatible with `K`-indexed
colimits. Then:
(1) The ∞-category `Fun_{O^⊗}(O^⊗, C^⊗)` of sections of `p` admits `K`-indexed colimits.
(2) A map `f̄ : K▷ ⟶ Fun_{O^⊗}(O^⊗, C^⊗)` is a colimit diagram if and only if, for each
    `X ∈ O^⊗`, the induced diagram `f̄_X : K▷ ⟶ C^⊗_X` is a colimit diagram.
(3) The full subcategories `Fun⊗_O(O, C) ⊆ Alg_{/O}(C) ⊆ Fun_{O^⊗}(O^⊗, C^⊗)` are stable under
    `K`-indexed colimits.
(4) A map `f̄ : K▷ ⟶ Alg_{/O}(C)` is a colimit diagram if and only if, for each `X ∈ O`, the
    induced diagram `f̄_X : K▷ ⟶ C_X` is a colimit diagram.

Siftedness is `HigherToposTheory.IsSifted` (HTT Definition 5.5.8.1). `isInfinityOperad`,
`isOperadCocartesianFibration`, `AlgO = Alg_{/O}(C)`, and `MonO = Fun⊗_O(O, C)` follow
Definitions 2.1.1.10, 2.1.2.13, 2.1.3.1, and 2.1.3.7. `CompatibleWithColimits` expresses
Definition 3.1.1.18: each fiber `C_X` for `X ∈ O` (lying over `⟨1⟩`) admits `K`-indexed colimits,
and for every multimorphism `f` (Remark 2.1.2.16), every tensor functor `G` preserves `K`-indexed
colimits separately in each variable (`sliceMap i x ≫ G`). `evalAt X` is evaluation of sections at
`X : O _⦋0⦌`, landing in the strict fiber `C^⊗_X`. Stability of a full subcategory under
`K`-indexed colimits asks that every colimit cone in `FunO` whose base factors through the full
subcategory lifts to a cone in the full subcategory extending the same base. -/
def siftedColimitsOfAlgebras : Prop :=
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
  ∀ (K O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O),
    IsSifted K → isInfinityOperad O r → isOperadCocartesianFibration r p →
      let fiber (X : O _⦋0⦌) : SSet.{u} := pullback p (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)
      let isSum {N : FinitePointed.{u}} (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T : O _⦋0⦌)
          (g : ∀ i, Edge T (T' i)) : Prop :=
        r.app (op ⦋0⦌) T = ComposableArrows.mk₀ N ∧
          ∀ i, r.app (op ⦋1⦌) (g i).edge = ComposableArrows.mk₁ (ρ N i) ∧
            IsCocartesianEdge r (SSet.yonedaEquiv.symm (g i).edge)
      let multimorphism (N : FinitePointed.{u}) {T U : O _⦋0⦌} (f : Edge T U) : Prop :=
        r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N)
      let induced {T T' : O _⦋0⦌} (g : Edge T T') (F : fiber T ⟶ fiber T') : Prop :=
        ∃ H : fiber T ⊗ Δ[1] ⟶ C,
          ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
          H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
          ∀ c : (fiber T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
      let isTensor {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌}
          (g : ∀ i, Edge T (T' i)) (f : Edge T U) (G : (∏ᶜ fun i ↦ fiber (T' i)) ⟶ fiber U) :
          Prop :=
        ∃ (F : ∀ i, fiber T ⟶ fiber (T' i)) (L : fiber T ⟶ fiber U),
          (∀ i, induced (g i) (F i)) ∧ induced f L ∧ AreHomotopic (Pi.lift F ≫ G) L
      let sliceMap {N : FinitePointed.{u}} (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌)
          (i : ULift.{u} (Fin N.arity)) (x : ∀ j, (fiber (T' j)) _⦋0⦌) :
          fiber (T' i) ⟶ (∏ᶜ fun j ↦ fiber (T' j)) :=
        Pi.lift fun j ↦
          if h : j = i then eqToHom (congrArg (fun k ↦ fiber (T' k)) h.symm)
          else SSet.const (x j)
      let CompatibleWithColimits : Prop :=
        (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
          AdmitsColimitsOfShape K (fiber X)) ∧
        ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
          (g : ∀ i, Edge T (T' i)) (f : Edge T U) (G : (∏ᶜ fun i ↦ fiber (T' i)) ⟶ fiber U),
          isSum T' T g → multimorphism N f → isTensor g f G →
            ∀ (i : ULift.{u} (Fin N.arity)) (x : ∀ j, (fiber (T' j)) _⦋0⦌),
              PreservesColimitsOfShape K (sliceMap T' i x ≫ G)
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
      CompatibleWithColimits →
        AdmitsColimitsOfShape K FunO ∧
        (∀ fbar : simplicialRightCone K ⟶ FunO,
          IsColimitDiagram fbar ↔ ∀ X : O _⦋0⦌, IsColimitDiagram (fbar ≫ evalAt X)) ∧
        (MonO ≤ AlgO ∧ StableUnder MonProp ∧ StableUnder AlgProp) ∧
        ∀ fbar : simplicialRightCone K ⟶ (AlgO : SSet.{u}),
          IsColimitDiagram fbar ↔
            ∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
              IsColimitDiagram (fbar ≫ AlgO.ι ≫ evalAt X)

end HASpec
