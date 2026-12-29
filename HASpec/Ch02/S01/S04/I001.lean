module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter2.CovariantSimplicialModel
public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge fullSubcategory nerveEdge overMappingSpace
  overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open HigherToposTheory (sliceSimplicialSectionIso sliceSimplicialEnrichment
  simplicialEnrichmentULift simplicialNerveFunctor)
open scoped Simplicial SimplicialUnstraightening

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.1.4.1, with the description of the simplicial category before
the definition and the assertion on its nerve just after it. The objects are small ∞-operads in
universe `u`. As in Definition 2.1.2.7, `Alg P Q` is the full subcategory of maps over the nerve
of the finite pointed sets spanned by the maps of ∞-operads. The mapping space is its core.

The two equations say that the units and composition are the ones in the simplicial category
of objects over this nerve. The map `j` includes the core into `Alg P Q` and then into the
simplicial set of all maps over the base. The section isomorphism expresses these as families
of maps with a common simplicial parameter. The objects lie in universe `u + 1`, so we lift
the mapping spaces to form the simplicial nerve in the same universe. The last two clauses
are the Kan property of the mapping spaces and the quasicategory property of the nerve
(HTT Proposition 1.1.5.10). -/
def infinityCategoryOfOperads : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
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
  let Operads : Type (u + 1) :=
    {P : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u} //
      ∃ _ : P.1.Quasicategory, isInfinityOperad P.1 P.2}
  let obj (P : Operads) := Over.mk P.1.2
  let Alg (P Q : Operads) :=
    fullSubcategory (overMappingSpace (obj P) (obj Q)) fun F ↦
      isOperadMap P.1.2 Q.1.2 (overMappingSpaceVertexEquiv (obj P) (obj Q)
        (HomotopyCategory.objEquiv F)).left
  let Map (P Q : Operads) := equivalenceCore (Alg P Q : SSet.{u})
  letI : EnrichedCategory SSet.{u} (Over FinitePointed.nerve.{u}) :=
    sliceSimplicialEnrichment _
  ∃ _ : EnrichedCategory SSet.{u} Operads,
    ∃ e : ∀ P Q : Operads, (P ⟶[SSet.{u}] Q) ≅ (Map P Q : SSet.{u}),
      let j (P Q : Operads) : (P ⟶[SSet.{u}] Q) ⟶ (obj P ⟶[SSet.{u}] obj Q) :=
        (e P Q).hom ≫ (Map P Q).ι ≫ (Alg P Q).ι ≫ (sliceSimplicialSectionIso (obj P) (obj Q)).hom
      (∀ P : Operads, eId SSet.{u} P ≫ j P P = eId SSet.{u} (obj P)) ∧
      (∀ P Q R : Operads, eComp SSet.{u} P Q R ≫ j P R =
        (j P Q ⊗ₘ j Q R) ≫ eComp SSet.{u} (obj P) (obj Q) (obj R)) ∧
      (∀ P Q : Operads, (P ⟶[SSet.{u}] Q).KanComplex) ∧
      (simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u, u + 1} Operads)).Quasicategory

end HASpec
