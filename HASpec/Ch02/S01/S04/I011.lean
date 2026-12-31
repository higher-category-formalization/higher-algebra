module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsQuasicategoryLeftAdjoint MarkedSSet MarkedSSetOver
  SmallQuasicategory SmallSimplicialCategory catInfinity catInfinitySimplicial
  coherentNerveVertexEquiv nerveEdge simplicialEnrichmentULift simplicialNerveFunctor
  simplicialULiftExpComparison)
open HigherToposTheory.MarkedSSet (flatMapOver ihomSubcomplex sharpMapOver sharpMapOverComp
  sharpMapOverId sharpMapOverUnitEquiv sharpMapOverUnitEquiv_comp sharpMapOverUnitEquiv_id)
open HigherToposTheory.SimplicialMap (IsFullyFaithful)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.1.4.11 (p. 190). Let `g : Op ⟶ catInfinity` be the functor
sending each small ∞-operad `P` to its underlying ∞-category `U P`, the fiber over `⟨1⟩`, and
let `f : catInfinity ⟶ Op` be a left adjoint to `g` (Remark 2.1.4.10).
* The functor `f` is fully faithful.
* An ∞-operad `P` lies in the essential image of `f` if and only if its structure map
  `P ⟶ N(Fin∗)` factors through the subcategory `Triv ⊆ N(Fin∗)` of inert morphisms
  (Example 2.1.1.20).

The functor `g` is the nerve of the simplicial functor restricting maps of ∞-operads to the
fibers over `⟨1⟩`, uniquely determined by the compatibility equation for `k`. The existence of
`g` and of a left adjoint `f` is part of the statement, and the conclusion is stated for every
left adjoint `f` of `g`.

The simplicial category `OpΔ` of 2.1.4.1 has the small ∞-operads in universe `u` as objects,
with mapping space `Map(P♮, Q♮)` in `POp`, lifted to universe `u + 1`, and `Op` is its
simplicial nerve. `POp` is the category of ∞-preoperads (Definition 2.1.4.2) and `natural O p`
is `O♮` (Notation 2.1.4.5). The three conditions of an ∞-operad are written out as in
Definition 2.1.1.10, and inert edges as in Definition 2.1.2.3. -/
def trivialOperadEmbedding : Prop :=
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
  let isPreoperad : ObjectProperty (MarkedSSetOver FinitePointed.nerve.{u}) := fun X ↦
    ∀ e ∈ X.left.marked, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ X.hom.hom = nerveEdge f ∧ inert f
  let POp := isPreoperad.FullSubcategory
  let natural (X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u}) : POp :=
    ⟨MarkedSSetOver.mk (MarkedSSet.ofEdges X {e | inertEdge p e}) p, by
      rintro _ (h | ⟨x, rfl⟩)
      · exact h.1
      · exact ⟨(p.app _ x).obj 0, (p.app _ x).obj 0, 𝟙 _, (SSet.const_comp x p).trans
          ((Equiv.eq_symm_apply _).2 (ComposableArrows.ext₁ rfl rfl
            (((p.app _ x).map_id 0).trans (Category.comp_id _).symm))),
          fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩⟩⟩
  letI : EnrichedOrdinaryCategory SSet.{u} POp :=
    { Hom := fun X Y ↦ sharpMapOver X.obj Y.obj
      id := fun X ↦ sharpMapOverId X.obj
      comp := fun X Y Z ↦ sharpMapOverComp X.obj Y.obj Z.obj
      id_comp := fun X Y ↦ e_id_comp SSet.{u} X.obj Y.obj
      comp_id := fun X Y ↦ e_comp_id SSet.{u} X.obj Y.obj
      assoc := fun W X Y Z ↦ e_assoc SSet.{u} W.obj X.obj Y.obj Z.obj
      homEquiv := fun {X Y} ↦
        isPreoperad.fullyFaithfulι.homEquiv.trans (sharpMapOverUnitEquiv X.obj Y.obj)
      homEquiv_id := fun X ↦ sharpMapOverUnitEquiv_id X.obj
      homEquiv_comp := fun f g ↦ sharpMapOverUnitEquiv_comp f.hom g.hom }
  let W : MorphismProperty FinitePointed.{u} := fun _ _ f ↦ inert f
  let Operads : Type (u + 1) :=
    {P : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u} //
      ∃ _ : P.1.Quasicategory, isInfinityOperad P.1 P.2}
  letI (P : Operads) : P.1.1.Quasicategory := P.2.choose
  let nat (P : Operads) : POp := natural P.1.1 P.1.2
  letI : EnrichedCategory SSet.{u} Operads :=
    { Hom := fun P Q ↦ nat P ⟶[SSet.{u}] nat Q
      id := fun P ↦ eId SSet.{u} (nat P)
      comp := fun P Q R ↦ eComp SSet.{u} (nat P) (nat Q) (nat R)
      id_comp := fun P Q ↦ e_id_comp SSet.{u} (nat P) (nat Q)
      comp_id := fun P Q ↦ e_comp_id SSet.{u} (nat P) (nat Q)
      assoc := fun P Q R S ↦ e_assoc SSet.{u} (nat P) (nat Q) (nat R) (nat S) }
  let OpΔ : SmallSimplicialCategory.{u + 1} := simplicialEnrichmentULift.{u, u + 1} Operads
  let Op : SSet.{u + 1} := simplicialNerveFunctor.obj OpΔ
  let L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}
  let inc (P Q : Operads) : (P ⟶[SSet.{u}] Q) ⟶ (ihom P.1.1).obj Q.1.1 :=
    (sharpMapOver (nat P).obj (nat Q).obj).ι ≫ (flatMapOver (nat P).obj (nat Q).obj).ι ≫
      (ihomSubcomplex (nat P).obj.left (nat Q).obj.left).ι
  let U (P : Operads) : SSet.{u} :=
    pullback P.1.2 (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
  let j (P : Operads) : U P ⟶ P.1.1 := pullback.fst _ _
  ∃ _ : W.IsMultiplicative,
    let Triv : SSet.{u} := nerve (WideSubcategory W)
    let incl : Triv ⟶ FinitePointed.nerve.{u} := nerveMap (wideSubcategoryInclusion W)
    ∃ (q : ∀ P : Operads, (U P).Quasicategory)
      (k : ∀ P Q : OpΔ, (P ⟶[SSet.{u + 1}] Q) ⟶
        ((⟨U P, q P⟩ : SmallQuasicategory.{u}) ⟶[SSet.{u + 1}] ⟨U Q, q Q⟩))
      (h₁ : ∀ P, eId SSet.{u + 1} P ≫ k P P = eId SSet.{u + 1} _)
      (h₂ : ∀ P Q R, eComp SSet.{u + 1} P Q R ≫ k P R = (k P Q ⊗ₘ k Q R) ≫
        eComp SSet.{u + 1} _ _ _),
      (∀ P Q : Operads, k P Q ≫ catInfinity.homInclusion ⟨U P, q P⟩ ⟨U Q, q Q⟩ ≫
          (ihom (L.obj (U P))).map (L.map (j Q)) =
        L.map (inc P Q) ≫ simplicialULiftExpComparison.{u, u + 1} P.1.1 Q.1.1 ≫
          (pre (L.map (j P))).app (L.obj Q.1.1)) ∧
      let g : Op ⟶ catInfinity.{u} := simplicialNerveFunctor.map
        (⟨fun P ↦ ⟨U P, q P⟩, k, h₁, h₂⟩ : OpΔ ⟶ catInfinitySimplicial.{u})
      (∃ f : catInfinity.{u} ⟶ Op, IsQuasicategoryLeftAdjoint f g) ∧
      ∀ f : catInfinity.{u} ⟶ Op, IsQuasicategoryLeftAdjoint f g →
        IsFullyFaithful f ∧ ∀ P : Operads,
          (mapHomotopyCategory f).essImage (HomotopyCategory.objEquiv.symm
            ((coherentNerveVertexEquiv OpΔ).symm P)) ↔
            ∃ s : P.1.1 ⟶ Triv, s ≫ incl = P.1.2

end HASpec
