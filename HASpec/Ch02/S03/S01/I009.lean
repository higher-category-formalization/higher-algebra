module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.WeakContractibility
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory HigherAlgebra HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsLocalizationEndofunctor IsQuasicategoryLeftAdjoint
  IsQuillenAdjunction IsSimplicialModelCategory MarkedSSet MarkedSSetOver bifibrantRightNerveMap
  bifibrantSimplicialCategory coherentNerveVertexEquiv enrichedUnderlying essentialImageProperty
  nerveEdge nerveProdComparison
  simplicialGeometricWeakEquivalences simplicialNerveFunctor)
open HigherToposTheory.MarkedSSet (sharpMapOver sharpMapOverComp sharpMapOverId
  sharpMapOverUnitEquiv sharpMapOverUnitEquiv_comp sharpMapOverUnitEquiv_id)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsWeaklyContractible
  rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.3.1.9, p. 246. An ∞-operad is unital exactly when it
lies in the essential image of the localization of 2.3.1.8.

Fix the derived endofunctor U before choosing the test operad. Its right adjoint is the
coherent nerve of the enriched right Quillen adjoint on the bifibrant preoperads.
The proof of the localization property uses the corrected arity-one maps in 2.3.1.7
(Hub erratum #4442).

As in 2.3.1.1 and 2.3.1.3, test the space of nullary operations at every empty sum and
every output color. On the other side use the actual vertex of the naturally marked
operad. Essential image means membership up to isomorphism in the homotopy category. -/
def unitalOperadEssentialImage : Prop :=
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
  let isC {X Y : POp} (f : X ⟶ Y) : Prop := Mono f.hom.left.hom
  let isW {X Y : POp} (f : X ⟶ Y) : Prop :=
    ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}), isInfinityOperad O p →
      simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} f (natural O p))
  let nullary : FinitePointed.obj.{u} 0 ⟶ FinitePointed.obj 1 :=
    ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let unital (X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    ∀ (x y : X _⦋0⦌), p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsWeaklyContractible (mapOver x y nullary : SSet.{u})
  let W : MorphismProperty FinitePointed.{u} := fun M N f ↦
    ∀ (i : ULift.{u} (Fin N.arity)) (x y : Option (ULift.{u} (Fin M.arity))),
      f.toFun x = some i → f.toFun y = some i → x = y
  let pair {m n : ℕ} (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)) :
      ULift.{u} (Fin (m * n)) := ⟨finProdFinEquiv (i.down, j.down)⟩
  ∀ _ : W.IsMultiplicative,
    let E₀ : SSet.{u} := nerve (WideSubcategory W)
    let incl : E₀ ⟶ FinitePointed.nerve.{u} := nerveMap (wideSubcategoryInclusion W)
    isInfinityOperad E₀ incl →
    ∀ (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
      (h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity)),
      (∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
        (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity)),
        let k := eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom (h M' N')
        k.toFun (some (pair i j)) =
          ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map (pair a))) →
      let smash := nerveProdComparison _ _ ≫ nerveMap F
      let E := natural E₀ incl
      let tensor (X : POp) := MarkedSSetOver.mk (X.obj.left ⊗ E.obj.left)
        ((X.obj.hom.hom ⊗ₘ E.obj.hom.hom) ≫ smash)
      ∀ M : ModelCategory POp, letI := M
        (∀ ⦃X Y : POp⦄ (f : X ⟶ Y), Cofibration f ↔ isC f) →
        (∀ ⦃X Y : POp⦄ (f : X ⟶ Y), WeakEquivalence f ↔ isW f) →
        IsSimplicialModelCategory.{u} POp →
        let B := bifibrantSimplicialCategory.{u, u+1, u, u+1} POp
        let Op := simplicialNerveFunctor.obj B
        Op.Quasicategory →
        ∀ (cof : ∀ X : POp, IsCofibrant X)
          (L : POp ⥤ POp) (G : EnrichedFunctor SSet.{u} POp POp)
          (adj : L ⊣ enrichedUnderlying G) (q : IsQuillenAdjunction adj),
          (∃ e : ∀ X, (L.obj X).obj ≅ tensor X,
            ∀ ⦃X Y : POp⦄ (f : X ⟶ Y), (L.map f).hom.left ≫ (e Y).hom.left =
              (e X).hom.left ≫ (f.hom.left ⊗ₘ 𝟙 E.obj.left)) →
          (∀ X Y : POp, IsIso (G.map (L.obj X) Y ≫
            eHomWhiskerRight SSet.{u} (adj.unit.app X) (G.obj Y))) →
          let V : Op ⟶ Op := bifibrantRightNerveMap q cof
          ∀ U : Op ⟶ Op, IsQuasicategoryLeftAdjoint U V → IsLocalizationEndofunctor U →
            ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
              isInfinityOperad X p →
              ∃ b : IsCofibrant (natural X p) ∧ IsFibrant (natural X p),
                let x := (coherentNerveVertexEquiv B).symm ⟨⟨natural X p, b⟩⟩
                unital X p ↔ essentialImageProperty U (HomotopyCategory.mk x)

end HASpec
