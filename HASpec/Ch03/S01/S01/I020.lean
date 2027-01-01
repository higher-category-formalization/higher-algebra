module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  evalAtVertex fullSubcategory nerveEdge relativeSimplicialUndercategory simplicialRightCone
  simplicialRightConeDiagram simplicialRightConeVertex simplicialUndercategoryProjection
  simplicialUndercategoryRelativeComparison trivialKanFibrations)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 3.1.1.20 (p. 328). For a coCartesian fibration of ∞-operads
compatible with `K`-indexed colimits, an active diagram `p` admits an operadic colimit cone
lifting any prescribed active cone `p₀` on its image whose vertex lies over ⟨1⟩.

As in Corollary 3.1.3.5, compatibility requires colimits in each color fiber and preservation
separately in every input of each operation. A single binary concatenation in the monoidal
envelope tests the operadic colimit condition against all objects. -/
def OperadicColimitLiftPrescribedCone : Prop :=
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
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let isSum {X : SSet.{u}} (r : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    r.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, r.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge r (SSet.yonedaEquiv.symm (e i).edge)
  let induced {X O : SSet.{u}} (p : X ⟶ O) {T T' : O _⦋0⦌} (g : Edge T T')
      (F : fiber p T ⟶ fiber p T') : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p T ∧ ι₁ ≫ H = F ≫ inc p T' ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isTensor {X O : SSet.{u}} (p : X ⟶ O) {N : FinitePointed.{u}}
      {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∃ (F : ∀ i, fiber p T ⟶ fiber p (T' i)) (L : fiber p T ⟶ fiber p U),
      (∀ i, induced p (g i) (F i)) ∧ induced p f L ∧ AreHomotopic (Pi.lift F ≫ G) L
  let admitsColimits (K E : SSet.{u}) : Prop :=
    ∀ d : K ⟶ E, ∃ d' : simplicialRightCone K ⟶ E,
      simplicialRightConeDiagram.app K ≫ d' = d ∧ IsColimitDiagram d'
  let preservesColimits (K : SSet.{u}) {E E' : SSet.{u}} (G : E ⟶ E') : Prop :=
    ∀ d' : simplicialRightCone K ⟶ E, IsColimitDiagram d' → IsColimitDiagram (d' ≫ G)
  let preservesColimitsInEach (K : SSet.{u}) {J : Type u} {E : J → SSet.{u}} {E' : SSet.{u}}
      (G : ∏ᶜ E ⟶ E') : Prop :=
    ∀ (i : J) (s : E i ⟶ ∏ᶜ E), s ≫ Pi.π E i = 𝟙 _ →
      (∀ j, j ≠ i → ∃ c, s ≫ Pi.π E j = SSet.const c) → preservesColimits K (s ≫ G)
  let actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {s | ∀ e : ⦋1⦌ ⟶ n.unop,
        activeEdge p (SSet.yonedaEquiv.symm (X.map e.op s))}
      map f s hs e := by
        have h := hs (e ≫ f.unop)
        rwa [op_comp, Functor.map_comp_apply] at h }
  let actMap {X Y : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}
      (f : X ⟶ Y) (hf : f ≫ q = p) : (actSub p : SSet.{u}) ⟶ (actSub q : SSet.{u}) :=
    Subcomplex.lift ((actSub p).ι ≫ f) (by
      rintro n _ ⟨s, rfl⟩ e
      rcases s.2 e with ⟨M, N, g, hg, hact⟩
      refine ⟨M, N, g, ?_, hact⟩
      have hnat : Y.map e.op (((actSub p).ι ≫ f).app n s) = f.app (op ⦋1⦌) (X.map e.op s.1) :=
        (NatTrans.naturality_apply f e.op s.1).symm
      have hyon : SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) (X.map e.op s.1)) =
          SSet.yonedaEquiv.symm (X.map e.op s.1) ≫ f :=
        SSet.yonedaEquiv.injective (by
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
      rw [hnat, hyon, Category.assoc, hf, hg])
  let ActFin : ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}).Subcomplex :=
    fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}) fun α ↦
      activeEdge (𝟙 FinitePointed.nerve.{u})
        ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) FinitePointed.nerve.{u}).symm
          (HomotopyCategory.objEquiv α))
  let isOplus {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (G : (actSub p : SSet.{u}) ⊗ (actSub p : SSet.{u}) ⟶ (actSub p : SSet.{u})) : Prop :=
    let Env : SSet.{u} :=
      pullback p (ActFin.ι ≫ evalAtVertex (vertex 0) FinitePointed.nerve.{u})
    let qEnv : Env ⟶ FinitePointed.nerve.{u} :=
      pullback.snd _ _ ≫ ActFin.ι ≫ evalAtVertex (vertex 1) FinitePointed.nerve.{u}
    let fib (M : FinitePointed.{u}) : SSet.{u} :=
      pullback qEnv (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
    let ind {M N : FinitePointed.{u}} (f : M ⟶ N) (F : fib M ⟶ fib N) : Prop :=
      ∃ H : fib M ⊗ Δ[1] ⟶ Env,
        ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
        H ≫ qEnv = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
        ∀ c : (fib M) _⦋0⦌, IsCocartesianEdge qEnv (lift (SSet.const c) (𝟙 _) ≫ H)
    let two : FinitePointed.{u} := FinitePointed.obj 2
    ∃ e : fib (FinitePointed.obj 1) ≅ (actSub p : SSet.{u}),
      e.hom ≫ (actSub p).ι = pullback.fst _ _ ≫ pullback.fst _ _ ∧
      ∃ (F : ULift.{u} (Fin 2) → (fib two ⟶ fib (FinitePointed.obj 1)))
        (L : fib two ⟶ fib (FinitePointed.obj 1)),
        (∀ i, ind (ρ two i) (F i)) ∧ ind (β two) L ∧
          AreHomotopic (lift (F ⟨0⟩ ≫ e.hom) (F ⟨1⟩ ≫ e.hom) ≫ G) (L ≫ e.hom)
  let isWeakOperadicColimit {C O : SSet.{u}} {sC : C ⟶ FinitePointed.nerve.{u}}
      {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} (hq : q ≫ r = sC)
      {K : SSet.{u}} (pBar : simplicialRightCone K ⟶ (actSub sC : SSet.{u})) : Prop :=
    let qAct : (actSub sC : SSet.{u}) ⟶ (actSub r : SSet.{u}) := actMap q hq
    let diag : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
    let comp := simplicialUndercategoryRelativeComparison diag pBar qAct
    let Base := relativeSimplicialUndercategory diag pBar qAct
    let BaseOne : Base.Subcomplex := fullSubcategory Base fun b ↦
      sC.app (op ⦋0⦌) ((actSub sC).ι.app (op ⦋0⦌)
        ((pullback.fst _ _ ≫ simplicialUndercategoryProjection (diag ≫ pBar)).app (op ⦋0⦌)
          (HomotopyCategory.objEquiv b))) = one
    trivialKanFibrations (pullback.snd comp BaseOne.ι)
  let isOperadicColimit {C O : SSet.{u}} {sC : C ⟶ FinitePointed.nerve.{u}}
      {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} (hq : q ≫ r = sC)
      {K : SSet.{u}} (pBar : simplicialRightCone K ⟶ (actSub sC : SSet.{u})) : Prop :=
    ∃ G, isOplus sC G ∧ ∀ c : (actSub sC : SSet.{u}) _⦋0⦌,
      isWeakOperadicColimit hq (pBar ≫ lift (𝟙 (actSub sC : SSet.{u})) (SSet.const c) ≫ G)
  ∀ (K O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
    isInfinityOperad O r → isOperadCocartesianFibration r q →
    ((∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = one → admitsColimits K (fiber q X)) ∧
      ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌)
        (T U : O _⦋0⦌) (g : ∀ m, Edge T (T' m)) (f : Edge T U),
        (∀ m, r.app (op ⦋0⦌) (T' m) = one) → r.app (op ⦋0⦌) U = one →
        isSum r T' T g → r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) →
        ∀ G, isTensor q g f G → preservesColimitsInEach K G) →
    let qAct : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u}) := actMap q rfl
    ∀ (p : K ⟶ (actSub (q ≫ r) : SSet.{u}))
      (p₀ : simplicialRightCone K ⟶ (actSub r : SSet.{u})),
      simplicialRightConeDiagram.app K ≫ p₀ = p ≫ qAct →
      r.app (op ⦋0⦌) (p₀.app (op ⦋0⦌) (simplicialRightConeVertex K)).val = one →
      ∃ pBar : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u}),
        simplicialRightConeDiagram.app K ≫ pBar = p ∧ pBar ≫ qAct = p₀ ∧
        isOperadicColimit (rfl : q ≫ r = q ≫ r) pBar

end HASpec
