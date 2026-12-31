module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration fullSubcategory
  nerveEdge overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse cylinderMappingFiber
  cylinderMappingFiberHomEquiv leftCylinderEndpoint rightMappingSpace rightMappingSpacePostcompose
  rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.2.6.11 (September 2017, p. 230).

Let `p : C ⟶ O` be a coCartesian fibration of ∞-operads and `q : D ⟶ O` a fibration of ∞-operads,
and let `(qE : E ⟶ O, α : E ×_O C ⟶ C ×_O D)` exhibit `E` as `Fun^O(C, D)⊗`, a norm of
`C ×_O D` along `p` (Construction 2.2.6.7). Let `{X_i}` be a finite collection of objects of `O`
over `⟨1⟩` with sum `X = ⊕ X_i` witnessed by inert edges `gX i : X ⟶ X_i`, let `Y` lie over `⟨1⟩`,
and let `φ : Δ[1] ⟶ O` be an active edge from `X` to `Y` over `β : ⟨n⟩ ⟶ ⟨1⟩`.

Given functors `F_i : C_{X_i} ⟶ D_{X_i}` and `G : C_Y ⟶ D_Y`, let `vF ∈ E_X` represent `{F_i}` via
inert edges `eF i` over `gX i` to vertices `vFi i ∈ E_{X_i}` corresponding to `F_i`, and let
`vG ∈ E_Y` correspond to `G`. Let `eC : ∏ C_{X_i} ⟶ C_X` be a homotopy inverse to the tautological
equivalence `C_X ⟶ ∏ C_{X_i}`, let `M : Δ[1] ⊗ ∏ C_{X_i} ⟶ C` be a `p`-coCartesian homotopy over
`φ` from `eC` to a tensor product functor `T : ∏ C_{X_i} ⟶ C_Y`, and let `F̃ : ∏ C_{X_i} ⟶ D_X`
represent the composite `∏ C_{X_i} → ∏ D_{X_i} ≃ D_X`.

The space `Mul^φ_E({F_i}, G)` is identified with the iterated fiber product
`fibFG = {vF} ×_{E_X} Fun_O(Δ[1], E) ×_{E_Y} {vG}`. Composing with `α` along `M` yields a canonical
map `ψ` from `fibFG` to `Map_{Fun(∏ C_{X_i}, Δ[1] ×_O D)}(eC ≫ F_E, G_E ∘ T)` which is a homotopy
equivalence; moreover `eC ≫ F_E` is homotopic to `F̃` and `G_E ∘ T` is homotopic to `G ∘ T` in
`Fun(∏ C_{X_i}, Δ[1] ×_O D)`, giving a homotopy equivalence
`fibFG ≃ Map_{Fun(∏ C_{X_i}, Δ[1] ×_O D)}(F̃, G ∘ T)`. -/
def dayConvolutionMultimorphismSpace : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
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
    let oneC : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let twoC : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let threeC : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    oneC ∧ twoC ∧ threeC
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (Fun α p).Subcomplex :=
    fullSubcategory (Fun α p) fun F ↦
      isOperadMap (α ≫ r) (p ≫ r) (map (HomotopyCategory.objEquiv F))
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
  let compFun {O C Ct Ot O' : SSet.{u}} (p : C ⟶ O) (qC : Ct ⟶ C) (qO : Ot ⟶ O)
      (α : pullback qO p ⟶ Ct) (hα : α ≫ qC = pullback.snd qO p) (f : O' ⟶ O) :
      Fun f qO ⟶ Fun (pullback.snd f p) qC :=
    let ev := overMappingSpaceHomEquiv (Over.mk f) (Over.mk qO) (Fun f qO) (𝟙 _)
    let toPb : pullback f p ⊗ Fun f qO ⟶ pullback qO p :=
      pullback.lift ((pullback.fst f p ▷ Fun f qO) ≫ ev.val)
        (fst (pullback f p) (Fun f qO) ≫ pullback.snd f p) (by
          have hev : ev.val ≫ qO = fst O' (Fun f qO) ≫ f := ev.property
          rw [Category.assoc, hev, ← Category.assoc,
            CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, Category.assoc,
            pullback.condition])
    (overMappingSpaceHomEquiv (Over.mk (pullback.snd f p)) (Over.mk qC) (Fun f qO)).symm
      ⟨toPb ≫ α, by
        dsimp only [Over.mk_left, Over.mk_hom]
        rw [Category.assoc, hα, pullback.lift_snd]⟩
  let isNorm {O C Ct Ot : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O) (qC : Ct ⟶ C)
      (qO : Ot ⟶ O) (α : pullback qO p ⟶ Ct) : Prop :=
    ∃ hα : α ≫ qC = pullback.snd qO p,
      isOperadMap (pullback.snd qO p ≫ p ≫ r) (qC ≫ p ≫ r) α ∧
      ∀ (O' : SSet.{u}) [O'.Quasicategory] (f : O' ⟶ O),
        isInfinityOperad O' (f ≫ r) → isOperadMap (f ≫ r) r f →
        ∃ Φ : (AlgOver r f qO : SSet.{u}) ⟶ (AlgOver (p ≫ r) (pullback.snd f p) qC : SSet.{u}),
          Φ ≫ (AlgOver (p ≫ r) (pullback.snd f p) qC).ι =
            (AlgOver r f qO).ι ≫ compFun p qC qO α hα f ∧
          categoricalEquivalences Φ
  ∀ (O C D E : SSet.{u}) [O.Quasicategory] [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O) (q : D ⟶ O) (qE : E ⟶ O)
    (α : pullback qE p ⟶ pullback p q),
    isInfinityOperad O r → isOperadCocartesianFibration r p →
    isInfinityOperad D (q ≫ r) → isOperadFibration (q ≫ r) r q →
    isInfinityOperad E (qE ≫ r) → isOperadFibration (qE ≫ r) r qE →
    isNorm r p (pullback.fst p q) qE α →
      ∀ (hα : α ≫ pullback.fst p q = pullback.snd qE p)
        (N : FinitePointed.{u}) (Xi : ULift.{u} (Fin N.arity) → O _⦋0⦌)
        (φ : (Δ[1] : SSet.{u}) ⟶ O),
        let X : O _⦋0⦌ := φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
        let Y : O _⦋0⦌ := φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
        (∀ i, r.app (op ⦋0⦌) (Xi i) = one) →
        φ ≫ r = nerveEdge (β N) →
        ∀ gX : ∀ i, Edge X (Xi i), isSum r Xi X gX →
          let CX : SSet.{u} := fiber p X
          let CXi (i : ULift.{u} (Fin N.arity)) : SSet.{u} := fiber p (Xi i)
          let CY : SSet.{u} := fiber p Y
          let prodC : SSet.{u} := ∏ᶜ CXi
          let DX : SSet.{u} := fiber q X
          let DXi (i : ULift.{u} (Fin N.arity)) : SSet.{u} := fiber q (Xi i)
          let DY : SSet.{u} := fiber q Y
          let EX : SSet.{u} := fiber qE X
          let EXi (i : ULift.{u} (Fin N.arity)) : SSet.{u} := fiber qE (Xi i)
          let EY : SSet.{u} := fiber qE Y
          let evalD (Z : O _⦋0⦌) (v : (fiber qE Z) _⦋0⦌) : fiber p Z ⟶ fiber q Z :=
            let toPbZ : fiber p Z ⟶ pullback qE p :=
              pullback.lift (SSet.const ((inc qE Z).app (op ⦋0⦌) v)) (inc p Z) (by
                have hqv : qE.app (op ⦋0⦌) ((inc qE Z).app (op ⦋0⦌) v) = Z := by
                  have h := ConcreteCategory.congr_hom
                    (congr_app (pullback.condition (f := qE)
                      (g := (SSet.const Z : (Δ[0] : SSet.{u}) ⟶ O))) (op ⦋0⦌)) v
                  simpa [inc, SSet.const_app] using h
                dsimp only [inc]
                rw [SSet.const_comp, hqv, pullback.condition, SSet.comp_const])
            pullback.lift (toPbZ ≫ α ≫ pullback.snd p q) (pullback.snd p _) (by
              dsimp only [toPbZ, inc]
              rw [Category.assoc, Category.assoc, ← pullback.condition (f := p) (g := q),
                ← Category.assoc α, hα, ← Category.assoc, pullback.lift_snd, pullback.condition])
          ∀ (Fi : ∀ i, CXi i ⟶ DXi i) (G : CY ⟶ DY)
            (vFi : ∀ i, (EXi i) _⦋0⦌) (vG : EY _⦋0⦌) (vF : EX _⦋0⦌)
            (eF : ∀ i, Edge ((inc qE X).app (op ⦋0⦌) vF) ((inc qE (Xi i)).app (op ⦋0⦌) (vFi i)))
            (FC : ∀ i, CX ⟶ CXi i) (eC : prodC ⟶ CX) (T : prodC ⟶ CY)
            (M : (Δ[1] : SSet.{u}) ⊗ prodC ⟶ C)
            (RD : ∀ i, DX ⟶ DXi i) (Ftilde : prodC ⟶ DX),
            (∀ i, AreHomotopic (evalD (Xi i) (vFi i)) (Fi i)) →
            AreHomotopic (evalD Y vG) G →
            (∀ i, qE.app (op ⦋1⦌) (eF i).edge = (gX i).edge ∧
              IsCocartesianEdge (qE ≫ r) (SSet.yonedaEquiv.symm (eF i).edge)) →
            (∀ i, induced p (gX i) (FC i)) →
            AreHomotopic (eC ≫ Pi.lift FC) (𝟙 prodC) →
            leftCylinderEndpoint 0 prodC ≫ M = eC ≫ inc p X →
            leftCylinderEndpoint 1 prodC ≫ M = T ≫ inc p Y →
            ∀ hMp : M ≫ p = fst (Δ[1] : SSet.{u}) prodC ≫ φ,
            (∀ c : prodC _⦋0⦌, IsCocartesianEdge p (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const c) ≫ M)) →
            (∀ i, induced q (gX i) (RD i)) →
            AreHomotopic (Ftilde ≫ Pi.lift RD) (Pi.lift fun i ↦ Pi.π CXi i ≫ Fi i) →
              let Dφ : SSet.{u} := pullback φ q
              let incD0 : DX ⟶ Dφ :=
                pullback.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (inc q X) (by
                  rw [SSet.const_comp, pullback.condition, SSet.comp_const])
              let incD1 : DY ⟶ Dφ :=
                pullback.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (inc q Y) (by
                  rw [SSet.const_comp, pullback.condition, SSet.comp_const])
              let FCD : SSet.{u} := (ihom prodC).obj Dφ
              let evFun := overMappingSpaceHomEquiv (Over.mk φ) (Over.mk qE) (Fun φ qE) (𝟙 _)
              let ev0 : Fun φ qE ⟶ EX :=
                pullback.lift (leftCylinderEndpoint 0 (Fun φ qE) ≫ evFun.val)
                  (stdSimplex.isTerminalObj₀.from _) (by
                    have hev : evFun.val ≫ qE = fst (Δ[1] : SSet.{u}) (Fun φ qE) ≫ φ :=
                      evFun.property
                    rw [Category.assoc, hev, ← Category.assoc, leftCylinderEndpoint,
                      CartesianMonoidalCategory.lift_fst, SSet.const_comp]
                    exact (SSet.comp_const _ _).symm)
              let ev1 : Fun φ qE ⟶ EY :=
                pullback.lift (leftCylinderEndpoint 1 (Fun φ qE) ≫ evFun.val)
                  (stdSimplex.isTerminalObj₀.from _) (by
                    have hev : evFun.val ≫ qE = fst (Δ[1] : SSet.{u}) (Fun φ qE) ≫ φ :=
                      evFun.property
                    rw [Category.assoc, hev, ← Category.assoc, leftCylinderEndpoint,
                      CartesianMonoidalCategory.lift_fst, SSet.const_comp]
                    exact (SSet.comp_const _ _).symm)
              let fibFG : SSet.{u} :=
                pullback (lift ev0 ev1) (SSet.const (Y := EX ⊗ EY) (vF, vG) : (Δ[0] : SSet.{u}) ⟶ _)
              let fibToFun : fibFG ⟶ Fun φ qE := pullback.fst _ _
              let toPbM : prodC ⊗ ((Δ[1] : SSet.{u}) ⊗ fibFG) ⟶ pullback qE p :=
                pullback.lift
                  (snd prodC ((Δ[1] : SSet.{u}) ⊗ fibFG) ≫ ((Δ[1] : SSet.{u}) ◁ fibToFun) ≫ evFun.val)
                  (lift (snd prodC ((Δ[1] : SSet.{u}) ⊗ fibFG) ≫ fst (Δ[1] : SSet.{u}) fibFG)
                    (fst prodC ((Δ[1] : SSet.{u}) ⊗ fibFG)) ≫ M) (by
                      have hev : evFun.val ≫ qE = fst (Δ[1] : SSet.{u}) (Fun φ qE) ≫ φ :=
                        evFun.property
                      rw [Category.assoc, Category.assoc, hev, ← Category.assoc _ (fst _ _),
                        CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc, hMp,
                        ← Category.assoc, CartesianMonoidalCategory.lift_fst_assoc])
              let toDφ : prodC ⊗ ((Δ[1] : SSet.{u}) ⊗ fibFG) ⟶ Dφ :=
                pullback.lift
                  (snd prodC ((Δ[1] : SSet.{u}) ⊗ fibFG) ≫ fst (Δ[1] : SSet.{u}) fibFG)
                  (toPbM ≫ α ≫ pullback.snd p q) (by
                    dsimp only [toPbM]
                    rw [Category.assoc, Category.assoc, Category.assoc,
                      ← pullback.condition (f := p) (g := q), ← Category.assoc α, hα,
                      ← Category.assoc (pullback.lift _ _ _), pullback.lift_snd, Category.assoc,
                      hMp, ← Category.assoc, CartesianMonoidalCategory.lift_fst_assoc])
              let vF0 : FCD _⦋0⦌ := SSet.functionSpaceVertexEquiv prodC Dφ (eC ≫ evalD X vF ≫ incD0)
              let vG0 : FCD _⦋0⦌ := SSet.functionSpaceVertexEquiv prodC Dφ (T ≫ evalD Y vG ≫ incD1)
              let vFtilde : FCD _⦋0⦌ := SSet.functionSpaceVertexEquiv prodC Dφ (Ftilde ≫ incD0)
              let vGT : FCD _⦋0⦌ := SSet.functionSpaceVertexEquiv prodC Dφ (T ≫ G ≫ incD1)
              (∃ ψ : fibFG ⟶ cylinderMappingFiber vF0 vG0,
                (cylinderMappingFiberHomEquiv vF0 vG0 ψ).val = curry toDφ ∧
                HasSimplicialHomotopyInverse ψ) ∧
              AreHomotopic (eC ≫ evalD X vF ≫ incD0) (Ftilde ≫ incD0) ∧
              AreHomotopic (T ≫ evalD Y vG ≫ incD1) (T ≫ G ≫ incD1) ∧
              ∃ χ : fibFG ⟶ cylinderMappingFiber vFtilde vGT, HasSimplicialHomotopyInverse χ

end HASpec
