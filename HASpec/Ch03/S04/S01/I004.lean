module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.HomotopyPullback
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.JoyalModelCategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge IsHomotopyPullback comp_evalAtVertex evalAtVertex
  fullSubcategory joyalModelCategory nerveEdge overMappingSpace overMappingSpaceHomEquiv
  overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsPointed
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 3.4.1.4 (p. 401). Let `r : O ⟶ N(Fin∗)` be a coherent ∞-operad,
let `q : C ⟶ O` be a fibration of ∞-operads, and let `A ∈ Alg_{/O}(C)`. Let `Mod_A^O(C)^⊗` be the
∞-operad of `A`-module objects (Definition 3.3.3.8), with forgetful functor `δ_A : Mod_A^O(C)^⊗ ⟶ C^⊗`
over `O^⊗`.

Then `δ_A` induces a Joyal homotopy pullback square of ∞-categories:
```
Mod_O(Mod_A^O(C))^⊗      ⟶   Mod_O(C)^⊗
         ↓                        ↓
Alg_{/O}(Mod_A^O(C)) × O^⊗ ⟶ Alg_{/O}(C) × O^⊗
``` -/
def iteratedOperadicModulesPullback : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let semiInert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∀ x y : Option (ULift.{u} (Fin M.arity)),
      f.toFun x = some i → f.toFun y = some i → x = y
  let isNull {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ x : Option (ULift.{u} (Fin M.arity)), f.toFun x = none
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
  let semiInertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ semiInert f) ∧
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 2 ≫ σ = e →
        inertEdge p (stdSimplex.δ 0 ≫ σ) →
        (∃ (M N : FinitePointed.{u}) (g : M ⟶ N), (stdSimplex.δ 1 ≫ σ) ≫ p = nerveEdge g ∧
          inert g) → inertEdge p (stdSimplex.δ 1 ≫ σ)
  let nullEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ isNull f
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let isFlatFibration {X S : SSet.{u}} (f : X ⟶ S) : Prop :=
    IsCategoricalFibration f ∧
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ S,
      categoricalEquivalences
        (pullback.map ((horn 2 1).ι ≫ σ) f σ f (horn 2 1).ι (𝟙 X) (𝟙 S)
          (by simp) (by simp))
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
    let s : C ⟶ FinitePointed.nerve.{u} := q ≫ r
    let v0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v1 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    let ArrO : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj O
    let KO : ArrO.Subcomplex :=
      fullSubcategory ArrO fun v ↦
        semiInertEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v))
    let K0O : (KO : SSet.{u}).Subcomplex :=
      fullSubcategory (KO : SSet.{u}) fun v ↦
        nullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (HomotopyCategory.objEquiv v).1)
    let e₀ : (KO : SSet.{u}) ⟶ O := KO.ι ≫ evalAtVertex v0 O
    let e₁ : (KO : SSet.{u}) ⟶ O := KO.ι ≫ evalAtVertex v1 O
    let e0Null : (K0O : SSet.{u}) ⟶ O := K0O.ι ≫ e₀
    let e1Null : (K0O : SSet.{u}) ⟶ O := K0O.ι ≫ e₁
    let O₁ : SSet.{u} :=
      pullback r (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
    let isCoherent : Prop := IsPointed O ∧ KanComplex O₁ ∧ isFlatFibration e₀
    let isPushforward {D : SSet.{u}} (qD : D ⟶ O) (K : SSet.{u}) (a₀ a₁ : K ⟶ O)
        (P : SSet.{u}) (π : P ⟶ O) (ev : pullback π a₀ ⟶ D)
        (hev : ev ≫ qD = pullback.snd π a₀ ≫ a₁) : Prop :=
      ∀ (Y : SSet.{u}) (f : Y ⟶ O),
        Function.Bijective
          (fun g : { g : Y ⟶ P // g ≫ π = f } ↦
            (⟨pullback.map f a₀ π a₀ g.1 (𝟙 K) (𝟙 O) (by simpa using g.2.symm) (by simp) ≫ ev, by
                rw [Category.assoc, hev, ← Category.assoc, pullback.lift_snd,
                  Category.comp_id]⟩ :
              { F : pullback f a₀ ⟶ D // F ≫ qD = pullback.snd f a₀ ≫ a₁ }))
    let fiberPreservesInert {D : SSet.{u}} (qD : D ⟶ O) (K : SSet.{u}) (a₀ a₁ : K ⟶ O)
        (P : SSet.{u}) (π : P ⟶ O) (ev : pullback π a₀ ⟶ D) (v : P _⦋0⦌) : Prop :=
      let vx : (Δ[0] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm v
      let fibMap : pullback (vx ≫ π) a₀ ⟶ pullback π a₀ :=
        pullback.map (vx ≫ π) a₀ π a₀ vx (𝟙 K) (𝟙 O) (by simp) (by simp)
      ∀ e : (Δ[1] : SSet.{u}) ⟶ pullback (vx ≫ π) a₀,
        inertEdge r (e ≫ pullback.snd _ _ ≫ a₀) →
        inertEdge r (e ≫ pullback.snd _ _ ≫ a₁) →
        inertEdge (qD ≫ r) (e ≫ fibMap ≫ ev)
    let FunOver : SSet.{u} := overMappingSpace (Over.mk (𝟙 O)) (Over.mk q)
    let mapOver (F : FunOver _⦋0⦌) : O ⟶ C :=
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk q) F).left
    let Alg : FunOver.Subcomplex :=
      fullSubcategory FunOver fun F ↦ isOperadMap r s (mapOver (HomotopyCategory.objEquiv F))
    let evAlg : O ⊗ (Alg : SSet.{u}) ⟶ C :=
      (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) (Alg : SSet.{u}) Alg.ι).val
    isInfinityOperad O r → isCoherent → isInfinityOperad C s → isOperadFibration s r q →
      ∀ (MMod : SSet.{u}) (πM : MMod ⟶ O) (evM : pullback πM e₀ ⟶ C)
        (hevM : evM ≫ q = pullback.snd πM e₀ ≫ e₁),
        isPushforward q (KO : SSet.{u}) e₀ e₁ MMod πM evM hevM →
        ∀ (AAlg : SSet.{u}) (πA : AAlg ⟶ O) (evA : pullback πA e0Null ⟶ C)
          (hevA : evA ≫ q = pullback.snd πA e0Null ≫ e1Null),
          isPushforward q (K0O : SSet.{u}) e0Null e1Null AAlg πA evA hevA →
          let ModTilde : MMod.Subcomplex :=
            fullSubcategory MMod fun v ↦
              fiberPreservesInert q (KO : SSet.{u}) e₀ e₁ MMod πM evM (HomotopyCategory.objEquiv v)
          let pAlg : AAlg.Subcomplex :=
            fullSubcategory AAlg fun v ↦
              fiberPreservesInert q (K0O : SSet.{u}) e0Null e1Null AAlg πA evA
                (HomotopyCategory.objEquiv v)
          ∀ (θ : (ModTilde : SSet.{u}) ⟶ (pAlg : SSet.{u}))
            (hθπ : θ ≫ pAlg.ι ≫ πA = ModTilde.ι ≫ πM),
            pullback.map (ModTilde.ι ≫ πM) e0Null πA e0Null (θ ≫ pAlg.ι) (𝟙 _) (𝟙 O)
                (by simpa [Category.assoc] using hθπ.symm) (by simp) ≫ evA =
              pullback.map (ModTilde.ι ≫ πM) e0Null πM e₀ ModTilde.ι K0O.ι (𝟙 O)
                (by simp) (by simp [e0Null]) ≫ evM →
            ∀ (φAlg : (Alg : SSet.{u}) ⊗ O ⟶ (pAlg : SSet.{u}))
              (hφπ : φAlg ≫ pAlg.ι ≫ πA = snd (Alg : SSet.{u}) O),
              pullback.map (snd (Alg : SSet.{u}) O) e0Null πA e0Null (φAlg ≫ pAlg.ι) (𝟙 _) (𝟙 O)
                  (by simpa [Category.assoc] using hφπ.symm) (by simp) ≫ evA =
                lift (pullback.snd _ _ ≫ e1Null) (pullback.fst _ _ ≫ fst (Alg : SSet.{u}) O) ≫
                  evAlg →
              ∀ (diagO : O ⟶ (KO : SSet.{u}))
                (hdiag : diagO ≫ KO.ι = curry (snd (Δ[1] : SSet.{u}) O)),
                let hdiag0 : diagO ≫ e₀ = 𝟙 O := by
                  change diagO ≫ KO.ι ≫ evalAtVertex v0 O = 𝟙 O
                  rw [← Category.assoc, hdiag, comp_evalAtVertex, uncurry_curry]
                  simp
                let hdiag1 : diagO ≫ e₁ = 𝟙 O := by
                  change diagO ≫ KO.ι ≫ evalAtVertex v1 O = 𝟙 O
                  rw [← Category.assoc, hdiag, comp_evalAtVertex, uncurry_curry]
                  simp
                let δMMod : MMod ⟶ C :=
                  pullback.lift (𝟙 MMod) (πM ≫ diagO) (by simp [Category.assoc, hdiag0]) ≫ evM
                let ModOC : SSet.{u} := pullback θ φAlg
                let ψ : ModOC ⟶ (Alg : SSet.{u}) ⊗ O := pullback.snd θ φAlg
                let δ : ModOC ⟶ C := pullback.fst θ φAlg ≫ ModTilde.ι ≫ δMMod
                let hδq : δ ≫ q = ψ ≫ snd (Alg : SSet.{u}) O := by
                  calc δ ≫ q
                      = pullback.fst θ φAlg ≫ ModTilde.ι ≫
                          pullback.lift (𝟙 MMod) (πM ≫ diagO)
                            (by simp [Category.assoc, hdiag0]) ≫ (evM ≫ q) := by
                        simp [δ, δMMod, Category.assoc]
                    _ = pullback.fst θ φAlg ≫ ModTilde.ι ≫ πM := by
                        rw [hevM, ← Category.assoc, pullback.lift_snd_assoc, Category.assoc,
                          Category.assoc, hdiag1, Category.comp_id]
                    _ = pullback.fst θ φAlg ≫ θ ≫ pAlg.ι ≫ πA := by rw [← hθπ]
                    _ = pullback.snd θ φAlg ≫ φAlg ≫ pAlg.ι ≫ πA := by
                        rw [← Category.assoc, pullback.condition, Category.assoc]
                    _ = ψ ≫ snd (Alg : SSet.{u}) O := by rw [hφπ]
                ∀ A : (Alg : SSet.{u}) _⦋0⦌,
                  let ModA : SSet.{u} :=
                    pullback (ψ ≫ fst (Alg : SSet.{u}) O)
                      (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (Alg : SSet.{u}))
                  let qA : ModA ⟶ O := pullback.fst _ _ ≫ ψ ≫ snd (Alg : SSet.{u}) O
                  let δA : ModA ⟶ C := pullback.fst _ _ ≫ δ
                  let FunOverA : SSet.{u} := overMappingSpace (Over.mk (𝟙 O)) (Over.mk qA)
                  let mapOverA (F : FunOverA _⦋0⦌) : O ⟶ ModA :=
                    (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk qA) F).left
                  let AlgModA : FunOverA.Subcomplex :=
                    fullSubcategory FunOverA fun F ↦
                      isOperadMap r (qA ≫ r) (mapOverA (HomotopyCategory.objEquiv F))
                  let evAlgA : O ⊗ (AlgModA : SSet.{u}) ⟶ ModA :=
                    (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk qA)
                      (AlgModA : SSet.{u}) AlgModA.ι).val
                  ∀ (MModA : SSet.{u}) (πMA : MModA ⟶ O) (evMA : pullback πMA e₀ ⟶ ModA)
                    (hevMA : evMA ≫ qA = pullback.snd πMA e₀ ≫ e₁),
                    isPushforward qA (KO : SSet.{u}) e₀ e₁ MModA πMA evMA hevMA →
                    ∀ (AAlgA : SSet.{u}) (πAA : AAlgA ⟶ O) (evAA : pullback πAA e0Null ⟶ ModA)
                      (hevAA : evAA ≫ qA = pullback.snd πAA e0Null ≫ e1Null),
                      isPushforward qA (K0O : SSet.{u}) e0Null e1Null AAlgA πAA evAA hevAA →
                      let ModTildeA : MModA.Subcomplex :=
                        fullSubcategory MModA fun v ↦
                          fiberPreservesInert qA (KO : SSet.{u}) e₀ e₁ MModA πMA evMA
                            (HomotopyCategory.objEquiv v)
                      let pAlgA : AAlgA.Subcomplex :=
                        fullSubcategory AAlgA fun v ↦
                          fiberPreservesInert qA (K0O : SSet.{u}) e0Null e1Null AAlgA πAA evAA
                            (HomotopyCategory.objEquiv v)
                      ∀ (θA : (ModTildeA : SSet.{u}) ⟶ (pAlgA : SSet.{u}))
                        (hθAπ : θA ≫ pAlgA.ι ≫ πAA = ModTildeA.ι ≫ πMA),
                        pullback.map (ModTildeA.ι ≫ πMA) e0Null πAA e0Null (θA ≫ pAlgA.ι) (𝟙 _)
                            (𝟙 O) (by simpa [Category.assoc] using hθAπ.symm) (by simp) ≫ evAA =
                          pullback.map (ModTildeA.ι ≫ πMA) e0Null πMA e₀ ModTildeA.ι K0O.ι (𝟙 O)
                            (by simp) (by simp [e0Null]) ≫ evMA →
                        ∀ (φAlgA : (AlgModA : SSet.{u}) ⊗ O ⟶ (pAlgA : SSet.{u}))
                          (hφAπ : φAlgA ≫ pAlgA.ι ≫ πAA = snd (AlgModA : SSet.{u}) O),
                          pullback.map (snd (AlgModA : SSet.{u}) O) e0Null πAA e0Null
                              (φAlgA ≫ pAlgA.ι) (𝟙 _) (𝟙 O)
                              (by simpa [Category.assoc] using hφAπ.symm) (by simp) ≫ evAA =
                            lift (pullback.snd _ _ ≫ e1Null)
                              (pullback.fst _ _ ≫ fst (AlgModA : SSet.{u}) O) ≫ evAlgA →
                          let ModModA : SSet.{u} := pullback θA φAlgA
                          let ψModA : ModModA ⟶ (AlgModA : SSet.{u}) ⊗ O := pullback.snd θA φAlgA
                          ∃ (fAlg : (AlgModA : SSet.{u}) ⟶ (Alg : SSet.{u}))
                            (fMod : ModModA ⟶ ModOC)
                            (hsq : fMod ≫ ψ = ψModA ≫ (fAlg ⊗ₘ 𝟙 O)),
                            (O ◁ fAlg) ≫ evAlg = evAlgA ≫ δA ∧
                            (pullback.map (ψModA ≫ snd (AlgModA : SSet.{u}) O) e₀ πM e₀
                                (fMod ≫ pullback.fst θ φAlg ≫ ModTilde.ι) (𝟙 _) (𝟙 O)
                                (by
                                  rw [Category.comp_id]
                                  symm
                                  rw [Category.assoc, Category.assoc, ← hθπ, pullback.condition_assoc,
                                    hφπ, ← Category.assoc, hsq, Category.assoc]
                                  simp) (by simp) ≫ evM =
                              pullback.map (ψModA ≫ snd (AlgModA : SSet.{u}) O) e₀ πMA e₀
                                (pullback.fst θA φAlgA ≫ ModTildeA.ι) (𝟙 _) (𝟙 O)
                                (by
                                  rw [Category.comp_id]
                                  symm
                                  rw [Category.assoc, ← hθAπ, ← Category.assoc, pullback.condition,
                                    Category.assoc, hφAπ]) (by simp) ≫ evMA ≫ δA) ∧
                            let := joyalModelCategory.{u}
                            IsHomotopyPullback (CommSq.mk hsq)

end HASpec
