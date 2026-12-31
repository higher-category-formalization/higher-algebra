module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge comp_evalAtVertex edgeSource evalAtVertex
  fullSubcategory intervalMax nerveEdge overMappingSpace overMappingSpaceHomEquiv
  overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsPointed
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 3.4.1.7 (p. 402). Let `r : O ⟶ N(Fin∗)` be a coherent ∞-operad, let
`q : C ⟶ O` be a fibration of ∞-operads, and let `A ∈ Alg_{/O}(C)` be an `O`-algebra object of `C`.

Then the categorical equivalence `θ : Alg_{/O}(Mod_O(C)) ⟶ Fun(Δ¹, Alg_{/O}(C))` of Corollary
3.4.1.5 restricts to a categorical equivalence
`θ_A : Alg_{/O}(Mod_A^O(C)) ⟶ Alg_{/O}(C)_{A/}`,
where `Alg_{/O}(C)_{A/}` is realized (as in the proof of Corollary 3.4.1.7) as the fiber of
`ev₀ : Fun(Δ¹, Alg_{/O}(C)) ⟶ Alg_{/O}(C)` over `A`. -/
def algebraOverModuleOperad : Prop :=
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
    let OPointed : ArrO.Subcomplex :=
      fullSubcategory ArrO fun v ↦
        r.app (op ⦋0⦌) (edgeSource ((functionSpaceVertexEquiv Δ[1] O).symm
          (HomotopyCategory.objEquiv v))) = ComposableArrows.mk₀ (FinitePointed.obj 0)
    let e₀ : (KO : SSet.{u}) ⟶ O := KO.ι ≫ evalAtVertex v0 O
    let e₁ : (KO : SSet.{u}) ⟶ O := KO.ι ≫ evalAtVertex v1 O
    let e0Null : (K0O : SSet.{u}) ⟶ O := K0O.ι ≫ e₀
    let e1Null : (K0O : SSet.{u}) ⟶ O := K0O.ι ≫ e₁
    let ePointed : (OPointed : SSet.{u}) ⟶ O := OPointed.ι ≫ evalAtVertex v1 O
    let O₁ : SSet.{u} :=
      pullback r (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
    let isCoherent : Prop := IsPointed O ∧ KanComplex O₁ ∧ isFlatFibration e₀
    let isPushforward (K : SSet.{u}) (a₀ a₁ : K ⟶ O)
        (P : SSet.{u}) (π : P ⟶ O) (ev : pullback π a₀ ⟶ C)
        (hev : ev ≫ q = pullback.snd π a₀ ≫ a₁) : Prop :=
      ∀ (Y : SSet.{u}) (f : Y ⟶ O),
        Function.Bijective
          (fun g : { g : Y ⟶ P // g ≫ π = f } ↦
            (⟨pullback.map f a₀ π a₀ g.1 (𝟙 K) (𝟙 O) (by simpa using g.2.symm) (by simp) ≫ ev, by
                rw [Category.assoc, hev, ← Category.assoc, pullback.lift_snd,
                  Category.comp_id]⟩ :
              { F : pullback f a₀ ⟶ C // F ≫ q = pullback.snd f a₀ ≫ a₁ }))
    let fiberPreservesInert (K : SSet.{u}) (a₀ a₁ : K ⟶ O)
        (P : SSet.{u}) (π : P ⟶ O) (ev : pullback π a₀ ⟶ C) (v : P _⦋0⦌) : Prop :=
      let vx : (Δ[0] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm v
      let fibMap : pullback (vx ≫ π) a₀ ⟶ pullback π a₀ :=
        pullback.map (vx ≫ π) a₀ π a₀ vx (𝟙 K) (𝟙 O) (by simp) (by simp)
      ∀ e : (Δ[1] : SSet.{u}) ⟶ pullback (vx ≫ π) a₀,
        inertEdge r (e ≫ pullback.snd _ _ ≫ a₀) →
        inertEdge r (e ≫ pullback.snd _ _ ≫ a₁) →
        inertEdge s (e ≫ fibMap ≫ ev)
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
        isPushforward (KO : SSet.{u}) e₀ e₁ MMod πM evM hevM →
        ∀ (AAlg : SSet.{u}) (πA : AAlg ⟶ O) (evA : pullback πA e0Null ⟶ C)
          (hevA : evA ≫ q = pullback.snd πA e0Null ≫ e1Null),
          isPushforward (K0O : SSet.{u}) e0Null e1Null AAlg πA evA hevA →
          let ModTilde : MMod.Subcomplex :=
            fullSubcategory MMod fun v ↦
              fiberPreservesInert (KO : SSet.{u}) e₀ e₁ MMod πM evM (HomotopyCategory.objEquiv v)
          let pAlg : AAlg.Subcomplex :=
            fullSubcategory AAlg fun v ↦
              fiberPreservesInert (K0O : SSet.{u}) e0Null e1Null AAlg πA evA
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
              let ModOC : SSet.{u} := pullback θ φAlg
              let j : ModOC ⟶ (ModTilde : SSet.{u}) := pullback.fst θ φAlg
              let ψ : ModOC ⟶ (Alg : SSet.{u}) ⊗ O := pullback.snd θ φAlg
              let hjπ : j ≫ ModTilde.ι ≫ πM = ψ ≫ snd (Alg : SSet.{u}) O := by
                dsimp only [j, ψ]
                rw [← hθπ, ← Category.assoc, pullback.condition, Category.assoc, hφπ]
              ∀ (A : (Alg : SSet.{u}) _⦋0⦌),
                let ModA : SSet.{u} :=
                  pullback (ψ ≫ fst (Alg : SSet.{u}) O)
                    (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (Alg : SSet.{u}))
                let incModA : ModA ⟶ ModOC := pullback.fst _ _
                let qA : ModA ⟶ O := incModA ≫ ψ ≫ snd (Alg : SSet.{u}) O
                let FunModA : SSet.{u} := overMappingSpace (Over.mk (𝟙 O)) (Over.mk qA)
                let mapModA (F : FunModA _⦋0⦌) : O ⟶ ModA :=
                  (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk qA) F).left
                let AlgModA : FunModA.Subcomplex :=
                  fullSubcategory FunModA fun F ↦
                    isOperadMap r (qA ≫ r) (mapModA (HomotopyCategory.objEquiv F))
                let evMA :=
                  overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk qA)
                    (AlgModA : SSet.{u}) AlgModA.ι
                let AlgUnderA : SSet.{u} :=
                  pullback (evalAtVertex v0 (Alg : SSet.{u}))
                    (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (Alg : SSet.{u}))
                ∀ (sSec : O ⟶ (OPointed : SSet.{u})) (hsSec : sSec ≫ ePointed = 𝟙 O)
                  (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO : SSet.{u}))
                  (hγO : γO ≫ KO.ι =
                    curry (lift
                      (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
                        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
                      (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
                      uncurry (sSec ≫ OPointed.ι))),
                  let hγ₁ : γO ≫ e₁ = fst O (Δ[1] : SSet.{u}) := by
                    have hmax1 :
                        lift (SSet.const v1 : O ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1]) (snd O Δ[1]) ≫
                            intervalMax = SSet.const v1 := by
                      ext d z
                      apply stdSimplex.objEquiv.injective
                      apply SimplexCategory.Hom.ext
                      apply OrderHom.ext
                      funext i
                      exact max_eq_left (Fin.le_last _)
                    change γO ≫ KO.ι ≫ evalAtVertex v1 O = fst O Δ[1]
                    rw [← Category.assoc, hγO, comp_evalAtVertex, uncurry_curry]
                    have hstep :
                        lift (SSet.const v1) (𝟙 (O ⊗ (Δ[1] : SSet.{u}))) ≫
                            lift (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
                                (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
                              (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) =
                          lift (SSet.const v1) (fst O Δ[1]) := by
                      apply CartesianMonoidalCategory.hom_ext
                      · simp [← Category.assoc, hmax1]
                      · simp
                    rw [← Category.assoc, hstep]
                    have hsec : lift (SSet.const v1) (fst O (Δ[1] : SSet.{u})) ≫
                        uncurry (sSec ≫ OPointed.ι) = fst O Δ[1] ≫ sSec ≫ ePointed := by
                      rw [show fst O Δ[1] ≫ sSec ≫ ePointed =
                            (fst O Δ[1] ≫ (sSec ≫ OPointed.ι)) ≫ evalAtVertex v1 O by
                          simp [ePointed, Category.assoc],
                        comp_evalAtVertex,
                        uncurry_natural_left (fst O (Δ[1] : SSet.{u})) (sSec ≫ OPointed.ι),
                        ← Category.assoc]
                      congr 1
                    rw [hsec, hsSec, Category.comp_id]
                  let Xdom : SSet.{u} := O ⊗ ((Δ[1] : SSet.{u}) ⊗ (AlgModA : SSet.{u}))
                  let toPair : Xdom ⟶ O ⊗ (Δ[1] : SSet.{u}) :=
                    lift (fst O _) (snd O _ ≫ fst (Δ[1] : SSet.{u}) _)
                  let toMMod : Xdom ⟶ MMod :=
                    lift (toPair ≫ γO ≫ e₀) (snd O _ ≫ snd (Δ[1] : SSet.{u}) _) ≫
                      evMA.val ≫ incModA ≫ j ≫ ModTilde.ι
                  let toC : Xdom ⟶ C :=
                    pullback.lift toMMod (toPair ≫ γO) (by
                      have h : evMA.val ≫ qA = fst O (AlgModA : SSet.{u}) := by
                        simpa using evMA.property
                      dsimp only [toMMod]
                      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hjπ]
                      change lift (toPair ≫ γO ≫ e₀) _ ≫ evMA.val ≫ qA = _
                      rw [h]
                      simp) ≫ evM
                  let toFunOver : (Δ[1] : SSet.{u}) ⊗ (AlgModA : SSet.{u}) ⟶ FunOver :=
                    (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q)
                      ((Δ[1] : SSet.{u}) ⊗ (AlgModA : SSet.{u}))).symm
                      ⟨toC, by
                        change (pullback.lift _ _ _ ≫ evM) ≫ q = _
                        rw [Category.assoc, hevM, ← Category.assoc, pullback.lift_snd,
                          Category.assoc, hγ₁]
                        simp [toPair]⟩
                  let θRawA : (AlgModA : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj FunOver :=
                    curry toFunOver
                  ∃ θA : (AlgModA : SSet.{u}) ⟶ AlgUnderA,
                    θA ≫ pullback.fst _ _ ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι = θRawA ∧
                    categoricalEquivalences θA

end HASpec
