module

public import HigherToposTheory.Chapter2.ContravariantRightFibrationInclusion
public import HigherToposTheory.Chapter2.NerveLeftFibrations
public import HigherToposTheory.Chapter7.CellLikeShapeEquivalence
public import HigherToposTheory.Chapter7.RelativeSingularToposEquivalence
public import Mathlib.Topology.Compactness.Paracompact

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open HigherToposTheory SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HASpec.ExitPathSheaves

/-! The models in HA A.9.1–A.9.3. Small spaces and their singular complexes live in universe
`u`. The coherent nerve of the enriched slice and the presheaf category live in `u + 1`. -/

@[expose, instance_reducible] public def upperTopology (A : Type u) [PartialOrder A] :
    TopologicalSpace A :=
  TopologicalSpace.generateFrom {V | IsUpperSet V}

/-- The cone topology has uniform radial neighborhoods of the vertex, also for noncompact links. -/
@[expose, instance_reducible] public def openConeTopology (Y : Type u) [TopologicalSpace Y] :
    TopologicalSpace (Option (Y × Set.Ioi (0 : ℝ))) :=
  TopologicalSpace.generateFrom {V |
    IsOpen (Option.some ⁻¹' V) ∧
      (none ∈ V → ∃ ε : ℝ, 0 < ε ∧
        ∀ y : Y, ∀ t : Set.Ioi (0 : ℝ), t.val < ε → some (y, t) ∈ V)}

/-- A conical chart based at the value of the stratification at `x`. -/
@[expose] public def HasConicalChart {A : Type u} [PartialOrder A] {X : TopCat.{u}}
    (s : X → A) (x : X) : Prop :=
  ∃ (Y Z : TopCat.{u}) (t : Y → {b : A // s x < b}),
    letI := upperTopology {b : A // s x < b}
    letI := openConeTopology Y
    Continuous t ∧
      ∃ e : Z × Option (Y × Set.Ioi (0 : ℝ)) → X,
        Topology.IsOpenEmbedding e ∧ x ∈ Set.range e ∧
          ∀ z c, s (e (z, c)) = c.elim (s x) (fun yt ↦ (t yt.1).val)

/-- The realization counit induces a shape equivalence on every open subspace. -/
@[expose] public noncomputable def IsLocallyOfSingularShape (X : TopCat.{u}) : Prop :=
  ∀ U : Opens X,
    let V := TopCat.of U
    let R := toTop.obj (TopCat.toSSet.obj V)
    let ε : C(ULift.{u + 1} R, ULift.{u + 1} U) :=
      ((TopCat.uliftFunctor.{u + 1, u}).map (sSetTopAdj.counit.app V)).hom
    CellLikeShapeEquivalence.IsShapeEquivalence (sheafGeometricMorphism ε)
      (CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} U))

/-- The exit simplices of HA A.6.2, generated in `Sing X` by the simplices whose
stratum is the chain entry at the last nonzero barycentric coordinate. -/
@[expose] public noncomputable def exitSingular {A : Type u} [PartialOrder A] (X : TopCat.{u})
    (s : X → A) : (TopCat.toSSet.obj X).Subcomplex :=
  ⨆ (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (_ : ∃ a : Fin (n + 1) →o A,
      ∀ (w : Convexity.StdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)),
        w.weights i ≠ 0 → (∀ j, i < j → w.weights j = 0) →
          s (X.toSSetObjEquiv (op ⦋n⦌) σ w) = a i),
    Subcomplex.ofSimplex σ

@[expose] public noncomputable def singularOpenInclusion {X : TopCat.{u}} (U : Opens X) :
    TopCat.toSSet.obj (TopCat.of U) ⟶ TopCat.toSSet.obj X :=
  TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set X)))

/-- The induced exit simplicial set of an open, regarded as an object over the exit simplicial set
of the ambient space. -/
@[expose] public noncomputable def exitOpen {A : Type u} [PartialOrder A] {X : TopCat.{u}}
    (s : X → A) (U : Opens X) : Over (exitSingular X s : SSet.{u}) :=
  Over.mk (pullback.snd (singularOpenInclusion U) (exitSingular X s).ι)

@[expose] public noncomputable def exitOpenMap {A : Type u} [PartialOrder A] {X : TopCat.{u}}
    (s : X → A) {U V : Opens X} (h : U ≤ V) : exitOpen s U ⟶ exitOpen s V :=
  let i : TopCat.of U ⟶ TopCat.of V :=
    TopCat.ofHom ⟨Set.inclusion h, continuous_subtype_val.subtype_mk _⟩
  let p := singularOpenInclusion U
  let q := singularOpenInclusion V
  let sι := (exitSingular X s).ι
  let hi : TopCat.toSSet.map i ≫ q = p :=
    (TopCat.toSSet.map_comp i (TopCat.ofHom (ContinuousMap.subtypeVal (V : Set X)))).symm.trans
      (congrArg TopCat.toSSet.map (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl)))
  let hpb : (pullback.fst p sι ≫ TopCat.toSSet.map i) ≫ q = pullback.snd p sι ≫ sι :=
    (Category.assoc _ _ _).trans ((congrArg (pullback.fst p sι ≫ ·) hi).trans pullback.condition)
  Over.homMk (pullback.lift _ _ hpb) (pullback.lift_snd _ _ _)

/-- The covariantly bifibrant slice in A.9.1 is the enriched full subcategory on left fibrations. -/
public abbrev leftFibrationObjects (S : SSet.{u}) : ObjectProperty (Over S) :=
  fun Y ↦ IsLeftFibration Y.hom

/-- The presentation `N(A_X^∘)` with the original enriched slice mapping spaces. -/
@[expose] public noncomputable def leftFibrationNerve (S : SSet.{u}) : SSet.{u + 1} :=
  letI := sliceFullEnrichment (leftFibrationObjects S)
  SplitUniverseQuillen.originalNerve.{u, u + 1} (leftFibrationObjects S).FullSubcategory

public abbrev sheaves (X : Type (u + 1)) [TopologicalSpace X] :=
  (sheavesOfSpace X spaces.{u} : SSet.{u + 1})

@[expose] public noncomputable def restrictSheaf {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (S : Set X) : sheaves X ⟶ sheaves S :=
  sheafPullback (ContinuousMap.subtypeVal S)

@[expose] public noncomputable def IsLocallyConstant {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (F : sheaves X _⦋0⦌) : Prop :=
  ∀ x : X, ∃ V : Opens X, x ∈ V ∧ ∃ K : spaces.{u} _⦋0⦌,
    Nonempty (HomotopyCategory.mk ((restrictSheaf (V : Set X)).app (op ⦋0⦌) F) ≅
      HomotopyCategory.mk ((constantSheafFunctor V).app (op ⦋0⦌) K))

public abbrev basisPresheaves (X : TopCat.{u}) : SSet.{u + 1} :=
  (ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u}

/-- The constructible full subcategory in the open `Fσ` presheaf model.
Constructibility is tested by inverse image to each stratum. -/
@[expose] public noncomputable def constructibleSheaves {A : Type u} (X : TopCat.{u}) (s : X → A) :
    (basisPresheaves X).Subcomplex :=
  fullSubcategory _ fun F ↦
    basisSheafObjects (liftedParacompactOpens X) spaces.{u} F ∧
      ∃ G : sheaves (ULift.{u + 1} X) _⦋0⦌,
        Nonempty (HomotopyCategory.mk
          ((paracompactSheafBasisRestriction X ≫ (paracompactBasisSheaves X).ι).app (op ⦋0⦌) G) ≅ F) ∧
        ∀ a : A,
          let stratum : Set (ULift.{u + 1} X) := {x | s x.down = a}
          IsLocallyConstant ((restrictSheaf stratum).app (op ⦋0⦌) G)

/-- The enriched evaluation defining `Ψ_X` in A.9.2. The three equations specify the mapping
spaces and both actions before taking the coherent nerve and currying. -/
@[expose] public noncomputable def IsExitEvaluation {A : Type u} [PartialOrder A]
    (X : TopCat.{u}) (s : X → A)
    (D : letI := sliceFullEnrichment (leftFibrationObjects (exitSingular X s : SSet.{u}))
      BivariateKanData (leftFibrationObjects (exitSingular X s : SSet.{u})).FullSubcategory
        (paracompactOpens X)ᵒᵖ) : Prop :=
  let S : SSet.{u} := exitSingular X s
  letI := sliceFullEnrichment (leftFibrationObjects S)
  letI := sliceSimplicialEnrichment S
  ∃ hObj : ∀ Y W, (D.obj Y W).obj = sliceEnrichedMapping (exitOpen s W.unop.val) Y.obj,
    (∀ Y Z W, D.mapA (a := Y) (b := Z) W ≫
      eqToHom (congrArg₂ (fun P Q : SSet.{u} ↦ (ihom P).obj Q) (hObj Y W) (hObj Z W)) =
        curry (eComp SSet.{u} (exitOpen s W.unop.val) Y.obj Z.obj)) ∧
    (∀ Y (V W : (paracompactOpens X)ᵒᵖ) (i : V ⟶ W),
      let j := exitOpenMap s (leOfHom i.unop)
      (D.mapC Y i).hom ≫ eqToHom (hObj Y W) =
        eqToHom (hObj Y V) ≫ (λ_ _).inv ≫
          ((sliceEnrichedUnitHomEquiv _ _ j) ▷ sliceEnrichedMapping (exitOpen s V.unop.val) Y.obj) ≫
          eComp SSet.{u} (exitOpen s W.unop.val) (exitOpen s V.unop.val) Y.obj)

end HASpec.ExitPathSheaves

open HASpec.ExitPathSheaves

/-- Higher Algebra, Theorem A.9.3 (pp. 1457, 1463–1465). For a paracompact space locally of
singular shape with a conical stratification by a poset satisfying the ascending chain condition,
the evaluation functor of A.9.2 induces an equivalence from the covariantly bifibrant slice
nerve to the constructible sheaves. -/
@[expose] public noncomputable def HASpec.exitPathConstructibleSheaves : Prop :=
  ∀ (A : Type u) [PartialOrder A] (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] (s : X → A),
    @Continuous X A inferInstance (upperTopology A) s →
    IsLocallyOfSingularShape X →
    (∀ x, HasConicalChart s x) →
    WellFounded (fun a b : A ↦ b < a) →
    let S : SSet.{u} := exitSingular X s
    letI := sliceFullEnrichment (leftFibrationObjects S)
    ∃ D : BivariateKanData (leftFibrationObjects S).FullSubcategory (paracompactOpens X)ᵒᵖ,
      IsExitEvaluation X s D ∧
        ∃ F : leftFibrationNerve S ⟶ (constructibleSheaves X s : SSet.{u + 1}),
          F ≫ (constructibleSheaves X s).ι = D.toFunSpaces ≫ paracompactNerveReindex X ∧
          SSet.categoricalEquivalences F
