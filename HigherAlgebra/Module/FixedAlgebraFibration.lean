module

public import HigherAlgebra.Fibrations.CocartesianArrows
public import HigherAlgebra.Module.LeftModuleDecomposition
public import HigherAlgebra.Module.LeftModuleFactorization
public import HigherAlgebra.Module.LeftModuleObjects
public import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherAlgebra.Fibrations.CocartesianEdgesOver
import HigherAlgebra.Fibrations.ProductFibers
import HigherAlgebra.Quasicategory.EdgeEndpoints
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.EdgeTransportIdentity
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.TransportNaturality
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter5.AdjointFunctorCategories.ParametricOuterTriangle
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter7.SheafStalks
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation

/-!
# The fibration of modules over a fixed algebra

Let `q : X ⟶ nerve LeftModuleOperators` be a coCartesian fibration such that `X` is an ∞-operad, and
let `A` be a section of `q` over the associative operad. Each object `x` of the left module operad
has a universal morphism to an object `reflection.obj x` of the associative operad. An object of
`FixedAlgebra hA` over `x` is an object of `X` over `x` with a coCartesian arrow over this morphism
that ends at the value of `A`. So all its components at the color `a` are values of `A`, and only
the components at the color `m` are free.

## Main results

- `FixedAlgebra.isLocallyCocartesianFibration_base`: the projection to the left module operad is a
  locally coCartesian fibration. In general it is not a coCartesian fibration.
- `FixedAlgebra.exists_fiberDecomposition`: its fibers are finite products of copies of the fiber of
  `X` over `m`.
- `FixedAlgebra.areHomotopic_transport`: the transports of `FixedAlgebra hA` are given by those of
  `X`.
- `FixedAlgebra.exists_action`: the transports along operations with values in `m` are iterated
  actions of objects of the algebra.
- `FixedAlgebra.isLocallyCocartesianEdge_base_iff`: an edge over a morphism to `m` is locally
  coCartesian if and only if the underlying edge of `X` is coCartesian.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsLocallyCocartesianEdge IsLocallyCocartesianFibration baseChangeMap baseChangeMap_fst
  isPullback_baseChangeMap)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra

open LeftModuleOperators

variable {X : SSet.{u}} {q : X ⟶ nerve LeftModuleOperators.{u}}
  {A : nerve FiberOrderedOperators.{u} ⟶ X}

namespace FixedAlgebra

/-- The homotopy from the identity of the left module operad to the reflection onto the associative
operad. -/
noncomputable abbrev unitHomotopy :
    nerve LeftModuleOperators.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ nerve LeftModuleOperators.{u} :=
  reflection.reflectionHomotopy.homotopy

/-- The retraction of the left module operad onto the associative operad. -/
noncomputable abbrev algebraRetraction :
    nerve LeftModuleOperators.{u} ⟶ nerve FiberOrderedOperators.{u} :=
  reflection.reflectionHomotopy.retraction

/-! ### Arrows to objects of the associative operad -/

/-- The source of a coCartesian arrow over the unit of the reflection. -/
noncomputable abbrev arrowSource : cocartesianArrows q unitHomotopy.{u} ⟶ X :=
  ι₀ ≫ cocartesianArrows.arrow q _

/-- The source of the arrows lies over the left module operad. -/
theorem arrowSource_comp :
    arrowSource (q := q) ≫ q = cocartesianArrows.base q unitHomotopy := by
  rw [arrowSource, Category.assoc, cocartesianArrows.arrow_comp, ← Category.assoc, ι₀_comp,
    Category.assoc, reflection.reflectionHomotopy.ι₀_homotopy, Category.comp_id]

/-- The source on the fibers over an object. -/
private noncomputable abbrev fiberSource (s : (nerve LeftModuleOperators.{u}) _⦋0⦌) :
    strictFiber (cocartesianArrows.base q unitHomotopy) s ⟶ strictFiber q s :=
  baseChangeMap arrowSource_comp (SSet.const s)

private theorem trivialKanFibrations_comp_isIso {Y Z W : SSet.{u}} {f : Y ⟶ Z} (g : Z ⟶ W)
    [IsIso g] (h : HigherToposTheory.trivialKanFibrations f) :
    HigherToposTheory.trivialKanFibrations (f ≫ g) := by
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at h ⊢
  exact MorphismProperty.comp_mem _ _ _ h (MorphismProperty.of_isIso _ _)

private theorem isIso_fst {Y Z : SSet.{u}} (f : Y ⟶ Z) {g : Z ⟶ Z} (hg : g = 𝟙 Z) :
    IsIso (pullback.fst f g) := by
  subst hg
  infer_instance

/-- An arrow is determined up to equivalence by its source. -/
theorem trivialKanFibrations_arrowSource (hq : IsCocartesianFibration q) :
    HigherToposTheory.trivialKanFibrations (arrowSource (q := q)) := by
  have := isIso_fst q (reflection.{u}.reflectionHomotopy.ι₀_homotopy)
  rw [arrowSource, ← cocartesianArrows.source_fst]
  exact trivialKanFibrations_comp_isIso _ (cocartesianArrows.trivialKanFibrations_source hq)

private theorem categoricalEquivalences_fiberSource (hq : IsCocartesianFibration q)
    (s : (nerve LeftModuleOperators.{u}) _⦋0⦌) :
    categoricalEquivalences (fiberSource (q := q) s) := by
  have h := trivialKanFibrations_arrowSource hq
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at h
  have h' := MorphismProperty.of_isPullback (isPullback_baseChangeMap arrowSource_comp
    (SSet.const s : (Δ[0] : SSet.{u}) ⟶ _)) h
  rw [← categoricalFibrations_inf_categoricalEquivalences] at h'
  exact h'.2

/-! ### The product decomposition of the arrows -/

private theorem snd_comp_const_whiskerRight {K O Z : SSet.{u}} (k : K ⟶ Δ[0]) (x : O _⦋0⦌)
    (H : O ⊗ (Δ[1] : SSet.{u}) ⟶ Z) :
    (k ≫ SSet.const x) ▷ _ ≫ H = snd _ _ ≫ lift (SSet.const x) (𝟙 _) ≫ H := by
  have h : (k ≫ SSet.const x) ▷ (Δ[1] : SSet.{u}) = snd _ _ ≫ lift (SSet.const x) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [h, Category.assoc]

section Legs

variable [X.Quasicategory] (hq : IsCocartesianFibration q)
  (hX : IsInfinityOperad (q ≫ leftModuleOperad))

omit [X.Quasicategory] in
/-- The target map lies over the left module operad. -/
theorem arrowTarget_comp : cocartesianArrows.target q unitHomotopy.{u} ≫ pullback.snd _ _ =
    cocartesianArrows.base q unitHomotopy := cocartesianArrows.target_snd _ _

omit [X.Quasicategory] in
include hq in
/-- A decomposition of the fiber of `X` over `x` gives a decomposition of the coCartesian arrows
that start in this fiber. -/
private theorem categoricalEquivalences_lift_target {x : LeftModuleOperators.{u}} {D : SSet.{u}}
    [D.Quasicategory] {F : strictFiber q (ComposableArrows.mk₀ x) ⟶ D}
    (h : ∀ {U HU}, IsEdgeTransport q (operatorEdge (reflection.unit x)) U HU →
      categoricalEquivalences (lift F U)) :
    categoricalEquivalences (lift (fiberSource (ComposableArrows.mk₀ x) ≫ F)
      (baseChangeMap (arrowTarget_comp (q := q)) (SSet.const (ComposableArrows.mk₀ x)))) := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let y : (nerve LeftModuleOperators.{u}) _⦋0⦌ :=
    ComposableArrows.mk₀ (ofAssociative.obj (reflection.obj x))
  have : (strictFiber q y).Quasicategory := quasicategory_strictFiber y
  have : (D ⊗ strictFiber q y).Quasicategory := quasicategory_of_innerFibration (snd D _)
  obtain ⟨U, HU, hU⟩ := exists_isEdgeTransport hq (operatorEdge (reflection.unit x))
  obtain ⟨e, he⟩ := exists_fiber_iso_of_isPullback (.of_hasPullback q (ι₁ ≫ unitHomotopy))
    (ι₁_reflectionHomotopy_app x)
  have key : AreHomotopic (fiberSource (ComposableArrows.mk₀ x) ≫ U)
      (baseChangeMap (arrowTarget_comp (q := q)) (SSet.const (ComposableArrows.mk₀ x)) ≫
        e.hom) := by
    refine areHomotopic_of_isCocartesianEdge hq (H := fiberSource _ ▷ _ ≫ HU)
      (H' := pullback.fst _ _ ▷ _ ≫ cocartesianArrows.arrow q _) ?_ ?_ ?_ ?_ (fun c ↦ ?_) fun c ↦ ?_
    · rw [ι₀_comp_assoc, hU.ι₀_comp, ι₀_comp_assoc, baseChangeMap_fst]
    · rw [ι₁_comp_assoc, hU.ι₁_comp, Category.assoc]
    · rw [Category.assoc, he, ι₁_comp_assoc, ← cocartesianArrows.target_fst, ← Category.assoc,
        ← Category.assoc, baseChangeMap_fst]
    · rw [Category.assoc, hU.comp_eq, whiskerRight_snd_assoc, Category.assoc,
        cocartesianArrows.arrow_comp, ← comp_whiskerRight_assoc, pullback.condition,
        ← reflectionHomotopy_unit]
      exact (snd_comp_const_whiskerRight _ _ _).symm
    · rw [lift_whiskerRight_assoc, SSet.const_comp]
      exact hU.isCocartesianEdge _
    · rw [lift_whiskerRight_assoc, SSet.const_comp]
      exact cocartesianArrows.isCocartesianEdge_arrow _ _ _
  have he' : categoricalEquivalences (lift (fiberSource (ComposableArrows.mk₀ x) ≫ F)
      (baseChangeMap (arrowTarget_comp (q := q)) (SSet.const (ComposableArrows.mk₀ x))) ≫
        D ◁ e.hom) := by
    rw [lift_whiskerLeft]
    have key' := AreHomotopic.lift (B := strictFiber q y)
      (AreHomotopic.refl (fiberSource (ComposableArrows.mk₀ x) ≫ F)) key
    refine (HigherToposTheory.categoricalEquivalences_iff_of_areHomotopic
      (B := D ⊗ strictFiber q y) key').1 ?_
    have h' := categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_fiberSource hq _) (h hU)
    exact (congrArg (fun f ↦ categoricalEquivalences f) (comp_lift (fiberSource _) F U)).mp h'
  exact categoricalEquivalences.of_postcomp _ _
    ((categoricalEquivalences.of_isIso e.hom).whiskerLeft D) he'

include hq hX in
private theorem exists_lift_target (s : (nerve LeftModuleOperators.{u}) _⦋0⦌) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory)
      (π : strictFiber (cocartesianArrows.base q unitHomotopy) s ⟶ D),
      categoricalEquivalences
        (lift π (baseChangeMap (arrowTarget_comp (q := q)) (SSet.const s))) := by
  obtain ⟨x, rfl⟩ : ∃ x, ComposableArrows.mk₀ x = s := ⟨s.obj 0, ComposableArrows.ext₀ rfl⟩
  obtain ⟨J, _, g, -, -, h⟩ := exists_inertLegs hq hX x
  choose F H hF using fun j ↦ exists_isEdgeTransport hq (operatorEdge (g j))
  have := quasicategory_moduleFiber hq
  have : (∏ᶜ fun _ : J ↦ ModuleFiber q).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  exact ⟨∏ᶜ fun _ : J ↦ ModuleFiber q, inferInstance, _,
    categoricalEquivalences_lift_target hq (F := Pi.lift F) fun hU ↦ h hU hF⟩

omit [X.Quasicategory] in
include hq in
private theorem preservesCocartesianEdges_target
    (e : (Δ[1] : SSet.{u}) ⟶ cocartesianArrows q unitHomotopy)
    (he : IsCocartesianEdge (cocartesianArrows.base q unitHomotopy) e) :
    IsCocartesianEdge (pullback.snd q (ι₁ ≫ unitHomotopy)) (e ≫ cocartesianArrows.target q _) :=
  cocartesianArrows.isCocartesianEdge_comp_target hq e he

include hq hX in
private theorem isLocallyCocartesianFibration_target :
    IsLocallyCocartesianFibration (cocartesianArrows.target q unitHomotopy) := by
  choose D hD π hπ using exists_lift_target hq hX
  exact Quasicategory.isLocallyCocartesianFibration_of_fiberwise_prod arrowTarget_comp
    (cocartesianArrows.isCocartesianFibration_base hq)
    (cocartesianArrows.categoricalFibrations_target hq) (preservesCocartesianEdges_target hq) hπ

include hq hX in
/-- Let an edge of coCartesian arrows be the composite of a coCartesian edge and of an edge `d` in
the fiber over `x`. It is locally coCartesian over its target if and only if all inert morphisms
`x ⟶ m` send `d` to an equivalence. -/
private theorem isLocallyCocartesianEdge_target_iff {x : LeftModuleOperators.{u}}
    (σ : (Δ[2] : SSet.{u}) ⟶ cocartesianArrows q unitHomotopy)
    (hσ : IsCocartesianEdge (cocartesianArrows.base q unitHomotopy) (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (d : (Δ[1] : SSet.{u}) ⟶
      strictFiber (cocartesianArrows.base q unitHomotopy) (ComposableArrows.mk₀ x))
    (hd : d ≫ pullback.fst _ _ = stdSimplex.δ (0 : Fin 3) ≫ σ) :
    IsLocallyCocartesianEdge (cocartesianArrows.target q unitHomotopy)
        (stdSimplex.δ (1 : Fin 3) ≫ σ) ↔
      ∀ (g : x ⟶ moduleColor) (F : _) (H : _), FinitePointed.IsInert (projection.map g) →
        IsEdgeTransport q (operatorEdge g) F H → IsEquivalenceEdge (d ≫ fiberSource _ ≫ F) := by
  obtain ⟨J, _, g, hg, hg', h⟩ := exists_inertLegs hq hX x
  choose F H hF using fun j ↦ exists_isEdgeTransport hq (operatorEdge (g j))
  have := quasicategory_moduleFiber hq
  have : (∏ᶜ fun _ : J ↦ ModuleFiber q).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  rw [Quasicategory.isLocallyCocartesianEdge_iff_of_fiberwise_prod arrowTarget_comp
    (cocartesianArrows.categoricalFibrations_target hq) (preservesCocartesianEdges_target hq)
    (categoricalEquivalences_lift_target hq (F := Pi.lift F) fun hU ↦ h hU hF) σ hσ d hd,
    HigherToposTheory.isEquivalenceEdge_pi_iff]
  have key (j) : (d ≫ fiberSource _ ≫ Pi.lift F) ≫ Pi.π (fun _ : J ↦ ModuleFiber q) j =
      d ≫ fiberSource _ ≫ F j := by
    rw [Category.assoc, Category.assoc, Pi.lift_comp_π]
  simp only [key]
  refine ⟨fun h' g' F' H' hg'' hF' ↦ ?_, fun h' j ↦ h' (g j) _ _ (hg j) (hF j)⟩
  obtain ⟨j, rfl⟩ := hg' g' hg''
  have h'' := (HigherToposTheory.isEquivalenceEdge_iff_of_areHomotopic
    (((hF j).areHomotopic hq hF').comp_left (d ≫ fiberSource _))).1
      ((congrArg IsEquivalenceEdge (Category.assoc _ _ _)).mpr (h' j))
  exact (congrArg IsEquivalenceEdge (Category.assoc _ _ _)).mp h''

private theorem fst_comp_const {Y S W : SSet.{u}} (p : Y ⟶ S) (v : S _⦋0⦌) (g : S ⟶ W) :
    pullback.fst p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ S) ≫ p ≫ g =
      SSet.const (g.app (op ⦋0⦌) v) := by
  rw [← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp, SSet.comp_const]

/-- An edge of a fiber is an equivalence if and only if it is coCartesian. -/
private theorem isEquivalenceEdge_iff_isCocartesianEdge {Y S : SSet.{u}} {p : Y ⟶ S}
    (hp : IsCocartesianFibration p) {s : S _⦋0⦌} (e : (Δ[1] : SSet.{u}) ⟶ strictFiber p s) :
    IsEquivalenceEdge e ↔ IsCocartesianEdge p (e ≫ pullback.fst _ _) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := quasicategory_strictFiber (p := p) s
  have : IsIso (lift (𝟙 (strictFiber p s)) (pullback.snd p (SSet.const s))) :=
    ⟨fst _ _, lift_fst _ _, by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have h := isCocartesianEdge_iff_of_equivalence_prod (π := 𝟙 (strictFiber p s))
    (r := pullback.snd p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
    (categoricalFibrations.of_isPullback (.of_hasPullback _ _)
      ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).1
        hp.isCategoricalFibration)) (categoricalEquivalences.of_isIso _) e
  rw [Category.comp_id] at h
  rw [← h, HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hp
    (.of_hasPullback _ _)]

private theorem isCocartesianEdge_last_iff_long {Y S : SSet.{u}} [S.Quasicategory] (p : Y ⟶ S)
    [InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ Y)
    (h : IsCocartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ)) :
    IsCocartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ) ↔
      IsCocartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  simp only [HigherToposTheory.isCocartesianEdge_iff_shared] at h ⊢
  open LeanFormalizations.Quasicategories in
  exact isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first p σ h

private theorem areHomotopic_of_pointwise {Z C : SSet.{u}} [C.Quasicategory]
    (H : Z ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (hH : ∀ z : Z _⦋0⦌, IsEquivalenceEdge (lift (SSet.const z) (𝟙 _) ≫ H)) :
    AreHomotopic (ι₀ ≫ H) (ι₁ ≫ H) := by
  let H' : SSet.Homotopy (ι₀ ≫ H) (ι₁ ≫ H) := ⟨H, rfl, rfl,
    ((SSet.Subcomplex.isInitialBot).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩
  refine HigherToposTheory.SliceClassification.areHomotopic_of_homotopy H' fun z ↦ ?_
  rw [← HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff,
    HigherToposTheory.SliceClassification.homEdge_yoneda]
  exact hH z

omit [X.Quasicategory] in
/-- Let `K` be a homotopy of coCartesian arrows over an edge `f` that ends in the fiber over `t`. It
is the composite of a homotopy given by a transport `G` along `f` and of a homotopy `θ` in the fiber
over `t`. -/
private theorem exists_prism (hq : IsCocartesianFibration q)
    {s t : (nerve LeftModuleOperators.{u}) _⦋0⦌} {f : Edge s t}
    {G : strictFiber (cocartesianArrows.base q unitHomotopy) s ⟶ strictFiber _ t} {HG}
    (hG : IsEdgeTransport (cocartesianArrows.base q unitHomotopy) f G HG) {Z : SSet.{u}}
    (φ : Z ⟶ strictFiber (cocartesianArrows.base q unitHomotopy) s)
    (Φ : Z ⟶ strictFiber (cocartesianArrows.base q unitHomotopy) t)
    (K : Z ⊗ (Δ[1] : SSet.{u}) ⟶ cocartesianArrows q unitHomotopy)
    (h₀ : ι₀ ≫ K = φ ≫ pullback.fst _ _) (h₁ : ι₁ ≫ K = Φ ≫ pullback.fst _ _)
    (hK : K ≫ cocartesianArrows.base q unitHomotopy = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge) :
    ∃ (U : Z ⊗ (Δ[2] : SSet.{u}) ⟶ cocartesianArrows q unitHomotopy)
      (θ : Z ⊗ (Δ[1] : SSet.{u}) ⟶ strictFiber (cocartesianArrows.base q unitHomotopy) t),
      Z ◁ stdSimplex.δ (2 : Fin 3) ≫ U = φ ▷ _ ≫ HG ∧ Z ◁ stdSimplex.δ (1 : Fin 3) ≫ U = K ∧
        Z ◁ stdSimplex.δ (0 : Fin 3) ≫ U = θ ≫ pullback.fst _ _ ∧
          ι₀ ≫ θ = φ ≫ G ∧ ι₁ ≫ θ = Φ := by
  let p := cocartesianArrows.base q unitHomotopy
  let b : Z ⊗ (Δ[2] : SSet.{u}) ⟶ nerve LeftModuleOperators.{u} :=
    snd _ _ ≫ stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge
  have hb (i : Fin 3) (hi : stdSimplex.δ.{u} i ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _) :
      Z ◁ stdSimplex.δ i ≫ b = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge := by
    rw [whiskerLeft_snd_assoc, reassoc_of% hi]
  have hδ : Z ◁ stdSimplex.δ (1 : Fin 2) = fst Z (Δ[0] : SSet.{u}) ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have he (z : Z _⦋0⦌) : IsCocartesianEdge p (lift (SSet.const z) (𝟙 _) ≫ φ ▷ _ ≫ HG) := by
    rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact hG.isCocartesianEdge _
  obtain ⟨U, hU, hU₂, hU₁⟩ :=
    HigherToposTheory.AdjointFunctorCategories.fillParametricFirstOuterTriangle
      (cocartesianArrows.isCocartesianFibration_base hq) (φ ▷ _ ≫ HG) K b he
      (by rw [hδ, Category.assoc, Category.assoc, ι₀_comp_assoc, hG.ι₀_comp, h₀])
      (by rw [hb 2 (stdSimplex.δ_comp_σ_succ (i := 1)), Category.assoc, hG.comp_eq,
        whiskerRight_snd_assoc])
      (by rw [hb 1 (stdSimplex.δ_comp_σ_self (i := 1)), hK])
  have w : (Z ◁ stdSimplex.δ (0 : Fin 3) ≫ U) ≫ p =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const t := by
    have h : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ.{u} (0 : Fin 2) :=
      stdSimplex.δ_comp_σ_of_le (i := 0) (j := 0) le_rfl
    have h' : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge = SSet.const t := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq, SSet.yonedaEquiv_symm_zero]
    rw [Category.assoc, hU, whiskerLeft_snd_assoc, reassoc_of% h, h', ← Category.assoc]
    exact congrArg (· ≫ SSet.const t) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hface (i j : Fin 2) (k l : Fin 3)
      (h : (SSet.const (stdSimplex.obj₀Equiv.symm i) : Z ⟶ _) ≫ stdSimplex.δ.{u} k =
        SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ stdSimplex.δ l) :
      lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Z ◁ stdSimplex.δ k =
        lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Z ◁ stdSimplex.δ l := by
    rw [lift_whiskerLeft, lift_whiskerLeft, h]
  refine ⟨U, pullback.lift _ _ w, hU₂, hU₁, (pullback.lift_fst _ _ _).symm, ?_, ?_⟩
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, Category.assoc, ← hG.ι₁_comp, ← ι₁_comp_assoc, ← hU₂,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ U) (hface 0 1 0 2 rfl)
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ← h₁, ← hU₁, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ U) (hface 1 1 0 1 rfl)

end Legs

/-! ### The fibration of modules over a fixed algebra -/

/-- The value of `A` at the reflection of each object, as a section of the base change of `q`. -/
noncomputable def algebraSection (hA : A ≫ q = associativeInclusion) :
    nerve LeftModuleOperators.{u} ⟶ pullback q (ι₁ ≫ unitHomotopy) :=
  pullback.lift (algebraRetraction ≫ A) (𝟙 _) (by
    rw [Category.assoc, hA, Category.id_comp]
    exact reflection.reflectionHomotopy.ι₁_homotopy.symm)

/-- The section `algebraSection hA` is a section. -/
theorem algebraSection_snd (hA : A ≫ q = associativeInclusion) :
    algebraSection hA ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _

/-- The section `algebraSection hA` is given by the values of `A`. -/
theorem algebraSection_fst (hA : A ≫ q = associativeInclusion) :
    algebraSection hA ≫ pullback.fst _ _ = algebraRetraction ≫ A := pullback.lift_fst _ _ _

end FixedAlgebra

open FixedAlgebra in
/-- Let `A` be an algebra in `X`. An object of this simplicial set over an object `x` of the left
module operad is an object of `X` over `x` with a coCartesian arrow to the value of `A` at the
reflection of `x`. -/
noncomputable def FixedAlgebra (hA : A ≫ q = associativeInclusion) : SSet.{u} :=
  pullback (cocartesianArrows.target q unitHomotopy) (algebraSection hA)

namespace FixedAlgebra

variable (hA : A ≫ q = associativeInclusion)

/-- The underlying map to the coCartesian arrows over the universal morphisms. -/
noncomputable def toArrows : FixedAlgebra hA ⟶ cocartesianArrows q unitHomotopy :=
  pullback.fst _ _

/-- The projection to the left module operad. -/
noncomputable def base : FixedAlgebra hA ⟶ nerve LeftModuleOperators.{u} := pullback.snd _ _

/-- `FixedAlgebra hA` is the base change of the target map along the section given by `A`. -/
theorem isPullback : IsPullback (toArrows hA) (base hA)
    (cocartesianArrows.target q unitHomotopy) (algebraSection hA) := .of_hasPullback _ _

/-- The map to the coCartesian arrows lies over the left module operad. -/
theorem toArrows_base :
    toArrows hA ≫ cocartesianArrows.base q unitHomotopy = base hA := by
  rw [← arrowTarget_comp, ← Category.assoc, (isPullback hA).w, Category.assoc, algebraSection,
    pullback.lift_snd, Category.comp_id]

/-- The universal family of arrows to the values of `A`. -/
noncomputable def arrow : FixedAlgebra hA ⊗ (Δ[1] : SSet.{u}) ⟶ X :=
  toArrows hA ▷ _ ≫ cocartesianArrows.arrow q _

/-- The arrows lie over the universal morphisms to the reflection. -/
theorem arrow_comp : arrow hA ≫ q = base hA ▷ _ ≫ unitHomotopy := by
  rw [arrow, Category.assoc, cocartesianArrows.arrow_comp, ← comp_whiskerRight_assoc,
    toArrows_base]

/-- The arrows end at the values of `A`. -/
theorem ι₁_arrow : ι₁ ≫ arrow hA = base hA ≫ algebraRetraction ≫ A := by
  rw [arrow, ι₁_comp_assoc, ← cocartesianArrows.target_fst, ← Category.assoc, (isPullback hA).w,
    Category.assoc, algebraSection, pullback.lift_fst]

/-- The arrows are coCartesian. -/
theorem isCocartesianEdge_arrow (x : (FixedAlgebra hA) _⦋0⦌) :
    IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ arrow hA) := by
  rw [arrow, lift_whiskerRight_assoc, SSet.const_comp]
  exact cocartesianArrows.isCocartesianEdge_arrow _ _ _

variable {hA}

/-- Maps to `FixedAlgebra hA` are equal if their projections and their arrows are equal. -/
theorem hom_ext {T : SSet.{u}} {f g : T ⟶ FixedAlgebra hA} (h₁ : f ≫ base hA = g ≫ base hA)
    (h₂ : f ▷ _ ≫ arrow hA = g ▷ _ ≫ arrow hA) : f = g := by
  refine (isPullback hA).hom_ext (cocartesianArrows.hom_ext ?_ ?_) h₁
  · rw [Category.assoc, Category.assoc, toArrows_base, h₁]
  · rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc]
    exact h₂

/-- A family of coCartesian arrows to the values of `A` defines a map to `FixedAlgebra hA`. -/
theorem exists_lift {T : SSet.{u}} (t : T ⟶ nerve LeftModuleOperators.{u})
    (h : T ⊗ (Δ[1] : SSet.{u}) ⟶ X) (hh : h ≫ q = t ▷ _ ≫ unitHomotopy)
    (h₁ : ι₁ ≫ h = t ≫ algebraRetraction ≫ A)
    (hc : ∀ v : T _⦋0⦌, IsCocartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ h)) :
    ∃ f : T ⟶ FixedAlgebra hA, f ≫ base hA = t ∧ f ▷ _ ≫ arrow hA = h := by
  obtain ⟨f, hf, hf'⟩ := cocartesianArrows.exists_lift t h hh hc
  have w : f ≫ cocartesianArrows.target q unitHomotopy = t ≫ algebraSection hA := by
    apply pullback.hom_ext
    · rw [Category.assoc, cocartesianArrows.target_fst, ← ι₁_comp_assoc, hf', h₁, Category.assoc,
        algebraSection, pullback.lift_fst]
    · rw [Category.assoc, cocartesianArrows.target_snd, hf, Category.assoc, algebraSection,
        pullback.lift_snd, Category.comp_id]
  refine ⟨(isPullback hA).lift f t w, (isPullback hA).lift_snd _ _ _, ?_⟩
  rw [arrow, ← comp_whiskerRight_assoc, (isPullback hA).lift_fst, hf']

variable (hA)

/-- The underlying object of `X`. -/
noncomputable def object : FixedAlgebra hA ⟶ X := ι₀ ≫ arrow hA

/-- The arrows start at the underlying objects. -/
theorem ι₀_arrow : ι₀ ≫ arrow hA = object hA := by rw [object]

/-- The underlying object is the source of the arrow. -/
theorem toArrows_source : toArrows hA ≫ arrowSource = object hA := by
  rw [object, arrow, arrowSource, ι₀_comp_assoc]

/-- The underlying object lies over the same object of the left module operad. -/
theorem object_comp : object hA ≫ q = base hA := by
  rw [← toArrows_source, Category.assoc, arrowSource_comp, toArrows_base]

/-- The underlying object on the fibers over an object `s`. -/
noncomputable abbrev fiberObject (s : (nerve LeftModuleOperators.{u}) _⦋0⦌) :
    strictFiber (base hA) s ⟶ strictFiber q s :=
  baseChangeMap (object_comp hA) (SSet.const s)

private noncomputable abbrev fiberArrows (s : (nerve LeftModuleOperators.{u}) _⦋0⦌) :
    strictFiber (base hA) s ⟶ strictFiber (cocartesianArrows.base q unitHomotopy) s :=
  baseChangeMap (toArrows_base hA) (SSet.const s)

private theorem fiberArrows_source (s : (nerve LeftModuleOperators.{u}) _⦋0⦌) :
    fiberArrows hA s ≫ fiberSource s = fiberObject hA s := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc, baseChangeMap_fst, Category.assoc,
      toArrows_source, baseChangeMap_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

section Fibration

variable [X.Quasicategory] (hq : IsCocartesianFibration q)
  (hX : IsInfinityOperad (q ≫ leftModuleOperad))

omit [X.Quasicategory] in
include hq in
/-- The projection of `FixedAlgebra hA` is a categorical fibration. -/
theorem categoricalFibrations_base : categoricalFibrations (base hA) :=
  categoricalFibrations.of_isPullback (isPullback hA)
    (cocartesianArrows.categoricalFibrations_target hq)

include hq hX in
/-- The projection of `FixedAlgebra hA` is a locally coCartesian fibration. -/
theorem isLocallyCocartesianFibration_base : IsLocallyCocartesianFibration (base hA) := by
  have h := isLocallyCocartesianFibration_target hq hX
  have := h.1
  exact ⟨(innerFibration_iff _).2 (innerFibrations.of_isPullback (isPullback hA)
    (mem_innerFibrations _)), fun e ↦
      (isCocartesianFibration_pullback_snd_comp_iff _ (algebraSection hA) e).2 (h.2 _)⟩

include hq hX in
/-- The fiber over an object `x` is equivalent to a finite product of copies of the fiber of `X`
over `m`. The projections are given by all inert morphisms `x ⟶ m`. -/
theorem exists_fiberDecomposition (x : LeftModuleOperators.{u}) :
    ∃ (J : Type u) (_ : Finite J) (g : J → (x ⟶ moduleColor)),
      (∀ j, FinitePointed.IsInert (projection.map (g j))) ∧
      (∀ f : x ⟶ moduleColor, FinitePointed.IsInert (projection.map f) → ∃ j, g j = f) ∧
      ∀ {F : ∀ _ : J, _} {H : ∀ _ : J, _},
        (∀ j, IsEdgeTransport q (operatorEdge (g j)) (F j) (H j)) →
          categoricalEquivalences (fiberObject hA (ComposableArrows.mk₀ x) ≫ Pi.lift F) := by
  obtain ⟨J, hJ, g, hg, hg', h⟩ := exists_inertLegs hq hX x
  refine ⟨J, hJ, g, hg, hg', fun {F H} hF ↦ ?_⟩
  have := quasicategory_moduleFiber hq
  have : (∏ᶜ fun _ : J ↦ ModuleFiber q).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have h' : fiberObject hA (ComposableArrows.mk₀ x) ≫ Pi.lift F = fiberArrows hA _ ≫
      fiberSource (ComposableArrows.mk₀ x) ≫ Pi.lift F :=
    (congrArg (· ≫ Pi.lift F) (fiberArrows_source hA (ComposableArrows.mk₀ x)).symm).trans
      (Category.assoc _ _ _)
  rw [h']
  exact categoricalEquivalences_strictFiber_of_fiberwise_prod arrowTarget_comp
    (cocartesianArrows.categoricalFibrations_target hq) (pullback.lift_snd _ _ _) (isPullback hA)
    (categoricalEquivalences_lift_target hq (F := Pi.lift F) fun hU ↦ h hU hF)
    (fiberArrows hA _) (baseChangeMap_fst _ _)

include hq hX in
/-- Let `K` be a homotopy of objects of `FixedAlgebra hA` over a morphism `f` with target `x` that
is locally coCartesian at each object. After composition with the maps induced by inert morphisms
`x ⟶ m`, its end is given by a transport along `f` in `X`. -/
theorem areHomotopic_transport {s : (nerve LeftModuleOperators.{u}) _⦋0⦌}
    {x : LeftModuleOperators.{u}} {f : Edge s (ComposableArrows.mk₀ x)}
    {G : strictFiber q s ⟶ strictFiber q (ComposableArrows.mk₀ x)} {HG}
    (hG : IsEdgeTransport q f G HG) {g : x ⟶ moduleColor}
    (hg : FinitePointed.IsInert (projection.map g)) {F H}
    (hF : IsEdgeTransport q (operatorEdge g) F H) {Z : SSet.{u}}
    (φ : Z ⟶ strictFiber (base hA) s) (Φ : Z ⟶ strictFiber (base hA) (ComposableArrows.mk₀ x))
    (K : Z ⊗ (Δ[1] : SSet.{u}) ⟶ FixedAlgebra hA)
    (h₀ : ι₀ ≫ K = φ ≫ pullback.fst _ _) (h₁ : ι₁ ≫ K = Φ ≫ pullback.fst _ _)
    (hK : K ≫ base hA = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (hK' : ∀ z, IsLocallyCocartesianEdge (base hA) (lift (SSet.const z) (𝟙 _) ≫ K)) :
    AreHomotopic (Φ ≫ fiberObject hA _ ≫ F) (φ ≫ fiberObject hA s ≫ G ≫ F) := by
  let y : (nerve LeftModuleOperators.{u}) _⦋0⦌ := ComposableArrows.mk₀ x
  have hE := cocartesianArrows.isCocartesianFibration_base (H := unitHomotopy) hq
  obtain ⟨GE, HGE, hGE⟩ := exists_isEdgeTransport hE f
  obtain ⟨U, θ, hU₂, hU₁, hU₀, hθ₀, hθ₁⟩ := exists_prism hq hGE (φ ≫ fiberArrows hA s)
    (Φ ≫ fiberArrows hA y) (K ≫ toArrows hA)
    (by rw [reassoc_of% h₀, Category.assoc, baseChangeMap_fst])
    (by rw [reassoc_of% h₁, Category.assoc, baseChangeMap_fst])
    (by rw [Category.assoc, toArrows_base, hK])
  have hface (z : Z _⦋0⦌) (i : Fin 3) : lift (SSet.const z) (𝟙 _) ≫ Z ◁ stdSimplex.δ i =
      stdSimplex.δ i ≫ lift (SSet.const z) (𝟙 _) := by
    rw [lift_whiskerLeft, comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]
  have hθ (z : Z _⦋0⦌) : IsEquivalenceEdge
      (lift (SSet.const z) (𝟙 _) ≫ θ ≫ fiberSource y ≫ F) := by
    have h := (isLocallyCocartesianEdge_target_iff hq hX (x := x)
      (lift (SSet.const z) (𝟙 _) ≫ U) ?_ (lift (SSet.const z) (𝟙 _) ≫ θ) ?_).1 ?_ g F H hg hF
    · exact (congrArg IsEquivalenceEdge (Category.assoc _ _ _)).mp h
    · rw [← Category.assoc, ← hface, Category.assoc, hU₂, lift_whiskerRight_assoc, SSet.const_comp]
      exact hGE.isCocartesianEdge _
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hU₀.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U) (hface z 0)).trans
          (Category.assoc _ _ _))))
    · rw [← Category.assoc, ← hface, Category.assoc, hU₁, ← Category.assoc,
        ← HigherToposTheory.isLocallyCocartesianEdge_iff_of_isPullback (isPullback hA)]
      exact hK' z
  have := quasicategory_moduleFiber hq
  have key₁ := areHomotopic_of_pointwise _ hθ
  have key₂ : AreHomotopic (GE ≫ fiberSource y) (fiberSource s ≫ G) :=
    hGE.areHomotopic_comp_baseChangeMap hq arrowSource_comp (fun e he ↦
      (cocartesianArrows.isCocartesianEdge_base_iff hq e).1 he) hG
  have key₃ := (key₂.comp_right F).comp_left (φ ≫ fiberArrows hA s)
  have e₀ : ι₀ ≫ θ ≫ fiberSource y ≫ F =
      (φ ≫ fiberArrows hA s) ≫ (GE ≫ fiberSource y) ≫ F := by
    rw [reassoc_of% hθ₀, Category.assoc, Category.assoc]
  have e₁ : ι₁ ≫ θ ≫ fiberSource y ≫ F = Φ ≫ fiberObject hA y ≫ F := by
    rw [reassoc_of% hθ₁, ← fiberArrows_source, Category.assoc]
  have e₂ : (φ ≫ fiberArrows hA s) ≫ (fiberSource s ≫ G) ≫ F =
      φ ≫ fiberObject hA s ≫ G ≫ F := by
    rw [← fiberArrows_source, Category.assoc, Category.assoc, Category.assoc]
  rw [e₀, e₁] at key₁
  rw [e₂] at key₃
  exact key₁.symm.trans key₃

omit [X.Quasicategory] in
include hq in
/-- The arrows give a homotopy from a transport of the underlying objects along the universal
morphism `x ⟶ reflection.obj x` to the constant map at the value of `A`. -/
private theorem areHomotopic_const {x : LeftModuleOperators.{u}} {U HU}
    (hU : IsEdgeTransport q (operatorEdge (reflection.unit x)) U HU)
    (a : (strictFiber q (ComposableArrows.mk₀ (ofAssociative.obj (reflection.obj x)))) _⦋0⦌)
    (ha : (pullback.fst q _).app (op ⦋0⦌) a =
      A.app (op ⦋0⦌) (ComposableArrows.mk₀ (reflection.obj x))) :
    AreHomotopic (fiberObject hA _ ≫ U) (SSet.const a) := by
  refine areHomotopic_of_isCocartesianEdge hq (H := fiberObject hA _ ▷ _ ≫ HU)
    (H' := pullback.fst _ _ ▷ _ ≫ arrow hA) ?_ ?_ ?_ ?_ (fun c ↦ ?_) fun c ↦ ?_
  · rw [ι₀_comp_assoc, hU.ι₀_comp, ι₀_comp_assoc, baseChangeMap_fst, ι₀_arrow]
  · rw [ι₁_comp_assoc, hU.ι₁_comp, Category.assoc]
  · have h : algebraRetraction.app (op ⦋0⦌) (ComposableArrows.mk₀ x) =
        ComposableArrows.mk₀ (reflection.obj x) := ComposableArrows.ext₀ rfl
    rw [ι₁_comp_assoc, ι₁_arrow, SSet.const_comp, ha, ← h]
    exact fst_comp_const _ _ _
  · rw [Category.assoc, hU.comp_eq, whiskerRight_snd_assoc, Category.assoc, arrow_comp,
      ← comp_whiskerRight_assoc, pullback.condition, ← reflectionHomotopy_unit]
    exact (snd_comp_const_whiskerRight _ _ _).symm
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact hU.isCocartesianEdge _
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact isCocartesianEdge_arrow _ _

include hq in
/-- Let `T` be the action map of `X` and let `d` be a morphism to the pair of colors that act. The
transport along `d ≫ act` is the transport along `d ≫ r`, followed by the action of the object
`V a` of the algebra, where `a` is the value of `A` at the reflection of the source of `d`. -/
private theorem areHomotopic_action {l : actionObject.{u} ⟶ algebraColor}
    {r act : actionObject.{u} ⟶ moduleColor} {FA FM L HA HM HL}
    (hFA : IsEdgeTransport q (operatorEdge l) FA HA)
    (hFM : IsEdgeTransport q (operatorEdge r) FM HM)
    (hL : IsEdgeTransport q (operatorEdge act) L HL)
    {T : strictFiber q (ComposableArrows.mk₀ algebraColor) ⊗ ModuleFiber q ⟶ ModuleFiber q}
    (hT : AreHomotopic (lift FA FM ≫ T) L) {x : LeftModuleOperators.{u}} (d : x ⟶ actionObject)
    {F HF G HG} (hF : IsEdgeTransport q (operatorEdge (d ≫ act)) F HF)
    (hG : IsEdgeTransport q (operatorEdge (d ≫ r)) G HG)
    {e : reflection.obj x ⟶ _} (he : reflection.unit x ≫ ofAssociative.map e = d ≫ l) {V HV}
    (hV : IsEdgeTransport q (operatorEdge (ofAssociative.map e)) V HV)
    (a : (strictFiber q (ComposableArrows.mk₀ (ofAssociative.obj (reflection.obj x)))) _⦋0⦌)
    (ha : (pullback.fst q _).app (op ⦋0⦌) a =
      A.app (op ⦋0⦌) (ComposableArrows.mk₀ (reflection.obj x))) :
    AreHomotopic (fiberObject hA _ ≫ F)
      ((fiberObject hA _ ≫ G) ≫ lift (SSet.const (V.app (op ⦋0⦌) a)) (𝟙 _) ≫ T) := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have := quasicategory_moduleFiber hq
  have := quasicategory_strictFiber (p := q) (ComposableArrows.mk₀ algebraColor)
  obtain ⟨D, HD, hD⟩ := exists_isEdgeTransport hq (operatorEdge d)
  obtain ⟨U, HU, hU⟩ := exists_isEdgeTransport hq (operatorEdge (reflection.unit x))
  have comp {x y z : LeftModuleOperators.{u}} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}
      (w : f ≫ g = h) {F₁ H₁ F₂ H₂ F₃ H₃} (h₁ : IsEdgeTransport q (operatorEdge f) F₁ H₁)
      (h₂ : IsEdgeTransport q (operatorEdge g) F₂ H₂)
      (h₃ : IsEdgeTransport q (operatorEdge h) F₃ H₃) : AreHomotopic F₃ (F₁ ≫ F₂) := by
    obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff f g h).2 w
    obtain ⟨_, h⟩ := IsEdgeTransport.exists_comp τ h₁ h₂
    exact h₃.areHomotopic hq h
  obtain ⟨W, HW, hW⟩ := exists_isEdgeTransport hq (operatorEdge (d ≫ l))
  have h₁ : AreHomotopic (fiberObject hA _ ≫ D ≫ FA) (SSet.const (V.app (op ⦋0⦌) a)) := by
    have h := ((comp rfl hD hFA hW).symm.trans (comp he hU hV hW)).comp_left (fiberObject hA _)
    have h' := (areHomotopic_const hA hq hU a ha).comp_right V
    rw [SSet.const_comp, Category.assoc] at h'
    exact h.trans h'
  have h₂ := (comp rfl hD hFM hG).comp_left (fiberObject hA _)
  have h₃ := ((comp rfl hD hL hF).trans (hT.symm.comp_left D)).comp_left (fiberObject hA _)
  have h₄ := (h₁.lift h₂.symm).comp_right T
  have e₁ : lift (fiberObject hA _ ≫ D ≫ FA) (fiberObject hA _ ≫ D ≫ FM) ≫ T =
      fiberObject hA _ ≫ D ≫ lift FA FM ≫ T := by
    rw [← comp_lift, ← comp_lift, Category.assoc, Category.assoc]
  have e₂ : lift (SSet.const (V.app (op ⦋0⦌) a)) (fiberObject hA _ ≫ G) ≫ T =
      (fiberObject hA _ ≫ G) ≫ lift (SSet.const (V.app (op ⦋0⦌) a)) (𝟙 _) ≫ T := by
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  rw [e₁, e₂] at h₄
  exact h₃.trans h₄

include hq in
/-- Let `T` be the action map of `X`, let `c₁` be the value of `A` at the color `a`, and let `d` be
a morphism to the pair of colors that act. After the transport along `d ≫ r`, the transport along
`d ≫ act` is the action of an object `c`. If `d ≫ l` is inert, then `c` is equivalent to `c₁`. -/
theorem exists_action {l : actionObject.{u} ⟶ algebraColor}
    {r act : actionObject.{u} ⟶ moduleColor} {FA FM L HA HM HL}
    (hFA : IsEdgeTransport q (operatorEdge l) FA HA)
    (hFM : IsEdgeTransport q (operatorEdge r) FM HM)
    (hL : IsEdgeTransport q (operatorEdge act) L HL)
    {T : strictFiber q (ComposableArrows.mk₀ algebraColor) ⊗ ModuleFiber q ⟶ ModuleFiber q}
    (hT : AreHomotopic (lift FA FM ≫ T) L)
    (hA' : ∀ {y : FiberOrderedOperators.{u}} (e : y ⟶ ⟨1⟩),
      FinitePointed.IsInert (projection.map (ofAssociative.map e)) →
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (nerve.edgeMk e).edge ≫ A))
    {c₁ : (strictFiber q (ComposableArrows.mk₀ algebraColor)) _⦋0⦌}
    (hc₁ : (pullback.fst q _).app (op ⦋0⦌) c₁ =
      A.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨1⟩ : FiberOrderedOperators.{u})))
    {x : LeftModuleOperators.{u}} (d : x ⟶ actionObject) :
    ∃ c : (strictFiber q (ComposableArrows.mk₀ algebraColor)) _⦋0⦌,
      (FinitePointed.IsInert (projection.map (d ≫ l)) →
        ∀ Z : SSet.{u}, AreHomotopic (SSet.const c : Z ⟶ _) (SSet.const c₁)) ∧
      ∀ {F HF G HG}, IsEdgeTransport q (operatorEdge (d ≫ act)) F HF →
        IsEdgeTransport q (operatorEdge (d ≫ r)) G HG →
          AreHomotopic (fiberObject hA _ ≫ F)
            ((fiberObject hA _ ≫ G) ≫ lift (SSet.const c) (𝟙 _) ≫ T) := by
  let e : reflection.obj x ⟶ _ := reflection.lift (z := ⟨1⟩) (d ≫ l)
  have he : reflection.unit x ≫ ofAssociative.map e = d ≫ l := reflection.unit_lift _
  obtain ⟨V, HV, hV⟩ := exists_isEdgeTransport hq (operatorEdge (ofAssociative.map e))
  have h₀ : q.app (op ⦋0⦌) (A.app (op ⦋0⦌) (ComposableArrows.mk₀ (reflection.obj x))) =
      ComposableArrows.mk₀ (ofAssociative.obj (reflection.obj x)) :=
    (congrArg (fun f ↦ f.app (op ⦋0⦌) (ComposableArrows.mk₀ (reflection.obj x))) hA).trans
      (nerveMap_app_mk₀ _ _)
  obtain ⟨a, ha⟩ : ∃ a : (strictFiber q
      (ComposableArrows.mk₀ (ofAssociative.obj (reflection.obj x)))) _⦋0⦌,
      (pullback.fst q _).app (op ⦋0⦌) a =
        A.app (op ⦋0⦌) (ComposableArrows.mk₀ (reflection.obj x)) := by
    refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.const (A.app (op ⦋0⦌)
      (ComposableArrows.mk₀ (reflection.obj x)))) (𝟙 _) ?_), ?_⟩
    · rw [SSet.const_comp, h₀, Category.id_comp]
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
      exact SSet.yonedaEquiv_const _
  refine ⟨V.app (op ⦋0⦌) a, fun hd Z ↦ ?_, fun hF hG ↦
    areHomotopic_action hA hq hFA hFM hL hT d hF hG he hV a ha⟩
  have hc := hA' e (isInert_of_reflection_unit_comp e (he ▸ hd))
  refine areHomotopic_of_isCocartesianEdge hq (H := (SSet.const a) ▷ _ ≫ HV)
    (H' := snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk e).edge ≫ A) ?_ ?_ ?_ ?_
    (fun c ↦ ?_) fun c ↦ ?_
  · rw [ι₀_comp_assoc, hV.ι₀_comp, SSet.const_comp, ha]
    exact ((ι₀_snd_edge_assoc (nerve.edgeMk e) Z A).trans (SSet.const_comp _ _)).symm
  · rw [ι₁_comp_assoc, hV.ι₁_comp, ← SSet.const_comp a V, Category.assoc]
  · rw [SSet.const_comp, hc₁]
    exact (ι₁_snd_edge_assoc (nerve.edgeMk e) Z A).trans (SSet.const_comp _ _)
  · rw [Category.assoc, hV.comp_eq, whiskerRight_snd_assoc, Category.assoc, Category.assoc, hA,
      SSet.yonedaEquiv_symm_comp]
    exact congrArg (fun t ↦ snd _ _ ≫ SSet.yonedaEquiv.symm t)
      (nerveMap_app_mk₁ ofAssociative e).symm
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact hV.isCocartesianEdge _
  · rwa [lift_snd_assoc, Category.id_comp]

include hq hX in
/-- An edge of `FixedAlgebra hA` over a morphism to `m` is locally coCartesian if and only if the
underlying edge of `X` is coCartesian. -/
theorem isLocallyCocartesianEdge_base_iff {s : (nerve LeftModuleOperators.{u}) _⦋0⦌}
    (f : Edge s moduleVertex) (d : (Δ[1] : SSet.{u}) ⟶ FixedAlgebra hA)
    (hd : d ≫ base hA = SSet.yonedaEquiv.symm f.edge) :
    IsLocallyCocartesianEdge (base hA) d ↔ IsCocartesianEdge q (d ≫ object hA) := by
  have hE := cocartesianArrows.isCocartesianFibration_base (H := unitHomotopy) hq
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  obtain ⟨GE, HGE, hGE⟩ := exists_isEdgeTransport hE f
  have hend (i : Fin 2) (v) (hv : (stdSimplex.δ i ≫ SSet.yonedaEquiv.symm f.edge) = SSet.const v) :
      ((stdSimplex.δ i ≫ d) ≫ toArrows hA) ≫ cocartesianArrows.base q unitHomotopy =
        𝟙 _ ≫ SSet.const v := by
    rw [Category.assoc, toArrows_base, Category.assoc, hd, hv, Category.id_comp]
  have h₀ := hend 1 s (by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq, SSet.yonedaEquiv_symm_zero])
  have h₁ := hend 0 moduleVertex (by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq, SSet.yonedaEquiv_symm_zero])
  obtain ⟨U, θ, hU₂, hU₁, hU₀, -, -⟩ := exists_prism hq hGE (pullback.lift _ _ h₀)
    (pullback.lift _ _ h₁) (snd _ _ ≫ d ≫ toArrows hA)
    (by
      rw [pullback.lift_fst, ← Category.assoc, ι₀_snd, Category.assoc, stdSimplex.δ_one_eq_const])
    (by
      rw [pullback.lift_fst, ← Category.assoc, ι₁_snd, Category.assoc, stdSimplex.δ_zero_eq_const])
    (by rw [Category.assoc, Category.assoc, toArrows_base, hd])
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hface (i : Fin 3) : lift (SSet.const v) (𝟙 _) ≫ _ ◁ stdSimplex.δ i =
      stdSimplex.δ i ≫ lift (SSet.const v) (𝟙 _) := by
    rw [lift_whiskerLeft, comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]
  let σ : (Δ[2] : SSet.{u}) ⟶ cocartesianArrows q unitHomotopy := lift (SSet.const v) (𝟙 _) ≫ U
  let e := lift (SSet.const v) (𝟙 _) ≫ θ
  have hσ₂ : IsCocartesianEdge (cocartesianArrows.base q unitHomotopy)
      (stdSimplex.δ (2 : Fin 3) ≫ σ) := by
    rw [← Category.assoc, ← hface, Category.assoc, hU₂, lift_whiskerRight_assoc, SSet.const_comp]
    exact hGE.isCocartesianEdge _
  have hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = d ≫ toArrows hA := by
    rw [← Category.assoc, ← hface, Category.assoc, hU₁, lift_snd_assoc, Category.id_comp]
  have hσ₀ : e ≫ pullback.fst _ _ = stdSimplex.δ (0 : Fin 3) ≫ σ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hU₀.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U) (hface 0)).trans
        (Category.assoc _ _ _))))
  have hid : IsEdgeTransport q (operatorEdge (𝟙 moduleColor.{u})) (𝟙 (strictFiber q moduleVertex))
      (fst _ _ ≫ pullback.fst _ _) :=
    isEdgeTransport_edgeMk_id q moduleColor.{u}
  rw [HigherToposTheory.isLocallyCocartesianEdge_iff_of_isPullback (isPullback hA), ← hσ₁,
    isLocallyCocartesianEdge_target_iff hq hX σ hσ₂ e hσ₀]
  have key : IsEquivalenceEdge (e ≫ fiberSource moduleVertex) ↔
      IsCocartesianEdge q (d ≫ object hA) := by
    have h : (e ≫ fiberSource moduleVertex) ≫ pullback.fst _ _ =
        stdSimplex.δ (0 : Fin 3) ≫ σ ≫ arrowSource := by
      rw [Category.assoc, baseChangeMap_fst, ← Category.assoc, hσ₀, Category.assoc]
    rw [isEquivalenceEdge_iff_isCocartesianEdge hq, h, isCocartesianEdge_last_iff_long,
      ← Category.assoc, hσ₁, Category.assoc, toArrows_source]
    exact (congrArg (IsCocartesianEdge q) (Category.assoc _ _ _)).mp
      ((cocartesianArrows.isCocartesianEdge_base_iff hq _).1 hσ₂)
  have := quasicategory_moduleFiber hq
  refine Iff.trans ⟨fun h ↦ ?_, fun h g F H hg hF ↦ ?_⟩ key
  · exact (congrArg (fun k ↦ IsEquivalenceEdge (e ≫ k)) (Category.comp_id _)).mp
      (h (𝟙 _) _ _ (by exact fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩) hid)
  · obtain rfl := eq_id_of_isInert g hg
    have h' := (hid.areHomotopic hq hF).comp_left (e ≫ fiberSource moduleVertex)
    have h'' := (HigherToposTheory.isEquivalenceEdge_iff_of_areHomotopic h').1
      ((congrArg IsEquivalenceEdge (Category.comp_id _)).mpr h)
    exact (congrArg IsEquivalenceEdge (Category.assoc _ _ _)).mp h''

end Fibration

end FixedAlgebra

end HigherAlgebra
