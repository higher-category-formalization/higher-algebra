module

public import HigherAlgebra.Module.FixedAlgebraFibration
public import HigherAlgebra.Module.ForgetfulFibration
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import HigherAlgebra.Fibrations.SectionEvaluation
import HigherAlgebra.Module.LeftModuleReflection
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Nerve.ReflectionRetraction
import HigherAlgebra.Operad.DiagramOperad
import HigherAlgebra.Operad.Generalized.InertProducts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.MapsOverTrivialFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Left modules over a fixed algebra as sections

A left module over a fixed algebra `A` is a section of the fibration `FixedAlgebra hA` over the left
module operad. The section must send each inert morphism with target `m` to a locally coCartesian
edge.

## Main results

* `LeftModuleOperators.inertEdgesToModule`: the edges of the left module operad given by the inert
  morphisms to `m`.
* `FixedAlgebra.isOperadMap_object_iff`: a section of `FixedAlgebra hA` is a left module exactly if
  it sends the inert morphisms with target `m` to locally coCartesian edges.
* `FixedAlgebra.exists_categoricalEquivalence_edgeCocartesianSections`: the comparison of the left
  modules over `A` with these sections is a categorical equivalence.

## Implementation notes

Each object of the left module operad has a universal morphism to an object of the associative
operad. A left module sends these morphisms to coCartesian edges. So it gives a section of the
simplicial set of coCartesian arrows, which is determined by its sources up to equivalence. The
targets of the arrows give an algebra, up to equivalence. The proof compares the fiber of the
forgetful map over `A` with the fiber of the map that takes the targets.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsLocallyCocartesianEdge overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SliceClassification (homEdge)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint sectionSpace)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra

open LeftModuleOperators
open FixedAlgebra (algebraRetraction algebraSection algebraSection_fst algebraSection_snd
  arrowSource arrowSource_comp arrowTarget_comp trivialKanFibrations_arrowSource unitHomotopy)

/-! ### Edges and homotopies -/

section Edges

variable {K Y S : SSet.{u}} [Y.Quasicategory] [S.Quasicategory] {q : Y ⟶ S} [InnerFibration q]

/-- Let `H` be a homotopy that is coCartesian at the source of an edge `e` and an equivalence at the
target of `e`. The two ends of `H` send `e` to coCartesian edges at the same time. -/
private theorem isCocartesianEdge_comp_iff_of_homotopy {F G : K ⟶ Y} (H : SSet.Homotopy F G)
    {x y : K _⦋0⦌} (e : Edge x y)
    (hx : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge H x).edge))
    (hy : IsIso (homMk (homEdge H y))) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge ≫ F) ↔
      IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge ≫ G) := by
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  obtain ⟨g, ⟨τ⟩⟩ := exists_compStruct (e.map F) (homEdge H y)
  have hg := homMk_comp_homMk τ
  obtain ⟨σ⟩ := nonempty_compStruct_iff.2
    ((HigherToposTheory.SliceClassification.homEdge_naturality H e).symm.trans hg)
  have hs := isCocartesianEdge_iff_of_compStruct (p := q) σ hx
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ hs.symm
  · exact (isCocartesianEdge_iff_of_compStruct τ h).1
      (isCocartesianEdge_of_isIso_homMk q (homEdge H y))
  · obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (homEdge H y)).1 hy
    have : IsIso (homMk I.inv) :=
      (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.invStructInv⟩
    obtain ⟨ρ⟩ := nonempty_compStruct_iff.2 (show homMk g ≫ homMk I.inv = homMk (e.map F) by
      rw [← hg, Category.assoc, homMk_comp_homMk I.homInvId, HomotopyCategory.homMk_id,
        Category.comp_id])
    exact (isCocartesianEdge_iff_of_compStruct ρ h).1 (isCocartesianEdge_of_isIso_homMk q I.inv)

/-- A coCartesian edge over a constant edge is an equivalence. -/
private theorem isIso_homMk_of_comp_eq_const {x y : Y _⦋0⦌} (d : Edge x y)
    (hd : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge)) {s : S _⦋0⦌}
    (h : SSet.yonedaEquiv.symm d.edge ≫ q = SSet.const s) : IsIso (homMk d) := by
  rw [SSet.yonedaEquiv_symm_comp] at h
  have hs : SSet.yonedaEquiv.symm (Edge.id s).edge = SSet.const s := by
    refine (stdSimplex.σ_comp_yonedaEquiv_symm _ _).symm.trans ?_
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
    (nonempty_invStruct_of_isCocartesianEdge (p := q) d hd
      ⟨(Edge.InvStruct.invStructId s).ofEq (SSet.yonedaEquiv.symm.injective (hs.trans h.symm))⟩)

private theorem isEquivalenceEdge_of_comp_eq_const (d : (Δ[1] : SSet.{u}) ⟶ Y)
    (hd : IsCocartesianEdge q d) {s : S _⦋0⦌} (h : d ≫ q = SSet.const s) : IsEquivalenceEdge d := by
  obtain ⟨e, rfl⟩ : ∃ e, SSet.yonedaEquiv.symm (Edge.mk' e).edge = d :=
    SSet.yonedaEquiv.symm.surjective d
  exact (isEquivalenceEdge_edge_iff _).2 (isIso_homMk_of_comp_eq_const _ hd h)

end Edges

/-! ### Sections that are left modules -/

section Criterion

variable {X : SSet.{u}} {q : X ⟶ nerve LeftModuleOperators.{u}}
  {A : nerve FiberOrderedOperators.{u} ⟶ X} {hA : A ≫ q = associativeInclusion}
  [X.Quasicategory] (hq : IsCocartesianFibration q)
  (hX : IsInfinityOperad (q ≫ leftModuleOperad))

include hq in
/-- A section of `FixedAlgebra hA` sends inert morphisms to objects of the associative operad to
coCartesian edges of `X`. -/
private theorem isCocartesianEdge_of_isInert_ofAssociative
    (hA' : ∀ {y z : FiberOrderedOperators.{u}} (e : y ⟶ z),
      FinitePointed.IsInert (projection.map (ofAssociative.map e)) →
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (nerve.edgeMk e).edge ≫ A))
    (x : nerve LeftModuleOperators.{u} ⟶ FixedAlgebra hA) (hx : x ≫ FixedAlgebra.base hA = 𝟙 _)
    {s : LeftModuleOperators.{u}} {z : FiberOrderedOperators.{u}} (g : s ⟶ ofAssociative.obj z)
    (hg : FinitePointed.IsInert (projection.map g)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm (operatorEdge g).edge ≫
      x ≫ FixedAlgebra.object hA) := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have h₁ : ι₁ ≫ x ▷ _ ≫ FixedAlgebra.arrow hA = algebraRetraction ≫ A := by
    rw [ι₁_comp_assoc, FixedAlgebra.ι₁_arrow, reassoc_of% hx]
  let H : SSet.Homotopy (x ≫ FixedAlgebra.object hA) (algebraRetraction ≫ A) :=
    ⟨x ▷ _ ≫ FixedAlgebra.arrow hA, (ι₀_comp_assoc _ _).trans
      (congrArg (x ≫ ·) (FixedAlgebra.ι₀_arrow hA)),
      h₁,
      ((SSet.Subcomplex.isInitialBot).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩
  have hH (v) : SSet.yonedaEquiv.symm (homEdge H v).edge =
      lift (SSet.const v) (𝟙 _) ≫ x ▷ _ ≫ FixedAlgebra.arrow hA :=
    HigherToposTheory.SliceClassification.homEdge_yoneda _ _
  have hH' (v) : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge H v).edge) := by
    rw [hH, lift_whiskerRight_assoc, SSet.const_comp]
    exact FixedAlgebra.isCocartesianEdge_arrow _ _
  refine (isCocartesianEdge_comp_iff_of_homotopy H (operatorEdge g) (hH' _) ?_).2 ?_
  · refine isIso_homMk_of_comp_eq_const (q := q) _ (hH' _)
      (s := ComposableArrows.mk₀ (ofAssociative.obj z)) ?_
    have key {t} (v) (hv : associativeInclusion.app (op ⦋0⦌) v = t) :
        SSet.yonedaEquiv.symm (homEdge H t).edge ≫ q = SSet.const t := by
      subst hv
      rw [hH, Category.assoc, Category.assoc, FixedAlgebra.arrow_comp, ← comp_whiskerRight_assoc,
        hx, id_whiskerRight, Category.id_comp, ← SSet.const_comp, ← lift_whiskerRight_assoc,
        reflection.reflectionHomotopy.whiskerRight_homotopy, lift_fst_assoc, SSet.const_comp]
    exact key _ (nerveMap_app_mk₀ ofAssociative z)
  · have h : SSet.yonedaEquiv.symm (operatorEdge g).edge ≫ algebraRetraction =
        SSet.yonedaEquiv.symm (nerve.edgeMk (reflection.functor.map g)).edge :=
      (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
        (nerveMap_app_mk₁ reflection.functor g))
    rw [reassoc_of% h]
    refine hA' _ (isInert_of_reflection_unit_comp _ ?_)
    have h' : reflection.unit s ≫ ofAssociative.map (reflection.functor.map g) =
        g ≫ reflection.unit _ := reflection.unit_lift _
    have h'' : FinitePointed.IsInert
        (projection.map (g ≫ reflection.unit (ofAssociative.obj z))) := by
      rw [Functor.map_comp]
      exact hg.comp (isInert_reflection_unit _)
    exact (congrArg (fun k ↦ FinitePointed.IsInert (projection.map k)) h').mpr h''

omit [X.Quasicategory] in
include hq in
/-- A section that is a map of ∞-operads sends inert operations to coCartesian edges. -/
private theorem isCocartesianEdge_of_isOperadMap (F : nerve LeftModuleOperators.{u} ⟶ X)
    (hF : F ≫ q = 𝟙 _)
    (h : IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad) F)
    {s t : LeftModuleOperators.{u}} (g : s ⟶ t) (hg : FinitePointed.IsInert (projection.map g)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm (operatorEdge g).edge ≫ F) := by
  have hid : IsOperadMap (𝟙 _ ≫ leftModuleOperad) leftModuleOperad
      (𝟙 (nerve LeftModuleOperators)) :=
    ⟨rfl, fun e he ↦ by rwa [Category.comp_id, ← Category.id_comp leftModuleOperad]⟩
  exact (isOperadMap_iff_isCocartesianEdge isInfinityOperad_leftModule.1 hq hid hF).1 h _
    (by rw [Category.id_comp]; exact isInertEdge_operatorEdge g hg)

omit [X.Quasicategory] in
include hq in
/-- An algebra sends inert operations to coCartesian edges. -/
theorem LeftModuleOperators.isCocartesianEdge_of_isOperadMap_associative
    (hA : A ≫ q = associativeInclusion)
    (hA' : IsOperadMap (associativeInclusion ≫ leftModuleOperad) (q ≫ leftModuleOperad) A)
    {y z : FiberOrderedOperators.{u}} (e : y ⟶ z)
    (he : FinitePointed.IsInert (projection.map (ofAssociative.map e))) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm (nerve.edgeMk e).edge ≫ A) := by
  obtain ⟨_, hi, -⟩ := LeftModuleOperators.exists_isOperadicReflection.{u}
  exact (isOperadMap_iff_isCocartesianEdge isInfinityOperad_leftModule.1 hq hi.isOperadMap hA).1 hA'
    _ (isInertEdge_ofAssociative e he)

omit [X.Quasicategory] in
/-- A vertex of the simplicial set of algebras is a map over the left module operad and a map of
∞-operads. -/
theorem FixedAlgebra.exists_algebraMap (a : (LeftModuleAlgebras q) _⦋0⦌) :
    ∃ A : nerve FiberOrderedOperators.{u} ⟶ X, A ≫ q = associativeInclusion ∧
      IsOperadMap (associativeInclusion ≫ leftModuleOperad) (q ≫ leftModuleOperad) A ∧
      (relativeAlgebraInclusion leftModuleOperad associativeInclusion q).app (op ⦋0⦌) a =
        functionSpaceVertexEquiv _ _ A := by
  refine ⟨_, ?_, prop_of_mapsOverSubcomplex a, (Equiv.apply_symm_apply _ _).symm⟩
  refine (congrArg (· ≫ q) (functionSpaceVertexEquiv_symm_mapsOverInclusion a)).trans ?_
  exact Over.w (overMappingSpaceVertexEquiv (Over.mk associativeInclusion) (Over.mk q) a.1)

include hq hX in
/-- The underlying section of a section of `FixedAlgebra hA` is a map of ∞-operads if and only if
the section sends inert morphisms with target `m` to locally coCartesian edges. -/
theorem FixedAlgebra.isOperadMap_object_iff
    (hA' : IsOperadMap (associativeInclusion ≫ leftModuleOperad) (q ≫ leftModuleOperad) A)
    (x : nerve LeftModuleOperators.{u} ⟶ FixedAlgebra hA) (hx : x ≫ FixedAlgebra.base hA = 𝟙 _) :
    IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad) (x ≫ FixedAlgebra.object hA) ↔
      ∀ {s : LeftModuleOperators.{u}} (g : s ⟶ moduleColor),
        FinitePointed.IsInert (projection.map g) → IsLocallyCocartesianEdge (FixedAlgebra.base hA)
          (SSet.yonedaEquiv.symm (operatorEdge g).edge ≫ x) := by
  have hF : (x ≫ FixedAlgebra.object hA) ≫ q = 𝟙 _ := by
    rw [Category.assoc, FixedAlgebra.object_comp, hx]
  have hO : HasInertLifts leftModuleOperad.{u} := isInfinityOperad_leftModule.1
  refine ⟨fun h s g hg ↦ ?_, fun h ↦ ?_⟩
  · refine (FixedAlgebra.isLocallyCocartesianEdge_base_iff hA hq hX (operatorEdge g) _ ?_).2 ?_
    · rw [Category.assoc, hx, Category.comp_id]
    · rw [Category.assoc]
      exact isCocartesianEdge_of_isOperadMap hq _ hF h g hg
  · have hA'' {y z : FiberOrderedOperators.{u}} (e : y ⟶ z) :=
      isCocartesianEdge_of_isOperadMap_associative hq hA hA' e
    have hr : (x ≫ FixedAlgebra.object hA) ≫ q ≫ leftModuleOperad = 𝟙 _ ≫ leftModuleOperad := by
      rw [← Category.assoc, hF]
    have hO' : HasInertLifts (𝟙 _ ≫ leftModuleOperad.{u}) := by rwa [Category.id_comp]
    refine ⟨hr, (forall_isInertEdge_iff_forall_ρ hO' hX.1 hX.2.1 hr).2 fun N i e he he' ↦ ?_⟩
    rw [Category.id_comp] at he he'
    refine (HasInertLifts.isInertEdge_comp_iff hO hq).2
      ⟨by rwa [Category.assoc, hF, Category.comp_id], ?_⟩
    obtain ⟨s, ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩⟩ := exists_operatorEdge_eq_of_isInertEdge e he' i he
    · exact isCocartesianEdge_of_isInert_ofAssociative hq hA'' x hx g hg
    · have h := (FixedAlgebra.isLocallyCocartesianEdge_base_iff hA hq hX (operatorEdge g) _
        (by rw [Category.assoc, hx, Category.comp_id])).1 (h g hg)
      rwa [Category.assoc] at h

end Criterion

/-! ### The comparison -/

section Comparison

variable {X : SSet.{u}} {q : X ⟶ nerve LeftModuleOperators.{u}}
  {A : nerve FiberOrderedOperators.{u} ⟶ X} (hA : A ≫ q = associativeInclusion)

private noncomputable abbrev reflectionMap :
    nerve LeftModuleOperators.{u} ⟶ nerve LeftModuleOperators.{u} :=
  ι₁ ≫ unitHomotopy

private theorem reflectionMap_eq : reflectionMap.{u} = algebraRetraction ≫ associativeInclusion :=
  reflection.reflectionHomotopy.ι₁_homotopy

private theorem unitHomotopy_comp_reflectionMap :
    unitHomotopy ≫ reflectionMap.{u} = fst _ _ ≫ reflectionMap := by
  rw [reflectionMap_eq, ← Category.assoc, reflection.homotopy_comp_retraction, Category.assoc]

private theorem inclusion_comp_retraction :
    associativeInclusion.{u} ≫ algebraRetraction = 𝟙 _ :=
  reflection.reflectionHomotopy.comp_retraction

/-- The sections of the coCartesian arrows that start at a left module. -/
private noncomputable abbrev ModuleArrows : SSet.{u} :=
  mapsOverSubcomplex (algebraSection hA ≫ pullback.snd _ _)
    (cocartesianArrows.target q unitHomotopy ≫ pullback.snd _ _)
    fun F ↦ IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad) (F ≫ arrowSource)

/-- The maps over the reflection that send all universal morphisms to equivalences. -/
private noncomputable abbrev ReflectedAlgebras (q : X ⟶ nerve LeftModuleOperators.{u}) : SSet.{u} :=
  mapsOverSubcomplex reflectionMap.{u} q
    fun F ↦ ∀ s : (nerve LeftModuleOperators.{u}) _⦋0⦌,
      IsEquivalenceEdge (lift (SSet.const s) (𝟙 _) ≫ unitHomotopy ≫ F)

/-- The maps from the associative operad to `X` over the left module operad. -/
private noncomputable abbrev AssociativeMaps (q : X ⟶ nerve LeftModuleOperators.{u}) : SSet.{u} :=
  overMappingSpace (Over.mk associativeInclusion.{u}) (Over.mk q)

private noncomputable abbrev associativeMapsInclusion (q : X ⟶ nerve LeftModuleOperators.{u}) :
    AssociativeMaps q ⟶ (ihom (nerve FiberOrderedOperators.{u})).obj X :=
  pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint associativeInclusion)

private theorem exists_curry {P Y T : SSet.{u}} (f : T ⟶ (ihom P).obj Y) :
    ∃ F : P ⊗ T ⟶ Y, curry F = f := ⟨uncurry f, curry_uncurry f⟩

private theorem comp_eq_of_mapsOverSubcomplex {P Y S : SSet.{u}} {b : P ⟶ S} {p : Y ⟶ S}
    {Q : (P ⟶ Y) → Prop} (t : (mapsOverSubcomplex b p Q : SSet.{u}) _⦋0⦌) :
    (functionSpaceVertexEquiv P Y).symm ((mapsOverInclusion b p Q).app (op ⦋0⦌) t) ≫ p = b := by
  rw [functionSpaceVertexEquiv_symm_mapsOverInclusion]
  exact Over.w (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk p) t.1)

private theorem functionSpaceVertexEquiv_symm_map {P Y Z : SSet.{u}} (g : Y ⟶ Z)
    (v : ((ihom P).obj Y) _⦋0⦌) :
    (functionSpaceVertexEquiv P Z).symm (((ihom P).map g).app (op ⦋0⦌) v) =
      (functionSpaceVertexEquiv P Y).symm v ≫ g := by
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv P Y).surjective v
  rw [functionSpaceVertexEquiv_post, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- A left module sends the universal morphisms of the reflection to coCartesian edges. -/
private theorem isCocartesianEdge_unit (hq : IsCocartesianFibration q)
    (F : nerve LeftModuleOperators.{u} ⟶ X) (hF : F ≫ q = 𝟙 _)
    (h : IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad) F)
    (x : (nerve LeftModuleOperators.{u}) _⦋0⦌) :
    IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ unitHomotopy ≫ F) := by
  obtain ⟨x, rfl⟩ : ∃ y, x = ComposableArrows.mk₀ y := ⟨x.obj 0, ComposableArrows.ext₀ rfl⟩
  have h' := isCocartesianEdge_of_isOperadMap hq F hF h (reflection.unit x)
    (isInert_reflection_unit x)
  rw [← reflectionHomotopy_unit] at h'
  exact (congrArg (IsCocartesianEdge q) (Category.assoc _ _ _)).mp h'

/-- Left modules give sections of the coCartesian arrows. -/
private theorem exists_moduleArrows (hq : IsCocartesianFibration q) :
    ∃ s : LeftModules q ⟶ ModuleArrows hA,
      ∃ (f : nerve LeftModuleOperators.{u} ⊗ LeftModules q ⟶ cocartesianArrows q unitHomotopy)
        (F : nerve LeftModuleOperators.{u} ⊗ LeftModules q ⟶ X),
        curry f = s ≫ mapsOverInclusion _ _ _ ∧
        curry F = relativeAlgebraInclusion leftModuleOperad (𝟙 _) q ∧
        f ≫ arrowSource = F ∧ f ≫ cocartesianArrows.target q unitHomotopy ≫ pullback.fst _ _ =
          reflectionMap ▷ _ ≫ F := by
  obtain ⟨F, hF⟩ := exists_curry (relativeAlgebraInclusion leftModuleOperad (𝟙 _) q)
  obtain ⟨hF₁, hF₂⟩ := (exists_comp_mapsOverInclusion_iff F).1
    ⟨𝟙 _, (Category.id_comp _).trans hF.symm⟩
  let K : (nerve LeftModuleOperators.{u} ⊗ LeftModules q) ⊗ (Δ[1] : SSet.{u}) ⟶
      nerve LeftModuleOperators.{u} ⊗ LeftModules q :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ unitHomotopy) (fst _ _ ≫ snd _ _)
  have hK₀ : ι₀ ≫ K = 𝟙 _ := by
    have h : ι₀ ≫ lift (fst _ _ ≫ fst (nerve LeftModuleOperators.{u}) (LeftModules q))
        (snd _ (Δ[1] : SSet.{u})) = fst _ _ ≫ ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, reassoc_of% h, reflection.reflectionHomotopy.ι₀_homotopy,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, lift_snd, ι₀_fst_assoc, Category.id_comp]
  have hK₁ : ι₁ ≫ K = reflectionMap ▷ _ := by
    have h : ι₁ ≫ lift (fst _ _ ≫ fst (nerve LeftModuleOperators.{u}) (LeftModules q))
        (snd _ (Δ[1] : SSet.{u})) = fst _ _ ≫ ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, reassoc_of% h, whiskerRight_fst]
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc, whiskerRight_snd]
  obtain ⟨f, hf, hf'⟩ := cocartesianArrows.exists_lift (q := q) (H := unitHomotopy) (fst _ _)
    (K ≫ F)
    (by rw [Category.assoc, hF₁, Category.comp_id, lift_fst]; rfl) fun v ↦ by
      have h : lift (SSet.const v) (𝟙 _) ≫ K = lift (SSet.const v.1) (𝟙 _) ≫ unitHomotopy ≫
          lift (𝟙 _) (SSet.const v.2) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, lift_fst, Category.comp_id,
            ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, SSet.const_comp]
          rfl
        · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, lift_snd, lift_fst_assoc,
            SSet.const_comp, SSet.comp_const, SSet.comp_const]
          rfl
      rw [← Category.assoc, h, Category.assoc, Category.assoc]
      exact isCocartesianEdge_unit hq _ (by rw [Category.assoc, hF₁, lift_fst_assoc,
        Category.id_comp]) (hF₂ v.2) v.1
  have hf₀ : f ≫ arrowSource = F := by
    rw [arrowSource, ← ι₀_comp_assoc, hf', reassoc_of% hK₀]
  have hf₁ : f ≫ cocartesianArrows.target q unitHomotopy ≫ pullback.fst _ _ =
      reflectionMap ▷ _ ≫ F := by
    rw [cocartesianArrows.target_fst, ← ι₁_comp_assoc, hf', reassoc_of% hK₁]
  obtain ⟨s, hs⟩ := (exists_comp_mapsOverInclusion_iff (a := algebraSection hA ≫ pullback.snd _ _)
    (p := cocartesianArrows.target q unitHomotopy ≫ pullback.snd _ _)
    (Q := fun F ↦ IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad)
      (F ≫ arrowSource)) f).2
      ⟨by rw [arrowTarget_comp, hf, algebraSection_snd, Category.comp_id], fun t ↦ by
        rw [Category.assoc, hf₀]
        exact hF₂ t⟩
  exact ⟨s, f, F, hs.symm, hF, hf₀, hf₁⟩

/-- Composition with the source sends the sections of arrows to left modules. A section of arrows
is determined by its source up to equivalence. -/
private theorem exists_sourceMap (hq : IsCocartesianFibration q) :
    ∃ σ : ModuleArrows hA ⟶ LeftModules q, categoricalEquivalences σ ∧
      σ ≫ relativeAlgebraInclusion leftModuleOperad (𝟙 _) q =
        mapsOverInclusion _ _ _ ≫ (ihom _).map arrowSource := by
  have hc : arrowSource ≫ q = cocartesianArrows.target q unitHomotopy ≫ pullback.snd _ _ :=
    arrowSource_comp.trans arrowTarget_comp.symm
  obtain ⟨σ, hσ⟩ := exists_comp_mapsOverInclusion (a := 𝟙 _) (p := q)
    (Q := IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad))
    ((mapsOverInclusion (algebraSection hA ≫ pullback.snd _ _)
      (cocartesianArrows.target q unitHomotopy ≫ pullback.snd _ _)
      fun F ↦ IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad) (F ≫ arrowSource)) ≫
        (ihom _).map arrowSource)
    (by rw [Category.assoc, ← Functor.map_comp, hc, mapsOverInclusion_comp_map,
      algebraSection_snd]) fun t ↦
        (congrArg (fun F ↦ IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad) F)
          (functionSpaceVertexEquiv_symm_map arrowSource _)).mpr (prop_of_mapsOverSubcomplex t)
  have h := trivialKanFibrations_mapsOverSubcomplex (trivialKanFibrations_arrowSource hq) hc
    (algebraSection_snd hA).symm hσ fun _ _ h ↦ h
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences] at h
  exact ⟨σ, h.2, hσ⟩

/-- Maps from the associative operad give maps over the reflection. -/
private theorem exists_reflectedAlgebras [X.Quasicategory] [InnerFibration q] :
    ∃ r : AssociativeMaps q ⟶ ReflectedAlgebras q, categoricalEquivalences r ∧
      r ≫ mapsOverInclusion _ _ _ =
        associativeMapsInclusion q ≫ (pre algebraRetraction).app X := by
  obtain ⟨G, hG⟩ := exists_curry (associativeMapsInclusion q)
  have hG₁ : G ≫ q = fst _ _ ≫ associativeInclusion :=
    (exists_comp_overMappingSpace_fst_iff G).1 ⟨𝟙 _, (Category.id_comp _).trans hG.symm⟩
  obtain ⟨r, hr⟩ := (exists_comp_mapsOverInclusion_iff (a := reflectionMap) (p := q)
    (Q := fun F ↦ ∀ s : (nerve LeftModuleOperators.{u}) _⦋0⦌,
      IsEquivalenceEdge (lift (SSet.const s) (𝟙 _) ≫ unitHomotopy ≫ F))
      (algebraRetraction ▷ _ ≫ G)).2 ⟨by
        rw [Category.assoc, hG₁, whiskerRight_fst_assoc, reflectionMap_eq], fun t s ↦ by
        have h : lift (SSet.const s) (𝟙 _) ≫ unitHomotopy ≫ algebraRetraction =
            SSet.const (algebraRetraction.app (op ⦋0⦌) s) := by
          rw [reflection.homotopy_comp_retraction, lift_fst_assoc, SSet.const_comp]
        rw [lift_whiskerRight_assoc, Category.id_comp, ← Category.comp_id algebraRetraction,
          ← SSet.comp_const algebraRetraction, ← comp_lift_assoc, reassoc_of% h, SSet.const_comp]
        exact HigherToposTheory.isEquivalenceEdge_const _⟩
  have hr' : r ≫ mapsOverInclusion _ _ _ =
      associativeMapsInclusion q ≫ (pre algebraRetraction).app X := by
    rw [hr, ← hG, curry_pre_app]
  obtain ⟨c, hc, -⟩ := exists_overMappingSpace_precomp (p := q) associativeInclusion.{u}
    (a := associativeInclusion) (b := reflectionMap) (by
      rw [reflectionMap_eq, reassoc_of% inclusion_comp_retraction])
  have hpre {P P' P'' : SSet.{u}} (k : P ⟶ P') (l : P' ⟶ P'') :
      (pre l).app X ≫ (pre k).app X = (pre (k ≫ l)).app X :=
    (congrArg (fun t ↦ t.app X) (pre_map k l)).symm
  have q₁ : (AssociativeMaps q).Quasicategory :=
    have : InnerFibration (Over.mk q).hom := ‹InnerFibration q›
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have q₂ : (overMappingSpace (Over.mk reflectionMap.{u}) (Over.mk q)).Quasicategory :=
    have : InnerFibration (Over.mk q).hom := ‹InnerFibration q›
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have q₃ : (ReflectedAlgebras q).Quasicategory := quasicategory_mapsOverSubcomplex _ _ _
  let ι : ReflectedAlgebras q ⟶ overMappingSpace (Over.mk reflectionMap.{u}) (Over.mk q) :=
    Subcomplex.ι _
  have hι : ι ≫ pullback.fst ((ihom (nerve LeftModuleOperators.{u})).map q)
      (functionSpaceDiagramPoint reflectionMap) = mapsOverInclusion _ _ _ := rfl
  have h₁ : r ≫ ι ≫ c = 𝟙 _ := by
    refine overMappingSpace_hom_ext ?_
    rw [Category.assoc, Category.assoc, hc, reassoc_of% hι, reassoc_of% hr', hpre,
      inclusion_comp_retraction, pre_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have h₂ : functionSpaceIsoClass ι = functionSpaceIsoClass (((ι ≫ c) ≫ r) ≫ ι) := by
    refine functionSpaceIsoClass_eq_of_homotopy (H := unitHomotopy) unitHomotopy_comp_reflectionMap
      (mapsOverInclusion_comp_map _ _ _) (fun k x ↦ ?_) ?_ ?_
    · have h := prop_of_mapsOverSubcomplex k
      exact h x
    · rw [reflection.reflectionHomotopy.ι₀_homotopy, pre_id]
      exact hι.trans (Category.comp_id _).symm
    · rw [Category.assoc, hι, Category.assoc, Category.assoc, hr', reassoc_of% hc, hpre,
        reassoc_of% hι]
      exact congrArg (fun k ↦ _ ≫ (pre k).app X) reflectionMap_eq.symm
  refine ⟨r, (categoricalEquivalences_iff_exists_inverse r).2 ⟨ι ≫ c, by rw [h₁], ?_⟩, hr'⟩
  refine (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ?_
  refine HigherToposTheory.PresheafToposCotensors.areHomotopic_of_comp_fullSubcategory_ι _ ?_
  exact ((HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂.symm)

/-- The edges of the left module operad given by the inert morphisms to `m`. -/
@[expose] def LeftModuleOperators.inertEdgesToModule :
    Set ((Δ[1] : SSet.{u}) ⟶ nerve LeftModuleOperators.{u}) :=
  {e | ∃ (s : LeftModuleOperators.{u}) (g : s ⟶ moduleColor),
    FinitePointed.IsInert (projection.map g) ∧ e = SSet.yonedaEquiv.symm (operatorEdge g).edge}

private theorem quasicategory_maps {P Y S : SSet.{u}} [Y.Quasicategory] (b : P ⟶ S) (p : Y ⟶ S)
    [InnerFibration p] : (overMappingSpace (Over.mk b) (Over.mk p)).Quasicategory :=
  have : InnerFibration (Over.mk p).hom := ‹InnerFibration p›
  HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _

private instance isClosedUnderIsomorphisms_operadMap [X.Quasicategory] {P : SSet.{u}}
    (p : P ⟶ FinitePointed.nerve.{u}) (r : X ⟶ FinitePointed.nerve.{u}) :
    ObjectProperty.IsClosedUnderIsomorphisms fun F : (overMappingSpace (Over.mk p)
      (Over.mk r)).HomotopyCategory ↦ IsOperadMap p r
        (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left :=
  isClosedUnderIsomorphisms_operadMapProperty

private theorem isClosedUnderIsomorphisms_moduleArrows [X.Quasicategory]
    [(cocartesianArrows q unitHomotopy.{u}).Quasicategory]
    [InnerFibration (cocartesianArrows.target q unitHomotopy ≫ pullback.snd q reflectionMap)] :
    ObjectProperty.IsClosedUnderIsomorphisms fun F : (overMappingSpace
        (Over.mk (algebraSection hA ≫ pullback.snd _ _))
        (Over.mk (cocartesianArrows.target q unitHomotopy ≫
          pullback.snd q reflectionMap))).HomotopyCategory ↦
      IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad)
        ((overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left ≫ arrowSource) := by
  have := quasicategory_maps (algebraSection hA ≫ pullback.snd _ _)
    (cocartesianArrows.target q unitHomotopy ≫ pullback.snd q reflectionMap)
  exact isClosedUnderIsomorphisms_mapsOver_comp (c := leftModuleOperad)
    (by rw [algebraSection_snd]) (by rw [← Category.assoc, arrowSource_comp, arrowTarget_comp])

private theorem isClosedUnderIsomorphisms_algebras [X.Quasicategory] [InnerFibration q] :
    ObjectProperty.IsClosedUnderIsomorphisms fun F : (AssociativeMaps q).HomotopyCategory ↦
      IsOperadMap (associativeInclusion ≫ leftModuleOperad) (q ≫ leftModuleOperad)
        (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left := by
  have := quasicategory_maps associativeInclusion q
  have h := isClosedUnderIsomorphisms_mapsOver_comp (g := 𝟙 X) (a := associativeInclusion) (p := q)
    (c := leftModuleOperad) rfl (Category.id_comp _)
    (Q := IsOperadMap (associativeInclusion ≫ leftModuleOperad) (q ≫ leftModuleOperad))
  exact (congrArg ObjectProperty.IsClosedUnderIsomorphisms
    (funext fun _ ↦ congrArg (IsOperadMap _ _) (Category.comp_id _))).mp h

private theorem isPullback_comp_mono {C : Type*} [Category* C] {P Y Z W W' : C} {f : P ⟶ Y}
    {g : P ⟶ Z} {h : Y ⟶ W} {k : Z ⟶ W} (sq : IsPullback f g h k) (i : W ⟶ W') [Mono i] :
    IsPullback f g (h ≫ i) (k ≫ i) :=
  ⟨⟨by rw [reassoc_of% sq.w]⟩, ⟨PullbackCone.isLimitOfCompMono h k i _ sq.isLimit⟩⟩

/-- The target map takes the section of arrows from a left module to a map that sends the universal
morphisms to equivalences. -/
private theorem isEquivalenceEdge_target [X.Quasicategory] (hq : IsCocartesianFibration q)
    (F : nerve LeftModuleOperators.{u} ⟶ cocartesianArrows q unitHomotopy)
    (hF : F ≫ cocartesianArrows.base q unitHomotopy = 𝟙 _)
    (h : IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad) (F ≫ arrowSource))
    (s : (nerve LeftModuleOperators.{u}) _⦋0⦌) :
    IsEquivalenceEdge (lift (SSet.const s) (𝟙 _) ≫ unitHomotopy ≫ F ≫
      cocartesianArrows.target q unitHomotopy ≫ pullback.fst _ _) := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have h₁ := cocartesianArrows.isCocartesianEdge_ι₁_arrow (q := q)
    (lift (SSet.const s) (𝟙 _) ≫ unitHomotopy ≫ F) (by
      have := isCocartesianEdge_unit hq (F ≫ arrowSource)
        (by rw [Category.assoc, arrowSource_comp, hF]) h s
      simpa only [Category.assoc] using this)
  rw [cocartesianArrows.target_fst]
  have h₂ : ((lift (SSet.const s) (𝟙 _) ≫ unitHomotopy ≫ F) ≫ ι₁ ≫
      cocartesianArrows.arrow q unitHomotopy) ≫ q = SSet.const (reflectionMap.app (op ⦋0⦌) s) := by
    have e : (ι₁ ≫ cocartesianArrows.arrow q unitHomotopy) ≫ q =
        cocartesianArrows.base q unitHomotopy ≫ reflectionMap := by
      rw [Category.assoc, cocartesianArrows.arrow_comp, ι₁_comp_assoc]
    rw [Category.assoc, e, Category.assoc, Category.assoc, reassoc_of% hF,
      unitHomotopy_comp_reflectionMap, lift_fst_assoc, SSet.const_comp]
  have h₃ := isEquivalenceEdge_of_comp_eq_const _ h₁ h₂
  simpa only [Category.assoc] using h₃

/-- Composition with the target map goes from the sections that start at a left module to the maps
that send all universal morphisms to equivalences. It is a categorical fibration, and its fiber
consists of the sections with a given target. -/
private theorem exists_targetMap [X.Quasicategory] (hq : IsCocartesianFibration q) :
    ∃ π : ModuleArrows hA ⟶ ReflectedAlgebras q,
      π ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫
        (ihom _).map (cocartesianArrows.target q unitHomotopy ≫ pullback.fst _ _) ∧
      HigherToposTheory.SimplicialMap.IsCategoricalFibration π ∧
      ∃ (t : (ReflectedAlgebras q) _⦋0⦌) (j : (mapsOverSubcomplex (algebraSection hA)
          (cocartesianArrows.target q unitHomotopy)
          fun F ↦ IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad)
            (F ≫ arrowSource) : SSet.{u}) ⟶ ModuleArrows hA),
        (mapsOverInclusion _ _ _).app (op ⦋0⦌) t =
          functionSpaceVertexEquiv _ _ (algebraRetraction ≫ A) ∧
        j ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ∧
          IsPullback j (stdSimplex.isTerminalObj₀.from _) π (SSet.const t) := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let T := cocartesianArrows.target q unitHomotopy.{u}
  let QW (F : nerve LeftModuleOperators.{u} ⟶ pullback q reflectionMap) : Prop :=
    ∀ s : (nerve LeftModuleOperators.{u}) _⦋0⦌,
      IsEquivalenceEdge (lift (SSet.const s) (𝟙 _) ≫ unitHomotopy ≫ F ≫ pullback.fst _ _)
  let b := algebraSection hA ≫ pullback.snd _ _
  obtain ⟨π, hπ⟩ := exists_comp_mapsOverInclusion (a := b) (p := pullback.snd q reflectionMap)
    (Q := QW) ((mapsOverInclusion b (T ≫ pullback.snd _ _)
      fun F ↦ IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad) (F ≫ arrowSource)) ≫
        (ihom _).map T) (by
      rw [Category.assoc, ← Functor.map_comp, mapsOverInclusion_comp_map]) fun t s ↦ by
      have h := prop_of_mapsOverSubcomplex t
      have h' := comp_eq_of_mapsOverSubcomplex t
      have e := functionSpaceVertexEquiv_symm_map T ((mapsOverInclusion b (T ≫ pullback.snd _ _)
        fun F ↦ IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad)
          (F ≫ arrowSource)).app (op ⦋0⦌) t)
      refine (congrArg (fun F ↦ IsEquivalenceEdge (lift (SSet.const s) (𝟙 _) ≫ unitHomotopy ≫
        F ≫ pullback.fst _ _)) e).mpr ?_
      have h₁ := isEquivalenceEdge_target hq _ (by
        rw [← arrowTarget_comp]
        exact h'.trans (algebraSection_snd hA)) h s
      simpa only [Category.assoc] using h₁
  obtain ⟨e, he⟩ := exists_mapsOverSubcomplex_iso_of_isPullback
    (IsPullback.of_hasPullback q reflectionMap.{u}) (a := b) (a' := reflectionMap)
    ((congrArg (· ≫ _) (algebraSection_snd hA)).trans (Category.id_comp _)) (Q := QW)
    (Q' := fun F ↦ ∀ s : (nerve LeftModuleOperators.{u}) _⦋0⦌,
      IsEquivalenceEdge (lift (SSet.const s) (𝟙 _) ≫ unitHomotopy ≫ F)) fun F _ ↦ Iff.rfl
  have : InnerFibration (cocartesianArrows.base q unitHomotopy.{u}) :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge _).1
      (cocartesianArrows.isCocartesianFibration_base hq)).1
  have : InnerFibration (T ≫ pullback.snd q reflectionMap) := by rwa [arrowTarget_comp]
  have : (cocartesianArrows q unitHomotopy.{u}).Quasicategory :=
    quasicategory_of_innerFibration (cocartesianArrows.base q unitHomotopy)
  have : (pullback q reflectionMap.{u}).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q reflectionMap)
  have := quasicategory_maps b (T ≫ pullback.snd q reflectionMap)
  have := quasicategory_maps b (pullback.snd q reflectionMap)
  have := isClosedUnderIsomorphisms_moduleArrows (q := q) hA
  have hfib : HigherToposTheory.SimplicialMap.IsCategoricalFibration π :=
    isCategoricalFibration_mapsOverSubcomplex
      ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2
        (cocartesianArrows.categoricalFibrations_target hq)) hπ
  obtain ⟨t, ht, j, hj, sq⟩ := exists_isPullback_mapsOverSubcomplex hπ (fun s ↦ by
    have h : lift (SSet.const s) (𝟙 _) ≫ unitHomotopy ≫ algebraRetraction =
        SSet.const (algebraRetraction.app (op ⦋0⦌) s) := by
      rw [reflection.homotopy_comp_retraction, lift_fst_assoc, SSet.const_comp]
    rw [algebraSection_fst, reassoc_of% h, SSet.const_comp]
    exact HigherToposTheory.isEquivalenceEdge_const _)
  refine ⟨π ≫ e.hom, by rw [Category.assoc, he, reassoc_of% hπ, ← Functor.map_comp], ?_,
    e.hom.app _ t, j, ?_, hj, ?_⟩
  · rw [HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations] at hfib ⊢
    exact MorphismProperty.comp_mem _ _ _ hfib (MorphismProperty.of_isIso _ _)
  · have h₁ := congrArg (fun k ↦ k.app (op ⦋0⦌) t) he
    have h₂ : (mapsOverInclusion b (pullback.snd q reflectionMap) QW).app (op ⦋0⦌) t =
        functionSpaceVertexEquiv _ _ (algebraSection hA) :=
      (Equiv.symm_apply_eq _).1 ((functionSpaceVertexEquiv_symm_mapsOverInclusion t).trans ht)
    refine h₁.trans ((congrArg (((ihom _).map (pullback.fst q reflectionMap)).app _) h₂).trans ?_)
    rw [functionSpaceVertexEquiv_post, algebraSection_fst]
  · have := isPullback_comp_mono sq e.hom
    rwa [SSet.const_comp] at this

private theorem sectionOfVertex_eq_left {Y S : SSet.{u}} (p : Y ⟶ S)
    (σ : (overMappingSpace (Over.mk (𝟙 S)) (Over.mk p)) _⦋0⦌) :
    HigherToposTheory.sectionOfVertex p σ = (overMappingSpaceVertexEquiv _ _ σ).left :=
  (Fibrations.sectionOfVertex_eq p σ).trans (functionSpaceVertexEquiv_symm_mapsOverInclusion
    (Q := fun _ ↦ True) ⟨σ, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 trivial⟩)

/-- Left modules over a fixed algebra are the sections of `FixedAlgebra hA` that send the inert
morphisms with target `m` to locally coCartesian edges. -/
theorem FixedAlgebra.exists_categoricalEquivalence_edgeCocartesianSections [X.Quasicategory]
    (hq : IsCocartesianFibration q) (hX : IsInfinityOperad (q ≫ leftModuleOperad))
    (a : (LeftModuleAlgebras q) _⦋0⦌)
    (ha : (relativeAlgebraInclusion leftModuleOperad associativeInclusion q).app (op ⦋0⦌) a =
      functionSpaceVertexEquiv _ _ A) :
    ∃ m : LeftModulesOver q a ⟶ (HigherToposTheory.edgeCocartesianSections (FixedAlgebra.base hA)
        inertEdgesToModule : SSet.{u}), categoricalEquivalences m ∧
      m ≫ (HigherToposTheory.edgeCocartesianSections _ _).ι ≫ pullback.fst _ _ ≫
          (ihom _).map (FixedAlgebra.object hA) =
        pullback.fst _ _ ≫ relativeAlgebraInclusion leftModuleOperad (𝟙 _) q := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  obtain ⟨s, f, F, hf, hF, hfF, hfT⟩ := exists_moduleArrows hA hq
  obtain ⟨σ, hσ, hσ'⟩ := exists_sourceMap hA hq
  obtain ⟨r, hr, hr'⟩ := exists_reflectedAlgebras (q := q)
  obtain ⟨π, hπ, hfib, t, j, ht, hj, sq⟩ := exists_targetMap hA hq
  have hsσ : s ≫ σ = 𝟙 _ := by
    rw [← cancel_mono (relativeAlgebraInclusion leftModuleOperad (𝟙 _) q), Category.assoc, hσ',
      ← reassoc_of% hf, ← curry_natural_right, hfF, hF, Category.id_comp]
  have hs : categoricalEquivalences s := by
    refine (categoricalEquivalences.postcomp_iff _ _ hσ).1 ?_
    rw [hsσ]
    exact categoricalEquivalences.id_mem _
  let ι : LeftModuleAlgebras q ⟶ AssociativeMaps q := Subcomplex.ι _
  have hι : ι ≫ associativeMapsInclusion q =
    relativeAlgebraInclusion leftModuleOperad associativeInclusion q := rfl
  have hsq : s ≫ π = (forgetModule q ≫ ι) ≫ r := by
    rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, hπ, ← reassoc_of% hf,
      ← curry_natural_right, hfT, ← curry_pre_app, hF, Category.assoc, Category.assoc, hr',
      reassoc_of% hι, reassoc_of% (forgetModule_comp_inclusion q), reflectionMap_eq]
    exact congrArg (fun k ↦ relativeAlgebraInclusion leftModuleOperad (𝟙 _) q ≫ k.app X)
      (pre_map _ _)
  have ha' : r.app _ (ι.app _ a) = t := by
    refine (mono_iff_injective ((mapsOverInclusion _ _ _).app _)).1 inferInstance
      (Eq.trans ?_ ht.symm)
    refine (congrArg (fun k ↦ k.app (op ⦋0⦌) (ι.app _ a)) hr').trans ?_
    exact (congrArg (((pre algebraRetraction).app X).app _) ha).trans
      (functionSpaceVertexEquiv_pre _ _)
  let u : (LeftModulesOver q a : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have sq₁ : IsPullback (pullback.fst (forgetModule q) (SSet.const a)) u
      (forgetModule q ≫ ι) (SSet.const (ι.app _ a)) := by
    have h := isPullback_comp_mono
      (IsPullback.of_hasPullback (forgetModule q) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)) ι
    rw [SSet.const_comp] at h
    exact stdSimplex.isTerminalObj₀.hom_ext (pullback.snd _ _) u ▸ h
  have q₁ : (AssociativeMaps q).Quasicategory := quasicategory_maps _ _
  have q₂ : (ReflectedAlgebras q).Quasicategory := quasicategory_mapsOverSubcomplex _ _ _
  have := isClosedUnderIsomorphisms_algebras (q := q)
  have q₃ : (LeftModuleAlgebras q).Quasicategory := quasicategory_mapsOverSubcomplex _ _ _
  have hiso : quasicategoryIsofibrations (forgetModule q ≫ ι) := by
    refine (categoricalFibrations_iff_quasicategoryIsofibrations _).1
      (MorphismProperty.comp_mem _ _ _
        (isCartesianFibration_forgetModule hq hX).categoricalFibrations ?_)
    exact (categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (HigherToposTheory.quasicategoryIsofibrations_fullSubcategory_ι
        fun F : (AssociativeMaps q).HomotopyCategory ↦
          IsOperadMap (associativeInclusion ≫ leftModuleOperad) (q ≫ leftModuleOperad)
            (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left)
  have hiso' : quasicategoryIsofibrations π :=
    (categoricalFibrations_iff_quasicategoryIsofibrations _).1
      ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 hfib)
  have hc : SSet.const (ι.app _ a) ≫ r = 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const t := by
    rw [SSet.const_comp, ha', Category.id_comp]
  let m₀ := sq.lift (pullback.fst (forgetModule q) (SSet.const a) ≫ s) u (by
    rw [Category.assoc, hsq, ← Category.assoc, sq₁.w, Category.assoc, hc, Category.id_comp])
  have hm₀ : categoricalEquivalences m₀ :=
    HigherToposTheory.categoricalEquivalences_of_pullbackMap sq₁.flip sq.flip hiso hiso' hc hsq.symm
      (categoricalEquivalences.id_mem _) hr hs (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (sq.lift_fst _ _ _)
  have hA' : IsOperadMap (associativeInclusion ≫ leftModuleOperad) (q ≫ leftModuleOperad) A := by
    have h := prop_of_mapsOverSubcomplex a
    exact (congrArg (IsOperadMap _ _) ((Equiv.symm_apply_eq _).2 ha)).mp h
  obtain ⟨e, he⟩ := exists_mapsOverSubcomplex_iso_of_isPullback (FixedAlgebra.isPullback hA)
    (a := 𝟙 _) (a' := algebraSection hA) (Category.id_comp _)
    (Q := fun F ↦ ∀ e ∈ inertEdgesToModule, IsLocallyCocartesianEdge (FixedAlgebra.base hA) (e ≫ F))
    (Q' := fun F ↦ IsOperadMap (𝟙 _ ≫ leftModuleOperad) (q ≫ leftModuleOperad) (F ≫ arrowSource))
    fun F hF ↦ by
      rw [Category.assoc, FixedAlgebra.toArrows_source, isOperadMap_object_iff hq hX hA' F hF]
      refine ⟨fun h s g hg ↦ h _ ⟨s, g, hg, rfl⟩, ?_⟩
      rintro h _ ⟨s, g, hg, rfl⟩
      exact h g hg
  have hE : HigherToposTheory.edgeCocartesianSections (FixedAlgebra.base hA) inertEdgesToModule =
      mapsOverSubcomplex (𝟙 _) (FixedAlgebra.base hA) fun F ↦ ∀ e ∈ inertEdgesToModule,
        IsLocallyCocartesianEdge (FixedAlgebra.base hA) (e ≫ F) := by
    refine congrArg (HigherToposTheory.fullSubcategory _) (funext fun x ↦ propext ?_)
    refine forall₂_congr fun e _ ↦
      (Fibrations.isCocartesianEdge_sectionEdge_iff _ _ _).trans ?_
    rw [sectionOfVertex_eq_left]
  rw [hE]
  refine ⟨m₀ ≫ e.inv, categoricalEquivalences.comp_mem _ _ hm₀
    (MorphismProperty.of_isIso _ _), ?_⟩
  have h₁ := (Iso.inv_comp_eq _).2 he.symm
  have h₂ : m₀ ≫ mapsOverInclusion _ _ _ ≫ (ihom _).map arrowSource =
      pullback.fst (forgetModule q) (SSet.const a) ≫
        relativeAlgebraInclusion leftModuleOperad (𝟙 _) q := by
    rw [← hj, Category.assoc, sq.lift_fst_assoc, ← hσ', Category.assoc, reassoc_of% hsσ]
  rw [← h₂, ← h₁, ← FixedAlgebra.toArrows_source, Functor.map_comp]
  simp only [Category.assoc]
  rfl

end Comparison

end HigherAlgebra
