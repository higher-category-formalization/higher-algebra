module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherAlgebra.Quasicategory.FiberwiseEquivalence
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence

/-!
# The universal family of maps over a base

Let `a : P ⟶ S` and `p : X ⟶ S` be maps of simplicial sets and let `Q` be a property of maps from
`P` to `X`. A map from `T` to `mapsOverSubcomplex a p Q` is the same as a map `P ⊗ T ⟶ X` over `S`
whose restriction to each vertex of `T` has the property `Q`. The universal such map is
`mapsOverFamily a p Q`.

The file `HigherAlgebra.Quasicategory.MapsOverFamilies` says when the transpose of a single family
`P ⊗ T ⟶ X` factors through `mapsOverSubcomplex a p Q`. Here we apply this criterion to define and
use the universal family, so that maps to `mapsOverSubcomplex a p Q` can be handled without
transposes.

If `F : X ⟶ Y` is a categorical equivalence between isofibrations over `S`, then composition with
`F` is a categorical equivalence between the simplicial sets of all maps over `S`.
-/

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
open MonoidalClosed Opposite SSet
open HigherToposTheory (AreHomotopic fullSubcategory)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {P X S T : SSet.{u}}

/-- The universal family of maps from `P` to `X` over `S` with the property `Q`. -/
@[expose] noncomputable def mapsOverFamily (a : P ⟶ S) (p : X ⟶ S) (Q : (P ⟶ X) → Prop) :
    P ⊗ (mapsOverSubcomplex a p Q : SSet.{u}) ⟶ X :=
  uncurry (mapsOverInclusion a p Q)

variable {a : P ⟶ S} {p : X ⟶ S} {Q : (P ⟶ X) → Prop}

private theorem mapsOverFamily_spec : mapsOverFamily a p Q ≫ p = fst _ _ ≫ a ∧
    ∀ t : (mapsOverSubcomplex a p Q : SSet.{u}) _⦋0⦌,
      Q (lift (𝟙 P) (SSet.const t) ≫ mapsOverFamily a p Q) :=
  (exists_comp_mapsOverInclusion_iff _).1 ⟨𝟙 _, by rw [mapsOverFamily, curry_uncurry,
    Category.id_comp]⟩

/-- The universal family lies over `S`. -/
@[reassoc]
theorem mapsOverFamily_comp : mapsOverFamily a p Q ≫ p = fst _ _ ≫ a :=
  mapsOverFamily_spec.1

/-- The restriction of the universal family to a vertex has the property `Q`. -/
theorem prop_mapsOverFamily (t : (mapsOverSubcomplex a p Q : SSet.{u}) _⦋0⦌) :
    Q (lift (𝟙 P) (SSet.const t) ≫ mapsOverFamily a p Q) :=
  mapsOverFamily_spec.2 t

/-- A composite with the inclusion into all maps, as a family of maps. -/
theorem uncurry_comp_mapsOverInclusion (L : T ⟶ (mapsOverSubcomplex a p Q : SSet.{u})) :
    uncurry (L ≫ mapsOverInclusion a p Q) = P ◁ L ≫ mapsOverFamily a p Q :=
  uncurry_natural_left _ _

/-- A family of maps over `S` with the property `Q` gives a map to `mapsOverSubcomplex a p Q`. -/
theorem exists_whiskerLeft_mapsOverFamily (h : P ⊗ T ⟶ X) (w : h ≫ p = fst _ _ ≫ a)
    (hQ : ∀ t : T _⦋0⦌, Q (lift (𝟙 P) (SSet.const t) ≫ h)) :
    ∃ L : T ⟶ (mapsOverSubcomplex a p Q : SSet.{u}), P ◁ L ≫ mapsOverFamily a p Q = h := by
  obtain ⟨L, hL⟩ := (exists_comp_mapsOverInclusion_iff h).2 ⟨w, hQ⟩
  exact ⟨L, by rw [← uncurry_comp_mapsOverInclusion, hL, uncurry_curry]⟩

/-- Two maps to `mapsOverSubcomplex a p Q` are equal if they give the same family of maps. -/
theorem mapsOverSubcomplex_hom_ext {L L' : T ⟶ (mapsOverSubcomplex a p Q : SSet.{u})}
    (h : P ◁ L ≫ mapsOverFamily a p Q = P ◁ L' ≫ mapsOverFamily a p Q) : L = L' := by
  rw [← cancel_mono (mapsOverInclusion a p Q)]
  apply uncurry_injective
  rwa [uncurry_comp_mapsOverInclusion, uncurry_comp_mapsOverInclusion]

/-- Let `p` be an inner fibration. Two maps to `mapsOverSubcomplex a p Q` are equivalent if their
composites with the inclusion into the simplicial set of all maps over `S` are equivalent. -/
theorem exists_mapsOverSubcomplex_inclusion (a : P ⟶ S) (p : X ⟶ S) [InnerFibration p]
    (Q : (P ⟶ X) → Prop) :
    ∃ j : (mapsOverSubcomplex a p Q : SSet.{u}) ⟶ (mapsOverSubcomplex a p fun _ ↦ True : SSet.{u}),
      P ◁ j ≫ mapsOverFamily a p _ = mapsOverFamily a p Q ∧
        ∀ {T : SSet.{u}} (f g : T ⟶ (mapsOverSubcomplex a p Q : SSet.{u})),
          AreHomotopic (f ≫ j) (g ≫ j) → AreHomotopic f g := by
  have : InnerFibration (Over.mk p).hom := ‹InnerFibration p›
  have : (HigherToposTheory.overMappingSpace (Over.mk a) (Over.mk p)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have h : mapsOverSubcomplex a p Q ≤ mapsOverSubcomplex a p fun _ ↦ True :=
    fun _ _ _ _ ↦ trivial
  refine ⟨Subcomplex.homOfLE h, ?_, fun f g hfg ↦ ?_⟩
  · rw [← uncurry_comp_mapsOverInclusion]
    rfl
  · exact HigherToposTheory.SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩
      (hfg.comp_right (mapsOverSubcomplex a p fun _ ↦ True).ι)

/-- The simplicial set of all maps over `S` is the fiber of composition with `p`. -/
private theorem isPullback_mapsOverInclusion (a : P ⟶ S) (p : X ⟶ S) :
    IsPullback (mapsOverInclusion a p fun _ ↦ True) (stdSimplex.isTerminalObj₀.from _)
      ((ihom P).map p) (functionSpaceDiagramPoint a) := by
  have h (s : PullbackCone ((ihom P).map p) (functionSpaceDiagramPoint a)) :=
    exists_comp_mapsOverInclusion (Q := fun _ ↦ True) s.fst
      (s.condition.trans (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
      fun _ ↦ trivial
  choose L hL using h
  exact ⟨⟨mapsOverInclusion_comp_map _ _ _⟩, ⟨PullbackCone.IsLimit.mk _ L hL
    (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun s m hm _ ↦ by rw [← cancel_mono (mapsOverInclusion a p _), hm, hL]⟩⟩

private theorem isofibrations_ihom_map (P : SSet.{u}) [S.Quasicategory] {p : X ⟶ S}
    (hp : quasicategoryIsofibrations p) : quasicategoryIsofibrations ((ihom P).map p) :=
  LeanFormalizations.Quasicategories.quasicategoryIsofibrations_leibnizCotensor hp
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to P) p
      initialIsInitial)

/-- Composition with an equivalence `F` between isofibrations over `S` is an equivalence between
the simplicial sets of all maps over `S`. -/
theorem exists_categoricalEquivalences_mapsOverSubcomplex {Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] [S.Quasicategory] (a : P ⟶ S) {q : Y ⟶ S}
    (hp : quasicategoryIsofibrations p) (hq : quasicategoryIsofibrations q) {F : X ⟶ Y}
    (w : F ≫ q = p) (hF : categoricalEquivalences F) :
    ∃ φ : (mapsOverSubcomplex a p fun _ ↦ True : SSet.{u}) ⟶
        (mapsOverSubcomplex a q fun _ ↦ True : SSet.{u}),
      P ◁ φ ≫ mapsOverFamily a q _ = mapsOverFamily a p _ ≫ F ∧
        categoricalEquivalences φ := by
  obtain ⟨φ, hφ⟩ := exists_whiskerLeft_mapsOverFamily (a := a) (p := q) (Q := fun _ ↦ True)
    (mapsOverFamily a p (fun _ ↦ True) ≫ F)
    (by rw [Category.assoc, w, mapsOverFamily_comp]) fun _ ↦ trivial
  refine ⟨φ, hφ, categoricalEquivalences_of_isPullback (isofibrations_ihom_map P hp)
    (isofibrations_ihom_map P hq) (by rw [← Functor.map_comp, w])
    (HigherToposTheory.PresheafToposCotensors.categoricalEquivalences_ihom_map hF)
    (isPullback_mapsOverInclusion a p) (isPullback_mapsOverInclusion a q)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (uncurry_injective ?_)⟩
  rw [uncurry_comp_mapsOverInclusion, hφ, uncurry_natural_right, mapsOverFamily]

end HigherAlgebra.Quasicategory
