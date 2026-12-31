module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Localization.InvertingEdges
import HigherAlgebra.Localization.MarkedReplacement
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter7.DirectImageStalks
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# Localizations with a section up to homotopy

Let `L : C ⟶ D` be a functor that inverts a collection `S` of edges, and let `R : D ⟶ C` be a
functor such that `R ≫ L` is homotopic to the identity. We show that `L` is the localization of `C`
at `S` if `L ≫ R ≫ F` is homotopic to `F` for every functor `F` that inverts `S`.

The proof compares `L` with an arbitrary localization `q` at `S`. The functor `L` factors through
`q`, and `R ≫ q` is an inverse of the second factor.

There are two applications. If `L` has a fully faithful left adjoint, then `L` is the localization
at the edges that it inverts, and the left adjoint identifies `D` with each localization of `C` at
these edges. If `L` is a localization at `S` and `S'` is a collection between `S` and the edges
inverted by `L`, then `L` is a localization at `S'`.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.SliceClassification
open HigherToposTheory.PresheafToposCotensors (areHomotopic_pre_app)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {C D E : SSet.{u}} {S S' : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop} {L L' : C ⟶ D} {R : D ⟶ C}

/-- Homotopic functors invert the same edges. -/
theorem invertsMorphisms_iff_of_areHomotopic [E.Quasicategory] {F G : C ⟶ E}
    (h : AreHomotopic F G) : InvertsMorphisms S F ↔ InvertsMorphisms S G :=
  forall₄_congr fun _ _ e _ ↦ h.isIso_homMk_map_iff e

/-- A functor that inverts `S` factors, up to homotopy, through each localization at `S`. -/
theorem exists_areHomotopic_comp_of_isLocalizationAt [E.Quasicategory] (hL : IsLocalizationAt S L)
    {F : C ⟶ E} (hF : InvertsMorphisms S F) : ∃ k : D ⟶ E, AreHomotopic (L ≫ k) F := by
  obtain ⟨G, ⟨e⟩⟩ := ((hL.2 E).2 F).2 hF
  induction G using HomotopyCategory.rec with | mk G => ?_
  obtain ⟨k, rfl⟩ := (functionSpaceVertexEquiv D E).surjective G
  refine ⟨k, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (Quotient.sound ⟨eqToIso ?_ ≪≫ e⟩)⟩
  exact congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre L k).symm

/-- A functor that is homotopic to a localization is a localization. -/
theorem isLocalizationAt_of_areHomotopic [D.Quasicategory] (hL : IsLocalizationAt S L)
    (h : AreHomotopic L L') : IsLocalizationAt S L' := by
  refine (isLocalizationAt_iff_precomposition _ _).2 fun E _ ↦ ?_
  have : ((ihom C).obj E).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom D).obj E).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h' := areHomotopic_pre_app h E
  obtain ⟨e⟩ := h'.nonempty_mapHomotopyCategory_iso
  refine ⟨(hL.2 E).1.of_areHomotopic h', fun F ↦ ?_⟩
  rw [← (hL.2 E).2 F, Functor.essImage_eq_of_natIso e]

/-- Let `L` be a functor that inverts `S`, and let `R` be a section of `L` up to homotopy. If
`L ≫ R ≫ F` is homotopic to `F` for every functor `F` that inverts `S`, then `L` is the localization
at `S`. -/
theorem isLocalizationAt_of_areHomotopic_section [C.Quasicategory] [D.Quasicategory]
    (hL : InvertsMorphisms S L) (hR : AreHomotopic (R ≫ L) (𝟙 D))
    (h : ∀ (E : SSet.{u}) [E.Quasicategory] (F : C ⟶ E), InvertsMorphisms S F →
      AreHomotopic (L ≫ R ≫ F) F) : IsLocalizationAt S L := by
  obtain ⟨D', _, q, hq⟩ := exists_isLocalizationAt C S
  obtain ⟨k, hk⟩ := exists_areHomotopic_comp_of_isLocalizationAt hq hL
  refine isLocalizationAt_of_areHomotopic
    (isLocalizationAt_comp_of_categoricalEquivalences hq (g := k) ?_) hk
  refine (categoricalEquivalences_iff_exists_inverse k).2 ⟨R ≫ q,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_of_isLocalizationAt hq ?_),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ?_⟩
  · rw [Category.comp_id, ← Category.assoc]
    exact (hk.comp_right (R ≫ q)).trans (h D' q hq.1)
  · rw [Category.assoc]
    exact (hk.comp_left R).trans hR

/-- A localization at `S` is a localization at every larger collection of edges that it inverts. -/
theorem IsLocalizationAt.mono (hL : IsLocalizationAt S L)
    (hS : ∀ ⦃x y : C _⦋0⦌⦄ (e : C.Edge x y), S e → S' e) (hL' : InvertsMorphisms S' L) :
    IsLocalizationAt S' L := by
  refine ⟨hL', fun E _ ↦ ⟨(hL.2 E).1, fun F ↦ ⟨fun hF ↦ ?_, fun hF ↦
    ((hL.2 E).2 F).2 fun x y e he ↦ hF e (hS e he)⟩⟩⟩
  obtain ⟨k, hk⟩ := exists_areHomotopic_comp_of_isLocalizationAt hL (((hL.2 E).2 F).1 hF)
  refine (invertsMorphisms_iff_of_areHomotopic hk).1 fun x y e he ↦ ?_
  have := hL' e he
  exact (mapHomotopyCategory k).map_isIso (homMk (e.map L))

/-! ### Right adjoints of fully faithful functors -/

variable [C.Quasicategory] [D.Quasicategory]

/-- If `R` is a fully faithful left adjoint of `L`, then there is a natural transformation from
`L ≫ R` to the identity whose components are inverted by `L`. -/
theorem exists_counit_isIso_map (h : IsQuasicategoryLeftAdjoint R L)
    (hR : SimplicialMap.IsFullyFaithful R) :
    ∃ ε : SSet.Homotopy (L ≫ R) (𝟙 C), ∀ x, IsIso (homMk ((homEdge ε x).map L)) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation R L).1 h
  obtain ⟨ε, hε, hε'⟩ := exists_counit η hη
  refine ⟨ε, fun x ↦ ?_⟩
  obtain ⟨ff⟩ := hR.ordinary
  have := ff.full
  have := ff.faithful
  -- The component of `ε` at an object of the image of `R` is invertible.
  let y := L.app (op ⦋0⦌) x
  have h₁ : IsIso (homMk (homEdge ε (R.app (op ⦋0⦌) y))) := by
    have : IsIso (homMk (homEdge η y)) := isIso_homMk_of_edge_eq (η.component y) _
      (yonedaEquiv.symm.injective ((η.component_yoneda y).trans (homEdge_yoneda η y).symm))
      ((η.isFullyFaithful_iff_isIso_component hη).1 hR y)
    have : IsIso (homMk ((homEdge η y).map R)) :=
      inferInstanceAs (IsIso ((mapHomotopyCategory R).map (homMk (homEdge η y))))
    have e := hε y
    exact IsIso.of_isIso_fac_left (h := 𝟙 _) e
  -- It agrees with the image of the component at `x`.
  have h₂ : homMk (((homEdge ε x).map L).map R) = homMk (homEdge ε (R.app (op ⦋0⦌) y)) := by
    obtain ⟨g, hg⟩ := (mapHomotopyCategory R).map_surjective
      (X := HomotopyCategory.mk _) (Y := HomotopyCategory.mk y)
      (homMk (homEdge ε (R.app (op ⦋0⦌) y)))
    refine Eq.trans (congrArg (mapHomotopyCategory R).map ((hε' _ x).1
      (a₁ := homMk ((homEdge ε x).map L)) (a₂ := g) ?_)) hg
    have := homEdge_naturality ε (homEdge ε x)
    dsimp only
    rw [hg]
    exact this
  have h₃ : IsIso ((mapHomotopyCategory R).map (homMk ((homEdge ε x).map L))) :=
    (congrArg IsIso h₂).mpr h₁
  exact isIso_of_reflects_iso _ (mapHomotopyCategory R)

/-- A functor with a fully faithful left adjoint is the localization at the edges that it
inverts. -/
theorem isLocalizationAt_of_isFullyFaithful_leftAdjoint (h : IsQuasicategoryLeftAdjoint R L)
    (hR : SimplicialMap.IsFullyFaithful R) :
    IsLocalizationAt (fun _ _ e ↦ IsIso (homMk (e.map L))) L := by
  obtain ⟨ε, hε⟩ := exists_counit_isIso_map h hR
  refine isLocalizationAt_of_areHomotopic_section (fun _ _ _ he ↦ he)
    (h.isFullyFaithful_iff_areHomotopic_id.1 hR) fun E _ F hF ↦ ?_
  have := areHomotopic_of_homotopy (homotopyPostcomp F ε) fun x ↦ by
    rw [homEdge_homotopyPostcomp]
    exact hF _ (hε x)
  rwa [Category.id_comp, Category.assoc] at this

/-- Let `R` be a fully faithful left adjoint of `L`. If `f` is a localization at the edges inverted
by `L`, then `R ≫ f` is a categorical equivalence. -/
theorem categoricalEquivalences_leftAdjoint_comp [E.Quasicategory]
    (h : IsQuasicategoryLeftAdjoint R L) (hR : SimplicialMap.IsFullyFaithful R) {f : C ⟶ E}
    (hf : IsLocalizationAt (fun _ _ e ↦ IsIso (homMk (e.map L))) f) :
    categoricalEquivalences (R ≫ f) := by
  obtain ⟨k, k', hk, -, h₁, h₂⟩ :=
    (isLocalizationAt_of_isFullyFaithful_leftAdjoint h hR).exists_comparison hf
  have hR' := h.isFullyFaithful_iff_areHomotopic_id.1 hR
  have e : AreHomotopic (R ≫ f) k := by
    have h' := hR'.comp_right k
    rw [Category.assoc, Category.id_comp] at h'
    exact (hk.comp_left R).symm.trans h'
  exact (categoricalEquivalences_iff_exists_inverse _).2 ⟨k',
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((e.comp_right _).trans h₁),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((e.comp_left _).trans h₂)⟩

end HigherAlgebra.Localization
