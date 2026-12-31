module

public import HigherToposTheory.Chapter3.MarkedMappingOverPoint
public import HigherToposTheory.Chapter3.MarkingEnlargement
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter3.LeftConeCartesianRestriction
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-!
# Existence of localization at a collection of edges

Higher Algebra, Remark 1.3.4.2 (September 18, 2017, p. 108).
The mapping object out of the marked source is a full subcategory of the functor category.
A marked anodyne replacement induces a trivial Kan fibration onto this mapping object.
To identify the essential image, we also check that taking a given edge to an equivalence
is invariant under isomorphism in the homotopy category of the functor category.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open ArrowHomotopyComparison
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

noncomputable section

variable {C D E : SSet.{u}}

private abbrev markedSource (W : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop) :=
  overPoint (ofEdges C {s | ∃ (x y : C _⦋0⦌) (e : C.Edge x y), W e ∧ yonedaEquiv.symm e.edge = s})

variable {W : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop}

private theorem marked_iff_iso [E.Quasicategory] {x y : E _⦋0⦌} (a : E.Edge x y) :
    yonedaEquiv.symm a.edge ∈ (naturalOverPoint E).left.marked ↔ IsIso (homMk a) :=
  isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀ a

private theorem preserves_iff [E.Quasicategory] (F : C ⟶ E) :
    (∀ s ∈ (markedSource W).left.marked, s ≫ F ∈ (naturalOverPoint E).left.marked) ↔
      InvertsMorphisms W F := by
  constructor
  · intro h x y e he
    rw [← marked_iff_iso, Edge.map_edge, ← yonedaEquiv_symm_comp]
    exact h _ (Or.inl ⟨x, y, e, he, rfl⟩)
  · rintro h _ (⟨x, y, e, he, rfl⟩ | ⟨v, rfl⟩)
    · rw [yonedaEquiv_symm_comp]
      exact (marked_iff_iso (e.map F)).mpr (h e he)
    · rw [SSet.const_comp]
      exact (naturalOverPoint E).left.const_mem _

/-- Restrict the isomorphism along each edge and evaluate the resulting isomorphism
of arrows in the homotopy category of the target. -/
private theorem iso_inverts [E.Quasicategory] {F G : C ⟶ E}
    (h : HomotopyCategory.mk (functionSpaceVertexEquiv C E F) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv C E G))
    (hF : InvertsMorphisms W F) : InvertsMorphisms W G := by
  intro x y e he
  let a := yonedaEquiv.symm e.edge
  let v (K : C ⟶ E) := functionSpaceVertexEquiv Δ[1] E (a ≫ K)
  have test (K : C ⟶ E) : IsIso (homMk (evaluatedEdge (v K))) ↔
      IsIso (homMk (e.map K)) := by
    rw [← marked_iff_iso, ← marked_iff_iso]
    have ev : (evaluatedEdge (v K)).edge = (e.map K).edge := by
      rw [evaluatedEdge_edge_uncurry]
      change yonedaEquiv (uncurry' (curry' (a ≫ K))) = _
      rw [uncurry'_curry', yonedaEquiv_comp, Edge.map_edge]
      simp [a]
    exact iff_of_eq (congrArg (fun s ↦ yonedaEquiv.symm s ∈ (naturalOverPoint E).left.marked) ev)
  let j := (mapHomotopyCategory ((pre a).app E)).mapIso h
  let t := (comparison E).mapIso
    (eqToIso (congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre a F).symm) ≪≫
      j ≪≫ eqToIso (congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre a G)))
  exact (test G).mp ((Arrow.isIso_hom_iff_isIso_hom_of_isIso t.hom).mp ((test F).mpr (hF e he)))

/-- A monomorphism onto a full subcategory is fully faithful. -/
private theorem fullyFaithful_of_range {X Y : SSet.{u}} [Y.Quasicategory] (f : X ⟶ Y) [Mono f]
    (P : ObjectProperty Y.HomotopyCategory) (h : Subcomplex.range f = fullSubcategory Y P) :
    SimplicialMap.IsFullyFaithful f := by
  have hι : SimplicialMap.IsFullyFaithful (Subcomplex.range f).ι := by
    rw [h]
    exact isFullyFaithful_fullSubcategory_ι P
  have he : SimplicialMap.IsCategoricalEquivalence (Subcomplex.toRange f) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).mpr
      (categoricalEquivalences.of_isIso _)
  exact Subcomplex.toRange_ι f ▸ ((SimplicialMap.isGeometricEquivalence_iff _).mp he).1.comp hι

private theorem inverts_post {f : C ⟶ D} (hf : InvertsMorphisms W f) (G : D ⟶ E) :
    InvertsMorphisms W (f ≫ G) := by
  intro x y a ha
  have ha' : IsIso (homMk (a.map f)) := hf a ha
  change IsIso (homMk ((a.map f).map G))
  rw [← mapHomotopyCategory_map_homMk]
  exact (mapHomotopyCategory G).map_isIso (homMk (a.map f))

variable [D.Quasicategory] [E.Quasicategory]

private theorem markedVertex (F : C ⟶ E) :
    functionSpaceVertexEquiv C E F ∈
      (Subcomplex.range (flatMapOverPointInclusion (markedSource W) (naturalOverPoint E))).obj
        (op ⦋0⦌) ↔ InvertsMorphisms W F := by
  erw [range_flatMapOverPointInclusion, mem_fullSubcategory_obj_zero]
  change (∀ s ∈ (markedSource W).left.marked,
    s ≫ (functionSpaceVertexEquiv C E).symm (functionSpaceVertexEquiv C E F) ∈
      (naturalOverPoint E).left.marked) ↔ _
  rw [Equiv.symm_apply_apply, preserves_iff]

/-- Factor ordinary precomposition through the full subcategory cut out by the marking. -/
private theorem fullyFaithful_restriction
    (i : markedSource W ⟶ naturalOverPoint D) (hi : markedAnodyne i.left) :
    SimplicialMap.IsFullyFaithful ((pre i.left.hom).app E) := by
  let t := flatMapOverPrecomp i (naturalOverPoint E)
  let j := flatMapOverPointInclusion (markedSource W) (naturalOverPoint E)
  let e := flatMapOverPointIso D E
  have hp : e.inv ≫ t ≫ j = (pre i.left.hom).app E := by
    rw [flatMapOverPointInclusion_precomp]
    have hd : flatMapOverPointInclusion (naturalOverPoint D) (naturalOverPoint E) =
        e.hom := (flatMapOverPointIso_hom D E).symm
    rw [hd]
    exact e.inv_hom_id_assoc ((pre (i.left.hom : C ⟶ D)).app E)
  have he : categoricalEquivalences (e.inv ≫ t) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_flatMapOverPrecomp i hi (isCartesianFibration_toPoint E))
  have hff := ((SimplicialMap.isGeometricEquivalence_iff _).mp
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)).1
  rw [← hp, ← Category.assoc]
  have hr := range_flatMapOverPointInclusion (markedSource W) (naturalOverPoint E)
  have : ((ihom (markedSource W).left.obj).obj (naturalOverPoint E).left.obj).Quasicategory :=
    inferInstanceAs (((ihom C).obj E).Quasicategory)
  have : Mono j := mono_comp _ _
  exact hff.comp (fullyFaithful_of_range j _ hr)

/-- Surjectivity on vertices gives an extension with the specified restriction on the nose. -/
private theorem extends_of_inverts (i : markedSource W ⟶ naturalOverPoint D)
    (hi : markedAnodyne i.left) {F : C ⟶ E} (h : InvertsMorphisms W F) :
    ∃ G : D ⟶ E, i.left.hom ≫ G = F := by
  obtain ⟨v, hv⟩ := (markedVertex F).mpr h
  obtain ⟨w, hw⟩ := trivialKanFibrations_surjective_app
    (trivialKanFibrations_flatMapOverPrecomp_natural i hi (isCartesianFibration_toPoint E))
      (op ⦋0⦌) v
  let G := (functionSpaceVertexEquiv D E).symm
    ((flatMapOverPointIso D E).hom.app (op ⦋0⦌) w)
  refine ⟨G, (functionSpaceVertexEquiv C E).injective ?_⟩
  have hg : functionSpaceVertexEquiv D E G =
      (flatMapOverPointIso D E).hom.app (op ⦋0⦌) w := Equiv.apply_symm_apply _ _
  erw [← functionSpaceVertexEquiv_pre (i.left.hom : C ⟶ D) G, hg,
    flatMapOverPointIso_hom]
  change ((flatMapOverPointInclusion (naturalOverPoint D) (naturalOverPoint E) ≫
    (pre i.left.hom).app E).app (op ⦋0⦌)) w = _
  erw [← flatMapOverPointInclusion_precomp i (naturalOverPoint E)]
  exact (congrArg ((flatMapOverPointInclusion (markedSource W)
    (naturalOverPoint E)).app (op ⦋0⦌)) hw).trans hv
/-- A marked anodyne replacement of the given edges, with equivalences marked on the target,
exhibits a localization for the original collection. No saturation of `W` is required. -/
public theorem isLocalizationAt_of_markedAnodyne
    (W : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop)
    (i : overPoint (ofEdges C {s | ∃ (x y : C _⦋0⦌) (e : C.Edge x y),
      W e ∧ yonedaEquiv.symm e.edge = s}) ⟶ naturalOverPoint D)
    (hi : markedAnodyne i.left) : IsLocalizationAt W i.left.hom := by
  let f : C ⟶ D := i.left.hom
  have h : InvertsMorphisms W f := (preserves_iff f).mp (fun _ he ↦ i.left.map_mem he)
  change IsLocalizationAt W f
  refine ⟨h, fun E _ ↦ ⟨fullyFaithful_restriction (W := W) i hi, fun F ↦ ?_⟩⟩
  constructor
  · rintro ⟨z, ⟨e⟩⟩
    induction z using HomotopyCategory.rec with
    | mk z =>
      obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv D E).surjective z
      have hx := congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre f G)
      apply iso_inverts (eqToIso hx.symm ≪≫ e)
      exact inverts_post h G
  · intro hF
    obtain ⟨G, rfl⟩ := extends_of_inverts i hi hF
    refine ⟨HomotopyCategory.mk (functionSpaceVertexEquiv D E G), ⟨eqToIso ?_⟩⟩
    exact congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre f G)

/-- HA 1.3.4.2. Any collection of edges admits an inversion in the same universe. -/
public theorem exists_isLocalizationAt (C : SSet.{u}) [C.Quasicategory]
    (W : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory) (f : C ⟶ D), IsLocalizationAt W f := by
  obtain ⟨D, p, hp, i, hi⟩ := exists_markedAnodyne_to_natural (markedSource W)
  have : InnerFibration p := hp.innerFibration
  have : D.Quasicategory := quasicategory_of_innerFibration p
  obtain rfl := stdSimplex.isTerminalObj₀.hom_ext p (stdSimplex.isTerminalObj₀.from D)
  exact ⟨D, inferInstance, i.left.hom, isLocalizationAt_of_markedAnodyne W i hi⟩

end

end HigherAlgebra.Localization
