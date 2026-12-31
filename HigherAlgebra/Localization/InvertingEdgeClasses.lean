module

public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter3.CartesianFibrantNaturalMarking
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
import HigherAlgebra.Localization.InvertingEdges
import HigherAlgebra.Localization.MarkedReplacement
import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
import HigherToposTheory.Chapter3.LeftConeCartesianRestriction
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences

/-!
# Inverting a class of edges

Let `C` be a quasicategory. A functor `f : C ⟶ D` is a localization at a collection of edges of `C`
if, for every quasicategory `E`, precomposition with `f` identifies the functors from `D` to `E`
with the functors from `C` to `E` that invert the collection. This file proves the following.

* If the collection is given as a set `W` of maps `Δ[1] ⟶ C`, a functor inverts it if and only if it
  carries each member of `W` to an equivalence, and a localization at `W` can be recognized by
  precomposition alone.
* Let `f` and `f'` be localizations at the same collection. Every functor `g` such that `f ≫ g` is
  homotopic to `f'` is a categorical equivalence, and any two such functors are homotopic.
* A localization followed by a categorical equivalence is again a localization.
* Mark the edges in `W` and the degenerate edges of `C`. Every fibrant replacement of this marked
  simplicial set over the point is a localization of `C` at `W`. For the proof, compare the given
  replacement with a marked anodyne one: the two differ by a Cartesian equivalence between fibrant
  objects over the point, and such a map is a categorical equivalence.
-/

public section

open CategoryTheory Limits MonoidalClosed SSet HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {C D D' E : SSet.{u}}

/-! ### Sets of maps from the edge -/

/-- An edge is carried to an equivalence by `F` if and only if the map from `Δ[1]` that classifies
it is. -/
theorem isEquivalenceEdge_comp_iff [E.Quasicategory] {x y : C _⦋0⦌} (e : C.Edge x y) (F : C ⟶ E) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge ≫ F) ↔
      IsIso (HomotopyCategory.homMk (e.map F)) := by
  rw [yonedaEquiv_symm_comp, ← Edge.map_edge]
  exact EdgeClass.isEquivalenceEdge_edge_iff _

/-- A functor inverts the edges classified by a set `W` of maps `Δ[1] ⟶ C` if and only if it carries
each member of `W` to an equivalence. -/
theorem invertsMorphisms_mem_iff [E.Quasicategory] {W : Set ((Δ[1] : SSet.{u}) ⟶ C)} {F : C ⟶ E} :
    InvertsMorphisms (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W) F ↔
      ∀ w ∈ W, IsEquivalenceEdge (w ≫ F) := by
  refine ⟨fun h w hw ↦ ?_, fun h _ _ e he ↦ (isEquivalenceEdge_comp_iff e F).1 (h _ he)⟩
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective w
  exact (isEquivalenceEdge_comp_iff (Edge.mk' v) F).2 (h (Edge.mk' v) hw)

/-- A functor is a localization at the edges classified by a set `W` of maps `Δ[1] ⟶ C` if and only
if, for every quasicategory `E`, precomposition with it is fully faithful and its essential image
consists of the functors that carry each member of `W` to an equivalence. -/
theorem isLocalizationAt_mem_iff [D.Quasicategory] {W : Set ((Δ[1] : SSet.{u}) ⟶ C)} {f : C ⟶ D} :
    IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W) f ↔
      ∀ (E : SSet.{u}) [E.Quasicategory],
        SimplicialMap.IsFullyFaithful ((pre f).app E) ∧
        ∀ F : C ⟶ E, (mapHomotopyCategory ((pre f).app E)).essImage
          (HomotopyCategory.mk (functionSpaceVertexEquiv C E F)) ↔
            ∀ w ∈ W, IsEquivalenceEdge (w ≫ F) := by
  rw [isLocalizationAt_iff_precomposition]
  exact forall₂_congr fun E _ ↦ and_congr_right' (forall_congr' fun F ↦
    iff_congr Iff.rfl invertsMorphisms_mem_iff)

/-! ### Uniqueness -/

section Uniqueness

variable {S : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop} {f : C ⟶ D} {f' : C ⟶ D'}

/-- Functors on a localization are homotopic if their restrictions are homotopic. -/
theorem areHomotopic_of_isLocalizationAt [E.Quasicategory] (hf : IsLocalizationAt S f)
    {g g' : D ⟶ E} (h : AreHomotopic (f ≫ g) (f ≫ g')) : AreHomotopic g g' := by
  obtain ⟨ff⟩ := (hf.2 E).1.ordinary
  obtain ⟨e⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hv (k : D ⟶ E) := congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre f k)
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound
    ⟨ff.preimageIso (eqToIso (hv g) ≪≫ e ≪≫ eqToIso (hv g').symm)⟩)

/-- Let `f` and `f'` be localizations of `C` at the same collection of edges. Every functor between
their targets that is compatible with `f` and `f'` up to homotopy is a categorical equivalence. -/
theorem categoricalEquivalences_of_isLocalizationAt [D.Quasicategory] [D'.Quasicategory]
    (hf : IsLocalizationAt S f) (hf' : IsLocalizationAt S f') {g : D ⟶ D'}
    (hg : AreHomotopic (f ≫ g) f') : categoricalEquivalences g := by
  obtain ⟨k, k', hk, -, h, h'⟩ := hf.exists_comparison hf'
  have hgk : AreHomotopic g k := areHomotopic_of_isLocalizationAt hf (hg.trans hk.symm)
  exact (categoricalEquivalences_iff_exists_inverse g).2 ⟨k',
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hgk.comp_right k').trans h),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hgk.comp_left k').trans h')⟩

/-- A localization followed by a categorical equivalence is a localization. -/
theorem isLocalizationAt_comp_of_categoricalEquivalences [D.Quasicategory] [D'.Quasicategory]
    (hf : IsLocalizationAt S f) {g : D ⟶ D'} (hg : categoricalEquivalences g) :
    IsLocalizationAt S (f ≫ g) := by
  refine (isLocalizationAt_iff_precomposition _ _).2 fun E _ ↦ ?_
  have hp : (pre (f ≫ g)).app E = (pre g).app E ≫ (pre f).app E := by
    rw [pre_map, NatTrans.comp_app]
  have hq : mapHomotopyCategory ((pre g).app E ≫ (pre f).app E) =
      mapHomotopyCategory ((pre g).app E) ⋙ mapHomotopyCategory ((pre f).app E) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  obtain ⟨hff, hes⟩ := (SimplicialMap.isGeometricEquivalence_iff _).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      ((categoricalEquivalences_iff_pre g).1 hg E))
  have : (mapHomotopyCategory ((pre g).app E)).EssSurj := hes
  rw [hp, hq, Functor.essImage_comp_of_essSurj]
  exact ⟨hff.comp (hf.2 E).1, (hf.2 E).2⟩

end Uniqueness

/-! ### Fibrant replacements of marked simplicial sets -/

/-- Over the point, a Cartesian equivalence between fibrant objects is a categorical equivalence of
the underlying simplicial sets. -/
theorem categoricalEquivalences_of_isCartesianFibrant {X Y : MarkedSSetOver (Δ[0] : SSet.{u})}
    (hX : IsCartesianFibrant X) (hY : IsCartesianFibrant Y) {k : X ⟶ Y}
    (hk : IsCartesianEquivalence k) : categoricalEquivalences k.left.hom := by
  obtain ⟨_, p, hp, ⟨a⟩⟩ := (isCartesianFibrant_iff_exists_iso_natural X).1 hX
  obtain ⟨_, q, hq, ⟨b⟩⟩ := (isCartesianFibrant_iff_exists_iso_natural Y).1 hY
  let P := categoricalEquivalences.{u}
  let Q := cartesianEquivalences (Δ[0] : SSet.{u})
  let U := Over.forget (sharp.obj (Δ[0] : SSet.{u})) ⋙ MarkedSSet.forget
  let l := a.inv ≫ k ≫ b.hom
  have hl : IsCartesianEquivalence l := Q.comp_mem _ _ (isCartesianEquivalence_of_isIso _)
    (Q.comp_mem _ _ hk (isCartesianEquivalence_of_isIso _))
  let s := 𝟙 (Δ[0] : SSet.{u})
  have hs {T : SSet.{u}} (r : T ⟶ Δ[0]) : P (pullback.fst r s) :=
    P.of_isIso (pullback.fst r (𝟙 _))
  let w : l.left.hom ≫ q = p := congrArg Hom.hom (Over.w l)
  -- The point has only one vertex, and the fiber over it is the whole simplicial set.
  have h := ((cartesianEquivalence_tfae hp hq l).out 1 3).1 hl
  have hl' : P (U.map l) := P.of_precomp (pullback.fst p s) _ (hs p)
    (baseChangeMap_fst w s ▸ P.comp_mem _ _
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 (h s)) (hs q))
  rw [U.map_comp, U.map_comp] at hl'
  exact P.of_postcomp _ _ (P.of_isIso (U.map b.hom))
    (P.of_precomp (U.map a.inv) _ (P.of_isIso _) hl')

/-- Mark the edges in `W` and the degenerate edges of `C`. A Cartesian equivalence over the point
from this marked simplicial set to a fibrant object `X` is a localization of `C` at `W`, and the
underlying simplicial set of `X` is a quasicategory. -/
theorem isLocalizationAt_of_isCartesianFibrant {W : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    {X : MarkedSSetOver (Δ[0] : SSet.{u})} (hX : IsCartesianFibrant X)
    (i : overPointFunctor.obj (ofEdges C W) ⟶ X) (hi : IsCartesianEquivalence i) :
    X.left.obj.Quasicategory ∧
      IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W) i.left.hom := by
  have (Y : MarkedSSetOver (Δ[0] : SSet.{u})) (hY : IsCartesianFibration Y.hom.hom) :
      Y.left.obj.Quasicategory :=
    have : InnerFibration Y.hom.hom := hY.innerFibration
    quasicategory_of_innerFibration Y.hom.hom
  have hD := this X hX.exists_eq_natural.1
  refine ⟨hD, ?_⟩
  obtain ⟨D, p, hp, j, hj⟩ := exists_markedAnodyne_to_natural (overPointFunctor.obj (ofEdges C W))
  have : D.Quasicategory := this (.mk (natural p hp) p) hp
  obtain rfl := stdSimplex.isTerminalObj₀.hom_ext p (stdSimplex.isTerminalObj₀.from D)
  have hjc := isCartesianEquivalence_of_markedAnodyne j hj
  obtain ⟨k, rfl⟩ := hX j (markedAnodyne_le_cofibrations _ hj) hjc i
  have hk := categoricalEquivalences_of_isCartesianFibrant (isCartesianFibrant_natural _ hp) hX
    ((cartesianEquivalences _).of_precomp j k hjc hi)
  have hW : {s | ∃ (x y : C _⦋0⦌) (e : C.Edge x y),
      SSet.yonedaEquiv.symm e.edge ∈ W ∧ SSet.yonedaEquiv.symm e.edge = s} = W := by
    ext s
    refine ⟨fun ⟨_, _, _, h, h'⟩ ↦ h' ▸ h, fun h ↦ ?_⟩
    obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective s
    exact ⟨_, _, Edge.mk' v, h, rfl⟩
  have hl := isLocalizationAt_of_markedAnodyne (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W)
    (D := D)
  rw [hW] at hl
  exact isLocalizationAt_comp_of_categoricalEquivalences (D := D)
    (D' := X.left.obj) (hl j hj) hk

end HigherAlgebra.Localization
