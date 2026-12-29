module

public import HigherAlgebra.Operad.RelativeAlgebras
public import HigherAlgebra.Quasicategory.MapsOverFiberwiseDiagrams
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operads.CocartesianLifts
import HigherToposTheory.Chapter5.ProductColimits
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences

/-!
# Diagrams in the fibers of a coCartesian fibration of ∞-operads

Let `r : O ⟶ N(Fin∗)` be an ∞-operad, let `p : X ⟶ O` be a coCartesian fibration such that the
composite of `p` and `r` is an ∞-operad, and let `K` be a simplicial set. Then the diagrams of shape
`K` in the fibers of `p` form an ∞-operad with a coCartesian fibration to `O`
(`IsInfinityOperad.fiberwiseDiagrams`). For the proof we use the criterion that compares the fiber
over a direct sum with the product of the fibers over the summands. For the diagrams, the comparison
map is composition with the comparison map of `p` on diagrams of shape `K`, and this preserves
equivalences.

Let `α : P ⟶ O` be a map of ∞-operads. The algebras over `O` with values in the diagrams are the
same as the diagrams of shape `K` of algebras with values in `X`
(`exists_iso_relativeAlgebraSubcomplex_fiberwiseDiagrams`). Indeed, a map over `O` to a coCartesian
fibration is a map of ∞-operads if and only if it sends inert edges to coCartesian edges
(`isOperadMap_iff_isCocartesianEdge`), and coCartesian edges of diagrams are detected at the
vertices of `K`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration evalAtVertex
  leftFibrationCotensorFibreIso leftFibrationCotensorFibreIso_hom_fst)
open HigherToposTheory.CoefficientSheafIntersection (functorSwapHom)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {O P X : SSet.{u}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}
  {p : X ⟶ O}

/-- The source of a coCartesian fibration over a quasicategory is a quasicategory. -/
private theorem quasicategory_of_isCocartesianFibration {Y : SSet.{u}} {q : Y ⟶ O}
    (hq : IsCocartesianFibration q) : Y.Quasicategory :=
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  quasicategory_of_innerFibration q

/-! ### The operad of diagrams -/

/-- If a map to a product of quasicategories is an equivalence, then so is the map on diagrams of
shape `K` whose components are composition with its components. The source and the factors may be
replaced by isomorphic simplicial sets. -/
private theorem categoricalEquivalences_lift_ihom {ι : Type u} {A : SSet.{u}} {B : ι → SSet.{u}}
    [A.Quasicategory] [∀ i, (B i).Quasicategory] (K : SSet.{u}) {F : ∀ i, A ⟶ B i}
    (hF : categoricalEquivalences (Pi.lift F)) {A' : SSet.{u}} {B' : ι → SSet.{u}}
    (e : A' ≅ (ihom K).obj A) (e' : ∀ i, B' i ≅ (ihom K).obj (B i)) :
    categoricalEquivalences (Pi.lift fun i ↦ e.hom ≫ (ihom K).map (F i) ≫ (e' i).inv) := by
  have : (∏ᶜ B).Quasicategory := HigherToposTheory.quasicategory_pi_of_factors inferInstance
  have h : Pi.lift (fun i ↦ e.hom ≫ (ihom K).map (F i) ≫ (e' i).inv) =
      e.hom ≫ (ihom K).map (Pi.lift F) ≫ piComparison (ihom K) _ ≫
        Limits.Pi.map fun i ↦ (e' i).inv := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp only [Limits.Pi.lift_comp_π, Category.assoc, Limits.Pi.map_π, piComparison_comp_π_assoc]
    rw [← Functor.map_comp_assoc, Limits.Pi.lift_comp_π]
  rw [h]
  have : IsIso (Limits.Pi.map fun i ↦ (e' i).inv) := inferInstance
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (hF.ihom_map K) (categoricalEquivalences.of_isIso _))

/-- Let `p` be a coCartesian fibration over an ∞-operad such that its source is an ∞-operad too.
Then the diagrams of shape `K` in the fibers of `p` form an ∞-operad. -/
theorem IsInfinityOperad.fiberwiseDiagrams [X.Quasicategory] (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hpr : IsInfinityOperad (p ≫ r)) (K : SSet.{u}) :
    ∃ _ : (fiberwiseDiagrams K p).Quasicategory,
      IsInfinityOperad (fiberwiseDiagrams.proj K p ≫ r) := by
  have hd := fiberwiseDiagrams.isCocartesianFibration_proj (K := K) hp
  have hq := quasicategory_of_isCocartesianFibration hd
  refine ⟨hq, ((isInfinityOperad_comp_tfae hr hd).out 1 3).2 fun N T hT ↦ ?_⟩
  have key := (isInfinityOperad_comp_tfae hr hp).out 1 3
  obtain ⟨T', g, F, hg, hF, hF'⟩ := key.1 hpr N T hT
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have (s : O _⦋0⦌) : (strictFiber p s).Quasicategory := quasicategory_strictFiber s
  let e (s : O _⦋0⦌) := leftFibrationCotensorFibreIso p K (SSet.const s)
  exact ⟨T', g, fun i ↦ (e T).hom ≫ (ihom K).map (F i) ≫ (e (T' i)).inv, hg,
    fun i ↦ (hF i).elim fun _ h ↦
      fiberwiseDiagrams.exists_isEdgeTransport_proj hp h
        (leftFibrationCotensorFibreIso_hom_fst _ _ _) (leftFibrationCotensorFibreIso_hom_fst _ _ _),
    categoricalEquivalences_lift_ihom K hF' (e T) fun i ↦ e (T' i)⟩

/-! ### Algebras -/

/-- Let `O` be a quasicategory over `N(Fin∗)` in which inert morphisms have coCartesian lifts, let
`q : Y ⟶ O` be a coCartesian fibration and let `α : P ⟶ O` be a map of ∞-operads. A map from `P` to
`Y` over `O` is a map of ∞-operads if and only if it sends inert edges to `q`-coCartesian edges. -/
theorem isOperadMap_iff_isCocartesianEdge {Y : SSet.{u}} {q : Y ⟶ O} (hr : HasInertLifts r)
    (hq : IsCocartesianFibration q) {α : P ⟶ O} (hα : IsOperadMap (α ≫ r) r α) {F : P ⟶ Y}
    (hF : F ≫ q = α) : IsOperadMap (α ≫ r) (q ≫ r) F ↔
      ∀ e, IsInertEdge (α ≫ r) e → IsCocartesianEdge q (e ≫ F) := by
  have := quasicategory_of_isCocartesianFibration hq
  refine ⟨fun h e he ↦ ?_, fun h ↦ ⟨by rw [← Category.assoc, hF], fun e he ↦ ?_⟩⟩
  · obtain ⟨M, N, f, hf, h'⟩ :=
      (isInertEdge_iff (e := Edge.mk' (SSet.yonedaEquiv (e ≫ F)))).1 (by
        rw [Edge.mk'_edge, Equiv.symm_apply_apply]
        exact h.2 e he)
    simpa only [Edge.mk'_edge, Equiv.symm_apply_apply] using (hr.isCocartesianLift_map hq hf h').2
  · have h' := hα.2 e he
    have w : (e ≫ F) ≫ q = e ≫ α := by rw [Category.assoc, hF]
    refine ⟨?_, Operads.isCocartesianEdge_comp q r _ (h e he) (w ▸ h'.2)⟩
    rw [← Category.assoc, w]
    exact h'.1

/-- Let `p` be a coCartesian fibration of ∞-operads over `O` and let `α : P ⟶ O` be a map of
∞-operads. Algebras over `O` with values in the diagrams of shape `K` in the fibers of `p` are the
same as diagrams of shape `K` of algebras over `O` with values in `X`. The isomorphism is the
exchange of the variables `P` and `K`. -/
theorem exists_iso_relativeAlgebraSubcomplex_fiberwiseDiagrams (hr : HasInertLifts r)
    (hp : IsCocartesianFibration p) {α : P ⟶ O} (hα : IsOperadMap (α ≫ r) r α) (K : SSet.{u}) :
    ∃ e : (relativeAlgebraSubcomplex r α (fiberwiseDiagrams.proj K p) : SSet.{u}) ≅
        (ihom K).obj (relativeAlgebraSubcomplex r α p : SSet.{u}),
      e.hom ≫ (ihom K).map (mapsOverInclusion α p _) =
        mapsOverInclusion α (fiberwiseDiagrams.proj K p) _ ≫
          (ihom P).map (fiberwiseDiagrams.ι K p) ≫ functorSwapHom P K X := by
  refine exists_iso_mapsOverSubcomplex_fiberwiseDiagrams fun F hF ↦ ?_
  have h (k : K _⦋0⦌) := isOperadMap_iff_isCocartesianEdge hr hp hα
    (F := F ≫ fiberwiseDiagrams.ι K p ≫ evalAtVertex k X)
    (by rw [Category.assoc, fiberwiseDiagrams.ι_evalAtVertex_comp, hF])
  rw [isOperadMap_iff_isCocartesianEdge hr (fiberwiseDiagrams.isCocartesianFibration_proj hp) hα hF]
  simp only [h, fiberwiseDiagrams.isCocartesianEdge_proj_iff hp, Category.assoc]
  exact ⟨fun h k e he ↦ h e he k, fun h e he k ↦ h k e he⟩

end HigherAlgebra.Operad
