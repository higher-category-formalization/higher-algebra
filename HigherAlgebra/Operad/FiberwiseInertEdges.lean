module

public import HigherAlgebra.Operad.InertCones
public import HigherAlgebra.Quasicategory.MapsOverFiberwiseDiagrams
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.MarkedSimplicialSet.NaturalMarking
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter3.CartesianExponentials

/-!
# Inert edges of diagrams in the fibers

Suppose a quasicategory over the nerve of finite pointed sets admits coCartesian lifts of
inert arrows. The projection from diagrams in its fibers admits the same lifts. An edge is
inert when its base edge is inert and each evaluation is inert. For the empty shape only
the condition on the base remains.

We use the lifting criterion for left marked anodyne maps, exponentiate by a minimally marked
shape, and pull back along the constant diagram map.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherToposTheory (MarkedSSet MarkedSSetOver evalAtVertex)
open HigherToposTheory.MarkedSSet (flat flatExp flatExpMap ihomFlatArrowIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad


private theorem lifts_flatExpMap (K : SSet.{u}) {Y Z : MarkedSSet.{u}} {f : Y ⟶ Z}
    (hf : leftMarkedAnodyne.rlp f) : leftMarkedAnodyne.rlp (flatExpMap K f) := by
  refine (leftMarkedAnodyne.rlp.arrow_mk_iso_iff (ihomFlatArrowIso K f)).1 ?_
  intro A B g hg
  apply ((ihom.adjunction (flat.obj K)).hasLiftingProperty_iff g f).1
  apply hf
  exact (leftMarkedAnodyne.arrow_mk_iso_iff (Arrow.isoMk (β_ A (flat.obj K))
    (β_ B (flat.obj K)) (BraidedCategory.braiding_naturality_left g (flat.obj K)).symm)).1
      (leftMarkedAnodyne_whiskerRight hg _)

private abbrev inertBase : MarkedSSet.{u} :=
  ⟨FinitePointed.nerve, inertEdges, const_mem_inertEdges⟩

private theorem lifts_iff {Y : MarkedSSet.{u}} (f : Y ⟶ inertBase.{u}) :
    leftMarkedAnodyne.rlp f ↔ InnerFibration f.hom ∧
      Y.marked = {e | IsInertEdge f.hom e} ∧ HasInertLifts f.hom := by
  let Z : MarkedOver inertEdges.{u} :=
    ⟨MarkedSSetOver.mk Y f.hom, fun _ he ↦ f.map_mem he⟩
  have : HasTerminal (MarkedOver inertEdges.{u}) := (isTerminalBase const_mem_inertEdges).hasTerminal
  refine Iff.trans ?_ (isLocal_leftMarkedAnodyneOver_iff_hasInertLifts (Z := Z))
  rw [leftMarkedAnodyne_rlp_iff, isLocal_leftMarkedAnodyneOver_iff_isCocartesianEdge
    const_mem_inertEdges, Set.ext_iff]
  rfl

open HigherAlgebra.Quasicategory.fiberwiseDiagrams

private theorem lifts_diagrams (K : SSet.{u}) {Y : MarkedSSet.{u}} (f : Y ⟶ inertBase.{u})
    (hf : leftMarkedAnodyne.rlp f) :
    InnerFibration (proj K f.hom) ∧ HasInertLifts (proj K f.hom) ∧
      ∀ e, IsInertEdge (proj K f.hom) e ↔ e ≫ proj K f.hom ∈ inertEdges ∧
        ∀ k : K _⦋0⦌, e ≫ ι K f.hom ≫ evalAtVertex k Y.obj ∈ Y.marked := by
  let D : MarkedSSet.{u} :=
    { obj := fiberwiseDiagrams K f.hom
      marked := {e | e ≫ proj K f.hom ∈ inertEdges ∧
        ∀ k : K _⦋0⦌, e ≫ ι K f.hom ≫ evalAtVertex k Y.obj ∈ Y.marked}
      const_mem x := ⟨by rw [SSet.const_comp]; exact const_mem_inertEdges _,
        fun k ↦ by rw [SSet.const_comp]; exact Y.const_mem _⟩ }
  let i : D ⟶ flatExp K Y :=
    ⟨ι K f.hom, fun he k ↦ by rw [Category.assoc]; exact he.2 k⟩
  let q : D ⟶ inertBase.{u} := ⟨proj K f.hom, fun he ↦ he.1⟩
  let c : inertBase.{u} ⟶ flatExp K inertBase.{u} :=
    ⟨curry (snd K FinitePointed.nerve.{u}), fun he k ↦ by
      rw [Category.assoc, HigherToposTheory.comp_evalAtVertex, uncurry_curry,
        CartesianMonoidalCategory.lift_snd, Category.comp_id]
      exact he⟩
  have pb : IsPullback i q (flatExpMap K f) c :=
    MarkedSSet.isPullback_of_marked_iff (IsPullback.of_hasPullback _ _) (by
      intro e
      rw [MarkedSSet.mem_flatExp_marked_iff, and_comm]
      simp only [Category.assoc]
      rfl)
  obtain ⟨hi, hm, hl⟩ := (lifts_iff q).1
    (leftMarkedAnodyne.rlp.of_isPullback pb (lifts_flatExpMap K hf))
  exact ⟨hi, hl, fun e ↦ (Set.ext_iff.mp hm e).symm⟩

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

/-- With only inert lifts available, the projection still has the inner lifting property
and lifts of inert arrows, and the pullback marking is precisely its inert marking. -/
private theorem diagram_criterion (hp : HasInertLifts p) (K : SSet.{u}) :
    InnerFibration (proj K p) ∧ HasInertLifts (proj K p) ∧
      ∀ e, IsInertEdge (proj K p) e ↔ e ≫ proj K p ∈ inertEdges ∧
        ∀ k : K _⦋0⦌, IsInertEdge p (e ≫ ι K p ≫ evalAtVertex k X) := by
  let Y := MarkedSSet.ofEdges X {e | IsInertEdge p e}
  let f : Y ⟶ inertBase.{u} := ⟨p, by
    rintro _ (h | ⟨x, rfl⟩)
    · exact h.1
    · rw [SSet.const_comp]
      exact const_mem_inertEdges _⟩
  have hi := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have hm : Y.marked = {e | IsInertEdge p e} := by
    let Z : MarkedOver inertEdges.{u} := ⟨MarkedSSetOver.mk Y p, fun _ he ↦ f.map_mem he⟩
    have : InnerFibration Z.obj.hom.hom := hi
    exact Z.marked_eq_cocartesian rfl
  obtain ⟨hi', hl, he⟩ := lifts_diagrams K f ((lifts_iff f).2 ⟨hi, hm, hp⟩)
  refine ⟨hi', hl, fun e ↦ (he e).trans (and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_)⟩
  exact Set.ext_iff.mp hm _

/-- The projection from diagrams in the fibers of a quasicategory with inert lifts is an
inner fibration. -/
theorem HasInertLifts.innerFibration_proj (hp : HasInertLifts p) (K : SSet.{u}) :
    InnerFibration (proj K p) :=
  (diagram_criterion hp K).1

/-- Inert arrows have coCartesian lifts between diagrams in the fibers. -/
theorem HasInertLifts.fiberwiseDiagrams (hp : HasInertLifts p) (K : SSet.{u}) :
    HasInertLifts (proj K p) :=
  (diagram_criterion hp K).2.1

/-- An edge of diagrams over an inert arrow is inert exactly when each of its evaluations
is inert. The condition on the base arrow is needed for the empty diagram. -/
theorem isInertEdge_fiberwiseDiagrams_iff (hp : HasInertLifts p) {K : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ fiberwiseDiagrams K p) :
    IsInertEdge (proj K p) e ↔ e ≫ proj K p ∈ inertEdges ∧
      ∀ k : K _⦋0⦌, IsInertEdge p (e ≫ ι K p ≫ evalAtVertex k X) :=
  (diagram_criterion hp K).2.2 e

variable {A : SSet.{u}} {a : A ⟶ FinitePointed.nerve.{u}} {E : ((Δ[1] : SSet.{u}) ⟶ A) → Prop}
  {K : SSet.{u}}

/-- For maps over the base, the condition of sending specified edges over inert arrows to
inert edges can be tested by evaluation. -/
theorem inertMaps_fiberwiseDiagrams_iff (hp : HasInertLifts p)
    (hE : ∀ e, E e → e ≫ a ∈ inertEdges) {F : A ⟶ fiberwiseDiagrams K p}
    (hF : F ≫ proj K p = a) :
    (F ≫ proj K p = a ∧ ∀ e, E e → IsInertEdge (proj K p) (e ≫ F)) ↔
      ∀ k : K _⦋0⦌, (F ≫ ι K p ≫ evalAtVertex k X) ≫ p = a ∧
        ∀ e, E e → IsInertEdge p (e ≫ F ≫ ι K p ≫ evalAtVertex k X) := by
  constructor
  · intro h k
    refine ⟨by rw [Category.assoc, ι_evalAtVertex_comp, hF], fun e he ↦ ?_⟩
    rw [← Category.assoc]
    exact ((isInertEdge_fiberwiseDiagrams_iff hp _).1 (h.2 e he)).2 k
  · intro h
    refine ⟨hF, fun e he ↦ (isInertEdge_fiberwiseDiagrams_iff hp _).2 ⟨?_, ?_⟩⟩
    · rw [Category.assoc, hF]
      exact hE e he
    · intro k
      rw [Category.assoc]
      exact (h k).2 e he

open HigherToposTheory.CoefficientSheafIntersection (functorSwapHom)

/-- Exchange maps carrying specified edges to inert edges with diagrams of such maps.
For maps of ∞-operads take `E` to be `IsInertEdge a`. -/
theorem exists_iso_inertMaps_fiberwiseDiagrams (hp : HasInertLifts p) (K : SSet.{u})
    (hE : ∀ e, E e → e ≫ a ∈ inertEdges) :
    let Q := fun F : A ⟶ fiberwiseDiagrams K p ↦
      F ≫ proj K p = a ∧ ∀ e, E e → IsInertEdge (proj K p) (e ≫ F)
    let Q' := fun G : A ⟶ X ↦ G ≫ p = a ∧ ∀ e, E e → IsInertEdge p (e ≫ G)
    ∃ i : (mapsOverSubcomplex a (proj K p) Q : SSet.{u}) ≅
        (ihom K).obj (mapsOverSubcomplex a p Q' : SSet.{u}),
      i.hom ≫ (ihom K).map (mapsOverInclusion a p Q') =
        mapsOverInclusion a (proj K p) Q ≫ (ihom A).map (ι K p) ≫ functorSwapHom A K X := by
  intro Q Q'
  exact exists_iso_mapsOverSubcomplex_fiberwiseDiagrams
    (Q := Q) (Q' := Q') fun _ hF ↦ inertMaps_fiberwiseDiagrams_iff hp hE hF

end HigherAlgebra.Operad
