module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
-- The proof of `functionSpaceVertexEquiv_symm_fst` unfolds `overMappingSpaceVertexEquiv`. The
-- public lemma `overMappingSpaceVertexEquiv_symm_apply` describes a vertex only through
-- `overMappingSpaceHomEquiv`, whose definition is not exposed.
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting

/-!
# Full simplicial subsets of maps over a base

Let `a : P ⟶ S` and `p : X ⟶ S` be maps of simplicial sets and let `Q` be a property of maps from
`P` to `X`. The simplicial set `mapsOverSubcomplex a p Q` is the full simplicial subset of the maps
from `P` to `X` over `S` whose vertices have the property `Q`.

The map `mapsOverInclusion a p Q` includes it into the simplicial set of all maps from `P` to `X`.
This inclusion is a monomorphism. A map `G` to the simplicial set of all maps factors through it if
and only if `G` lies over `a` and the vertices of `G` have the property `Q`. All constructions in
this file follow from this fact.

Let `r : S ⟶ B` be another map. Composition with `p` goes from maps over `B` with values in `X` to
maps over `B` with values in `S`. If `p` is a categorical fibration and the property of maps to `X`
is invariant under equivalence, then this map is a categorical fibration between the full
simplicial subsets. Its fiber over the vertex `a` consists of maps over `S`.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (fullSubcategory overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {P X S : SSet.{u}}

/-- The full simplicial subset of the maps from `P` to `X` over `S` with the property `Q`. -/
noncomputable def mapsOverSubcomplex (a : P ⟶ S) (p : X ⟶ S) (Q : (P ⟶ X) → Prop) :
    (overMappingSpace (Over.mk a) (Over.mk p)).Subcomplex :=
  fullSubcategory _ fun F ↦
    Q (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) (HomotopyCategory.objEquiv F)).left

/-- Maps over `S` to the total space of an inner fibration form a quasicategory. -/
theorem quasicategory_mapsOverSubcomplex (a : P ⟶ S) (p : X ⟶ S) [InnerFibration p]
    (Q : (P ⟶ X) → Prop) : (mapsOverSubcomplex a p Q : SSet.{u}).Quasicategory :=
  have : InnerFibration (Over.mk p).hom := ‹InnerFibration p›
  have : (overMappingSpace (Over.mk a) (Over.mk p)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  HigherToposTheory.fullSubcategory_quasicategory fun F ↦
    Q (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) (HomotopyCategory.objEquiv F)).left

/-- The inclusion of `mapsOverSubcomplex a p Q` into the simplicial set of all maps. -/
noncomputable def mapsOverInclusion (a : P ⟶ S) (p : X ⟶ S) (Q : (P ⟶ X) → Prop) :
    (mapsOverSubcomplex a p Q : SSet.{u}) ⟶ (ihom P).obj X :=
  (mapsOverSubcomplex a p Q).ι ≫ pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a)

private theorem mono_fst (a : P ⟶ S) (p : X ⟶ S) :
    Mono (pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a)) :=
  ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

instance mono_mapsOverInclusion (a : P ⟶ S) (p : X ⟶ S) (Q : (P ⟶ X) → Prop) :
    Mono (mapsOverInclusion a p Q) :=
  have := mono_fst a p
  mono_comp (mapsOverSubcomplex a p Q).ι
    (pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a))

/-- A map over `S` and the corresponding vertex of the simplicial set of all maps. -/
private theorem functionSpaceVertexEquiv_symm_fst {a : P ⟶ S} {p : X ⟶ S}
    (F : (overMappingSpace (Over.mk a) (Over.mk p)) _⦋0⦌) :
    (functionSpaceVertexEquiv P X).symm
        ((pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a)).app (op ⦋0⦌) F) =
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left := by
  refine (HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app
    (pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a)) F).trans (Eq.symm ?_)
  change CartesianMonoidalCategory.lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm F ≫
      pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a)) = _
  rw [MonoidalClosed.uncurry_natural_left, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerLeft, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- The map given by a vertex of `mapsOverSubcomplex a p Q`. -/
theorem functionSpaceVertexEquiv_symm_mapsOverInclusion {a : P ⟶ S} {p : X ⟶ S}
    {Q : (P ⟶ X) → Prop} (t : (mapsOverSubcomplex a p Q : SSet.{u}) _⦋0⦌) :
    (functionSpaceVertexEquiv P X).symm ((mapsOverInclusion a p Q).app (op ⦋0⦌) t) =
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) t.1).left :=
  functionSpaceVertexEquiv_symm_fst t.1

/-- The vertices of `mapsOverSubcomplex a p Q` have the property `Q`. -/
theorem prop_of_mapsOverSubcomplex {a : P ⟶ S} {p : X ⟶ S} {Q : (P ⟶ X) → Prop}
    (t : (mapsOverSubcomplex a p Q : SSet.{u}) _⦋0⦌) :
    Q ((functionSpaceVertexEquiv P X).symm ((mapsOverInclusion a p Q).app (op ⦋0⦌) t)) := by
  rw [functionSpaceVertexEquiv_symm_mapsOverInclusion]
  exact (HigherToposTheory.mem_fullSubcategory_obj_zero _ t.1).1 t.2

/-- Postcomposition with `f` takes the vertex of a map `g` to the vertex of `g ≫ f`. -/
theorem functionSpaceDiagramPoint_comp_map (a : P ⟶ X) (f : X ⟶ S) :
    functionSpaceDiagramPoint a ≫ (ihom P).map f = functionSpaceDiagramPoint (a ≫ f) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertexEquiv_post,
    Equiv.apply_symm_apply]

/-- The simplicial set `mapsOverSubcomplex a p Q` lies over the vertex `a`. -/
@[reassoc]
theorem mapsOverInclusion_comp_map (a : P ⟶ S) (p : X ⟶ S) (Q : (P ⟶ X) → Prop) :
    mapsOverInclusion a p Q ≫ (ihom P).map p =
      stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a := by
  rw [mapsOverInclusion, Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A map to the simplicial set of all maps factors through `mapsOverInclusion a p Q` if it lies
over `a` and its vertices have the property `Q`. -/
theorem exists_comp_mapsOverInclusion {a : P ⟶ S} {p : X ⟶ S} {Q : (P ⟶ X) → Prop} {T : SSet.{u}}
    (G : T ⟶ (ihom P).obj X)
    (hG : G ≫ (ihom P).map p = stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a)
    (hQ : ∀ t : T _⦋0⦌, Q ((functionSpaceVertexEquiv P X).symm (G.app (op ⦋0⦌) t))) :
    ∃ L : T ⟶ (mapsOverSubcomplex a p Q : SSet.{u}), L ≫ mapsOverInclusion a p Q = G := by
  let G' : T ⟶ overMappingSpace (Over.mk a) (Over.mk p) := pullback.lift G _ hG
  have hG' : G' ≫ pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a) = G :=
    pullback.lift_fst _ _ _
  refine ⟨Subcomplex.lift G' (HigherToposTheory.range_le_fullSubcategory_of_vertices _ G'
    fun t ↦ ?_), ?_⟩
  · refine (congrArg Q ((functionSpaceVertexEquiv_symm_fst (G'.app _ t)).symm.trans
      (congrArg _ ?_))).mpr (hQ t)
    exact ConcreteCategory.congr_hom (congr_app hG' (op ⦋0⦌)) t
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) (Subcomplex.lift_ι _ _)).trans hG')

/-- A map over `S` with the property `Q` is given by a vertex of `mapsOverSubcomplex a p Q`. -/
theorem exists_mapsOverInclusion_app_eq {a : P ⟶ S} {p : X ⟶ S} {Q : (P ⟶ X) → Prop} (F : P ⟶ X)
    (hF : F ≫ p = a) (hQ : Q F) : ∃ t : (mapsOverSubcomplex a p Q : SSet.{u}) _⦋0⦌,
      (mapsOverInclusion a p Q).app (op ⦋0⦌) t = functionSpaceVertexEquiv P X F ∧
        (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) t.1).left = F := by
  let t := (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p)).symm (Over.homMk F hF)
  have ht : (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) t).left = F := by
    rw [Equiv.apply_symm_apply]
    rfl
  let t' : (mapsOverSubcomplex a p Q : SSet.{u}) _⦋0⦌ :=
    ⟨t, (HigherToposTheory.mem_fullSubcategory_obj_zero _ t).2 ((congrArg Q ht).mpr hQ)⟩
  exact ⟨t', (Equiv.symm_apply_eq _).1
    ((functionSpaceVertexEquiv_symm_mapsOverInclusion t').trans ht), ht⟩

/-! ### Composition with a map -/

section Postcomposition

variable {B : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) (r : S ⟶ B) {Q : (P ⟶ X) → Prop}
  {Q' : (P ⟶ S) → Prop}

/-- Composition with `p`, as a map between full simplicial subsets of maps over `B`. -/
theorem exists_comp_mapsOverInclusion_eq_comp_map (b : P ⟶ B) (hQ : ∀ F, Q F → Q' (F ≫ p)) :
    ∃ π : (mapsOverSubcomplex b (p ≫ r) Q : SSet.{u}) ⟶ (mapsOverSubcomplex b r Q' : SSet.{u}),
      π ≫ mapsOverInclusion b r Q' = mapsOverInclusion b (p ≫ r) Q ≫ (ihom P).map p := by
  refine exists_comp_mapsOverInclusion _ ?_ fun t ↦ ?_
  · rw [Category.assoc, ← Functor.map_comp, mapsOverInclusion_comp_map]
  · have h := hQ _ (prop_of_mapsOverSubcomplex t)
    obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv P X).surjective
      ((mapsOverInclusion b (p ≫ r) Q).app (op ⦋0⦌) t)
    rw [← hg, Equiv.symm_apply_apply] at h
    refine (congrArg Q' ?_).mpr h
    refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_ (functionSpaceVertexEquiv_post g p))
    exact congrArg (((ihom P).map p).app (op ⦋0⦌)) hg.symm

variable {a p r}

/-- The fiber of composition with `p` over the vertex `a` consists of the maps over `S`. -/
theorem exists_isPullback_mapsOverSubcomplex
    {π : (mapsOverSubcomplex (a ≫ r) (p ≫ r) Q : SSet.{u}) ⟶
      (mapsOverSubcomplex (a ≫ r) r Q' : SSet.{u})}
    (hπ : π ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (ihom P).map p) (ha : Q' a) :
    ∃ t : (mapsOverSubcomplex (a ≫ r) r Q' : SSet.{u}) _⦋0⦌,
      (overMappingSpaceVertexEquiv (Over.mk (a ≫ r)) (Over.mk r) t.1).left = a ∧
        ∃ j : (mapsOverSubcomplex a p Q : SSet.{u}) ⟶
            (mapsOverSubcomplex (a ≫ r) (p ≫ r) Q : SSet.{u}),
          j ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ∧
            IsPullback j (stdSimplex.isTerminalObj₀.from _) π (SSet.const t) := by
  obtain ⟨t, ht, ht'⟩ := exists_mapsOverInclusion_app_eq (a := a ≫ r) (Q := Q') a rfl ha
  refine ⟨t, ht', ?_⟩
  obtain ⟨j, hj⟩ := exists_comp_mapsOverInclusion (a := a ≫ r) (p := p ≫ r) (Q := Q)
    (mapsOverInclusion a p Q)
    (by rw [Functor.map_comp, mapsOverInclusion_comp_map_assoc, functionSpaceDiagramPoint_comp_map])
    prop_of_mapsOverSubcomplex
  refine ⟨j, hj, ?_⟩
  have hc (T : SSet.{u}) : stdSimplex.isTerminalObj₀.from T ≫ SSet.const t ≫
      mapsOverInclusion (a ≫ r) r Q' =
        stdSimplex.isTerminalObj₀.from T ≫ functionSpaceDiagramPoint a := by
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply, ht]
  have ex (s : PullbackCone π (SSet.const t : (Δ[0] : SSet.{u}) ⟶ _)) :
      ∃ L : s.pt ⟶ (mapsOverSubcomplex a p Q : SSet.{u}),
        L ≫ mapsOverInclusion a p Q = s.fst ≫ mapsOverInclusion (a ≫ r) (p ≫ r) Q := by
    refine exists_comp_mapsOverInclusion _ ?_ fun x ↦
      prop_of_mapsOverSubcomplex (s.fst.app (op ⦋0⦌) x)
    rw [Category.assoc, ← hπ, reassoc_of% s.condition, ← hc,
      stdSimplex.isTerminalObj₀.hom_ext s.snd (stdSimplex.isTerminalObj₀.from _)]
  choose L hL using ex
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ L (fun s ↦ ?_)
    (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) (fun s m h _ ↦ ?_)⟩⟩
  · rw [← cancel_mono (mapsOverInclusion (a ≫ r) r Q'), Category.assoc]
    refine (congrArg (j ≫ ·) hπ).trans ?_
    rw [reassoc_of% hj, mapsOverInclusion_comp_map, Category.assoc, hc]
  · rw [← cancel_mono (mapsOverInclusion (a ≫ r) (p ≫ r) Q), Category.assoc, hj]
    exact hL s
  · rw [← cancel_mono (mapsOverInclusion a p Q)]
    refine Eq.trans ?_ (hL s).symm
    rw [← h, Category.assoc, hj]

/-- Composition with `p` on all maps over `B` is a base change of composition with `p` on all
maps. -/
private theorem exists_isPullback_overMappingSpace (b : P ⟶ B) (p : X ⟶ S) (r : S ⟶ B) :
    ∃ m : overMappingSpace (Over.mk b) (Over.mk (p ≫ r)) ⟶ overMappingSpace (Over.mk b) (Over.mk r),
      IsPullback (pullback.fst ((ihom P).map (p ≫ r)) (functionSpaceDiagramPoint b)) m
        ((ihom P).map p) (pullback.fst ((ihom P).map r) (functionSpaceDiagramPoint b)) := by
  have w : pullback.fst ((ihom P).map (p ≫ r)) (functionSpaceDiagramPoint b) ≫ (ihom P).map p ≫
      (ihom P).map r = pullback.snd _ _ ≫ functionSpaceDiagramPoint b := by
    rw [← Functor.map_comp, pullback.condition]
  refine ⟨pullback.lift (pullback.fst _ _ ≫ (ihom P).map p) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans w), ?_⟩
  refine (IsPullback.of_right (h₁₂ := pullback.snd ((ihom P).map r) _)
    (v₁₃ := functionSpaceDiagramPoint b) (h₂₂ := (ihom P).map r) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback _ _).flip).flip
  rw [pullback.lift_snd, ← Functor.map_comp]
  exact (IsPullback.of_hasPullback _ _).flip

/-- Let `p` be a categorical fibration between quasicategories. Composition with `p` is a
categorical fibration between full simplicial subsets of maps over `B` if the property of maps to
the source of `p` is invariant under equivalence. -/
theorem isCategoricalFibration_mapsOverSubcomplex [X.Quasicategory] [S.Quasicategory] {b : P ⟶ B}
    [(overMappingSpace (Over.mk b) (Over.mk (p ≫ r))).Quasicategory]
    [(overMappingSpace (Over.mk b) (Over.mk r)).Quasicategory]
    [ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk b) (Over.mk (p ≫ r))).HomotopyCategory ↦
        Q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left]
    (hp : IsCategoricalFibration p)
    {π : (mapsOverSubcomplex b (p ≫ r) Q : SSet.{u}) ⟶ (mapsOverSubcomplex b r Q' : SSet.{u})}
    (hπ : π ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (ihom P).map p) :
    IsCategoricalFibration π := by
  rw [HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations,
    SSet.categoricalFibrations_iff_quasicategoryIsofibrations] at hp
  obtain ⟨m, sq⟩ := exists_isPullback_overMappingSpace b p r
  have hm : quasicategoryIsofibrations m := MorphismProperty.of_isPullback sq
    (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_leibnizCotensor hp
      (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to P) p
        initialIsInitial))
  have e : π ≫ (mapsOverSubcomplex b r Q').ι = (mapsOverSubcomplex b (p ≫ r) Q).ι ≫ m := by
    have := mono_fst b r
    rw [← cancel_mono (pullback.fst ((ihom P).map r) (functionSpaceDiagramPoint b)),
      Category.assoc, Category.assoc, ← sq.w, ← Category.assoc]
    exact hπ
  have h : IsCategoricalFibration (π ≫ (mapsOverSubcomplex b r Q').ι) := by
    rw [e, HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations]
    exact SSet.categoricalFibrations_of_quasicategoryIsofibrations
      (MorphismProperty.comp_mem _ _ _
        (HigherToposTheory.quasicategoryIsofibrations_fullSubcategory_ι _) hm)
  refine fun {_ _} i _ hi ↦ ⟨fun {f g} sq ↦ ?_⟩
  have := h i hi
  have sq' : CommSq f i (π ≫ (mapsOverSubcomplex b r Q').ι) (g ≫ (mapsOverSubcomplex b r Q').ι) :=
    ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  exact CommSq.HasLift.mk' ⟨sq'.lift, sq'.fac_left, by
    rw [← cancel_mono (mapsOverSubcomplex b r Q').ι, Category.assoc, sq'.fac_right]⟩

end Postcomposition

end HigherAlgebra.Quasicategory
