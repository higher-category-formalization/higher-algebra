module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen
public import HigherAlgebra.Operad.PreoperadMonoidal
import HigherAlgebra.MarkedSimplicialSet.DiscreteConeEdges
-- We use the private lemma `hasInertLifts_iff`, which describes lifts of inert morphisms by edges.
import all HigherAlgebra.Operad.InertCones
-- We use the private lemma `forall_marked_iff`, which identifies the sections with marked edges
-- with the coCartesian sections.
import all HigherAlgebra.MarkedSimplicialSet.PatternLifting

/-!
# Correspondences that preserve ∞-operads

Let `K` be a marked simplicial set with two maps `π` and `π'` to `N(Fin⁎)`, whose marked edges
have inert images. Pullback along `π` followed by composition with `π'` is a functor on
∞-preoperads. We give conditions under which its right adjoint maps ∞-operads to ∞-operads
(`isMarkedOperad_correspondenceRightFunctor`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherAlgebra.MarkedOver HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherToposTheory (IsCartesianFibration IsCocartesianEdge IsCocartesianFibration
  IsEquivalenceEdge IsLocallyCartesianEdge MarkedSSet MarkedSSetOver simplicialLeftCone
  simplicialLeftConeDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert)
open SmashPattern (SpecifiedCone shape)

/-- A simplicial set with an inner fibration to `S` has a coCartesian marking if the marked edges
are the coCartesian edges over `MS`, and if each edge in `MS` has a marked lift with given
source. -/
theorem hasCocartesianMarking_univ {S : SSet.{u}} [S.Quasicategory]
    {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {V : MarkedSSet.{u}} (p : V.obj ⟶ S) [InnerFibration p]
    (hm : ∀ e, e ∈ V.marked ↔ e ≫ p ∈ MS ∧ IsCocartesianEdge p e)
    (hl : ∀ (x : (Δ[0] : SSet.{u}) ⟶ V.obj), ∀ e ∈ MS, stdSimplex.δ 1 ≫ e = x ≫ p →
      ∃ e' ∈ V.marked, stdSimplex.δ 1 ≫ e' = x ∧ e' ≫ p = e) :
    HasCocartesianMarking MS Set.univ (MarkedSSetOver.mk V p) := by
  refine ⟨‹_›, fun e he ↦ (isCocartesianFibration_pullback_snd_iff p e).2 fun x hx ↦ ?_,
    fun e ↦ ?_, fun e he σ _ hσ ↦ ⟨hσ, ?_⟩⟩
  · obtain ⟨e', h, h₁, h₂⟩ := hl x e he hx.symm
    exact ⟨e', h₁, h₂, ((hm e').1 h).2.isLocallyCocartesianEdge⟩
  · change e ∈ V.marked ↔ e ≫ p ∈ MS ∧ IsCocartesianEdgeOver p (e ≫ p) e (𝟙 _)
    refine ⟨fun h ↦ ⟨((hm e).1 h).1, ((isCocartesianEdgeOver_id_iff _ _).2
      ((hm e).1 h).2.isLocallyCocartesianEdge)⟩, fun ⟨h, w, hc⟩ ↦ (hm e).2 ⟨h, ?_⟩⟩
    let d := pullback.lift e (𝟙 (Δ[1] : SSet.{u})) w
    have hd : d ≫ pullback.fst p (e ≫ p) = e := pullback.lift_fst _ _ _
    obtain ⟨k, hk, hk₁, hk₂⟩ := hl (stdSimplex.δ 1 ≫ e) _ h (Category.assoc _ _ _).symm
    let D := Edge.mk' (SSet.yonedaEquiv d)
    have hD : SSet.yonedaEquiv.symm D.edge = d := Equiv.symm_apply_apply _ _
    have hx : (V.obj.δ 1 (SSet.yonedaEquiv k)) =
        (pullback.fst p (e ≫ p)).app _ ((pullback p (e ≫ p)).δ 1 (SSet.yonedaEquiv d)) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, hk₁,
        ← SSet.yonedaEquiv_comp, Category.assoc, hd]
    have H := isCocartesianEdge_map_of_isPullback (IsPullback.of_hasPullback p (e ≫ p)) D
      (hD.symm ▸ hc) (Edge.mk (SSet.yonedaEquiv k) hx rfl) (by
        have hk' : SSet.yonedaEquiv.symm (SSet.yonedaEquiv k) = k := Equiv.symm_apply_apply _ _
        exact hk'.symm ▸ ((hm k).1 hk).2) (by
        change p.app _ (SSet.yonedaEquiv k) = (e ≫ p).app _ ((pullback.snd p (e ≫ p)).app _
          (SSet.yonedaEquiv d))
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hk₂]
        exact congrArg SSet.yonedaEquiv (w.trans (congrArg (· ≫ e ≫ p)
          (pullback.lift_snd e (𝟙 _) w).symm)))
    have hD' : SSet.yonedaEquiv.symm (D.map (pullback.fst p (e ≫ p))).edge = e := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hD, hd]
    rwa [hD'] at H
  · refine HigherToposTheory.isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    rw [pullback.lift_fst]
    exact ((hm e).1 he).2

/-- The cones over `N(Fin⁎)` that exhibit a finite pointed set as the union of blocks. -/
abbrev BlockCone : Type u :=
  Σ J : FinitePointed.{u}, {c : shape (ULift.{u} (Fin J.arity)) ⟶ FinitePointed.nerve.{u} //
    SpecifiedCone c}

/-- The inert edges and the cones in `BlockCone` form a categorical pattern on `N(Fin⁎)`. -/
theorem isCategoricalPattern_blockCone :
    IsCategoricalPattern FinitePointed.nerve.{u} inertEdges Set.univ
      (fun c : BlockCone.{u} ↦ nerve (Discrete (ULift.{u} (Fin c.1.arity)))) fun c ↦ c.2.1 := by
  refine ⟨fun e he ↦ ?_, fun _ _ ↦ trivial, fun c ↦ ⟨fun e ↦ ?_, fun _ ↦ trivial⟩⟩
  · obtain ⟨x, rfl⟩ := (HigherToposTheory.isDegenerateEdge_iff_mem_degenerate e).2 he
    exact const_mem_inertEdges x
  · obtain ⟨J, c, M, N, f, hf, h₀, h₁⟩ := c
    refine forall_edge_of_discreteConeLeg (X := inertBase) (c := c) (fun j ↦ ?_) e
    exact ⟨_, _, _, h₁ j, hf.1 j⟩

/-- A marked ∞-operad is fibered for the pattern of all decompositions into blocks. -/
theorem IsMarkedOperad.isPatternFibered {O : MarkedOver inertEdges.{u}} (hO : IsMarkedOperad O) :
    IsPatternFibered inertEdges Set.univ (fun c : BlockCone.{u} ↦ c.2.1) O.obj := by
  have h (c : BlockCone.{u}) := c.2.2.tests hO
  obtain ⟨_, hp, hm⟩ := hO
  let p : O.obj.left.obj ⟶ FinitePointed.nerve.{u} := O.obj.hom.hom
  have : InnerFibration p :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  have hM : HasCocartesianMarking inertEdges Set.univ O.obj :=
    hasCocartesianMarking_univ (V := O.obj.left) p (fun e ↦ iff_of_eq (congrArg (e ∈ ·) hm))
      fun x e he hx ↦ by
        obtain ⟨e', he', h₁, h₂⟩ := (hasInertLifts_iff p).1 hp.1 x e he hx
        exact ⟨e', hm.ge he', h₁, h₂⟩
  unfold HasMarkedLimits LiftsMarkedCones at h
  rw [hom_base] at h
  have hL (c : BlockCone.{u}) : CocartesianSectionsAreLimits p c.2.1 := fun s hs hc ↦
    (h c).1 s ⟨hs, fun j ↦ (forall_marked_iff hM (isCategoricalPattern_blockCone.2.2 c).1
      (fun _ ↦ trivial) hs).2 hc _⟩
  refine ⟨hM, fun c ↦ isClassifiedByLimitDiagram_of_marked_extensions hM
    (isCategoricalPattern_blockCone.2.2 c).1 (fun _ ↦ trivial) (hL c) fun t ht _ ↦ ?_, hL⟩
  obtain ⟨s, hs, hst, -⟩ := (h c).2 t c.2.1 ⟨Category.comp_id _, fun j ↦
    (isCategoricalPattern_blockCone.2.2 c).1 _⟩ ht
  exact ⟨s, hs.1, hst, forall_edge_of_discreteConeLeg hs.2⟩

/-- An ∞-preoperad is a marked ∞-operad if it has a coCartesian marking for the inert edges, and
if over the cones `inertCone N` coCartesian sections are relative limits and families of marked
edges can be extended. -/
theorem isMarkedOperad_of_hasCocartesianMarking {Z : MarkedOver inertEdges.{u}}
    (h : HasCocartesianMarking inertEdges Set.univ Z.obj)
    (h₂ : ∀ N, CocartesianSectionsAreLimits Z.obj.hom.hom (inertCone N))
    (h₃ : ∀ (N : FinitePointed.{u}) (t : nerve (Discrete (ULift.{u} (Fin N.arity))) ⟶
      Z.obj.left.obj), t ≫ Z.obj.hom.hom = simplicialLeftConeDiagram.app _ ≫ inertCone N →
      (∀ e, e ≫ t ∈ Z.obj.left.marked) → ∃ s, s ≫ Z.obj.hom.hom = inertCone N ∧
        simplicialLeftConeDiagram.app _ ≫ s = t ∧ ∀ e, e ≫ s ∈ Z.obj.left.marked) :
    IsMarkedOperad Z := by
  let p : Z.obj.left.obj ⟶ FinitePointed.nerve.{u} := Z.obj.hom.hom
  let π : Z.obj.left ⟶ inertBase := ⟨p, fun {_} he ↦ Z.property _ he⟩
  obtain ⟨hi, hm, hl⟩ := (HigherAlgebra.leftMarkedAnodyne_rlp_iff π).1
    (leftMarkedAnodyne_rlp_of_hasCocartesianMarking π h)
  have : Z.obj.left.obj.Quasicategory :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).1 hi
  have hm : Z.obj.left.marked = {e | IsInertEdge p e} := Set.ext hm
  refine ⟨this, ⟨(hasInertLifts_iff p).2 fun x e he hx ↦ ?_,
    (hasMarkedLimits_inertCone_iff hm).1 fun N c hc ↦ ?_,
    (liftsMarkedCones_inertCone_iff hm).1 fun N z c hc hz ↦ ?_⟩, hm⟩
  · obtain ⟨e', he', h₁, h₂⟩ := hl x e he hx
    exact ⟨e', hm.le he', h₁, h₂⟩
  · rw [hom_base]
    refine h₂ N c hc.1 ((forall_marked_iff h ?_ (fun _ ↦ trivial) hc.1).1
      (forall_edge_of_discreteConeLeg hc.2))
    exact forall_edge_of_discreteConeLeg (X := inertBase) (leg_inertCone_mem N)
  · obtain rfl : c = inertCone N := (Category.comp_id _).symm.trans hc.1
    rw [hom_base] at hz ⊢
    obtain ⟨s, hs, hst, hsm⟩ := h₃ N z hz (discrete_edge_mem _ z)
    exact ⟨s, ⟨hs, fun j ↦ hsm _⟩, hst, hs⟩

section Correspondence

variable {K : MarkedSSet.{u}} (π π' : K ⟶ inertBase.{u})

/-- Let `K` be a marked simplicial set with two maps `π` and `π'` to `N(Fin⁎)`. Suppose that `π` is
a flat categorical fibration, and that it is a Cartesian fibration over inert edges and a
coCartesian fibration over the cones `inertCone N`. Suppose that the coCartesian sections over these
cones have images under `π'` that are decompositions into blocks. Then, under conditions on the
marked edges of `K`, the right adjoint of the functor `X ↦ X ×_{N(Fin⁎)} K` preserves
∞-operads. -/
theorem isMarkedOperad_correspondenceRightFunctor
    (hπ : HigherToposTheory.SimplicialMap.IsCategoricalFibration π.hom) (hflat : IsFlat π.hom)
    (hKeq : ∀ e, IsEquivalenceEdge e → e ∈ K.marked)
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      stdSimplex.δ 2 ≫ σ ∈ K.marked → stdSimplex.δ 0 ≫ σ ∈ K.marked →
        stdSimplex.δ 1 ≫ σ ∈ K.marked)
    (h₄ : ∀ e ∈ inertEdges.{u}, IsCartesianFibration (pullback.snd π.hom e))
    (h₅ : ∀ N, IsCocartesianFibration (pullback.snd π.hom (inertCone N)))
    (h₆ : ∀ (N : FinitePointed.{u}) (s : shape (ULift.{u} (Fin N.arity)) ⟶
        pullback π.hom (inertCone N)), s ≫ pullback.snd π.hom (inertCone N) = 𝟙 _ →
      (∀ e, IsCocartesianEdge (pullback.snd π.hom (inertCone N)) (e ≫ s)) →
        SpecifiedCone (s ≫ pullback.fst π.hom (inertCone N) ≫ π'.hom))
    (h₇ : ∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      IsLocallyCartesianEdge π.hom (stdSimplex.δ 0 ≫ σ) →
      (stdSimplex.δ 0 ≫ σ) ≫ π.hom ∈ inertEdges →
      IsEquivalenceEdge ((stdSimplex.δ 2 ≫ σ) ≫ π.hom) →
      (stdSimplex.δ 2 ≫ σ ∈ K.marked ↔ stdSimplex.δ 1 ≫ σ ∈ K.marked))
    (h₈ : ∀ N (σ : (Δ[2] : SSet.{u}) ⟶ pullback π.hom (inertCone N)),
      IsCocartesianEdge (pullback.snd π.hom (inertCone N)) (stdSimplex.δ 2 ≫ σ) →
      IsEquivalenceEdge ((stdSimplex.δ 0 ≫ σ) ≫ pullback.snd π.hom (inertCone N)) →
      ((stdSimplex.δ 0 ≫ σ) ≫ pullback.fst π.hom (inertCone N) ∈ K.marked ↔
        (stdSimplex.δ 1 ≫ σ) ≫ pullback.fst π.hom (inertCone N) ∈ K.marked))
    {O : MarkedOver inertEdges.{u}} (hO : IsMarkedOperad O) :
    IsMarkedOperad ((correspondenceRightFunctor π π').obj O) := by
  have : InnerFibration π.hom := hπ.innerFibration
  have : inertBase.{u}.obj.Quasicategory := inferInstanceAs FinitePointed.nerve.{u}.Quasicategory
  have : K.obj.Quasicategory := quasicategory_of_innerFibration π.hom
  have hπ' : categoricalFibrations π.hom := by
    intro U V i hi
    have : Mono i := hi.1
    exact hπ i (HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
      _ hi.2)
  let X := (toOver inertBase ⋙ Over.pullback π').obj O
  have hX := intermediateFiberedData_pullback (C := inertBase) (C' := inertBase) (T := Set.univ)
    (A := FinitePointed.{u}) (d := inertCone) isCategoricalPattern_blockCone π π' hπ hKeq
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun N s hs hc ↦ ⟨⟨N, _, h₆ N s hs hc⟩, Iso.refl _, by
      rw [Functor.mapIso_refl]
      exact (Category.id_comp _).symm⟩) O hO.isPatternFibered
  have hY := hasCocartesianMarking_markedPushforward (C := inertBase) (T := Set.univ) π hπ' hflat h₄
    (fun _ _ ↦ trivial) hcomp h₇ X hX.hasCocartesianMarking hX.categoricalFibration
  have hd (N : FinitePointed.{u}) (e) : e ≫ inertCone N ∈ inertBase.{u}.marked :=
    forall_edge_of_discreteConeLeg (X := inertBase) (leg_inertCone_mem N) e
  have hL (N : FinitePointed.{u}) := cocartesianSectionsAreLimits_markedPushforward (C := inertBase)
    (T := Set.univ) π (inertCone N) (hd N) (fun _ ↦ trivial) (h₅ N) (h₈ N) X
    hX.hasCocartesianMarking hX.categoricalFibration (hX.limitSections N) hY
  exact isMarkedOperad_of_hasCocartesianMarking hY hL
    fun N ↦ exists_markedPushforward_extension (C := inertBase) (T := Set.univ) π (inertCone N)
      (hd N) (fun _ ↦ trivial) hcomp (h₅ N) (h₈ N) X hX.hasCocartesianMarking
      hX.categoricalFibration (hX.limitSections N) (hX.limitClassified N)

end Correspondence

end HigherAlgebra.Operad
