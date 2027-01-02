module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Operad.OperadMap
-- for the lemmas on coCartesian lifts of composites and the relative direct sums over `⟨1⟩`
import all HigherAlgebra.Operad.CocartesianFibrationCriterion

/-!
# Objects over the summands of a direct sum

Let `L` be a category over finite pointed sets and `q : X ⟶ nerve L` a coCartesian fibration such
that `X` is an ∞-operad. Let `f j : x ⟶ y j` be a family of inert morphisms of `L` such that the
elements of `x` are the elements of the objects `y j`. We show that every family of objects `z j` of
`X` over the objects `y j` is the family of targets of coCartesian lifts of the morphisms `f j` with
a common source (`exists_isCocartesianLift_family`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration nerveEdge)
open HomotopyCategory (homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ)

variable {L : Type u} [SmallCategory L] {r : L ⥤ FinitePointed.{u}}

private theorem eq_id_of_comp_lifts (hr : HasSegalMappingSpaces (nerveMap.{u, u} r)) {y : L}
    {w : ULift.{u} (Fin (r.obj y).arity) → L} {d : ∀ a, y ⟶ w a}
    (hd : ∀ a, IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk (d a)) (ρ (r.obj y) a))
    (h : y ⟶ y) (hh : ∀ a, h ≫ d a = d a) (h₁ : r.map h = 𝟙 _) : h = 𝟙 y := by
  have key := (hr _ _ (𝟙 (r.obj y)) (nerveEquiv.symm y) (nerveEquiv.symm y)
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) (fun a ↦ nerveEquiv.symm (w a))
      (fun a ↦ nerve.edgeMk (d a)) hd).homMk_eq (g := nerve.edgeMk h) (g' := nerve.edgeMk (𝟙 y))
      (by rw [← h₁]; exact nerveMap_app_mk₁ r h)
      (by rw [← r.map_id]; exact nerveMap_app_mk₁ r (𝟙 y)) fun a ↦ by
        rw [homMk_comp_homMk (Classical.choice ((nerve.nonempty_compStruct_iff _ _ _).2 (hh a))),
          homMk_comp_homMk (Classical.choice
            ((nerve.nonempty_compStruct_iff _ _ _).2 (Category.id_comp (d a))))]
  have := (nerve.nonempty_compStruct_iff h (𝟙 y) (𝟙 y)).1 (nonempty_compStruct_iff.2 (by
    rw [key, homMk_comp_homMk (Classical.choice
            ((nerve.nonempty_compStruct_iff _ _ _).2 (Category.id_comp (𝟙 y))))]))
  simpa using this

/-- Objects `z j` over the targets of a family of inert morphisms `f j : x ⟶ y j`, which divides the
elements of `x`, are the targets of coCartesian lifts of the morphisms `f j` with a common source
over `x`. -/
theorem exists_isCocartesianLift_family {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ nerve L}
    (hr₁ : HasInertLifts (nerveMap.{u, u} r)) (hr₂ : HasSegalMappingSpaces (nerveMap.{u, u} r))
    (hq : IsCocartesianFibration q) (h : IsInfinityOperad (q ≫ nerveMap.{u, u} r)) {x : L}
    {J : Type u} {y : J → L} (f : ∀ j, x ⟶ y j)
    (hf : ∀ j, IsCocartesianEdge (nerveMap.{u, u} r) (nerveEdge (f j)))
    (hf' : ∀ j, IsInert (r.map (f j)))
    (α : (Σ j, ULift.{u} (Fin (r.obj (y j)).arity)) ≃ ULift.{u} (Fin (r.obj x).arity))
    (hα : ∀ s, (r.map (f s.1)).toFun (some (α s)) = some s.2)
    (z : J → X _⦋0⦌) (hz : ∀ j, q.app (op ⦋0⦌) (z j) = ComposableArrows.mk₀ (y j)) :
    ∃ (v : X _⦋0⦌) (e : ∀ j, Edge v (z j)), q.app (op ⦋0⦌) v = ComposableArrows.mk₀ x ∧
      ∀ j, IsCocartesianLift q (e j) (f j) := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have ir : InnerFibration (nerveMap.{u, u} r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  let p := q ≫ nerveMap.{u, u} r
  -- the components of the `z j`
  have hcomp (s : Σ j, ULift.{u} (Fin (r.obj (y j)).arity)) :
      ∃ (w : L) (d : y s.1 ⟶ w),
        IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk d) (ρ (r.obj (y s.1)) s.2) := by
    obtain ⟨w, d, hd⟩ := hr₁ _ _ (ρ (r.obj (y s.1)) s.2) (FinitePointed.isInert_ρ _ _)
      (nerveEquiv.symm (y s.1)) (ComposableArrows.ext₀ rfl)
    obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective w
    obtain ⟨d, rfl⟩ := nerve.edgeMk_surjective d
    exact ⟨w, d, hd⟩
  choose w d hd using hcomp
  have hD (s) : ∃ (t : X _⦋0⦌) (D : Edge (z s.1) t), IsCocartesianLift q D (d s) := by
    obtain ⟨t, D, hD, hD'⟩ := exists_cocartesian_edge hq (nerve.edgeMk (d s)) (x := z s.1)
      ((hz s.1).trans (ComposableArrows.ext₀ rfl))
    exact ⟨t, D, hD, hD'⟩
  choose t D hD using hD
  have hfd (s) : IsCocartesianLift (nerveMap.{u, u} r) (nerve.edgeMk (f s.1 ≫ d s))
      (ρ (r.obj x) (α s)) := by
    have σ := Classical.choice ((nerve.nonempty_compStruct_iff (f s.1) (d s) _).2 rfl)
    refine ⟨?_, (isCocartesianEdge_iff_of_compStruct σ (hf s.1)).1 (hd s).2⟩
    rw [← comp_ρ_eq (hf' s.1) (hα s)]
    exact EdgeOver.comp σ (nerveMap_app_mk₁ r (f s.1)) (hd s).1
  obtain ⟨v, e, hv, he⟩ := exists_edge_of_isDirectSum (r := nerveMap.{u, u} r) (p := q)
    (N := r.obj x) (T := nerveEquiv.symm x) (T' := fun i ↦ nerveEquiv.symm (w (α.symm i)))
    (g := fun i ↦ nerve.edgeMk (f _ ≫ d (α.symm i))) hr₁ hr₂ hq h.2.2
    ⟨ComposableArrows.ext₀ rfl, fun i ↦ by simpa using hfd (α.symm i)⟩
    (fun i ↦ t (α.symm i)) (fun i ↦ (hD _).1.target.trans (ComposableArrows.ext₀ rfl))
  have he' (s) : ∃ E : Edge v (t s), IsCocartesianLift q E (f s.1 ≫ d s) := by
    obtain ⟨i, rfl⟩ := α.symm.surjective s
    exact ⟨e i, he i⟩
  choose E hE using he'
  have key (j : J) : ∃ e : Edge v (z j), IsCocartesianLift q e (f j) := by
    obtain ⟨z', b, hb, hb'⟩ := exists_cocartesian_edge hq (nerve.edgeMk (f j)) (x := v) hv
    choose c hc τ using fun a ↦ exists_edge_of_compStruct hb' (E ⟨j, a⟩)
      (Classical.choice ((nerve.nonempty_compStruct_iff (f j) (d ⟨j, a⟩) _).2 rfl)) hb (hE ⟨j, a⟩).1
    have hc' (a) : IsCocartesianLift q (c a) (d ⟨j, a⟩) :=
      ⟨hc a, (isCocartesianEdge_iff_of_compStruct (τ a).some hb').2 (hE ⟨j, a⟩).2⟩
    have hb₁ : q.app (op ⦋0⦌) z' = ComposableArrows.mk₀ (y j) := EdgeOver.target (f := f j) hb
    have sum {u : X _⦋0⦌} (hu : q.app (op ⦋0⦌) u = ComposableArrows.mk₀ (y j))
        {k : ∀ a, Edge u (t ⟨j, a⟩)} (hk : ∀ a, IsCocartesianLift q (k a) (d ⟨j, a⟩)) :
        IsDirectSum p (N := r.obj (y j)) (fun a ↦ t ⟨j, a⟩) u k :=
      ⟨(congrArg ((nerveMap.{u, u} r).app (op ⦋0⦌)) hu).trans (ComposableArrows.ext₀ rfl),
        fun a ↦ isCocartesianLift_comp (hd ⟨j, a⟩) (hk a).1 (hk a).2⟩
    obtain ⟨g, hg, hg₁, hgc, -⟩ := (sum hb₁ hc').exists_invStruct h.2.1
      (sum (hz j) fun a ↦ hD ⟨j, a⟩)
    obtain ⟨k, hk⟩ := exists_edgeOver g hb₁ (hz j)
    obtain rfl : k = 𝟙 _ := by
      refine eq_id_of_comp_lifts hr₂ (fun a ↦ hd ⟨j, a⟩) k (fun a ↦ ?_) ?_
      · exact (hk.comp (hgc a).some (hD ⟨j, a⟩).1).unique (hc a)
      · refine mk₁_injective ((nerveMap_app_mk₁ r k).symm.trans ?_)
        exact (congrArg ((nerveMap.{u, u} r).app (op ⦋1⦌)) hk).symm.trans hg₁
    obtain ⟨e, ⟨σ⟩⟩ := exists_compStruct b g
    have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct g).2 hg
    exact ⟨e, Category.comp_id (f j) ▸ EdgeOver.comp σ hb hk,
      (isCocartesianEdge_iff_of_compStruct σ hb').1 (isCocartesianEdge_of_isIso_homMk q g)⟩
  choose e he using key
  exact ⟨v, e, hv.trans (ComposableArrows.ext₀ rfl), he⟩

end HigherAlgebra.Operad
