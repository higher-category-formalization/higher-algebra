module

public import HigherAlgebra.Fibrations.CocartesianEdgesOver
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertex
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
-- For the private lemmas `isRelativeLimitDiagram_iff_op` and `innerFibration_op`, which compare
-- relative limits with relative colimits in the opposite simplicial sets.
import all HigherAlgebra.Quasicategory.RelativeLimit

/-!
# The simplicial set of cotransitive relations

A relation `r` on a linear order is cotransitive if `r i k` implies `r i j` or `r j k` for all
`i ≤ j ≤ k`. The cotransitive relations on `[n]` that are contained in the relation `i < j` are the
`n`-simplices of a simplicial set. It has one vertex and one nondegenerate edge `a`. It has a
2-simplex with first edge `a` and two degenerate edges, but no 2-simplex with long edge `a` and two
degenerate edges.

We show that the inclusion of the vertex is an inner fibration, and that the cone on a point in the
vertex is not a limit relative to this inclusion. So over a general simplicial set a constant cone
on a weakly contractible simplicial set need not be a relative limit.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (opEdgeMap)
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

/-- The simplicial set whose `n`-simplices are the cotransitive relations on `[n]` that are
contained in the relation `i < j`. -/
@[expose] def cotransitiveRelations : SSet.{u} where
  obj n := ULift.{u} {r : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → Prop //
    (∀ i j, r i j → i < j) ∧ ∀ i j k, i ≤ j → j ≤ k → r i k → r i j ∨ r j k}
  map α := ↾fun x ↦ ⟨fun i j ↦ x.down.1 (α.unop.toOrderHom i) (α.unop.toOrderHom j),
    fun i j h ↦ lt_of_not_ge fun hij ↦
      absurd (x.down.2.1 _ _ h) (not_lt_of_ge (α.unop.toOrderHom.monotone hij)),
    fun i j k hij hjk ↦ x.down.2.2 _ _ _ (α.unop.toOrderHom.monotone hij)
      (α.unop.toOrderHom.monotone hjk)⟩

namespace cotransitiveRelations

private theorem ext_rel {n : SimplexCategoryᵒᵖ} {x y : cotransitiveRelations.{u}.obj n}
    (h : ∀ i j, x.down.1 i j ↔ y.down.1 i j) : x = y :=
  ULift.down_injective (Subtype.ext (funext fun i ↦ funext fun j ↦ propext (h i j)))

/-- The relation on `[n]` that belongs to a map from `Δ[n]`. -/
@[expose] def rel {n : ℕ} (c : (Δ[n] : SSet.{u}) ⟶ cotransitiveRelations.{u}) (i j : Fin (n + 1)) :
    Prop :=
  (SSet.yonedaEquiv c).down.1 i j

/-- The empty relation, which is the only vertex. -/
@[expose] def vertex : cotransitiveRelations.{u} _⦋0⦌ :=
  ⟨fun _ _ ↦ False, fun _ _ h ↦ h.elim, fun _ _ _ _ _ h ↦ h.elim⟩

/-- The inclusion of the vertex. -/
abbrev vertexInclusion : (Δ[0] : SSet.{u}) ⟶ cotransitiveRelations.{u} := SSet.const vertex

section Relations

variable {n : ℕ} {c : (Δ[n] : SSet.{u}) ⟶ cotransitiveRelations.{u}}

private theorem app_rel_iff (c : (Δ[n] : SSet.{u}) ⟶ cotransitiveRelations.{u}) {m : ℕ}
    (x : (Δ[n] : SSet.{u}) _⦋m⦌) (i j : Fin (m + 1)) :
    (c.app _ x).down.1 i j ↔ rel c (x i) (x j) := by
  obtain ⟨α, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
  have : c.app _ (stdSimplex.objEquiv.symm α) =
      cotransitiveRelations.{u}.map α.op (SSet.yonedaEquiv c) := by
    rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  rw [this]
  rfl

/-- The relation of a composite is the preimage of the relation. -/
theorem rel_comp_iff {m : ℕ} (a : (Δ[m] : SSet.{u}) ⟶ Δ[n])
    (c : (Δ[n] : SSet.{u}) ⟶ cotransitiveRelations.{u}) (i j : Fin (m + 1)) :
    rel (a ≫ c) i j ↔ rel c (SSet.yonedaEquiv a i) (SSet.yonedaEquiv a j) :=
  app_rel_iff c (SSet.yonedaEquiv a) i j

/-- The relation of a constant map is empty. -/
theorem not_rel_of_eq_const (h : c = SSet.const vertex) (i j : Fin (n + 1)) : ¬ rel c i j := by
  subst h
  exact fun h ↦ h

private theorem eq_const (h : ∀ i j, i < j → ¬ rel c i j) : c = SSet.const vertex := by
  apply SSet.yonedaEquiv.injective
  apply ext_rel
  intro i j
  exact iff_of_false (fun hij ↦ h i j ((SSet.yonedaEquiv c).down.2.1 i j hij) hij) (fun h ↦ h)

private theorem lt_of_rel {i j : Fin (n + 1)} (h : rel c i j) : i < j :=
  (SSet.yonedaEquiv c).down.2.1 i j h

private theorem rel_or_rel {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) (h : rel c i k) :
    rel c i j ∨ rel c j k :=
  (SSet.yonedaEquiv c).down.2.2 i j k hij hjk h

/-- If the restriction of `c` to a horn is constant, then the relation of `c` contains no pair that
lies in a face of the horn. -/
private theorem not_rel_of_horn {i : Fin (n + 1)} {d : (Λ[n, i] : SSet.{u}) ⟶ Δ[0]}
    (w : d ≫ vertexInclusion = (horn n i).ι ≫ c) {j k l : Fin (n + 1)}
    (hjk : j ≤ k) (hi : l ≠ i) (hj : l ≠ j) (hk : l ≠ k) : ¬ rel c j k := by
  intro h
  let x : (Δ[n] : SSet.{u}) _⦋1⦌ := stdSimplex.edge n j k hjk
  have hx : x ∈ (horn n i).obj (op ⦋1⦌) := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨l, hi, ?_⟩
    rintro ⟨t, ht⟩
    fin_cases t
    · exact hj ht.symm
    · exact hk ht.symm
  have h2 := congrArg (fun g : (Λ[n, i] : SSet.{u}) ⟶ cotransitiveRelations.{u} ↦
    g.app (op ⦋1⦌) ⟨x, hx⟩) w
  have h3 : (c.app (op ⦋1⦌) x).down.1 0 1 := (app_rel_iff c x 0 1).2 h
  exact (congrArg (fun y : cotransitiveRelations.{u} _⦋1⦌ ↦ y.down.1 0 1) h2).mpr h3

end Relations

private theorem exists_ne_of_four_le {m : ℕ} (hm : 4 ≤ m) (i j k : Fin m) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i, j, k} : Finset (Fin m))) (t := Finset.univ) (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_le_three hm)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨l, hl⟩

/-- The inclusion of the vertex is an inner fibration. -/
theorem innerFibration_vertexInclusion : InnerFibration vertexInclusion.{u} := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {d c} sq ↦ ⟨⟨⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩⟩⟩⟩
  rw [SSet.comp_const]
  refine (eq_const fun j k hjk hr ↦ ?_).symm
  rename_i n
  obtain _ | n := n
  · have h01 : ¬ rel c 0 1 :=
      not_rel_of_horn (l := 2) sq.w (by decide) hn.ne' (by decide) (by decide)
    have h12 : ¬ rel c 1 2 :=
      not_rel_of_horn (l := 0) sq.w (by decide) h0.ne (by decide) (by decide)
    have h02 : ¬ rel c 0 2 := fun h ↦ (rel_or_rel (by decide) (by decide) h).elim h01 h12
    revert hr
    fin_cases j <;> fin_cases k <;> try assumption
    all_goals exact absurd hjk (by decide)
  · obtain ⟨l, h1, h2, h3⟩ := exists_ne_of_four_le (by omega) i j k
    exact not_rel_of_horn sq.w hjk.le h1 h2 h3 hr

/-- Let `σ` be a 2-simplex with constant first edge. Suppose that the relation of `σ` contains
`(0, 2)` if it contains `(1, 2)`. Then the edge of the vertex over the first edge of `σ` is
coCartesian in the base change along `σ`. -/
theorem isCocartesianEdgeOver_vertexInclusion (σ : (Δ[2] : SSet.{u}) ⟶ cotransitiveRelations.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (w : e ≫ vertexInclusion = stdSimplex.δ (2 : Fin 3) ≫ σ)
    (h : rel σ 1 2 → rel σ 0 2) :
    Quasicategory.IsCocartesianEdgeOver vertexInclusion σ e (stdSimplex.δ (2 : Fin 3)) := by
  refine ⟨w, (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2 fun n d c sq he ↦ ?_⟩
  have sw : (d ≫ pullback.fst vertexInclusion σ) ≫ vertexInclusion =
      (horn (0 + n + 2) 0).ι ≫ c ≫ σ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, sq.w, Category.assoc]
  have hc : c ≫ σ = SSet.const vertex := by
    refine eq_const fun j k hjk hr ↦ ?_
    obtain _ | n := n
    · have hedge : stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin 3) 1 (Fin.zero_le _)) ≫ c =
          stdSimplex.δ (2 : Fin 3) := by
        have h1 := LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι.{u} 0
        have h2 := congrArg (· ≫ pullback.snd vertexInclusion σ) he
        rw [Category.assoc, sq.w, ← Category.assoc, h1, pullback.lift_snd] at h2
        exact h2
      have hr' (a b) : rel (c ≫ σ) a b ↔ rel σ (SSet.yonedaEquiv c a) (SSet.yonedaEquiv c b) :=
        rel_comp_iff c σ a b
      have hedge' := congrArg SSet.yonedaEquiv hedge
      rw [← SSet.yonedaEquiv_naturality] at hedge'
      have c0 : SSet.yonedaEquiv c (0 : Fin 3) = 0 :=
        congrArg (fun g : (Δ[2] : SSet.{u}) _⦋1⦌ ↦ g 0) hedge'
      have c1 : SSet.yonedaEquiv c (1 : Fin 3) = 1 :=
        congrArg (fun g : (Δ[2] : SSet.{u}) _⦋1⦌ ↦ g 1) hedge'
      have h01 : ¬ rel (c ≫ σ) (0 : Fin 3) 1 :=
        not_rel_of_horn (n := 2) (l := 2) sw (by decide) (by decide) (by decide) (by decide)
      have h02 : ¬ rel (c ≫ σ) (0 : Fin 3) 2 :=
        not_rel_of_horn (n := 2) (l := 1) sw (by decide) (by decide) (by decide) (by decide)
      have h12 : ¬ rel (c ≫ σ) (1 : Fin 3) 2 := by
        rw [hr', c1]
        rw [hr', c0] at h02
        generalize SSet.yonedaEquiv c (2 : Fin 3) = t at h02 ⊢
        intro ht
        have key : ∀ t : Fin 3, 1 < t → t = 2 := by decide
        have : t = 2 := key t (lt_of_rel ht)
        subst this
        exact h02 (h ht)
      revert hr
      change Fin 3 at j k
      fin_cases j <;> fin_cases k <;> try assumption
      all_goals exact absurd hjk (by decide)
    · obtain ⟨l, h1, h2, h3⟩ := exists_ne_of_four_le (by omega) 0 j k
      exact not_rel_of_horn sw hjk.le h1 h2 h3 hr
  refine ⟨⟨⟨pullback.lift (stdSimplex.isTerminalObj₀.from _) c ?_, ?_, pullback.lift_snd _ _ _⟩⟩⟩
  · rw [SSet.comp_const, hc]
  · apply pullback.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, pullback.lift_snd, sq.w]

/-- The 2-simplex with first edge `a` and two degenerate edges does not lift along the inclusion of
the vertex, although its restriction to the last outer horn does. -/
private theorem not_isCartesianEdge_vertexInclusion (e : (Δ[1] : SSet.{u}) ⟶ Δ[0]) :
    ¬ IsCartesianEdge vertexInclusion e := by
  intro he
  let y : cotransitiveRelations.{u} _⦋2⦌ := ⟨fun i j ↦ i = 0 ∧ j = 1, by decide, by decide⟩
  let c : (Δ[2] : SSet.{u}) ⟶ cotransitiveRelations.{u} := SSet.yonedaEquiv.symm y
  have hc (i j) : rel c i j ↔ i = 0 ∧ j = 1 := by
    change (SSet.yonedaEquiv (SSet.yonedaEquiv.symm y)).down.1 i j ↔ _
    rw [Equiv.apply_symm_apply]
  have w : (stdSimplex.isTerminalObj₀.from _ : (Λ[2, Fin.last 2] : SSet.{u}) ⟶ Δ[0]) ≫
      vertexInclusion = (horn 2 (Fin.last 2)).ι ≫ c := by
    rw [SSet.comp_const]
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    ext ⟨x, hx⟩
    refine ext_rel fun i j ↦ iff_of_false (fun h ↦ h) fun h ↦ ?_
    have h4 := (hc _ _).1 ((app_rel_iff c x i j).1 h)
    obtain ⟨l, hl, hl'⟩ := (mem_horn_iff_notMem_range x _).1 hx
    have : l = 0 ∨ l = 1 := by
      revert hl; clear hl'; revert l; decide
    rcases this with rfl | rfl
    · exact hl' ⟨i, h4.1⟩
    · exact hl' ⟨j, h4.2⟩
  obtain ⟨⟨l, -, hl⟩⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn _ e).1 he 0 ⟨w⟩
    (stdSimplex.isTerminalObj₀.hom_ext _ _)).exists_lift
  rw [SSet.comp_const] at hl
  exact not_rel_of_eq_const hl.symm 0 1 ((hc 0 1).2 ⟨rfl, rfl⟩)

/-- The cone on a point in the vertex is not a limit relative to the inclusion of the vertex. -/
theorem not_isRelativeLimitDiagram_vertexInclusion
    (s : simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ Δ[0]) :
    ¬ IsRelativeLimitDiagram vertexInclusion s := by
  intro h
  have : InnerFibration vertexInclusion.{u} := innerFibration_vertexInclusion
  have : InnerFibration (opFunctor.map vertexInclusion.{u}) := Quasicategory.innerFibration_op _
  have ht : IsTerminal (Δ[0] : SSet.{u}).op :=
    stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso ⦋0⦌).symm
  let i := stdSimplex.opIso.{u} ⦋0⦌
  have h1 := (Quasicategory.isRelativeLimitDiagram_iff_op _ _).1 h
  have h2 : IsRelativeColimitDiagram (opFunctor.map vertexInclusion.{u})
      (ht.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0])) := by
    refine (PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits _ _).1
      (PointwiseKanExtension.isRelativeColimitDiagram_of_rightAnodyne_restrict i.hom
        (MorphismProperty.llp_of_isIso _ _) _ _
        ((PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits _ _).2 ?_))
    exact (congrArg (IsRelativeColimitDiagram _) (ht.hom_ext _ _)).mpr h1
  have h3 := (isRelativeColimitDiagram_pointCone_iff_isCocartesianEdge _ _).1 h2
  let e : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  rw [ht.hom_ext ((simplicialJoinStdIso 0 0).inv ≫ _) (opEdgeMap e)] at h3
  exact not_isCartesianEdge_vertexInclusion e ((isCartesianEdge_iff_isCocartesianEdge_op _ _).2 h3)

end cotransitiveRelations

end HigherAlgebra.SimplicialSet
