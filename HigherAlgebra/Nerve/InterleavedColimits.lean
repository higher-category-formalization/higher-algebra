module

public import HigherAlgebra.Nerve.InterleavedOrder
public import HigherAlgebra.Quasicategories.Triangles
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfiniteDiagrams
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.RelativeUndercategories
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.SequentialDiagramComparison
import Mathlib.Tactic.FinCases

/-!
# Colimits of interleaved diagrams

Factor each successor map through a chosen intermediate object. The doubled
order retains all the original simplices, even those crossing a limit stage.
Both copies of the index are cofinal. Extend the given colimit cone along the
first copy, then restrict to the second to retain the very same apex.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategories
open scoped Prod.Lex Simplicial

universe u

namespace HigherAlgebra.Nerve.InterleavedOrder

private theorem copy_mono (I : Type u) [LinearOrder I] (k : Fin 2) :
    Monotone fun x : I ↦ toLex (x, k) :=
  fun _ _ h ↦ Prod.Lex.toLex_mono ⟨h, le_rfl⟩

private def copy (I : Type u) [LinearOrder I] (k : Fin 2) : nerve I ⟶ nerve (I ×ₗ Fin 2) :=
  nerveMap (copy_mono I k).functor

private theorem cofinal_copy (I : Type u) [LinearOrder I] [NoMaxOrder I] (k : Fin 2) :
    IsCofinal (copy I k) := by
  refine isCofinal_nerveMap_of_isDirected (copy_mono I k) fun b ↦ ?_
  obtain ⟨x, hx⟩ := exists_gt (ofLex b).1
  exact ⟨x, Prod.Lex.le_iff.mpr (.inl hx)⟩

private theorem apex_reindex {J K C : SSet.{u}} (i : J ⟶ K)
    (q : simplicialRightCone K ⟶ C) :
    colimitConeApex (simplicialRightConeFunctor.map i ≫ q) = colimitConeApex q :=
  congrArg (q.app (op ⦋0⦌)) (simplicialRightConeVertex_map i)

private theorem extend_cone {J K C : SSet.{u}} [C.Quasicategory]
    (i : J ⟶ K) [Mono i] (hi : IsCofinal i)
    {c : simplicialRightCone J ⟶ C} {Φ : K ⟶ C}
    (hΦ : simplicialRightConeDiagram.app J ≫ c = i ≫ Φ) :
    ∃ Q : simplicialRightCone K ⟶ C, simplicialRightConeFunctor.map i ≫ Q = c ∧
      simplicialRightConeDiagram.app K ≫ Q = Φ := by
  have h := (isCofinal_iff_isRightAnodyne_of_mono i).mp hi
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_simplicialUndercategoryRestrict i h Φ)
  let a := (simplicialUndercategoryHomEquiv (i ≫ Φ) Δ[0]).symm ⟨c, hΦ⟩
  let Q := simplicialUndercategoryHomEquiv Φ Δ[0] (a ≫ s)
  refine ⟨Q.val, ?_, Q.property⟩
  have eq := simplicialUndercategoryHomEquiv_change (r := i ≫ Φ) Φ i (𝟙 C) (by simp) (a ≫ s)
  rw [Category.assoc, hs, Category.comp_id, Category.comp_id] at eq
  unfold a at eq
  rw [Equiv.apply_symm_apply] at eq
  exact eq.symm

private theorem colimit_middle {I : Type u} [LinearOrder I] [NoMaxOrder I]
    {C : SSet.{u}} [C.Quasicategory] {c : simplicialRightCone (nerve I) ⟶ C}
    (hc : IsColimitDiagram c) (Φ : nerve (I ×ₗ Fin 2) ⟶ C)
    (hΦ : simplicialRightConeDiagram.app (nerve I) ≫ c = copy I 0 ≫ Φ) :
    ∃ q : simplicialRightCone (nerve I) ⟶ C, IsColimitDiagram q ∧
      simplicialRightConeDiagram.app (nerve I) ≫ q = copy I 1 ≫ Φ ∧
      colimitConeApex q = colimitConeApex c := by
  let i := copy I 0
  let j := copy I 1
  let r : nerve (I ×ₗ Fin 2) ⟶ nerve I := nerveMap Prod.Lex.monotone_fst_ofLex.functor
  have hr : i ≫ r = 𝟙 _ := nerve_hom_ext_of_vertices fun _ ↦ rfl
  have : Mono i := mono_of_mono_fac hr
  obtain ⟨Q, h₀, h₁⟩ := extend_cone i (cofinal_copy I 0) hΦ
  have hQ := ((cofinal_copy I 0).isColimitDiagram_reindex_iff Q).mp (h₀.symm ▸ hc)
  refine ⟨simplicialRightConeFunctor.map j ≫ Q,
    ((cofinal_copy I 1).isColimitDiagram_reindex_iff Q).mpr hQ, ?_, ?_⟩
  · rw [← Category.assoc, ← simplicialRightConeDiagram.naturality j, Category.assoc, h₁]
    rfl
  · exact (apex_reindex j Q).trans ((apex_reindex i Q).symm.trans (congrArg colimitConeApex h₀))

/-- Any diagram indexed by a linear order without a last element has the same colimit
as a diagram on prescribed intermediate objects factoring each successor edge. -/
theorem interleavedColimit {I : Type u} [LinearOrder I] [SuccOrder I] [NoMaxOrder I] [Nonempty I]
    {C : SSet.{u}} [C.Quasicategory] {c : simplicialRightCone (nerve I) ⟶ C}
    (hc : IsColimitDiagram c) {y : I → C _⦋0⦌}
    {f g : I → ((Δ[1] : SSet.{u}) ⟶ C)}
    (hf : ∀ i, (f i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y i)
    (ht : ∀ i, IsTriangle (f i) (g i) (nerveLEEdge (Order.le_succ i) ≫
      simplicialRightConeDiagram.app (nerve I) ≫ c)) :
    ∃ q : simplicialRightCone (nerve I) ⟶ C, IsColimitDiagram q ∧
      (∀ i : I, (simplicialRightConeDiagram.app (nerve I) ≫ q).app (op ⦋0⦌)
        (ComposableArrows.mk₀ i) = y i) ∧
      colimitConeApex q = colimitConeApex c := by
  choose T hT using ht
  obtain ⟨Φ, hΦ, htri⟩ := exists_interleaved (simplicialRightConeDiagram.app (nerve I) ≫ c) T
    (fun i ↦ (hT i).2.2)
  obtain ⟨q, hq, he, ha⟩ := colimit_middle hc Φ hΦ.symm
  refine ⟨q, hq, fun i ↦ ?_, ha⟩
  rw [he, ← hf, ← (hT i).1, ← htri]
  rfl

/-- Insert chosen factorizations into a limit ordinal diagram and keep its last object
as the colimit of the new intermediate vertices. -/
theorem ordinalInterleavedColimit {α : Ordinal.{u}} (hα : Order.IsSuccLimit α)
    {C : SSet.{u + 1}} [C.Quasicategory] {X : nerve (Set.Iic α) ⟶ C}
    (hc : IsColimitDiagram ((nerveIicRightConeIso α).hom ≫ X))
    {y : Set.Iio α → C _⦋0⦌}
    {f g : Set.Iio α → ((Δ[1] : SSet.{u + 1}) ⟶ C)}
    (hf : ∀ i, (f i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y i)
    (ht : ∀ i : Set.Iio α, IsTriangle (f i) (g i)
      (nerveIicEdge (α := α) (β := ⟨i.1, Set.mem_Iic.2 (Set.mem_Iio.mp i.2).le⟩)
        (γ := ⟨Order.succ i.1, Set.mem_Iic.2 (Order.succ_le_of_lt (Set.mem_Iio.mp i.2))⟩)
        (Order.le_succ i.1) ≫ X)) :
    ∃ q : simplicialRightCone (nerve (Set.Iio α)) ⟶ C, IsColimitDiagram q ∧
      (∀ i : Set.Iio α, (simplicialRightConeDiagram.app (nerve (Set.Iio α)) ≫ q).app
        (op ⦋0⦌) (nerveIioVertex α i) = y i) ∧
      colimitConeApex q = X.app (op ⦋0⦌) (nerveIicVertex α ⊤) := by
  let : Nonempty (Set.Iio α) := ⟨⟨⊥, Set.mem_Iio.2 hα.bot_lt⟩⟩
  let : NoMaxOrder (Set.Iio α) := hα.isSuccPrelimit.noMaxOrder_Iio
  let : SuccOrder (Set.Iio α) := SuccOrder.ofSuccLeIff
    (fun i ↦ ⟨Order.succ i.1, Set.mem_Iio.2 (hα.succ_lt (Set.mem_Iio.mp i.2))⟩)
    (fun {a b} ↦ show Order.succ a.1 ≤ b.1 ↔ a.1 < b.1 from Order.succ_le_iff)
  have he (i : Set.Iio α) :
      nerveLEEdge (Order.le_succ i) ≫ nerveIioInclusion (le_refl α) =
      nerveIicEdge (α := α) (β := ⟨i.1, Set.mem_Iic.2 (Set.mem_Iio.mp i.2).le⟩)
        (γ := ⟨Order.succ i.1, Set.mem_Iic.2 (Order.succ_le_of_lt (Set.mem_Iio.mp i.2))⟩)
        (Order.le_succ i.1) := by
    apply nerve_hom_ext_of_vertices
    intro x
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases k <;> rfl
  have ht' (i : Set.Iio α) : IsTriangle (f i) (g i) (nerveLEEdge (Order.le_succ i) ≫
      simplicialRightConeDiagram.app (nerve (Set.Iio α)) ≫ (nerveIicRightConeIso α).hom ≫ X) := by
    rw [nerveIicRightConeIso_inl_assoc, ← Category.assoc, he]
    exact ht i
  obtain ⟨q, hq, hv, ha⟩ := interleavedColimit hc hf ht'
  refine ⟨q, hq, hv, ha.trans ?_⟩
  change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ (nerveIicRightConeIso α).hom ≫ X) = _
  rw [nerveIicRightConeIso_inr_assoc, SSet.const_comp, SSet.yonedaEquiv_const]
  rfl

end HigherAlgebra.Nerve.InterleavedOrder
