module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CartesianFibrations
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CartesianInverseEdges

/-!
# Cartesian edges in full subcategories

Let `p : X ⟶ S` be a Cartesian fibration and let `D` be the full subcategory of `X` on the objects
with a property `P`. Suppose that the source of a `p`-Cartesian edge has the property `P` whenever
its target does. Then the restriction of `p` to `D` is a Cartesian fibration, and its Cartesian
edges are the `p`-Cartesian edges between objects of `D`.

The last statement uses that two Cartesian edges with the same target and the same image in `S`
differ by an equivalence. We also state this fact in the following form. If a map between total
spaces sends one of the two edges to a Cartesian edge, then it sends the other one to a Cartesian
edge.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}}

/-- An edge of the total space that is Cartesian over a constant edge is an equivalence. -/
private theorem invStruct_of_isCartesianEdge_const [S.Quasicategory] {p : X ⟶ S}
    {e : (Δ[1] : SSet.{u}) ⟶ X} (h : IsCartesianEdge p e) {x : S _⦋0⦌}
    (hx : e ≫ p = SSet.const x) : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  apply LeanFormalizations.Quasicategories.invStruct_of_cartesian_of_map p
  · rw [Edge.mk'_edge, Equiv.symm_apply_apply]
    exact (isCartesianEdge_iff_shared _ _).1 h
  · refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
    change S.σ 0 x = p.app _ (SSet.yonedaEquiv e)
    rw [← SSet.yonedaEquiv_comp, hx, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]

/-- Let `G` be a map from the total space of `p` to the total space of a Cartesian fibration `q`.
Let `e` and `e'` be `p`-Cartesian edges with the same target and the same image in the base. If `G`
sends `e'` to a `q`-Cartesian edge, then `G` sends `e` to a `q`-Cartesian edge. -/
theorem isCartesianEdge_comp_of_same_target {Y T : SSet.{u}} [S.Quasicategory] [T.Quasicategory]
    {p : X ⟶ S} {q : Y ⟶ T} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {G : X ⟶ Y} {e e' : (Δ[1] : SSet.{u}) ⟶ X}
    (he : IsCartesianEdge p e) (he' : IsCartesianEdge p e')
    (ht : stdSimplex.δ 0 ≫ e = stdSimplex.δ 0 ≫ e') (hb : e ≫ p = e' ≫ p)
    (h : IsCartesianEdge q (e' ≫ G)) : IsCartesianEdge q (e ≫ G) := by
  have := hq.innerFibration
  obtain ⟨t, h₀, h₁, htp⟩ := exists_triangle_of_isCartesianEdge p he' ht.symm hb.symm
  have hc : IsCartesianEdge p (stdSimplex.δ 2 ≫ t) :=
    (hp.isCartesianEdge_first_iff_long t (by rwa [h₀])).2 (by rwa [h₁])
  have hk : (stdSimplex.δ 2 ≫ t) ≫ p =
      SSet.const (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e ≫ p)) := by
    rw [Category.assoc, htp, ← Category.assoc, show stdSimplex.δ.{u} (2 : Fin 3) ≫
      stdSimplex.σ 0 = stdSimplex.σ 0 ≫ stdSimplex.δ 1 from by decide, Category.assoc,
      ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  obtain ⟨I⟩ := invStruct_of_isCartesianEdge_const hc hk
  have hi : IsCartesianEdge q (stdSimplex.δ 2 ≫ t ≫ G) := by
    refine (isCartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct q _ ⟨(I.map G).ofEq ?_⟩)
    rw [← Category.assoc, Edge.mk'_edge, SSet.yonedaEquiv_comp]
    rfl
  have := (hq.isCartesianEdge_first_iff_long (t ≫ G) (by rwa [← Category.assoc, h₀])).1 hi
  rwa [← Category.assoc, h₁] at this

variable {P : ObjectProperty X.HomotopyCategory}

/-- Every edge of a full subcategory is Cartesian for the inclusion. -/
theorem isCartesianEdge_fullSubcategory_ι
    (e : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u})) :
    IsCartesianEdge (fullSubcategory X P).ι e := by
  refine (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2 fun n d c sq _ ↦ ?_
  have hr : Subcomplex.range c ≤ fullSubcategory X P := by
    refine range_le_fullSubcategory_of_vertices P c fun v ↦ ?_
    let v' : (horn (0 + n + 2) (Fin.last (0 + n + 2)) : SSet.{u}) _⦋0⦌ :=
      ⟨v, by rw [horn_obj_zero]; trivial⟩
    have hv := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v'
    exact (congrArg (fun t ↦ P (HomotopyCategory.mk t)) hv).mp
      (prop_fullSubcategory (d.app (op ⦋0⦌) v'))
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift c hr, ?_, Subcomplex.lift_ι _ _⟩
  rw [← cancel_mono (fullSubcategory X P).ι, Category.assoc, Subcomplex.lift_ι, ← sq.w]

variable {p : X ⟶ S}

/-- A `p`-Cartesian edge between objects of a full subcategory is Cartesian for the restriction of
`p`. -/
theorem isCartesianEdge_fullSubcategory_ι_comp
    {e : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u})}
    (h : IsCartesianEdge p (e ≫ (fullSubcategory X P).ι)) :
    IsCartesianEdge ((fullSubcategory X P).ι ≫ p) e :=
  isCartesianEdge_comp _ _ _ (isCartesianEdge_fullSubcategory_ι e) h

/-- The property `P` is closed under the sources of `p`-Cartesian edges. -/
@[expose] def IsClosedUnderCartesianSources (p : X ⟶ S) (P : ObjectProperty X.HomotopyCategory) :
    Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e →
    P (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e))) →
      P (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e)))

/-- A Cartesian edge whose target lies in the full subcategory lies in the full subcategory. -/
private theorem exists_comp_ι (hP : IsClosedUnderCartesianSources p P)
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsCartesianEdge p e)
    {y : (Δ[0] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u})}
    (hy : stdSimplex.δ 0 ≫ e = y ≫ (fullSubcategory X P).ι) :
    ∃ e' : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u}),
      e' ≫ (fullSubcategory X P).ι = e ∧ stdSimplex.δ 0 ≫ e' = y := by
  have h₀ : P (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e))) := by
    rw [hy, SSet.yonedaEquiv_comp]
    exact prop_fullSubcategory (SSet.yonedaEquiv y)
  have hr : Subcomplex.range e ≤ fullSubcategory X P := by
    refine range_le_fullSubcategory_of_vertices P e fun v ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hv (j : Fin 2) : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
        SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ e) := by
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
    rw [hv]
    fin_cases i
    · rw [Fin.zero_eta, ← stdSimplex.δ_one_eq_const]
      exact hP e he h₀
    · rw [Fin.mk_one, ← stdSimplex.δ_zero_eq_const]
      exact h₀
  refine ⟨Subcomplex.lift e hr, Subcomplex.lift_ι _ _, ?_⟩
  rw [← cancel_mono (fullSubcategory X P).ι, Category.assoc, Subcomplex.lift_ι, hy]

/-- If `P` is closed under the sources of `p`-Cartesian edges, then the restriction of the Cartesian
fibration `p` to the full subcategory on `P` is a Cartesian fibration. -/
theorem isCartesianFibration_fullSubcategory_ι_comp (hp : IsCartesianFibration p)
    (hP : IsClosedUnderCartesianSources p P) :
    IsCartesianFibration ((fullSubcategory X P).ι ≫ p) := by
  have := hp.innerFibration
  refine ⟨innerFibration_fullSubcategory_ι_comp, fun f y hy ↦ ?_⟩
  obtain ⟨e, he, hef, hc⟩ := hp.2 f (y ≫ (fullSubcategory X P).ι) (by rwa [Category.assoc])
  obtain ⟨e', rfl, he'⟩ := exists_comp_ι hP hc he
  exact ⟨e', he', by rwa [← Category.assoc], isCartesianEdge_fullSubcategory_ι_comp hc⟩

/-- If `P` is closed under the sources of `p`-Cartesian edges, then an edge of the full subcategory
on `P` is Cartesian for the restriction of the Cartesian fibration `p` if and only if it is
`p`-Cartesian. -/
theorem isCartesianEdge_fullSubcategory_ι_comp_iff [S.Quasicategory] (hp : IsCartesianFibration p)
    (hP : IsClosedUnderCartesianSources p P)
    {e : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u})} :
    IsCartesianEdge ((fullSubcategory X P).ι ≫ p) e ↔
      IsCartesianEdge p (e ≫ (fullSubcategory X P).ι) := by
  refine ⟨fun h ↦ ?_, isCartesianEdge_fullSubcategory_ι_comp⟩
  obtain ⟨d, hd, hde, hc⟩ := hp.2 (e ≫ (fullSubcategory X P).ι ≫ p)
    ((stdSimplex.δ 0 ≫ e) ≫ (fullSubcategory X P).ι) (by simp only [Category.assoc])
  obtain ⟨d', rfl, hd'⟩ := exists_comp_ι hP hc hd
  exact isCartesianEdge_comp_of_same_target
    (isCartesianFibration_fullSubcategory_ι_comp hp hP) hp h
    (isCartesianEdge_fullSubcategory_ι_comp hc) hd'.symm
    (by rw [← hde, Category.assoc]) hc

end HigherAlgebra.Quasicategory
