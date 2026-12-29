module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter4.FullSubcategoryFactorization

/-!
# CoCartesian edges in full subcategories

Let `p : X ⟶ S` be a map of simplicial sets and let `D` be the full subcategory of `X` on the
objects with a property `P`. An edge of `X` between objects of `D` is an edge of `D`. If it is
coCartesian for `p`, then it is coCartesian for the restriction of `p` to `D`. The converse holds
when the image of the edge in `S` has a `p`-coCartesian lift with the same source and with target
in `D`, because two coCartesian lifts differ by an invertible edge.

If `p` is a coCartesian fibration and `P` is preserved along `p`-coCartesian edges, then the
restriction of `p` to `D` is a coCartesian fibration, and its coCartesian edges are the
`p`-coCartesian edges between objects of `D`.
-/

public section

open CategoryTheory HomotopicalAlgebra Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory
  mem_fullSubcategory_obj_zero)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}} {P : ObjectProperty X.HomotopyCategory}

/-- The objects of the full subcategory on `P` have the property `P`. -/
theorem prop_fullSubcategory (x : (fullSubcategory X P : SSet.{u}) _⦋0⦌) :
    P (HomotopyCategory.mk x.val) :=
  (mem_fullSubcategory_obj_zero P _).1 x.property

/-- An edge between objects of a full subcategory is an edge of the full subcategory. -/
theorem exists_fullSubcategory_edge {x y : (fullSubcategory X P : SSet.{u}) _⦋0⦌}
    (e : Edge x.val y.val) : ∃ e' : Edge x y, e'.map (fullSubcategory X P).ι = e := by
  have : e.edge ∈ (fullSubcategory X P).obj (op ⦋1⦌) := by
    intro v
    obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.δ i := by
      refine ⟨if v.toOrderHom 0 = 0 then 1 else 0, SimplexCategory.Hom.ext _ _ ?_⟩
      ext t
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
      generalize v.toOrderHom 0 = s
      fin_cases s <;> rfl
    fin_cases i
    · exact e.tgt_eq.symm ▸ prop_fullSubcategory y
    · exact e.src_eq.symm ▸ prop_fullSubcategory x
  exact ⟨Edge.mk ⟨e.edge, this⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), rfl⟩

/-- Every edge of a full subcategory is coCartesian for the inclusion. -/
theorem isCocartesianEdge_fullSubcategory_ι (e : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory X P)) :
    IsCocartesianEdge (fullSubcategory X P).ι e := by
  refine (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2 fun n d c sq _ ↦ ?_
  have hr : Subcomplex.range c ≤ fullSubcategory X P := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices P c fun v ↦ ?_
    let v' : (Λ[0 + n + 2, (0 : Fin (0 + n + 3))] : SSet.{u}) _⦋0⦌ :=
      ⟨v, by rw [horn_obj_zero]; trivial⟩
    have hv := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v'
    have hP := prop_fullSubcategory (d.app (op ⦋0⦌) v')
    exact (congrArg (fun t ↦ P (HomotopyCategory.mk t)) hv).mp hP
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift c hr, ?_, Subcomplex.lift_ι _ _⟩
  rw [← cancel_mono (fullSubcategory X P).ι, Category.assoc, Subcomplex.lift_ι, ← sq.w]

variable {p : X ⟶ S}

/-- The restriction of an inner fibration to a full subcategory is an inner fibration. -/
theorem innerFibration_fullSubcategory_ι_comp [InnerFibration p] :
    InnerFibration ((fullSubcategory X P).ι ≫ p) :=
  (innerFibration_iff _).2 (MorphismProperty.comp_mem _ _ _
    ((innerFibration_iff _).1 (HigherToposTheory.innerFibration_fullSubcategory_ι P))
    ((innerFibration_iff p).1 inferInstance))

variable {x y : (fullSubcategory X P : SSet.{u}) _⦋0⦌}

/-- A `p`-coCartesian edge between objects of a full subcategory is coCartesian for the restriction
of `p`. -/
theorem isCocartesianEdge_fullSubcategory_ι_comp {e : Edge x y} (h : IsCocartesianEdge p
      (SSet.yonedaEquiv.symm (e.map (fullSubcategory X P).ι).edge)) :
    IsCocartesianEdge ((fullSubcategory X P).ι ≫ p) (SSet.yonedaEquiv.symm e.edge) := by
  refine Operads.isCocartesianEdge_comp _ _ _ (isCocartesianEdge_fullSubcategory_ι _) ?_
  rwa [SSet.yonedaEquiv_symm_comp]

/-- Let `e` be an edge of a full subcategory whose image in the base has a `p`-coCartesian lift `d`
with the same source and with target in the full subcategory. Then `e` is coCartesian for the
restriction of `p` if and only if it is `p`-coCartesian. -/
theorem isCocartesianEdge_fullSubcategory_ι_comp_iff [X.Quasicategory] [S.Quasicategory]
    [InnerFibration p] {e : Edge x y} {y' : X _⦋0⦌} {d : Edge x.val y'}
    (hd : IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge))
    (h : p.app _ d.edge = p.app _ (e.map (fullSubcategory X P).ι).edge)
    (hy' : P (HomotopyCategory.mk y')) :
    IsCocartesianEdge ((fullSubcategory X P).ι ≫ p) (SSet.yonedaEquiv.symm e.edge) ↔
      IsCocartesianEdge p (SSet.yonedaEquiv.symm (e.map (fullSubcategory X P).ι).edge) := by
  refine ⟨fun he ↦ ?_, isCocartesianEdge_fullSubcategory_ι_comp⟩
  have := innerFibration_fullSubcategory_ι_comp (P := P) (p := p)
  obtain ⟨d, rfl⟩ := exists_fullSubcategory_edge (x := x)
    (y := ⟨y', (mem_fullSubcategory_obj_zero P _).2 hy'⟩) d
  obtain ⟨k, ⟨I⟩, ⟨τ⟩, -⟩ := exists_invStruct_of_isCocartesianEdge d e
    (isCocartesianEdge_fullSubcategory_ι_comp hd) he h
  have : IsIso (HomotopyCategory.homMk (k.map (fullSubcategory X P).ι)) :=
    (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.map _⟩
  exact (isCocartesianEdge_iff_of_compStruct (τ.map (fullSubcategory X P).ι) hd).1
    (isCocartesianEdge_of_isIso_homMk p _)

/-- If `P` is preserved along `p`-coCartesian edges, then the restriction of the coCartesian
fibration `p` to the full subcategory on `P` is a coCartesian fibration. -/
theorem isCocartesianFibration_fullSubcategory_ι_comp (hp : IsCocartesianFibration p)
    (hP : ∀ {x y : X _⦋0⦌} (e : Edge x y),
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) →
        P (HomotopyCategory.mk x) → P (HomotopyCategory.mk y)) :
    IsCocartesianFibration ((fullSubcategory X P).ι ≫ p) := by
  have ip := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  refine (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge _).2
    ⟨innerFibration_fullSubcategory_ι_comp, fun g x hx ↦ ?_⟩
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  have hx : S.δ 1 g = p.app (op ⦋0⦌) x.val := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at hx
    exact (SSet.yonedaEquiv.symm.injective hx).symm
  obtain ⟨y, d, hd, hc⟩ := exists_cocartesian_edge hp (Edge.mk g rfl rfl) hx.symm
  have hy := (mem_fullSubcategory_obj_zero P _).2 (hP d hc (prop_fullSubcategory x))
  obtain ⟨e, rfl⟩ := exists_fullSubcategory_edge (x := x) (y := ⟨y, hy⟩) d
  refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, ?_, isCocartesianEdge_fullSubcategory_ι_comp hc⟩
  · rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg _ hd

/-- If `P` is preserved along `p`-coCartesian edges, then an edge of the full subcategory on `P` is
coCartesian for the restriction of the coCartesian fibration `p` if and only if it is
`p`-coCartesian. -/
theorem isCocartesianEdge_fullSubcategory_ι_comp_iff_of_isCocartesianFibration [X.Quasicategory]
    [S.Quasicategory] (hp : IsCocartesianFibration p)
    (hP : ∀ {x y : X _⦋0⦌} (e : Edge x y),
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) →
        P (HomotopyCategory.mk x) → P (HomotopyCategory.mk y)) {e : Edge x y} :
    IsCocartesianEdge ((fullSubcategory X P).ι ≫ p) (SSet.yonedaEquiv.symm e.edge) ↔
      IsCocartesianEdge p (SSet.yonedaEquiv.symm (e.map (fullSubcategory X P).ι).edge) := by
  have ip := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  obtain ⟨y', d, hd, hc⟩ := exists_cocartesian_edge hp ((e.map (fullSubcategory X P).ι).map p) rfl
  exact isCocartesianEdge_fullSubcategory_ι_comp_iff hc hd (hP d hc (prop_fullSubcategory x))

end HigherAlgebra.Quasicategory
