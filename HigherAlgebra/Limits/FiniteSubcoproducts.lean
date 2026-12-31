module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.PresheafAmbient
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import all HigherToposTheory.Chapter5.ProductPreservingLocalization
import all HigherToposTheory.Chapter6.CompactLocalClassifiers

/-!
# Factorization through finite subcoproducts

For a discrete diagram, the colimit of its finite subdiagrams recovers
the coproduct. We use the decomposition of HTT §4.2.3 with the given cone
fixed. Compactness selects a stage. An edge of that stage cone shows that
its comparison with the full coproduct respects each original injection.

The proof reuses the private decomposition of a fixed cone from
`CompactLocalClassifiers` and the discrete subcomplex comparison from
`ProductPreservingLocalization`. The conclusion is stated directly for
colimiting cofans of the homotopy category.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open HigherToposTheory.DiagramDecomposition
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u + 1}}

private theorem legEq {K : SSet.{u + 1}} (q : simplicialRightCone K ⟶ C) (k : K _⦋0⦌) :
    (colimitConeLeg q k).edge = SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map (SSet.const k) ≫ q) :=
  colimitConeLeg_edge q k

-- Restricting a cone along a map of shapes retains the original leg.
set_option backward.isDefEq.respectTransparency false in
private theorem legRestrict {K L : SSet.{u + 1}} (q : simplicialRightCone L ⟶ C)
    (i : K ⟶ L) (k : K _⦋0⦌) :
    (colimitConeLeg (simplicialRightConeFunctor.map i ≫ q) k).edge =
      (colimitConeLeg q (i.app (op ⦋0⦌) k)).edge := by
  refine (legEq (K := K) _ k).trans (Eq.trans ?_ (legEq q _).symm)
  rw [← Category.assoc (simplicialRightConeFunctor.map _), ← Functor.map_comp,
    SSet.const_comp]

variable [C.Quasicategory]

-- Keep the factorization on the larger cone, so its leg can later be
-- compared with the original coproduct injections.
private theorem factorLeg {K L : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] {x : C _⦋0⦌}
    (hx : IsCompactObject.{u + 1, u} x) (hK : IsKappaFiltered K Cardinal.aleph0.{u})
    (q : simplicialRightCone L ⟶ C) (i : K ⟶ L)
    (hq : IsColimitDiagram (simplicialRightConeFunctor.map i ≫ q))
    (f : mk x ⟶ mk (colimitConeApex q)) :
    ∃ k : K _⦋0⦌, ∃ g : mk x ⟶ mk ((colimitConeDiagram q).app (op ⦋0⦌) (i.app (op ⦋0⦌) k)),
      g ≫ homMk (colimitConeLeg q (i.app (op ⦋0⦌) k)) = f := by
  obtain ⟨(e : Edge x (colimitConeApex q)), (he : homMk e = f)⟩ :=
    exists_edge_of_homotopyCategory_hom f
  have hy : simplicialRightConePoint.app K ≫ simplicialRightConeFunctor.map i ≫ q =
      SSet.const (colimitConeApex q) := by
    rw [← Category.assoc, simplicialRightConePoint_naturality]
    exact (colimitConeApex_const q).symm
  obtain ⟨k, T, h₀, h₁⟩ := ((isCompactObject_iff_isKappaCompactObject.{u + 1, u, u} _).mp hx)
    |>.exists_triangle_along_filteredConeLeg hK _ hq hy e
  let l := colimitConeLeg q (i.app (op ⦋0⦌) k)
  let t := SSet.yonedaEquiv T
  have a : C.δ 0 t = l.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀]
    exact (legEq _ _).symm.trans (legRestrict q i k)
  have b : C.δ 1 t = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  let d : Edge x ((colimitConeDiagram q).app (op ⦋0⦌) (i.app (op ⦋0⦌) k)) := Edge.mk (C.δ 2 t)
    (by
      rw [← e.src_eq, ← b]
      exact SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t)
    (by
      rw [← l.src_eq, ← a]
      exact SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t)
  exact ⟨k, homMk d, (HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := d) (e₁₂ := l) (e₀₂ := e) t rfl a b)).trans he⟩

variable {I : Type (u + 1)}

-- A finite subcomplex of the discrete nerve is the discrete nerve of a
-- finite subset, with exactly the prescribed vertex inclusion.
private theorem finiteChart
    (A : SmallSubcomplex (nerve (Discrete I)) Cardinal.aleph0.{u}) :
    ∃ (s : Finset I) (e : nerve (Discrete ↥s) ≅ (A.1 : SSet.{u + 1})),
      ∀ a : ↥s, (e.hom ≫ A.1.ι).app (op ⦋0⦌) (discreteVertex a) = discreteVertex a.val := by
  classical
  let S : Set I := { i | discreteVertex i ∈ A.1.obj (op ⦋0⦌) }
  let V := (A.1 : SSet.{u + 1}) _⦋0⦌
  let : Finite V := ProductPreservingLocalization.finite_vertices A
  let m : S → V := fun a => ⟨discreteVertex a.val, a.property⟩
  have hm : Function.Injective m := by
    intro a b hab
    exact Subtype.ext (congrArg (fun v : V => (v.val.obj 0).as) hab)
  have hs : S.Finite := Finite.of_injective m hm
  let s := hs.toFinset
  let j : ↥s → V := fun a => ⟨discreteVertex a.val, hs.mem_toFinset.mp a.property⟩
  have hj : Function.Bijective j := by
    constructor
    · intro a b hab
      exact Subtype.ext (congrArg (fun v : V => (v.val.obj 0).as) hab)
    · intro v
      have hv : discreteVertex (v.val.obj 0).as = v.val :=
        CategoryTheory.Functor.ext (fun i => congrArg v.val.obj
          (Subsingleton.elim (α := Fin 1) 0 i)) (fun _ _ _ => Subsingleton.elim _ _)
      have hmem : (v.val.obj 0).as ∈ S := by
        change discreteVertex (v.val.obj 0).as ∈ A.1.obj (op ⦋0⦌)
        rw [hv]
        exact v.property
      exact ⟨⟨_, hs.mem_toFinset.mpr hmem⟩, Subtype.ext hv⟩
  have hconst := (ProductPreservingLocalization.isConstant_nerve_discrete I).subcomplex A.1
  let e := ProductPreservingLocalization.discreteIso hconst (Equiv.ofBijective j hj)
  refine ⟨s, e, fun a => ?_⟩
  exact congrArg Subtype.val (discreteDiagram_app_zero j a)

-- Identify a colimiting cofan from its actual apex and the simplices
-- underlying its legs. The index type is allowed to be empty.
private theorem cofanOfLegs {Y : I → C _⦋0⦌} {T : C _⦋0⦌}
    (l : ∀ i, Edge (Y i) T) (q : simplicialRightCone (nerve (Discrete I)) ⟶ C)
    (hq : IsColimitDiagram q) (ht : T = colimitConeApex q)
    (hl : ∀ i, (l i).edge = (colimitConeLeg q (discreteVertex i)).edge) :
    Nonempty (IsColimit (Cofan.mk (mk T) fun i => homMk (l i))) := by
  subst T
  have hy : Y = fun i => (colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i) := by
    funext i
    exact (l i).src_eq.symm.trans ((congrArg _ (hl i)).trans (colimitConeLeg q _).src_eq)
  subst Y
  obtain rfl : l = fun i => colimitConeLeg q (discreteVertex i) :=
    funext fun i => Edge.ext (hl i)
  exact IsCoproductDiagram.nonempty_isColimit_cofan hq

variable {L : SSet.{u + 1}}

private theorem prefixCofan (Q : simplicialRightCone L ⟶ C) (j : nerve (Discrete I) ⟶ L)
    (hQ : IsColimitDiagram (simplicialRightConeFunctor.map j ≫ Q)) :
    Nonempty (IsColimit (Cofan.mk (mk (colimitConeApex Q)) fun i : I =>
      homMk (colimitConeLeg Q (j.app (op ⦋0⦌) (discreteVertex i))))) := by
  apply cofanOfLegs _ _ hQ _ (fun i => (legRestrict Q j (discreteVertex i)).symm)
  change SSet.yonedaEquiv (simplicialRightConePoint.app L ≫ Q) = SSet.yonedaEquiv
    (simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map j ≫ Q)
  rw [← Category.assoc, simplicialRightConePoint_naturality]

-- Compatibility of a stage leg with the summand legs follows by taking
-- the edges of the stage cone inside the larger decomposition diagram.
set_option backward.isDefEq.respectTransparency false in
private theorem stageCofan (Q : simplicialRightCone L ⟶ C)
    (t : simplicialRightCone (nerve (Discrete I)) ⟶ L)
    (ht : IsColimitDiagram (t ≫ colimitConeDiagram Q)) (z : I → L _⦋0⦌)
    (hz : ∀ i, (colimitConeDiagram t).app (op ⦋0⦌) (discreteVertex i) = z i) :
    ∃ (d : Cofan (fun i => mk ((colimitConeDiagram Q).app (op ⦋0⦌) (z i))))
      (hd : IsColimit d) (m : mk ((colimitConeDiagram Q).app (op ⦋0⦌)
        (colimitConeApex t)) ⟶ d.pt),
      m ≫ Cofan.IsColimit.desc hd (fun i => homMk (colimitConeLeg Q (z i))) =
        homMk (colimitConeLeg Q (colimitConeApex t)) := by
  obtain rfl := (funext hz).symm
  let l := fun i : I => (colimitConeLeg t (discreteVertex i)).map (colimitConeDiagram Q)
  have hleg (i : I) : (l i).edge = (colimitConeLeg (t ≫ colimitConeDiagram Q)
      (discreteVertex i)).edge := by
    change (colimitConeDiagram Q).app (op ⦋1⦌) (colimitConeLeg t (discreteVertex i)).edge = _
    rw [legEq, legEq]
    refine (SSet.yonedaEquiv_comp _ (colimitConeDiagram Q)).symm.trans ?_
    simp only [Category.assoc]
    rfl
  obtain ⟨hd⟩ := cofanOfLegs l _ ht (by
    rw [show colimitConeApex t = SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ t) from rfl,
      ← SSet.yonedaEquiv_comp, Category.assoc]; rfl) hleg
  refine ⟨_, hd, 𝟙 _, ?_⟩
  rw [Category.id_comp]
  apply Cofan.IsColimit.hom_ext hd
  intro i
  rw [Cofan.IsColimit.fac]
  exact (homMk_map_comp_homMk_colimitConeLeg Q (colimitConeLeg t (discreteVertex i))).symm

private def Factors (x : C _⦋0⦌) {Y : I → C.HomotopyCategory} (c : Cofan Y) : Prop :=
  ∀ f : mk x ⟶ c.pt,
    ∃ (s : Finset I) (d : Cofan (fun i : ↥s => Y i.val)) (hd : IsColimit d)
      (g : mk x ⟶ d.pt), g ≫ Cofan.IsColimit.desc hd (fun i => c.inj i.val) = f

-- Transfer the comparison, including its injections, to any chosen coproduct.
omit [C.Quasicategory] in
private theorem Factors.transfer {x : C _⦋0⦌} {Y : I → C.HomotopyCategory}
    {c c' : Cofan Y} (h : Factors x c) (hc : IsColimit c) (hc' : IsColimit c') :
    Factors x c' := by
  intro f
  let e := hc.coconePointUniqueUpToIso hc'
  obtain ⟨s, d, hd, g, hg⟩ := h (f ≫ e.inv)
  refine ⟨s, d, hd, g, ?_⟩
  have ht : Cofan.IsColimit.desc hd (fun i => c'.inj i.val) =
      Cofan.IsColimit.desc hd (fun i => c.inj i.val) ≫ e.hom := by
    apply Cofan.IsColimit.hom_ext hd
    intro i
    rw [Cofan.IsColimit.fac, ← Category.assoc, Cofan.IsColimit.fac]
    exact (hc.comp_coconePointUniqueUpToIso_hom hc' ⟨i.val⟩).symm
  rw [ht, ← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem factorAtStage {x : C _⦋0⦌}
    (Q : simplicialRightCone L ⟶ C) (z : I → L _⦋0⦌)
    (f : mk x ⟶ mk (colimitConeApex Q)) (s : Finset I)
    (t : simplicialRightCone (nerve (Discrete ↥s)) ⟶ L)
    (ht : IsColimitDiagram (t ≫ colimitConeDiagram Q))
    (hz : ∀ i : ↥s, (colimitConeDiagram t).app (op ⦋0⦌) (discreteVertex i) = z i.val)
    (h : ∃ g : mk x ⟶ mk ((colimitConeDiagram Q).app (op ⦋0⦌) (colimitConeApex t)),
      g ≫ homMk (colimitConeLeg Q (colimitConeApex t)) = f) :
    ∃ (s : Finset I) (d : Cofan (fun i : ↥s =>
        mk ((colimitConeDiagram Q).app (op ⦋0⦌) (z i.val)))) (hd : IsColimit d)
      (g : mk x ⟶ d.pt),
      g ≫ Cofan.IsColimit.desc hd (fun i => homMk (colimitConeLeg Q (z i.val))) = f := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨d, hd, m, hm⟩ := stageCofan Q t ht _ hz
  exact ⟨s, d, hd, g ≫ m, by rw [Category.assoc, hm, hg]⟩

variable [Small.{u} I] {x : C _⦋0⦌}

private abbrev stages (I : Type (u + 1)) :=
  subcomplexDiagram (smallSubcomplexFamily (nerve (Discrete I)) Cardinal.aleph0.{u})

-- The nerve indexes stages by finite subcomplexes of the original shape.
set_option backward.isDefEq.respectTransparency false in
private theorem factorsPrefix (hx : IsCompactObject.{u + 1, u} x)
    (Q : simplicialRightCone (decompositionSSet (stages I)) ⟶ C)
    (hQ : IsColimitDiagram (simplicialRightConeFunctor.map (nerveInclusion (stages I)) ≫ Q))
    (hstage : ∀ A, IsColimitDiagram (coneMap (stages I) A ≫ colimitConeDiagram Q)) :
    Factors x (Cofan.mk (mk (colimitConeApex Q)) fun i : I => homMk
      (colimitConeLeg Q ((prefixInclusion (stages I)).app (op ⦋0⦌) (discreteVertex i)))) := by
  intro f
  let F := stages I
  let J := nerve (Discrete I)
  let : FunctorToTypes.Small.{u} (nerve (SmallSubcomplex J Cardinal.aleph0.{u})) :=
    small_nerve_smallSubcomplex_local J _
  have hfilt := SmallSubcomplex.isKappaFiltered_nerve (K := J) Cardinal.isRegular_aleph0.{u}
  obtain ⟨k, hk⟩ := factorLeg hx hfilt Q (nerveInclusion F) hQ f
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective k
  obtain ⟨s, e, he⟩ := finiteChart A
  let t := simplicialRightConeFunctor.map e.hom ≫ coneMap F A
  have ht : IsColimitDiagram (t ≫ colimitConeDiagram Q) := by
    unfold t
    rw [Category.assoc]
    exact ((isCofinal_of_isIso e.hom).isColimitDiagram_reindex_iff _).mpr (hstage A)
  let z := fun i : I => (prefixInclusion F).app (op ⦋0⦌) (discreteVertex i)
  apply factorAtStage Q z f s t ht
  · intro a
    have hb : colimitConeDiagram t = e.hom ≫ A.1.ι ≫ prefixInclusion F := by
      change simplicialRightConeDiagram.app _ ≫ simplicialRightConeFunctor.map e.hom ≫
        coneMap F A = _
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality,
        Category.assoc]
      exact congrArg (e.hom ≫ ·) (simplicialRightConeDiagram_coneMap F A)
    rw [hb, ← Category.assoc]
    exact congrArg (fun v => (prefixInclusion F).app (op ⦋0⦌) v) (he a)
  · have hv : colimitConeApex t = vertex F A := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫
        simplicialRightConeFunctor.map e.hom ≫ coneMap F A) = _
      rw [← Category.assoc, simplicialRightConePoint_naturality, SSet.yonedaEquiv_comp]
      exact coneMap_vertex F A
    exact (congrArg (fun v => ∃ g : mk x ⟶ mk ((colimitConeDiagram Q).app (op ⦋0⦌) v),
      g ≫ homMk (colimitConeLeg Q v) = f) hv).mpr hk

/-- In a quasicategory admitting small colimits, every map from a compact
object to a small coproduct factors in the homotopy category through a
finite subcoproduct. The map out of the finite coproduct is induced by
the original injections. No stability or local smallness is required. -/
public theorem exists_finite_subcoproduct_factorization (col : AdmitsSmallColimits.{u} C)
    (hx : IsCompactObject.{u + 1, u} x) (Y : I → C.HomotopyCategory) (c : Cofan Y)
    (hc : Nonempty (IsColimit c)) (f : mk x ⟶ c.pt) :
    ∃ (s : Finset I) (d : Cofan (fun i : ↥s => Y i.val)) (hd : IsColimit d)
      (g : mk x ⟶ d.pt), g ≫ Cofan.IsColimit.desc hd (fun i => c.inj i.val) = f := by
  let y := fun i => HomotopyCategory.objEquiv (Y i)
  obtain ⟨q, hq, hcol⟩ := col (discreteDiagram y)
  obtain ⟨r, Q, hp, hr, hs, he, hn⟩ :=
    exists_smallSubcomplexCone_of_colimit col Cardinal.isRegular_aleph0.{u} q hcol
  let F := stages I
  let z := fun i : I => (prefixInclusion F).app (op ⦋0⦌) (discreteVertex i)
  let Y' := fun i => mk ((colimitConeDiagram Q).app (op ⦋0⦌) (z i))
  have hs' : ∀ A, IsColimitDiagram (coneMap F A ≫ colimitConeDiagram Q) := by
    rw [← hr] at hs
    exact hs
  have he' : IsColimitDiagram (simplicialRightConeFunctor.map (prefixInclusion F) ≫ Q) :=
    he.symm ▸ hcol
  -- The retained prefix gives a colimiting cofan on the original family.
  have all : ∀ c' : Cofan Y', Nonempty (IsColimit c') → Factors x c' := by
    rintro c' ⟨hc'⟩
    obtain ⟨hd⟩ := prefixCofan Q (prefixInclusion F) he'
    exact (factorsPrefix hx Q hn hs').transfer hd hc'
  have hy : Y' = Y := by
    funext i
    have h : prefixInclusion F ≫ colimitConeDiagram Q = discreteDiagram y :=
      (congrArg (prefixInclusion F ≫ ·) hr).trans (hp.trans hq)
    exact congrArg mk ((congrArg (fun p => p.app (op ⦋0⦌) (discreteVertex i)) h).trans
      (discreteDiagram_app_zero y i))
  rw [hy] at all
  exact all c hc f

end HigherAlgebra.Limits
