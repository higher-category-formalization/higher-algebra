module

public import HigherAlgebra.BrownRepresentability.Representability
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherAlgebra.BrownRepresentability.SliceSquares
import HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
import HigherToposTheory.Chapter5.SequentialDiagramComparison
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex

/-!
# Telescopes of compact objects

Let `C` be a quasicategory with small colimits. A sequence of morphisms `X n ⟶ X (n + 1)` of the
homotopy category lifts to a diagram on the natural numbers in `C`. If the sequence has compatible
morphisms to an object `T`, then it even lifts to a diagram in the slice `C_{/T}`. The colimit of
this diagram maps to `T`, and each morphism from a compact object to the colimit factors through a
term of the sequence. So a family of compact objects has compact telescopes
(`hasCompactTelescopes`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.SliceClassification (sliceOver sliceProj structEdge)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u w

namespace HigherAlgebra.BrownRepresentability

variable {C : SSet.{w}} [C.Quasicategory]

/-- A morphism from a compact object to a filtered colimit factors through a leg of the colimit
cone. -/
private theorem exists_comp_colimitConeLeg {K : SSet.{w}} [FunctorToTypes.Small.{u} K]
    (hK : IsKappaFiltered K Cardinal.aleph0.{0}) {q : simplicialJoin K (Δ[0] : SSet.{w}) ⟶ C}
    (hq : IsColimitDiagram q) {x : C _⦋0⦌} (hx : IsCompactObject.{w, u} x)
    (f : mk x ⟶ mk (colimitConeApex q)) :
    ∃ (k : K _⦋0⦌) (g : mk x ⟶ mk ((colimitConeDiagram q).app (op ⦋0⦌) k)),
      g ≫ homMk (colimitConeLeg q k) = f := by
  obtain ⟨e, rfl⟩ : ∃ e : Edge x (colimitConeApex q), homMk e = f :=
    exists_edge_of_homotopyCategory_hom f
  obtain ⟨k, T, h₀, h₁⟩ := hx.exists_triangle_along_filteredConeLeg hK q hq
    (y := colimitConeApex q) (colimitConeApex_const q).symm e
  let t := SSet.yonedaEquiv T
  have a : C.δ 0 t = (colimitConeLeg q k).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, colimitConeLeg_edge]
    rfl
  have b : C.δ 1 t = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  let d : Edge x ((colimitConeDiagram q).app (op ⦋0⦌) k) := Edge.mk (C.δ 2 t)
    (by
      rw [← e.src_eq, ← b]
      exact SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t)
    (by
      rw [← (colimitConeLeg q k).src_eq, ← a]
      exact SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t)
  exact ⟨k, homMk d, HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk t rfl a b)⟩

omit [C.Quasicategory] in
/-- The legs of the image of a cone under a functor. -/
private theorem map_colimitConeLeg_edge {K D : SSet.{w}}
    (q : simplicialJoin K (Δ[0] : SSet.{w}) ⟶ C) (F : C ⟶ D) (k : K _⦋0⦌) :
    ((colimitConeLeg q k).map F).edge = (colimitConeLeg (q ≫ F) k).edge := by
  change F.app (op ⦋1⦌) (colimitConeLeg q k).edge = _
  rw [colimitConeLeg_edge, colimitConeLeg_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
    Category.assoc]

private theorem isKappaFiltered_nerve_nat :
    IsKappaFiltered (nerve (ULift.{w} ℕ)) Cardinal.aleph0.{0} := by
  refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun B hB ↦ ?_
  have : Finite B := (hasCardinalLT_aleph0_iff _).1 hB
  by_cases hne : Nonempty B
  · obtain ⟨M, hM⟩ := Finite.exists_max fun b : B ↦ (b.val : ULift.{w} ℕ).down
    exact ⟨M.val, fun b hb ↦ hM ⟨b, hb⟩⟩
  · exact ⟨⟨0⟩, fun b hb ↦ (hne ⟨⟨b, hb⟩⟩).elim⟩

/-- **Compact telescopes.** Let `C` have small colimits. A family of compact objects of `C` has
compact telescopes in the homotopy category. -/
theorem hasCompactTelescopes (hC : AdmitsSmallColimits.{u} C) {A : Type*} (S : A → C _⦋0⦌)
    (hS : ∀ a, IsCompactObject.{w, u} (S a)) : HasCompactTelescopes fun a ↦ mk (S a) := by
  intro X e T l hl
  obtain ⟨T, rfl⟩ : ∃ y : C _⦋0⦌, mk y = T := ⟨HomotopyCategory.objEquiv T, rfl⟩
  have : (sliceOver T).Quasicategory := quasicategory_simplicialOvercategory _
  have : FunctorToTypes.Small.{u} (nerve (ULift.{w} ℕ) : SSet.{w}) := small_nerve_uliftNat
  let vtx (n : ℕ) : (nerve (ULift.{w} ℕ)) _⦋0⦌ := nerveEquiv.symm (ULift.up n)
  let κ (n : ℕ) : Edge (vtx n) (vtx (n + 1)) := Edge.mk (natSuccEdge n)
    (by apply nerveEquiv.injective; rfl) (by apply nerveEquiv.injective; rfl)
  -- The sequence in the slice over `T`.
  obtain ⟨x, rfl, hx⟩ : ∃ (x : ℕ → (sliceOver T) _⦋0⦌)
      (h : (fun n ↦ mk ((sliceProj T).app (op ⦋0⦌) (x n))) = X),
        ∀ n, homMk (structEdge T (x n)) = eqToHom (congrFun h n) ≫ l n := by
    have (n : ℕ) : ∃ (x : (sliceOver T) _⦋0⦌) (h : mk ((sliceProj T).app (op ⦋0⦌) x) = X n),
        homMk (structEdge T x) = eqToHom h ≫ l n := by
      generalize l n = f
      generalize X n = Y at f
      obtain ⟨Y, rfl⟩ : ∃ y : C _⦋0⦌, mk y = Y := ⟨HomotopyCategory.objEquiv Y, rfl⟩
      obtain ⟨f, rfl⟩ : ∃ e : Edge Y T, homMk e = f := exists_edge_of_homotopyCategory_hom f
      obtain ⟨x, rfl, rfl⟩ := exists_structEdge_eq f
      exact ⟨x, rfl, (Category.id_comp _).symm⟩
    choose x h hx using this
    exact ⟨x, funext h, hx⟩
  replace hx (n : ℕ) : homMk (structEdge T (x n)) = l n := (hx n).trans (Category.id_comp _)
  have he (n : ℕ) : ∃ E : Edge (x n) (x (n + 1)), homMk (E.map (sliceProj T)) = e n := by
    obtain ⟨g, hg⟩ := exists_map_sliceProj_eq (e n) (by rw [hx, hx]; exact hl n)
    obtain ⟨g, rfl⟩ : ∃ E : Edge (x n) (x (n + 1)), homMk E = g :=
      exists_edge_of_homotopyCategory_hom g
    exact ⟨g, hg⟩
  choose E hE using he
  -- The diagram on the natural numbers and its colimit.
  obtain ⟨Φ, hΦ⟩ := exists_sequentialDiagram_of_edges x E
  obtain ⟨c, rfl, hc⟩ := admitsSmallColimits_simplicialOvercategory hC _ Φ
  obtain rfl : (fun n ↦ (colimitConeDiagram c).app (op ⦋0⦌) (vtx n)) = x := funext fun n ↦
    ((κ n).map (colimitConeDiagram c)).src_eq.symm.trans
      ((congrArg ((sliceOver T).δ 1) (hΦ n)).trans (E n).src_eq)
  have hκ (n : ℕ) : (κ n).map (colimitConeDiagram c) = E n := Edge.ext (hΦ n)
  let π := mapHomotopyCategory (sliceProj T)
  refine ⟨_, fun n ↦ π.map (homMk (colimitConeLeg c (vtx n))),
    homMk (structEdge T (colimitConeApex c)), fun n ↦ ?_, fun n ↦ ?_, fun a g ↦ ?_⟩
  · rw [← hE n, ← hκ n]
    exact (π.map_comp _ _).symm.trans
      (congrArg π.map (homMk_map_comp_homMk_colimitConeLeg c (κ n)))
  · exact (map_comp_structEdge _).trans (hx n)
  · have hc' : IsColimitDiagram (c ≫ sliceProj T) :=
      (isColimitDiagram_comp_simplicialOvercategoryProjection_iff hC (SSet.const T) c).2 hc
    obtain ⟨k, g', hg'⟩ := exists_comp_colimitConeLeg isKappaFiltered_nerve_nat hc' (hS a) g
    obtain ⟨n, rfl⟩ : ∃ n, vtx n = k := ⟨(k.obj 0).down, nerveEquiv.symm_apply_apply k⟩
    refine ⟨n, g', Eq.trans (congrArg (g' ≫ homMk ·) (Edge.ext ?_)) hg'⟩
    exact map_colimitConeLeg_edge c (sliceProj T) (vtx n)

end HigherAlgebra.BrownRepresentability
