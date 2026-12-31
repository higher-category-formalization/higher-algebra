module

public import HigherAlgebra.Quasicategories.Triangles
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
-- Reuse the private morphism `eEdge` of the enriched homotopy category and the private lemmas
-- `eEdge_comp`, `isIso_eEdge_iff`, `isIso_preHom`, `preHom_map`, `hMap_id` and
-- `homotopyHomMap_comp`.
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Retracts of inverted arrows

Let `i : C ⟶ D` and `r : D ⟶ C` be maps of quasicategories with `i ≫ r = 𝟙 C`. Let `f` be an arrow
of `C` such that `i(f)` is the composite of two arrows `g` and `k` of `D`, and suppose that `r(k)`
is an equivalence. If composition with `g` is an equivalence on the mapping spaces into `i(z)`, then
composition with `f` is an equivalence on the mapping spaces into `z`.

If `r(k)` is an identity, the map `Map(y, z) ⟶ Map(x, z)` given by `f` is a retract of the map given
by `g`. In general the same maps show that it has a left inverse and a right inverse in the homotopy
category of spaces.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherAlgebra.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "ho" => SSet.HomotopyCategory.homMk
local notation "preHom" => eHomWhiskerRight H

variable {C D : SSet.{u}}

/-- The diagram chase behind `isEquivalenceEdge_representedEdge_of_retraction`. -/
private theorem isIso_of_diagram {V : Type*} [Category* V] {A B A' B' W A'' B'' W'' : V}
    {f : A ⟶ B} {f' : A' ⟶ B'} {iA : A ⟶ A'} {iB : B ⟶ B'} {rA : A' ⟶ A''} {rB : B' ⟶ B''}
    {rW : W ⟶ W''} {k : A' ⟶ W} {g : W ⟶ B'} {k' : A'' ⟶ W''} {g' : W'' ⟶ B''}
    (hf : f ≫ iB = iA ≫ f') (hkg : k ≫ g = f') (hk : k ≫ rW = rA ≫ k') (hg : g ≫ rB = rW ≫ g')
    (hA : IsIso (iA ≫ rA)) (hB : IsIso (iB ≫ rB)) (hk' : IsIso k') (hg' : IsIso g) :
    IsIso f := by
  have hmono : Mono f := by
    have h₁ : IsIso ((iA ≫ k) ≫ rW) := by
      rw [Category.assoc, hk, ← Category.assoc]
      infer_instance
    have h₂ : Mono (iA ≫ k) := mono_of_mono _ rW
    have h₃ : f ≫ iB = (iA ≫ k) ≫ g := by rw [hf, ← hkg, Category.assoc]
    have h₄ : Mono (f ≫ iB) := h₃ ▸ inferInstance
    exact mono_of_mono _ iB
  have hepi : IsSplitEpi f := by
    refine IsSplitEpi.mk' ⟨iB ≫ inv g ≫ rW ≫ inv k' ≫ inv (iA ≫ rA), ?_⟩
    rw [← cancel_mono (iB ≫ rB)]
    have h : f ≫ iB ≫ rB = (iA ≫ rA) ≫ k' ≫ g' := by
      rw [reassoc_of% hf, ← hkg, Category.assoc, hg, reassoc_of% hk, Category.assoc]
    have h' : (iB ≫ inv g ≫ rW ≫ inv k' ≫ inv (iA ≫ rA)) ≫ f ≫ iB ≫ rB = iB ≫ rB := by
      rw [h]
      simp only [Category.assoc]
      rw [← Category.assoc iA rA, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc, ← hg,
        IsIso.inv_hom_id_assoc]
    rw [Category.assoc, h', Category.id_comp]
  exact isIso_of_mono_of_isSplitEpi _

/-- Precomposition with an edge on the enriched mapping spaces into `z`. -/
private noncomputable abbrev precomp {x y : C _⦋0⦌} (f : Edge x y) (z : C _⦋0⦌) :=
  preHom (eEdge f) (eVertex C z)

private theorem isIso_precomp_iff [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y) (z : C _⦋0⦌) :
    IsIso (precomp f z) ↔ IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm f.edge)) :=
  (isEquivalenceEdge_representedEdge_iff_isIso_homotopyHomPrecompose f z).symm

/-- The action of a map on the enriched mapping spaces. -/
private noncomputable abbrev homMap (f : C ⟶ D) (x y : C _⦋0⦌) :=
  homotopyHomMap f (x := x) (y := y) rfl rfl

private theorem isIso_homMap_comp {i : C ⟶ D} {r : D ⟶ C} (h : i ≫ r = 𝟙 C) (x y : C _⦋0⦌) :
    IsIso (homMap i x y ≫ homMap r (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y)) := by
  have aux (F : C ⟶ C) (hF : F = 𝟙 C) : IsIso (homMap F x y) := by
    subst hF
    rw [show homMap (𝟙 C) x y = _ from hMap_id x y]
    infer_instance
  refine (homotopyHomMap_comp i r _ rfl rfl rfl rfl rfl rfl rfl).symm ▸ aux _ h

private theorem precomp_comp {x y w : C _⦋0⦌} {f : Edge x y} {g : Edge y w} {k : Edge x w}
    (t : f.CompStruct g k) (z : C _⦋0⦌) : precomp g z ≫ precomp f z = precomp k z :=
  (eHomWhiskerRight_comp ..).symm.trans (congrArg (preHom · _) (eEdge_comp t))

private theorem isEquivalenceEdge_representedEdge_of_edges [C.Quasicategory] [D.Quasicategory]
    {i : C ⟶ D} {r : D ⟶ C} (h : i ≫ r = 𝟙 C) {x y z : C _⦋0⦌} {w : D _⦋0⦌} (f : Edge x y)
    (g : Edge (i.app (op ⦋0⦌) x) w) (k : Edge w (i.app (op ⦋0⦌) y))
    (hgk : g.CompStruct k (f.map i)) (hk : IsIso (ho (k.map r)))
    (hg : IsEquivalenceEdge (representedEdge (i.app (op ⦋0⦌) z) (SSet.yonedaEquiv.symm g.edge))) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm f.edge)) := by
  rw [← isIso_precomp_iff] at hg ⊢
  have hx := isIso_homMap_comp h y z
  have hy := isIso_homMap_comp h x z
  have hk' : IsIso (eEdge (k.map r)) := (isIso_eEdge_iff _).2 hk
  have hk'' := isIso_preHom (eEdge (k.map r)) (eVertex C (r.app _ (i.app (op ⦋0⦌) z)))
  exact isIso_of_diagram (preHom_map i f z) (precomp_comp hgk (i.app (op ⦋0⦌) z))
    (preHom_map r k (i.app (op ⦋0⦌) z)) (preHom_map r g (i.app (op ⦋0⦌) z)) hx hy hk'' hg

/-- Let `i ≫ r = 𝟙`. If `i(f)` is the composite of `g` and `k`, if `r(k)` is an equivalence, and if
the object `i(z)` inverts `g`, then the object `z` inverts `f`. -/
theorem isEquivalenceEdge_representedEdge_of_retraction [C.Quasicategory] [D.Quasicategory]
    {i : C ⟶ D} {r : D ⟶ C} (h : i ≫ r = 𝟙 C) {f : (Δ[1] : SSet.{u}) ⟶ C}
    {g k : (Δ[1] : SSet.{u}) ⟶ D} (t : IsTriangle g k (f ≫ i)) (hk : IsEquivalenceEdge (k ≫ r))
    {z : C _⦋0⦌} (hg : IsEquivalenceEdge (representedEdge (i.app (op ⦋0⦌) z) g)) :
    IsEquivalenceEdge (representedEdge z f) := by
  obtain ⟨x, y, e, rfl⟩ : ∃ (x y : C _⦋0⦌) (e : Edge x y), SSet.yonedaEquiv.symm e.edge = f :=
    ⟨_, _, exists_edge_yonedaEquiv_symm f rfl rfl⟩
  obtain ⟨x', w, y', a, b, c, rfl, rfl, hc, ⟨s⟩⟩ := t.exists_edges
  have hc' : c.edge = (e.map i).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [hc, yonedaEquiv_symm_edge_map]
  obtain rfl : i.app (op ⦋0⦌) x = x' :=
    (e.map i).src_eq.symm.trans ((congrArg (D.δ 1) hc').symm.trans c.src_eq)
  obtain rfl : i.app (op ⦋0⦌) y = y' :=
    (e.map i).tgt_eq.symm.trans ((congrArg (D.δ 0) hc').symm.trans c.tgt_eq)
  obtain rfl : c = e.map i := Edge.ext hc'
  rw [← yonedaEquiv_symm_edge_map, isEquivalenceEdge_edge_iff] at hk
  exact isEquivalenceEdge_representedEdge_of_edges h e a b s hk hg

end HigherAlgebra.Localization
