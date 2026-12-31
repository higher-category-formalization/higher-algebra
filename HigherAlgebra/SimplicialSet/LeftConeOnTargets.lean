module

public import HigherToposTheory.Chapter1.SimplicialCones
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.DiscreteCone
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter6.ToposSectionProperties
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Left cones on discrete simplicial sets

Edges `g s` with a common source `v` exhibit a simplicial set as the left cone on their targets if
they cover it and two of them have only the vertex `v` in common (`IsLeftConeOnTargets`). The edges
from the cone point of the left cone on a constant simplicial set have this property
(`isLeftConeOnTargets_simplicialLeftCone`). This describes all simplices of the cone.
-/

open CategoryTheory MonoidalCategory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategories (edge_app_one edge_app_zero)
open HigherAlgebra.Quasicategory (discreteConeLeg discreteVertex δ_one_discreteConeLeg
  δ_zero_discreteConeLeg existsUnique_discreteCone)
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.SimplicialSet

/-- The edges `g s` with common source `v` exhibit `L` as the left cone on their targets: they cover
`L`, and two of them have only the vertex `v` in common. -/
structure IsLeftConeOnTargets {L : SSet.{u}} {v : L _⦋0⦌} {I : Type u} {t : I → L _⦋0⦌}
    (g : ∀ s, Edge v (t s)) : Prop where
  /-- Every simplex is degenerate at `v` or comes from one of the edges. -/
  exists_eq {n : SimplexCategoryᵒᵖ} (x : L.obj n) : x = (SSet.const v : L ⟶ L).app n x ∨
    ∃ s y, (SSet.yonedaEquiv.symm (g s).edge).app n y = x
  /-- If two edges agree on simplices of `Δ[1]`, then these are the same simplices of the same edge,
  or both of them are degenerate at the source. -/
  eq_or_mem {n : SimplexCategoryᵒᵖ} {s s' : I} {y y' : (Δ[1] : SSet.{u}).obj n}
    (h : (SSet.yonedaEquiv.symm (g s).edge).app n y =
      (SSet.yonedaEquiv.symm (g s').edge).app n y') :
    (s = s' ∧ y = y') ∨
      (y ∈ (stdSimplex.face {(0 : Fin 2)}).obj n ∧ y' ∈ (stdSimplex.face {(0 : Fin 2)}).obj n)
  /-- A simplex of an edge is degenerate at `v` only at the source of the edge. -/
  mem_of_eq {n : SimplexCategoryᵒᵖ} {s : I} {y : (Δ[1] : SSet.{u}).obj n}
    (h : (SSet.yonedaEquiv.symm (g s).edge).app n y = (SSet.const v : Δ[1] ⟶ L).app n y) :
    y ∈ (stdSimplex.face {(0 : Fin 2)}).obj n

/-- The values of a constant map lie in the face of its vertex. -/
private theorem const_app_mem {A : SSet.{u}} (i : Fin 2) {n : SimplexCategoryᵒᵖ} (y : A.obj n) :
    (SSet.const (stdSimplex.obj₀Equiv.symm i) : A ⟶ Δ[1]).app n y ∈
      (stdSimplex.face.{u} {i}).obj n := by
  obtain ⟨⟨n⟩⟩ := n
  exact (stdSimplex.mem_face_iff _ _).2 fun _ ↦ Finset.mem_singleton.2 rfl

/-- Two maps `Δ[1] ⟶ Δ[1]` agree if they agree on the vertices. -/
private theorem hom_ext_vertices {x y : (Δ[1] : SSet.{u}) ⟶ Δ[1]}
    (h₀ : x.app _ (stdSimplex.obj₀Equiv.symm 0) = y.app _ (stdSimplex.obj₀Equiv.symm 0))
    (h₁ : x.app _ (stdSimplex.obj₀Equiv.symm 1) = y.app _ (stdSimplex.obj₀Equiv.symm 1)) :
    x = y := by
  refine LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices fun a ↦ ?_
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  fin_cases k
  exacts [h₀, h₁]

variable (I : Type u)

/-- The constant simplicial set on `I` is the nerve of the discrete category on `I`. -/
private def constIso : (Functor.const SimplexCategoryᵒᵖ).obj I ≅ nerve (Discrete I) where
  hom := { app n := ↾fun s ↦ (Functor.const _).obj ⟨s⟩ }
  inv :=
    { app n := ↾fun z ↦ (z.obj 0).as
      naturality n m f := by
        ext z
        exact (Discrete.eq_of_hom (z.map (homOfLE (Fin.zero_le _)))).symm }
  hom_inv_id := rfl
  inv_hom_id := by
    ext n z i
    let z' : ComposableArrows (Discrete I) n.unop.len := z
    exact Discrete.eq_of_hom (z'.map (homOfLE (Fin.zero_le i)))

/-- The left cone on a constant simplicial set has edges from the cone point to the points of `I`,
and they have a universal property. -/
private theorem exists_universal_edges :
    ∃ ℓ : I → (Δ[1] ⟶ simplicialLeftCone ((Functor.const SimplexCategoryᵒᵖ).obj I)),
      (∀ s, (ℓ s).app _ (stdSimplex.obj₀Equiv.symm 0) = simplicialLeftConeVertex _) ∧
      (∀ s, (ℓ s).app _ (stdSimplex.obj₀Equiv.symm 1) =
        (simplicialLeftConeDiagram.app ((Functor.const SimplexCategoryᵒᵖ).obj I)).app (op ⦋0⦌) s) ∧
      ∀ {X : SSet.{u}} (x : X _⦋0⦌) (f : I → ((Δ[1] : SSet.{u}) ⟶ X))
        (_ : ∀ s, (f s).app _ (stdSimplex.obj₀Equiv.symm 0) = x),
        ∃! c : simplicialLeftCone ((Functor.const SimplexCategoryᵒᵖ).obj I) ⟶ X,
          c.app _ (simplicialLeftConeVertex _) = x ∧ ∀ s, ℓ s ≫ c = f s := by
  let Φ := simplicialLeftConeFunctor.mapIso (constIso I)
  have hP : simplicialLeftConePoint.app _ ≫ Φ.hom =
      simplicialLeftConePoint.app (nerve (Discrete I)) := by
    have h := (simplicialLeftConePoint.naturality (constIso I).hom).symm
    exact h.trans (Category.id_comp (simplicialLeftConePoint.app (nerve (Discrete I))))
  have hD : (constIso I).hom ≫ simplicialLeftConeDiagram.app (nerve (Discrete I)) ≫ Φ.inv =
      simplicialLeftConeDiagram.app _ := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    exact simplicialLeftConeDiagram.naturality (constIso I).hom
  have hv {X : SSet.{u}} (c : simplicialLeftCone ((Functor.const SimplexCategoryᵒᵖ).obj I) ⟶ X)
      (x : X _⦋0⦌) : c.app _ (simplicialLeftConeVertex _) = x ↔
        simplicialLeftConePoint.app _ ≫ Φ.inv ≫ c = SSet.const x := by
    rw [← hP, Category.assoc, Iso.hom_inv_id_assoc, ← SSet.yonedaEquiv.injective.eq_iff,
      SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    rfl
  refine ⟨fun s ↦ discreteConeLeg s ≫ Φ.inv, fun s ↦ ?_, fun s ↦ ?_, fun x f hf ↦ ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, ← stdSimplex.δ_one_eq_const,
      ← Category.assoc, δ_one_discreteConeLeg, ← hP, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    exact (Equiv.symm_apply_apply _ _).symm
  · apply SSet.yonedaEquiv.symm.injective
    have h : discreteVertex s = SSet.const s ≫ (constIso I).hom := by
      rw [SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, ← stdSimplex.δ_zero_eq_const,
      ← Category.assoc, δ_zero_discreteConeLeg, h]
    refine congr(SSet.const s ≫ $hD).trans ?_
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    rfl
  · obtain ⟨c, ⟨h₁, h₂⟩, h₃⟩ := existsUnique_discreteCone x f fun s ↦ by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, hf]
    refine ⟨Φ.hom ≫ c, ⟨(hv _ _).2 (by rwa [Iso.inv_hom_id_assoc]), fun s ↦ ?_⟩,
      fun c' ⟨h₁', h₂'⟩ ↦ ?_⟩
    · rw [Category.assoc, Iso.inv_hom_id_assoc, h₂]
    · rw [← h₃ (Φ.inv ≫ c') ⟨(hv _ _).1 h₁', fun s ↦ ?_⟩, Iso.hom_inv_id_assoc]
      rw [← h₂', Category.assoc]

variable {I}

/-- The left cone on a constant simplicial set is a quasicategory. -/
theorem quasicategory_simplicialLeftCone_const (I : Type u) :
    Quasicategory (simplicialLeftCone ((Functor.const SimplexCategoryᵒᵖ).obj I)) :=
  have := quasicategory_of_iso (constIso I)
  have := quasicategory_stdSimplex.{u} 0
  quasicategory_simplicialJoin Δ[0] ((Functor.const SimplexCategoryᵒᵖ).obj I)

/-- Every family of edges from the cone point to the points of `I` exhibits the left cone on the
constant simplicial set `I` as the left cone on their targets. -/
theorem isLeftConeOnTargets_simplicialLeftCone
    (g : ∀ s : I, Edge (simplicialLeftConeVertex ((Functor.const SimplexCategoryᵒᵖ).obj I))
      ((simplicialLeftConeDiagram.app ((Functor.const SimplexCategoryᵒᵖ).obj I)).app (op ⦋0⦌) s)) :
    IsLeftConeOnTargets g := by
  classical
  obtain ⟨ℓ, hv, ht, hℓ⟩ := exists_universal_edges I
  have cov {n : SimplexCategoryᵒᵖ}
      (x : (simplicialLeftCone ((Functor.const SimplexCategoryᵒᵖ).obj I)).obj n) :
      x = (SSet.const (simplicialLeftConeVertex _) : _ ⟶ simplicialLeftCone _).app n x ∨
        ∃ s y, (ℓ s).app n y = x := by
    let A : (simplicialLeftCone ((Functor.const SimplexCategoryᵒᵖ).obj I)).Subcomplex :=
      { obj n := {x | x = (SSet.const (simplicialLeftConeVertex _) :
          _ ⟶ simplicialLeftCone _).app n x ∨ ∃ s y, (ℓ s).app n y = x}
        map {n m} f x hx := by
          obtain hx | ⟨s, y, rfl⟩ := hx
          · refine .inl ?_
            rw [NatTrans.naturality_apply, ← hx]
          · exact .inr ⟨s, _, NatTrans.naturality_apply (ℓ s) f y⟩ }
    have hA (s) : Subcomplex.range (ℓ s) ≤ A := by
      rintro n _ ⟨y, rfl⟩
      exact .inr ⟨s, y, rfl⟩
    obtain ⟨c, ⟨hc, hc'⟩, -⟩ := hℓ (X := A) ⟨simplicialLeftConeVertex _,
      .inl (by simp)⟩ (fun s ↦ Subcomplex.lift (ℓ s) (hA s))
      fun s ↦ Subtype.ext (hv s)
    have h : c ≫ A.ι = 𝟙 _ := (hℓ (simplicialLeftConeVertex _) ℓ hv).unique
      ⟨congrArg Subtype.val hc, fun s ↦ by rw [← Category.assoc, hc']; rfl⟩
      ⟨rfl, fun s ↦ Category.comp_id _⟩
    exact (congr($(h).app n x) : (c.app n x).1 = x) ▸ (c.app n x).2
  choose c hc using fun s ↦ (hℓ (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0)
    (fun s' ↦ if s' = s then 𝟙 _ else SSet.const (stdSimplex.obj₀Equiv.symm 0)) fun s' ↦ by
      split_ifs
      · rfl
      · simp).exists
  have hc₁ (s) : ℓ s ≫ c s = 𝟙 _ := ((hc s).2 s).trans (ite_eq_left rfl)
  have hc₂ (s s') (h : s' ≠ s) : ℓ s' ≫ c s = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    ((hc s).2 s').trans (ite_eq_right h)
  have uniq (s) (e : Δ[1] ⟶ simplicialLeftCone ((Functor.const SimplexCategoryᵒᵖ).obj I))
      (h₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = simplicialLeftConeVertex _)
      (h₁ : e.app _ (stdSimplex.obj₀Equiv.symm 1) = (simplicialLeftConeDiagram.app
        ((Functor.const SimplexCategoryᵒᵖ).obj I)).app (op ⦋0⦌) s) : e = ℓ s := by
    have hne : e ≠ SSet.const (simplicialLeftConeVertex _) := by
      rintro rfl
      have h₂ : simplicialLeftConeVertex _ = _ := Eq.trans (by simp) (h₁.trans (ht s).symm)
      have := (hc s).1.symm.trans ((congrArg ((c s).app _) h₂).trans
        congr($(hc₁ s).app _ (stdSimplex.obj₀Equiv.symm 1)))
      exact Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective this)
    obtain h | ⟨s', y, h⟩ := cov (SSet.yonedaEquiv e)
    · refine (hne (SSet.yonedaEquiv.injective (h.trans ?_))).elim
      rfl
    obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.surjective y
    rw [← SSet.yonedaEquiv_comp] at h
    obtain rfl := SSet.yonedaEquiv.injective h
    have e₀ : y.app _ (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 :=
      congr($(hc₁ s').app _ (y.app _ (stdSimplex.obj₀Equiv.symm 0))).symm.trans
        ((congrArg ((c s').app _) h₀).trans (hc s').1)
    have e₁ : y.app _ (stdSimplex.obj₀Equiv.symm 1) =
        (ℓ s ≫ c s').app _ (stdSimplex.obj₀Equiv.symm 1) :=
      congr($(hc₁ s').app _ (y.app _ (stdSimplex.obj₀Equiv.symm 1))).symm.trans
        (congrArg ((c s').app _) (h₁.trans (ht s).symm))
    by_cases hs : s = s'
    · subst hs
      rw [hc₁] at e₁
      rw [hom_ext_vertices (y := 𝟙 _) e₀ e₁, Category.id_comp]
    · rw [hc₂ s' s hs] at e₁
      refine (hne ?_).elim
      rw [hom_ext_vertices (y := SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (e₀.trans (by simp)) e₁, SSet.const_comp, hv]
  have hg (s) : SSet.yonedaEquiv.symm (g s).edge = ℓ s := uniq s _
    (edge_app_zero (g s))
    (edge_app_one (g s))
  have mem {n : SimplexCategoryᵒᵖ} {s s' : I} (hs : s' ≠ s) {y y' : (Δ[1] : SSet.{u}).obj n}
      (h : (ℓ s).app n y = (ℓ s').app n y') : y ∈ (stdSimplex.face {(0 : Fin 2)}).obj n := by
    have e : y = (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app n y' :=
      congr($(hc₁ s).app n y).symm.trans
        ((congrArg ((c s).app n) h).trans congr($(hc₂ s s' hs).app n y'))
    rw [e]
    exact const_app_mem 0 y'
  refine ⟨fun x ↦ ?_, fun {n s s' y y'} h ↦ ?_, fun {n s y} h ↦ ?_⟩
  · simp only [hg]
    exact cov x
  · rw [hg, hg] at h
    by_cases hs : s = s'
    · subst hs
      exact .inl ⟨rfl, congr($(hc₁ s).app n y).symm.trans
        ((congrArg ((c s).app n) h).trans congr($(hc₁ s).app n y'))⟩
    · exact .inr ⟨mem (Ne.symm hs) h, mem hs h.symm⟩
  · rw [hg] at h
    have e : y = (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app n y := by
      refine congr($(hc₁ s).app n y).symm.trans ((congrArg ((c s).app n) h).trans ?_)
      rw [← (hc s).1, ← SSet.const_comp]
      rfl
    rw [e]
    exact const_app_mem 0 y

end HigherAlgebra.SimplicialSet
