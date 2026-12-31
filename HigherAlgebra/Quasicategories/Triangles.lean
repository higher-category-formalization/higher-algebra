module

public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.TCompleteness

/-!
# Triangles of arrows

The arrows of a simplicial set `X` are the maps `Δ[1] ⟶ X`. Three arrows `f`, `g`, `h` form a
triangle, written `IsTriangle f g h`, if they are the faces of a map `Δ[2] ⟶ X`, with `h` as the
composite of `f` and `g`. In this form the endpoints of the arrows do not occur in the types, so
that triangles can be transported along equalities of maps of simplicial sets.

For a quasicategory we prove that composites exist, that triangles are detected in the homotopy
category, that equivalences satisfy the two-out-of-three property, and that an arrow `h` out of the
source of `f` factors through `f` if the target of `h` inverts `f`.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.LocalEquivalences (representedEdge
  isIso_nativePrecomposition_iff_representedEdge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {X Y : SSet.{u}}

/-- The arrow `f` goes from `x` to `y`. -/
@[expose] def IsArrow (f : (Δ[1] : SSet.{u}) ⟶ X) (x y : X _⦋0⦌) : Prop :=
  f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y

/-- The image of an arrow from `x` to `y` goes from the image of `x` to the image of `y`. -/
theorem IsArrow.map {f : (Δ[1] : SSet.{u}) ⟶ X} {x y : X _⦋0⦌} (h : IsArrow f x y) (F : X ⟶ Y) :
    IsArrow (f ≫ F) (F.app _ x) (F.app _ y) :=
  ⟨congrArg (F.app _) h.1, congrArg (F.app _) h.2⟩

/-- A constant arrow goes from its value to its value. -/
theorem isArrow_const (x : X _⦋0⦌) : IsArrow (SSet.const x) x x := by
  constructor <;> simp

/-- The arrow given by an edge goes from the source to the target of the edge. -/
theorem isArrow_edge {x y : X _⦋0⦌} (e : Edge x y) :
    IsArrow (SSet.yonedaEquiv.symm e.edge) x y := by
  have h {a : (Δ[1] : SSet.{u}) _⦋0⦌} {z : X _⦋0⦌}
      (h : SSet.const a ≫ SSet.yonedaEquiv.symm e.edge = (SSet.const z : Δ[0] ⟶ X)) :
      (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) a = z := by
    rw [SSet.const_comp] at h
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  refine ⟨h ?_, h ?_⟩
  · rw [← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [← stdSimplex.δ_zero_eq_const, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

/-- The arrows `f`, `g` and `h` are the faces of a `2`-simplex, with `h` as the composite of `f`
and `g`. This is the same condition as
`HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle`. We give our own definition because
the body of the other one is not exposed and its basic lemmas are private. -/
@[expose] def IsTriangle (f g h : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  ∃ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 2 ≫ σ = f ∧ stdSimplex.δ 0 ≫ σ = g ∧
    stdSimplex.δ 1 ≫ σ = h

/-- The image of a triangle is a triangle. -/
theorem IsTriangle.map {f g h : (Δ[1] : SSet.{u}) ⟶ X} (t : IsTriangle f g h) (F : X ⟶ Y) :
    IsTriangle (f ≫ F) (g ≫ F) (h ≫ F) := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := t
  exact ⟨σ ≫ F, rfl, rfl, rfl⟩

/-- Three arrows form a triangle if and only if the corresponding edges bound a `2`-simplex. -/
theorem isTriangle_iff_nonempty_compStruct {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} : IsTriangle (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge)
      (SSet.yonedaEquiv.symm h.edge) ↔ Nonempty (Edge.CompStruct f g h) := by
  constructor
  · rintro ⟨σ, h₂, h₀, h₁⟩
    refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_⟩ <;>
      rw [← stdSimplex.yonedaEquiv_δ_comp]
    · rw [h₂, Equiv.apply_symm_apply]
    · rw [h₀, Equiv.apply_symm_apply]
    · rw [h₁, Equiv.apply_symm_apply]
  · rintro ⟨t⟩
    refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩ <;> apply SSet.yonedaEquiv.injective <;>
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · exact t.d₂
    · exact t.d₀
    · exact t.d₁

/-- The sides of a triangle are given by edges between its vertices. -/
theorem IsTriangle.exists_edges {f g h : (Δ[1] : SSet.{u}) ⟶ X} (t : IsTriangle f g h) :
    ∃ (x y z : X _⦋0⦌) (a : Edge x y) (b : Edge y z) (c : Edge x z),
      SSet.yonedaEquiv.symm a.edge = f ∧ SSet.yonedaEquiv.symm b.edge = g ∧
        SSet.yonedaEquiv.symm c.edge = h ∧ Nonempty (Edge.CompStruct a b c) := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := t
  obtain ⟨x, y, z, a, b, c, s, hs⟩ := Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv σ)
  refine ⟨x, y, z, a, b, c, ?_, ?_, ?_, ⟨s⟩⟩ <;> apply SSet.yonedaEquiv.injective <;>
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp, ← hs]
  · exact s.d₂.symm
  · exact s.d₀.symm
  · exact s.d₁.symm

/-- An arrow from `x` to `y` is given by an edge from `x` to `y`. -/
theorem IsArrow.exists_edge {f : (Δ[1] : SSet.{u}) ⟶ X} {x y : X _⦋0⦌} (h : IsArrow f x y) :
    ∃ e : Edge x y, SSet.yonedaEquiv.symm e.edge = f :=
  exists_edge_yonedaEquiv_symm f h.1 h.2

/-- The endpoints of the third side of a triangle. -/
theorem IsTriangle.isArrow_comp {f g h : (Δ[1] : SSet.{u}) ⟶ X} (t : IsTriangle f g h)
    {x y z : X _⦋0⦌} (hf : IsArrow f x y) (hg : IsArrow g y z) : IsArrow h x z := by
  obtain ⟨_, _, _, a, b, c, rfl, rfl, rfl, -⟩ := t.exists_edges
  exact ⟨(isArrow_edge c).1.trans ((isArrow_edge a).1.symm.trans hf.1),
    (isArrow_edge c).2.trans ((isArrow_edge b).2.symm.trans hg.2)⟩

variable [X.Quasicategory]

/-- Triangles of a quasicategory are detected in the homotopy category. -/
theorem isTriangle_iff_homMk {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z} :
    IsTriangle (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge)
      (SSet.yonedaEquiv.symm h.edge) ↔ homMk f ≫ homMk g = homMk h :=
  isTriangle_iff_nonempty_compStruct.trans Quasicategory.nonempty_compStruct_iff

namespace IsTriangle

variable {f g h k : (Δ[1] : SSet.{u}) ⟶ X}

/-- The composite of two equivalences is an equivalence. -/
theorem isEquivalenceEdge_comp (t : IsTriangle f g h) (hf : IsEquivalenceEdge f)
    (hg : IsEquivalenceEdge g) : IsEquivalenceEdge h := by
  obtain ⟨_, _, _, a, b, c, rfl, rfl, rfl, s⟩ := t.exists_edges
  rw [isEquivalenceEdge_edge_iff] at *
  rw [← Quasicategory.nonempty_compStruct_iff.1 s]
  infer_instance

/-- If `f` and the composite are equivalences, then so is `g`. -/
theorem isEquivalenceEdge_right (t : IsTriangle f g h) (hf : IsEquivalenceEdge f)
    (hh : IsEquivalenceEdge h) : IsEquivalenceEdge g := by
  obtain ⟨_, _, _, a, b, c, rfl, rfl, rfl, s⟩ := t.exists_edges
  rw [isEquivalenceEdge_edge_iff] at *
  rw [← Quasicategory.nonempty_compStruct_iff.1 s] at hh
  exact IsIso.of_isIso_comp_left (homMk a) _

/-- If `g` and the composite are equivalences, then so is `f`. -/
theorem isEquivalenceEdge_left (t : IsTriangle f g h) (hg : IsEquivalenceEdge g)
    (hh : IsEquivalenceEdge h) : IsEquivalenceEdge f := by
  obtain ⟨_, _, _, a, b, c, rfl, rfl, rfl, s⟩ := t.exists_edges
  rw [isEquivalenceEdge_edge_iff] at *
  rw [← Quasicategory.nonempty_compStruct_iff.1 s] at hh
  exact IsIso.of_isIso_comp_right _ (homMk b)

end IsTriangle

/-- Two arrows such that the first one ends where the second one starts have a composite. -/
theorem exists_isTriangle {f g : (Δ[1] : SSet.{u}) ⟶ X} {x y z : X _⦋0⦌} (hf : IsArrow f x y)
    (hg : IsArrow g y z) : ∃ k, IsArrow k x z ∧ IsTriangle f g k := by
  obtain ⟨a, rfl⟩ := hf.exists_edge
  obtain ⟨b, rfl⟩ := hg.exists_edge
  obtain ⟨c, hc⟩ := Quasicategory.exists_compStruct a b
  exact ⟨_, isArrow_edge c, isTriangle_iff_nonempty_compStruct.2 hc⟩

/-- A triangle with a constant first side shows that its other sides have the same class. Hence one
of them can replace the other one as the composite in a second triangle. -/
theorem IsTriangle.of_const {x : X _⦋0⦌} {f g h k : (Δ[1] : SSet.{u}) ⟶ X}
    (t : IsTriangle f g h) (s : IsTriangle (SSet.const x) k h) : IsTriangle f g k := by
  obtain ⟨x₀, x₁, x₂, a, b, c, rfl, rfl, rfl, ⟨t⟩⟩ := t.exists_edges
  obtain ⟨y₀, y₁, y₂, a', b', c', ha, rfl, hc, ⟨s⟩⟩ := s.exists_edges
  have hc' : c'.edge = c.edge := SSet.yonedaEquiv.symm.injective hc
  have ha' : a'.edge = (Edge.id x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [ha, yonedaEquiv_symm_id_edge]
  obtain rfl : y₀ = x₀ := c'.src_eq.symm.trans ((congrArg (X.δ 1) hc').trans c.src_eq)
  obtain rfl : y₂ = x₂ := c'.tgt_eq.symm.trans ((congrArg (X.δ 0) hc').trans c.tgt_eq)
  obtain rfl : y₀ = x := a'.src_eq.symm.trans ((congrArg (X.δ 1) ha').trans (Edge.id x).src_eq)
  obtain rfl : y₁ = y₀ := a'.tgt_eq.symm.trans ((congrArg (X.δ 0) ha').trans (Edge.id _).tgt_eq)
  obtain rfl : c' = c := Edge.ext hc'
  obtain rfl : a' = Edge.id y₁ := Edge.ext ha'
  have h₁ := HomotopyCategory.homMk_comp_homMk s
  rw [HomotopyCategory.homMk_id, Category.id_comp] at h₁
  rw [isTriangle_iff_homMk, h₁]
  exact HomotopyCategory.homMk_comp_homMk t

/-- If the target of `h` inverts `f`, then `h` factors through `f`. -/
theorem exists_isTriangle_of_isEquivalenceEdge_representedEdge {f h : (Δ[1] : SSet.{u}) ⟶ X}
    {x y z : X _⦋0⦌} (hf : IsArrow f x y) (hh : IsArrow h x z)
    (hz : IsEquivalenceEdge (representedEdge z f)) : ∃ g, IsArrow g y z ∧ IsTriangle f g h := by
  obtain ⟨a, rfl⟩ := hf.exists_edge
  obtain ⟨c, rfl⟩ := hh.exists_edge
  rw [← isIso_nativePrecomposition_iff_representedEdge] at hz
  obtain ⟨g, hg⟩ := (bijective_homMk_comp_of_isIso_nativePrecomposition a hz).2 (homMk c)
  obtain ⟨b, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
  exact ⟨_, isArrow_edge b, isTriangle_iff_homMk.2 hg⟩

/-- An arrow that is inverted by its source and by its target is an equivalence. -/
theorem isEquivalenceEdge_of_representedEdge {f : (Δ[1] : SSet.{u}) ⟶ X} {x y : X _⦋0⦌}
    (h : IsArrow f x y) (hx : IsEquivalenceEdge (representedEdge x f))
    (hy : IsEquivalenceEdge (representedEdge y f)) : IsEquivalenceEdge f := by
  obtain ⟨a, rfl⟩ := h.exists_edge
  rw [← isIso_nativePrecomposition_iff_representedEdge] at hx hy
  have b₀ := bijective_homMk_comp_of_isIso_nativePrecomposition a hx
  have b₁ := bijective_homMk_comp_of_isIso_nativePrecomposition a hy
  rw [isEquivalenceEdge_edge_iff]
  obtain ⟨g, hg⟩ := b₀.2 (𝟙 _)
  refine ⟨g, hg, b₁.1 ?_⟩
  change homMk a ≫ g ≫ homMk a = homMk a ≫ 𝟙 _
  rw [← Category.assoc, show homMk a ≫ g = 𝟙 _ from hg, Category.id_comp, Category.comp_id]

end HigherAlgebra.Quasicategories
