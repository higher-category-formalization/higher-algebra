module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Decompositions of mapping spaces along a map

Let `i : Y ⟶ X` be a map of quasicategories that induces isomorphisms of mapping spaces, such as the
inclusion of a full subcategory, and let `p : X ⟶ N(C)` be a map to the nerve of an ordinary
category. If mapping spaces of `X` decompose along the images of a family of edges `e j` of `Y`,
then mapping spaces of `Y` decompose along the edges `e j`. The isomorphisms of mapping spaces
restrict to the parts over a morphism of `C`. They commute with postcomposition up to homotopy.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialSet Limits Opposite SSet
open LeanFormalizations.Quasicategories (rightMappingSpace rightMappingSpaceMap
  rightMappingSpaceVertexEquiv isIso_toKanHomotopyCategory_map_iff_of_kan toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X Y : SSet.{u}} {p : X ⟶ nerve C} {i : Y ⟶ X}
  {x y : Y _⦋0⦌} {M N : C}

/-- An isomorphism of mapping spaces induced by a map over `N(C)` restricts to the parts over a
morphism of `C`. -/
private theorem exists_isIso_mappingSpaceOver (x y : Y _⦋0⦌) [IsIso (rightMappingSpaceMap i x y)]
    (f : M ⟶ N) :
    ∃ l : (mappingSpaceOver (i ≫ p) x y f : SSet.{u}) ⟶
        (mappingSpaceOver p (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y) f : SSet.{u}),
      l ≫ (mappingSpaceOver p _ _ f).ι =
        (mappingSpaceOver (i ≫ p) x y f).ι ≫ rightMappingSpaceMap i x y ∧ IsIso l := by
  let m := rightMappingSpaceMap i x y
  have key (s : (rightMappingSpace x y) _⦋0⦌) :
      EdgeOver p (rightMappingSpaceVertexEquiv _ _ (m.app _ s)) f ↔
        EdgeOver (i ≫ p) (rightMappingSpaceVertexEquiv x y s) f := by
    rw [HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map]
    exact Iff.rfl
  let l : (mappingSpaceOver (i ≫ p) x y f : SSet.{u}) ⟶ (mappingSpaceOver p _ _ f : SSet.{u}) :=
    Subcomplex.lift ((mappingSpaceOver (i ≫ p) x y f).ι ≫ m)
      (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun s ↦
        (key s.val).2 (mem_mappingSpaceOver_zero.1 s.property))
  let k : (mappingSpaceOver p (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y) f : SSet.{u}) ⟶
      (mappingSpaceOver (i ≫ p) x y f : SSet.{u}) :=
    Subcomplex.lift ((mappingSpaceOver p _ _ f).ι ≫ inv m)
      (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun s ↦ by
        refine (key _).1 ?_
        have h : m.app _ ((inv m).app _ s.val) = s.val :=
          ConcreteCategory.congr_hom (congr_app (IsIso.inv_hom_id m) (op ⦋0⦌)) s.val
        exact h.symm ▸ mem_mappingSpaceOver_zero.1 s.property)
  have hl : l ≫ (mappingSpaceOver p _ _ f).ι = _ ≫ m := Subcomplex.lift_ι _ _
  have hk : k ≫ (mappingSpaceOver (i ≫ p) x y f).ι = _ ≫ inv m := Subcomplex.lift_ι _ _
  refine ⟨l, hl, k, ?_, ?_⟩
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hk, reassoc_of% hl, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hl, reassoc_of% hk, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]

/-- Let `i` be a map of quasicategories that induces isomorphisms of mapping spaces. If mapping
spaces decompose along the images of the edges `e j`, then they decompose along the edges `e j`. -/
theorem IsMappingSpaceProduct.of_map [X.Quasicategory] [Y.Quasicategory]
    (hi : ∀ a b : Y _⦋0⦌, IsIso (rightMappingSpaceMap i a b)) {J : Type u} {R : J → C}
    {r : ∀ j, N ⟶ R j} {f : M ⟶ N} {z : J → Y _⦋0⦌} {e : ∀ j, Edge y (z j)}
    (he : ∀ j, EdgeOver (i ≫ p) (e j) (r j))
    (h : IsMappingSpaceProduct p r f (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y)
      (fun j ↦ i.app (op ⦋0⦌) (z j)) fun j ↦ (e j).map i) :
    IsMappingSpaceProduct (i ≫ p) r f x y z e := by
  have he' (j) : EdgeOver p ((e j).map i) (r j) := he j
  rw [isMappingSpaceProduct_iff he'] at h
  rw [isMappingSpaceProduct_iff he]
  obtain ⟨l, hl, _⟩ := exists_isIso_mappingSpaceOver (p := p) (i := i) x y f
  choose m hm _ using fun j ↦ exists_isIso_mappingSpaceOver (p := p) (i := i) x (z j) (f ≫ r j)
  have (a : X _⦋0⦌) (b : J → X _⦋0⦌) :
      (∏ᶜ fun j ↦ (mappingSpaceOver p a (b j) (f ≫ r j) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have : (∏ᶜ fun j ↦ (mappingSpaceOver (i ≫ p) x (z j) (f ≫ r j) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have (j : J) := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) (z j))
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at h ⊢
  -- The two comparison maps differ by the isomorphisms `l` and `m j`, up to homotopy.
  have H : toKanHomotopyCategory.map (Pi.lift (fun j ↦ mappingSpaceOverPostcompose
        (p := i ≫ p) (f := f) x (e j) (he j) rfl) ≫ Limits.Pi.map m) =
      toKanHomotopyCategory.map (l ≫ Pi.lift fun j ↦ mappingSpaceOverPostcompose (p := p) (f := f)
        (i.app (op ⦋0⦌) x) ((e j).map i) (he' j) rfl) := by
    rw [HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy]
    refine nonempty_homotopy_pi fun j ↦ nonempty_homotopy_of_comp_ι ?_
    simp only [Category.assoc, Limits.Pi.map_π_assoc, Limits.Pi.lift_comp_π_assoc, hm,
      mappingSpaceOverPostcompose_ι, mappingSpaceOverPostcompose_ι_assoc, reassoc_of% hl]
    rw [← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp,
      Functor.map_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg _ (HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory
      i x (e j)).symm
  rw [Functor.map_comp, Functor.map_comp] at H
  exact IsIso.of_isIso_fac_right H

end HigherAlgebra.Quasicategory
