module

public import HigherAlgebra.Quasicategory.MappingSpaceOver
public import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherAlgebra.Quasicategory.GeometricHomotopyMappingSpaces
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions

/-!
# Maps of mapping spaces over a morphism of an ordinary category

Let `p : X ⟶ N(C)` and `q : Y ⟶ N(C)` be maps from quasicategories to the nerve of an ordinary
category, and `F : X ⟶ Y` a map over `N(C)`. Then `F` maps the part over `f` of the mapping space
from `x` to `y` to the part over `f` of the mapping space from `F x` to `F y`
(`mappingSpaceOverMap`). We show two ways to reduce the question whether this map is a homotopy
equivalence.

* If mapping spaces into `y` and into `F y` decompose along edges `e j : y ⟶ z j` and their images,
  then it is enough to consider the targets `z j`
  (`hasSimplicialHomotopyInverse_mappingSpaceOverMap_of_isMappingSpaceProduct`).
* If `d : x ⟶ x'` is a coCartesian edge with coCartesian image, then it is enough to consider the
  source `x'` (`hasSimplicialHomotopyInverse_mappingSpaceOverMap_of_isCocartesianLift`).
-/

public section

open CategoryTheory HigherAlgebra.SimplicialSet Limits Opposite SSet
open HigherToposTheory (homotopyEnrichmentEdge homotopyHomMap homotopyHomPrecompose
  rightMappingSpaceHomotopyIso rightMappingSpaceHomotopyIso_naturality
  rightMappingSpaceHomotopyIso_naturality_assoc toSimplicialGeometricHomotopyCategory)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan rightMappingSpaceMap
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv rightMappingSpace_kanComplex
  toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X Y : SSet.{u}} {p : X ⟶ nerve C} {q : Y ⟶ nerve C}
  {F : X ⟶ Y}

/-- The image of an edge over `f` under a map over `N(C)` lies over `f`. -/
theorem EdgeOver.map (w : F ≫ q = p) {x y : X _⦋0⦌} {e : Edge x y} {M N : C} {f : M ⟶ N}
    (h : EdgeOver p e f) : EdgeOver q (e.map F) f := by
  subst w
  exact h

/-- The map from the part over `f` of a mapping space of `X` to the part over `f` of a mapping space
of `Y` that is induced by a map `F : X ⟶ Y` over `N(C)`. -/
noncomputable def mappingSpaceOverMap (w : F ≫ q = p) (x y : X _⦋0⦌) {M N : C} (f : M ⟶ N) :
    (mappingSpaceOver p x y f : SSet.{u}) ⟶
      (mappingSpaceOver q (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) f : SSet.{u}) :=
  Subcomplex.lift ((mappingSpaceOver p x y f).ι ≫ rightMappingSpaceMap F x y)
    (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun s ↦ by
      change EdgeOver q (rightMappingSpaceVertexEquiv _ _ ((rightMappingSpaceMap F x y).app _ _)) f
      rw [HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map]
      exact EdgeOver.map w (mem_mappingSpaceOver_zero.1 s.property))

/-- The map on the part over `f` is the restriction of the map on the whole mapping space. -/
@[reassoc (attr := simp)]
theorem mappingSpaceOverMap_ι (w : F ≫ q = p) (x y : X _⦋0⦌) {M N : C} (f : M ⟶ N) :
    mappingSpaceOverMap w x y f ≫ (mappingSpaceOver q _ _ f).ι =
      (mappingSpaceOver p x y f).ι ≫ rightMappingSpaceMap F x y :=
  Subcomplex.lift_ι _ _

/-- The maps of the parts over `f` of the mapping spaces are functorial. -/
theorem mappingSpaceOverMap_comp {Z : SSet.{u}} {t : Z ⟶ nerve C} {G : Z ⟶ X} (w₁ : G ≫ p = t)
    (w₂ : F ≫ q = p) {w : (G ≫ F) ≫ q = t} (x y : Z _⦋0⦌) {M N : C} (f : M ⟶ N) :
    mappingSpaceOverMap w₁ x y f ≫ mappingSpaceOverMap w₂ _ _ f = mappingSpaceOverMap w x y f := by
  rw [← cancel_mono (mappingSpaceOver q _ _ f).ι]
  simp only [Category.assoc, mappingSpaceOverMap_ι, mappingSpaceOverMap_ι_assoc]
  rw [← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
  exact (mappingSpaceOverMap_ι w x y f).symm

/-- The part over `f` of a mapping space of `X` is the preimage of the part over `f` of a mapping
space of `Y`. -/
theorem isPullback_mappingSpaceOverMap (w : F ≫ q = p) (x y : X _⦋0⦌) {M N : C} (f : M ⟶ N) :
    IsPullback (mappingSpaceOver p x y f).ι (mappingSpaceOverMap w x y f)
      (rightMappingSpaceMap F x y) (mappingSpaceOver q _ _ f).ι := by
  refine ⟨⟨(mappingSpaceOverMap_ι w x y f).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ Subcomplex.lift s.fst (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _
      fun t ↦ ?_)) (fun s ↦ Subcomplex.lift_ι _ _) (fun s ↦ ?_) fun s m hm _ ↦ ?_⟩⟩
  · have h := mem_mappingSpaceOver_zero.1 (s.snd.app _ t).property
    have e : (s.fst ≫ rightMappingSpaceMap F x y).app _ t =
        (s.snd ≫ (mappingSpaceOver q _ _ f).ι).app _ t := by rw [s.condition]
    have e' : (rightMappingSpaceMap F x y).app _ (s.fst.app _ t) = (s.snd.app _ t).val := e
    rw [← e', HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map] at h
    subst w
    exact h
  · rw [← cancel_mono (mappingSpaceOver q _ _ f).ι, Category.assoc, mappingSpaceOverMap_ι,
      Subcomplex.lift_ι_assoc, s.condition]
  · rw [← cancel_mono (mappingSpaceOver p x y f).ι, hm, Subcomplex.lift_ι]

variable [X.Quasicategory] [Y.Quasicategory]

/-- Suppose that mapping spaces into `y` decompose along edges `e j : y ⟶ z j`, and mapping spaces
into `F y` decompose along their images. If `F` is a homotopy equivalence on the parts over
`f ≫ r j` of the mapping spaces into `z j`, then also on the part over `f` of the mapping space into
`y`. -/
theorem hasSimplicialHomotopyInverse_mappingSpaceOverMap_of_isMappingSpaceProduct
    (w : F ≫ q = p) {x y : X _⦋0⦌} {M N : C} {J : Type u} {R : J → C} {r : ∀ j, N ⟶ R j}
    {f : M ⟶ N} {z : J → X _⦋0⦌} {e : ∀ j, Edge y (z j)} (he : ∀ j, EdgeOver p (e j) (r j))
    (hX : IsMappingSpaceProduct p r f x y z e)
    (hY : IsMappingSpaceProduct q r f (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
      (fun j ↦ F.app (op ⦋0⦌) (z j)) fun j ↦ (e j).map F)
    (h : ∀ j, HasSimplicialHomotopyInverse (mappingSpaceOverMap w x (z j) (f ≫ r j))) :
    HasSimplicialHomotopyInverse (mappingSpaceOverMap w x y f) := by
  have he' (j) : EdgeOver q ((e j).map F) (r j) := (he j).map w
  rw [isMappingSpaceProduct_iff he] at hX
  rw [isMappingSpaceProduct_iff he'] at hY
  have : (∏ᶜ fun j ↦ (mappingSpaceOver p x (z j) (f ≫ r j) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have : (∏ᶜ fun j ↦ (mappingSpaceOver q (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) (z j))
      (f ≫ r j) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have (j : J) := rightMappingSpace_kanComplex (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) (z j))
  have hm : HasSimplicialHomotopyInverse
      (Limits.Pi.map fun j ↦ mappingSpaceOverMap w x (z j) (f ≫ r j)) :=
    LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_piMap _ h
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hX hY hm ⊢
  have H : toKanHomotopyCategory.map (Pi.lift (fun j ↦ mappingSpaceOverPostcompose
        (p := p) (f := f) x (e j) (he j) rfl) ≫
          Limits.Pi.map fun j ↦ mappingSpaceOverMap w x (z j) (f ≫ r j)) =
      toKanHomotopyCategory.map (mappingSpaceOverMap w x y f ≫
        Pi.lift fun j ↦ mappingSpaceOverPostcompose (p := q) (f := f)
          (F.app (op ⦋0⦌) x) ((e j).map F) (he' j) rfl) := by
    rw [HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy]
    refine nonempty_homotopy_pi fun j ↦ nonempty_homotopy_of_comp_ι ?_
    simp only [Category.assoc, Limits.Pi.map_π_assoc, Limits.Pi.lift_comp_π_assoc,
      mappingSpaceOverMap_ι, mappingSpaceOverMap_ι_assoc, Limits.Pi.lift_comp_π,
      mappingSpaceOverPostcompose_ι, mappingSpaceOverPostcompose_ι_assoc]
    rw [← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp,
      Functor.map_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg _ (HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory
      F x (e j)).symm
  rw [Functor.map_comp, Functor.map_comp] at H
  have := IsIso.comp_isIso' hX hm
  exact IsIso.of_isIso_fac_right H.symm

local notation "Q" => toSimplicialGeometricHomotopyCategory

/-- Let `d : x ⟶ x'` be a coCartesian edge over `g` with coCartesian image. If `F` is a homotopy
equivalence on the part over `f` of the mapping space from `x'` to `y`, then also on the part over
`g ≫ f` of the mapping space from `x` to `y`. -/
theorem hasSimplicialHomotopyInverse_mappingSpaceOverMap_of_isCocartesianLift (w : F ≫ q = p)
    {x x' y : X _⦋0⦌} {L M N : C} {d : Edge x x'} {g : L ⟶ M} {f : M ⟶ N} {k : L ⟶ N}
    (hk : g ≫ f = k) (hd : IsCocartesianLift p d g) (hd' : IsCocartesianLift q (d.map F) g)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N)
    (h : HasSimplicialHomotopyInverse (mappingSpaceOverMap w x' y f)) :
    HasSimplicialHomotopyInverse (mappingSpaceOverMap w x y k) := by
  have (a b : Y _⦋0⦌) := rightMappingSpace_kanComplex a b
  obtain ⟨φ, hφ, hφ'⟩ := exists_cocartesianPrecomposition_eq hd f hk hy
  obtain ⟨ψ, hψ, hψ'⟩ := exists_cocartesianPrecomposition_eq hd' f hk
    (y := F.app (op ⦋0⦌) y) (by subst w; exact hy)
  rw [← isIso_toSimplicialGeometricHomotopyCategory_map_iff] at h hφ' hψ' ⊢
  have H : (Q).map φ ≫ (Q).map (mappingSpaceOverMap w x y k) =
      (Q).map (mappingSpaceOverMap w x' y f) ≫ (Q).map ψ := by
    refine cancel_mono_mappingSpaceOver_ι ?_
    have h₁ := congrArg (Q).map (mappingSpaceOverMap_ι w x y k)
    have h₂ := congrArg (Q).map (mappingSpaceOverMap_ι w x' y f)
    rw [Functor.map_comp, Functor.map_comp] at h₁ h₂
    rw [Category.assoc, Category.assoc, hψ, reassoc_of% h₁, reassoc_of% h₂,
      rightMappingSpaceHomotopyIso_naturality, rightMappingSpaceHomotopyIso_naturality_assoc,
      ← homotopyHomPrecompose_map, reassoc_of% hφ]
  have := IsIso.comp_isIso' h hψ'
  exact IsIso.of_isIso_fac_left H

end HigherAlgebra.Quasicategory
