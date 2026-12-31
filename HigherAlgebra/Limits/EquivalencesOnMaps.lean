module

public import HigherAlgebra.Limits.TruncatedEdgesAndColimits
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
import HigherAlgebra.Limits.ColimitCones
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
-- `rightMappingSpacePostcompose` is not exposed and has no public lemma that unfolds it. We need
-- that it is the section over the edge, followed by restriction to the target.
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Equivalences on the maps out of an object

An edge `q : x ⟶ y` is an equivalence on the maps out of `V` if composition with `q` is an
equivalence from the maps `V ⟶ x` to the maps `V ⟶ y`. This file proves four facts.

* The property can be checked after a functor that is an equivalence on the two mapping spaces.
* Composition with `q` is then a bijection on homotopy classes of maps.
* Let `V` be a colimit cone in an ∞-category of cones. The maps out of `V` are the maps out of its
  base, so an edge that is an isomorphism on the base is an equivalence on the maps out of `V`.
* Each cone receives a map from a colimit cone that is an isomorphism on the base.
-/

public section

open CategoryTheory Limits Opposite
open HigherToposTheory hiding rightMappingSpace_kanComplex rightMappingSpaceMap
  rightMappingSpace
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom rightMappingSpace
  rightMappingSpaceMap rightMappingSpaceVertexEquiv rightMappingSpacePostcompose
  toKanHomotopyCategory rightMappingSpace_kanComplex
  isIso_toKanHomotopyCategory_map_iff_of_kan rightMappingSpacePostcompose_triangle
  HasSimplicialHomotopyInverse quasicategory_simplicialJoin)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.CompactGlobalSectionsMate
open HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]

private theorem isEquivalenceOnMaps_iff_postcompose (V : X _⦋0⦌) {x y : X _⦋0⦌} (q : Edge x y) :
    IsEquivalenceOnMaps V q ↔ HasSimplicialHomotopyInverse (rightMappingSpacePostcompose V q) :=
  have := rightMappingSpace_kanComplex V x
  have := rightMappingSpace_kanComplex V y
  isTruncatedKanMap_neg_two_iff (edgePostcompose V q)

/-- Let the functor `F` induce equivalences on the spaces of maps from `V` to `x` and to `y`. Then
composition with `q : x ⟶ y` is an equivalence on the maps out of `V` if composition with `F q` is
one on the maps out of `F V`. -/
theorem isEquivalenceOnMaps_of_map (F : X ⟶ Y) (V : X _⦋0⦌) {x y : X _⦋0⦌} (q : Edge x y)
    (hx : HasSimplicialHomotopyInverse (rightMappingSpaceMap F V x))
    (hy : HasSimplicialHomotopyInverse (rightMappingSpaceMap F V y))
    (hq : IsEquivalenceOnMaps (F.app (op ⦋0⦌) V) (q.map F)) : IsEquivalenceOnMaps V q := by
  have := rightMappingSpace_kanComplex V x
  have := rightMappingSpace_kanComplex V y
  have := rightMappingSpace_kanComplex (F.app (op ⦋0⦌) V) (F.app (op ⦋0⦌) x)
  have := rightMappingSpace_kanComplex (F.app (op ⦋0⦌) V) (F.app (op ⦋0⦌) y)
  rw [isEquivalenceOnMaps_iff_postcompose, ← isIso_toKanHomotopyCategory_map_iff_of_kan] at hq ⊢
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hx hy
  have h := rightMappingSpacePostcompose_naturality_in_homotopyCategory F V q
  have h' : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose V q) ≫
      toKanHomotopyCategory.map (rightMappingSpaceMap F V y)) := by
    rw [← h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (rightMappingSpaceMap F V y))

/-- If composition with `q : x ⟶ y` is an equivalence on the maps out of `V`, then it is bijective
on the maps out of `V` in the homotopy category. -/
theorem IsEquivalenceOnMaps.bijective {V x y : X _⦋0⦌} {q : Edge x y}
    (h : IsEquivalenceOnMaps V q) :
    Function.Bijective fun φ : mk V ⟶ mk x ↦ φ ≫ homMk q := by
  have hq := BandedGerbeMappingSpaces.bijective_mapπ₀_of_hasSimplicialHomotopyInverse
    ((isEquivalenceOnMaps_iff_postcompose V q).1 h)
  have hc (a : (rightMappingSpace V x) _⦋0⦌) := SSet.HomotopyCategory.homMk_comp_homMk
    (rightMappingSpacePostcompose_triangle V q a)
  constructor
  · intro φ ψ hφψ
    obtain ⟨a, rfl⟩ : ∃ a : Edge V x, homMk a = φ := exists_edge_of_homotopyCategory_hom φ
    obtain ⟨b, rfl⟩ : ∃ b : Edge V x, homMk b = ψ := exists_edge_of_homotopyCategory_hom ψ
    obtain ⟨a, rfl⟩ := (rightMappingSpaceVertexEquiv V x).surjective a
    obtain ⟨b, rfl⟩ := (rightMappingSpaceVertexEquiv V x).surjective b
    exact (π₀_mk_eq_iff_homMk_eq a b).1 (hq.1 ((π₀_mk_eq_iff_homMk_eq _ _).2
      ((hc a).symm.trans (hφψ.trans (hc b)))))
  · intro φ
    obtain ⟨k, rfl⟩ : ∃ k : Edge V y, homMk k = φ := exists_edge_of_homotopyCategory_hom φ
    obtain ⟨k, rfl⟩ := (rightMappingSpaceVertexEquiv V y).surjective k
    obtain ⟨c, hk⟩ := hq.2 (SSet.π₀.mk k)
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨homMk (rightMappingSpaceVertexEquiv V x a),
      (hc a).trans ((π₀_mk_eq_iff_homMk_eq _ _).1 hk)⟩

private theorem isIso_pre_app {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] (D : SSet.{u}) :
    IsIso ((MonoidalClosed.pre f).app D) :=
  inferInstanceAs (IsIso ((MonoidalClosed.internalHom.map f.op).app D))

variable {K S D : SSet.{u}} [K.Quasicategory] [D.Quasicategory]
  (i : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ S) [IsIso i]
  {Z : ((ihom S).obj D) _⦋0⦌}

/-- The space of maps out of a colimit cone is equivalent to the space of maps of the bases. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isColimitDiagram
    (hZ : IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S D).symm Z))
    (G : ((ihom S).obj D) _⦋0⦌) : HasSimplicialHomotopyInverse (rightMappingSpaceMap
      ((MonoidalClosed.pre (simplicialJoinInl K Δ[0] ≫ i)).app D) Z G) := by
  have : (simplicialJoin K (Δ[0] : SSet.{u})).Quasicategory := quasicategory_simplicialJoin _ _
  have (L : SSet.{u}) := quasicategory_ihom L D
  let P := rightConeBaseObjects K
  let b := rightConeBaseIso K
  have h : (MonoidalClosed.pre (simplicialJoinInl K Δ[0] ≫ i)).app D =
      (MonoidalClosed.pre i).app D ≫
        (MonoidalClosed.pre (HigherToposTheory.fullSubcategory _ P).ι).app D ≫
          (MonoidalClosed.pre b.hom).app D := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      ← MonoidalClosed.pre_map, rightConeBaseIso_hom_ι]
  have := isIso_pre_app i D
  have := isIso_pre_app b.hom D
  obtain ⟨Z, rfl⟩ := (SSet.functionSpaceVertexEquiv S D).surjective Z
  obtain ⟨G, rfl⟩ := (SSet.functionSpaceVertexEquiv S D).surjective G
  rw [Equiv.symm_apply_apply] at hZ
  rw [h]
  refine hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _)
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp ?_
      (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _))
  rw [SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_pre]
  exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_geometric
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_rightMappingSpace_pre_of_isPointwiseLeftKan P _ _
        ((isPointwiseLeftKan_iff_isColimitDiagram _).2 hZ)))

/-- Let `Z` be a colimit cone and `q : x ⟶ y` a map of cones that is an isomorphism at each vertex
of the base. Then composition with `q` is an equivalence on the maps out of `Z`. -/
theorem isEquivalenceOnMaps_of_isColimitDiagram [((ihom S).obj D).Quasicategory]
    [((ihom K).obj D).Quasicategory]
    (hZ : IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S D).symm Z))
    {x y : ((ihom S).obj D) _⦋0⦌} (q : Edge x y)
    (hq : ∀ k : K _⦋0⦌, IsIso (homMk (q.map
      (evalAtVertex ((simplicialJoinInl K Δ[0] ≫ i).app (op ⦋0⦌) k) D)))) :
    IsEquivalenceOnMaps Z q := by
  refine isEquivalenceOnMaps_of_map ((MonoidalClosed.pre (simplicialJoinInl K Δ[0] ≫ i)).app D) Z q
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isColimitDiagram i hZ _)
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isColimitDiagram i hZ _)
    ((isTruncatedMorphism_neg_two_iff_isIso _).2 ?_ _)
  rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
  refine fun k ↦ isIso_homMk_of_edge_eq _ _ ?_ (hq k)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (pre_app_comp_evalAtVertex (simplicialJoinInl K Δ[0] ≫ i) k D).symm (op ⦋1⦌)) q.edge

private theorem exists_edge_isIso {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {ρ : X ⟶ Y}
    {x y : X _⦋0⦌} (h : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap ρ x y))
    (hρ : ρ.app (op ⦋0⦌) x = ρ.app (op ⦋0⦌) y) :
    ∃ κ : Edge x y, IsIso (homMk (κ.map ρ)) := by
  obtain ⟨φ, hφ⟩ := (bijective_mapHomotopyCategory_of_hasSimplicialHomotopyInverse h).2
    (eqToHom (congrArg mk hρ))
  obtain ⟨κ, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  have hi : IsIso (eqToHom (congrArg mk hρ)) := inferInstance
  exact ⟨κ, (congrArg (fun e ↦ IsIso e) hφ).mpr hi⟩

private theorem isIso_map_of_comp_eq {X Y Z : SSet.{u}} [Z.Quasicategory] {ρ : X ⟶ Y} {F : Y ⟶ Z}
    {G : X ⟶ Z} (hG : ρ ≫ F = G) {x y : X _⦋0⦌} (e : Edge x y)
    (h : IsIso (homMk ((e.map ρ).map F))) : IsIso (homMk (e.map G)) := by
  subst hG
  exact h

/-- Each diagram `G` on a cone shape receives a map from the colimit cone of its base that is an
isomorphism on the base. -/
theorem exists_colimit_comparison {K S D : SSet.{u}} [K.Quasicategory] [D.Quasicategory]
    [((ihom S).obj D).Quasicategory] [((ihom K).obj D).Quasicategory]
    (i : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ S) [IsIso i]
    (hD : ∀ d : K ⟶ D, ∃ q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D,
      simplicialJoinInl K Δ[0] ≫ q = d ∧ IsColimitDiagram q)
    (G : ((ihom S).obj D) _⦋0⦌) :
    ∃ (Z : ((ihom S).obj D) _⦋0⦌) (κ : Edge Z G),
      IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S D).symm Z) ∧
        ∀ k : K _⦋0⦌, IsIso (homMk (κ.map
          (evalAtVertex ((simplicialJoinInl K Δ[0] ≫ i).app (op ⦋0⦌) k) D))) := by
  obtain ⟨G, rfl⟩ := (SSet.functionSpaceVertexEquiv S D).surjective G
  obtain ⟨q, hq, hc⟩ := hD (simplicialJoinInl K Δ[0] ≫ i ≫ G)
  let Z := SSet.functionSpaceVertexEquiv S D (inv i ≫ q)
  have hZ : IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S D).symm Z) := by
    simpa only [Z, Equiv.symm_apply_apply, IsIso.hom_inv_id_assoc] using hc
  let ρ := (MonoidalClosed.pre (simplicialJoinInl K Δ[0] ≫ i)).app D
  have hρ : ρ.app (op ⦋0⦌) Z = ρ.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv S D G) := by
    refine (SSet.functionSpaceVertexEquiv_pre _ _).trans
      (Eq.trans (congrArg _ ?_) (SSet.functionSpaceVertexEquiv_pre _ _).symm)
    rw [Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, hq]
  obtain ⟨κ, h⟩ := exists_edge_isIso
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isColimitDiagram i hZ
      (SSet.functionSpaceVertexEquiv S D G)) hρ
  refine ⟨Z, κ, hZ, fun k ↦ ?_⟩
  exact isIso_map_of_comp_eq (pre_app_comp_evalAtVertex (simplicialJoinInl K Δ[0] ≫ i) k D) κ
    ((LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).1 h k)

end HigherAlgebra.Limits
