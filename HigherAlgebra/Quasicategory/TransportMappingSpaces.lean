module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherAlgebra.Quasicategory.CocartesianFamilies
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter5.AccessibleProducts
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions

/-!
# Transport between fibers and mapping spaces

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of a category. Let `F` be a map from
the fiber over `N` to a product of fibers over objects `R j`, whose components are ends of
homotopies that consist of coCartesian edges. We show that `F` is an equivalence on the mapping
space from `x` to `y` if and only if the mapping space of `X` from `x` to `y` over the identity of
`N` decomposes along the edges of the homotopies at `y`
(`isMappingSpaceProduct_iff_of_cocartesian_cylinder`).
-/

public section

open CategoryTheory HigherAlgebra.SimplicialSet Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpaceMap rightMappingSpacePostcompose toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X : SSet.{u}} {p : X ⟶ nerve C} {J : Type u}

/-- The mapping spaces of a product are the products of the mapping spaces of the factors. -/
private theorem isIso_lift_rightMappingSpaceMap_π {Y : J → SSet.{u}} (x y : (∏ᶜ Y) _⦋0⦌) :
    IsIso (Pi.lift fun j ↦ rightMappingSpaceMap (Pi.π Y j) x y) := by
  have h : (Pi.lift fun j ↦ rightMappingSpaceMap (Pi.π Y j) x y) =
      (HigherToposTheory.rightMappingSpaceIso x y).inv ≫
        (HigherToposTheory.AccessibleProducts.rightMappingSpacePiIso x y).hom ≫
        Limits.Pi.map fun j ↦ (HigherToposTheory.rightMappingSpaceIso _ _).hom := by
    rw [Iso.eq_inv_comp]
    refine Pi.hom_ext _ _ fun j ↦ ?_
    simp [HigherToposTheory.AccessibleProducts.rightMappingSpacePiIso,
      HigherToposTheory.rightMappingSpaceIso_naturality]
  rw [h]
  infer_instance

/-- Let `A` be the fiber of `p` over `N` and `B j` the fiber over `R j`, with inclusions `k` and
`l j`. Let `F` be a map from `A` to the product of the `B j` and `H j` homotopies over `r j` from
`k` to the components of `F` that are coCartesian edges at each object. Let `e j` be the edge of
`H j` at an object `y`. Then the mapping space over the identity of `N` from an object `x` of `A` to
`y` decomposes along the edges `e j` if and only if `F` is a homotopy equivalence on the mapping
space from `x` to `y`. -/
theorem isMappingSpaceProduct_iff_of_cocartesian_cylinder [X.Quasicategory] {N : C} {R : J → C}
    {r : ∀ j, N ⟶ R j} {A : SSet.{u}} {B : J → SSet.{u}} {k : A ⟶ X} {s : A ⟶ Δ[0]}
    (hA : IsPullback k s p (SSet.const (ComposableArrows.mk₀ N))) {l : ∀ j, B j ⟶ X}
    {t : ∀ j, B j ⟶ Δ[0]}
    (hB : ∀ j, IsPullback (l j) (t j) p (SSet.const (ComposableArrows.mk₀ (R j))))
    (F : A ⟶ ∏ᶜ B) (H : J → (A ⊗ Δ[1] ⟶ X)) (h₀ : ∀ j, ι₀ ≫ H j = k)
    (h₁ : ∀ j, ι₁ ≫ H j = (F ≫ Pi.π B j) ≫ l j)
    (hp : ∀ j, H j ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (r j)))
    (hc : ∀ j, ∀ a : A _⦋0⦌, IsCocartesianEdge p (lift (SSet.const a) (𝟙 _) ≫ H j))
    (x y : A _⦋0⦌)
    (e : ∀ j, Edge (k.app (op ⦋0⦌) y) ((l j).app (op ⦋0⦌) ((F ≫ Pi.π B j).app (op ⦋0⦌) y)))
    (he : ∀ j, SSet.yonedaEquiv.symm (e j).edge = lift (SSet.const y) (𝟙 _) ≫ H j) :
    IsMappingSpaceProduct p r (𝟙 N) (k.app (op ⦋0⦌) x) (k.app (op ⦋0⦌) y) _ e ↔
      HasSimplicialHomotopyInverse (rightMappingSpaceMap F x y) := by
  have ip : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have qf {D : SSet.{u}} {i : D ⟶ X} {v : D ⟶ Δ[0]} {M : C}
      (sq : IsPullback i v p (SSet.const (ComposableArrows.mk₀ M))) : D.Quasicategory :=
    have : InnerFibration v := (innerFibration_iff _).2
      (innerFibrations.of_isPullback sq (mem_innerFibrations p))
    quasicategory_of_innerFibration v
  have := qf hA
  have qB (j) := qf (hB j)
  have : (∏ᶜ B).Quasicategory := HigherToposTheory.quasicategory_pi_of_factors qB
  have kan {Y : SSet.{u}} [Y.Quasicategory] (a b : Y _⦋0⦌) : (rightMappingSpace a b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  have hr (j) : EdgeOver p (e j) (r j) := edgeOver_of_cylinder (hp j) (he j)
  have key (j) := exists_comparison_of_cocartesian_cylinder (hB j) (F ≫ Pi.π B j) (H j) (h₀ j)
    (h₁ j) (f := 𝟙 N ≫ r j) (by rw [Category.id_comp]; exact hp j) (hc j) x y (e j) (he j)
  choose g hg hgh using key
  obtain ⟨m, hm, hmi⟩ := exists_isIso_mappingSpaceOver_of_isPullback hA x y (𝟙 N)
    (nonempty_isTerminal_rightMappingSpace_point _ _).some fun _ ↦ nerve.σ₀_mk₀_eq N
  let D := Pi.lift fun j ↦ rightMappingSpaceMap (Pi.π B j) (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
  have hDi : IsIso D := isIso_lift_rightMappingSpaceMap_π _ _
  have hD (j) : rightMappingSpaceMap F x y ≫ D ≫ Pi.π _ j =
      rightMappingSpaceMap (F ≫ Pi.π B j) x y := by
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    exact congrArg (_ ≫ ·) (Limits.Pi.lift_comp_π _ j)
  have : (∏ᶜ fun j ↦ rightMappingSpace ((F ≫ Pi.π B j).app (op ⦋0⦌) x)
      ((F ≫ Pi.π B j).app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have : (∏ᶜ fun j ↦ (mappingSpaceOver p (k.app (op ⦋0⦌) x)
      ((l j).app (op ⦋0⦌) ((F ≫ Pi.π B j).app (op ⦋0⦌) y)) (𝟙 N ≫ r j) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have hG := LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_piMap g hg
  rw [isMappingSpaceProduct_iff hr]
  let φ := Pi.lift fun j ↦ mappingSpaceOverPostcompose (p := p) (f := 𝟙 N) (k.app (op ⦋0⦌) x)
    (e j) (hr j) rfl
  have K : Nonempty (SSet.Homotopy (rightMappingSpaceMap F x y ≫ D ≫ Limits.Pi.map g)
      (m ≫ φ)) := by
    refine nonempty_homotopy_pi fun j ↦ nonempty_homotopy_of_comp_ι ?_
    have e₁ : ((m ≫ φ) ≫ Pi.π _ j) ≫ (mappingSpaceOver p _ _ (𝟙 N ≫ r j)).ι =
        rightMappingSpaceMap k x y ≫ rightMappingSpacePostcompose _ (e j) := by
      have hj : φ ≫ Pi.π _ j = mappingSpaceOverPostcompose _ (e j) (hr j) rfl :=
        Limits.Pi.lift_comp_π _ j
      rw [← hm, Category.assoc m, hj, Category.assoc, mappingSpaceOverPostcompose_ι,
        Category.assoc]
    have e₂ : ((rightMappingSpaceMap F x y ≫ D ≫ Limits.Pi.map g) ≫ Pi.π _ j) =
        rightMappingSpaceMap (F ≫ Pi.π B j) x y ≫ g j := by
      rw [Category.assoc, Category.assoc, Limits.Pi.map_π, ← hD j, Category.assoc, Category.assoc]
    rw [e₁, e₂, Category.assoc]
    exact hgh j
  have K' := (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 K
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan] at hG
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← isIso_comp_left_iff (toKanHomotopyCategory.map m), ← Functor.map_comp, ← K',
    Functor.map_comp, Functor.map_comp, isIso_comp_right_iff]

end HigherAlgebra.Quasicategory
