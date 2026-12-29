module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianEdgeUnique
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Homotopy categories of simplicial sets over a category

A map `p : X ⟶ N(C)` gives a functor from the homotopy category of `X` to `C`
(`homotopyCategoryToBase`). An edge `e` of `X` lies over a morphism `f` if and only if the class of
`e` is a lift of `f` (`isHomLift_homMk_iff`). If `X` is a quasicategory, then the class of a
coCartesian edge is a strongly coCartesian morphism of the homotopy category
(`IsCocartesianLift.isStronglyCocartesian_homMk`). For a coCartesian fibration the converse holds
(`isStronglyCocartesian_homMk_iff`).
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsCocartesianFibration)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X : SSet.{u}} {p : X ⟶ nerve C} {M N K : C}

variable (p) in
/-- The functor from the homotopy category of `X` to `C` given by a map from `X` to the nerve
of `C`. -/
@[expose] def homotopyCategoryToBase : X.HomotopyCategory ⥤ C :=
  Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map p)

/-- The functor to the base on the class of an object. -/
theorem homotopyCategoryToBase_obj (x : X _⦋0⦌) :
    (homotopyCategoryToBase p).obj (HomotopyCategory.mk x) = nerveEquiv (p.app (op ⦋0⦌) x) :=
  rfl

/-- The class of `x` lies over `M` if and only if `x` does. -/
theorem homotopyCategoryToBase_obj_eq_iff {x : X _⦋0⦌} :
    (homotopyCategoryToBase p).obj (HomotopyCategory.mk x) = M ↔
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M :=
  (Equiv.eq_symm_apply nerveEquiv).symm

private theorem edgeOver_map {x y : X _⦋0⦌} (e : Edge x y) :
    EdgeOver p e ((homotopyCategoryToBase p).map (homMk e)) := by
  have h : (homotopyCategoryToBase p).map (homMk e) = nerve.homEquiv (e.map p) :=
    Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _
  rw [EdgeOver, h]
  exact (ComposableArrows.mk₁_hom _).symm.trans (nerve.mk₁_homEquiv_apply (e.map p)).symm

/-- The edge `e` lies over `f` if and only if its class is a lift of `f`. -/
theorem isHomLift_homMk_iff {x y : X _⦋0⦌} {e : Edge x y} {f : M ⟶ N} :
    (homotopyCategoryToBase p).IsHomLift f (homMk e) ↔ EdgeOver p e f := by
  constructor
  · intro h
    obtain rfl := IsHomLift.domain_eq (homotopyCategoryToBase p) f (homMk e)
    obtain rfl := IsHomLift.codomain_eq (homotopyCategoryToBase p) f (homMk e)
    rw [IsHomLift.eq_of_isHomLift (homotopyCategoryToBase p) f (homMk e)]
    exact edgeOver_map e
  · intro h
    obtain rfl := homotopyCategoryToBase_obj_eq_iff.2 h.source
    obtain rfl := homotopyCategoryToBase_obj_eq_iff.2 h.target
    rw [h.unique (edgeOver_map e)]
    infer_instance

/-- Two triangles in a nerve with the same first and last edges are equal. -/
private theorem nerve_two_ext {s s' : (nerve C) _⦋2⦌}
    (h₀ : (nerve C).δ 0 s = (nerve C).δ 0 s') (h₂ : (nerve C).δ 2 s = (nerve C).δ 2 s') :
    s = s' := by
  refine (IsStrictSegal.segal (X := nerve C) 2).1 (SSet.Path.ext' fun i ↦ ?_)
  fin_cases i
  · simpa [SSet.spine_arrow, SimplexCategory.mkOfSucc_zero_eq_δ, SimplicialObject.δ] using h₂
  · simpa [SSet.spine_arrow, SimplexCategory.mkOfSucc_one_eq_δ, SimplicialObject.δ] using h₀

/-- A triangle whose first and last edges lie over `g` and `k` lies over the triangle of `g`
and `k`. -/
theorem EdgeOver.app_simplex {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z} {h : Edge x z}
    {g : M ⟶ N} {k : N ⟶ K} (he : EdgeOver p e g) (hf : EdgeOver p f k)
    (τ : Edge.CompStruct e f h) : p.app (op ⦋2⦌) τ.simplex = ComposableArrows.mk₂ g k := by
  refine nerve_two_ext ?_ ?_
  · rw [← SSet.δ_naturality_apply, τ.d₀, nerve.δ₀_mk₂_eq]
    exact hf
  · rw [← SSet.δ_naturality_apply, τ.d₂, nerve.δ₂_mk₂_eq]
    exact he

variable [X.Quasicategory]

/-- The class of a coCartesian lift of `f` in a quasicategory is a strongly coCartesian lift
of `f`. -/
theorem IsCocartesianLift.isStronglyCocartesian_homMk {x y : X _⦋0⦌} {e : Edge x y} {f : M ⟶ N}
    (he : IsCocartesianLift p e f) :
    (homotopyCategoryToBase p).IsStronglyCocartesian f (homMk e) where
  toIsHomLift := isHomLift_homMk_iff.2 he.1
  universal_property' {w} g a ha := by
    induction w using HomotopyCategory.rec with | mk w => ?_
    obtain ⟨a, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom a
    have ha' := isHomLift_homMk_iff.1 ha
    obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    obtain ⟨b, hb, ⟨τ⟩⟩ := exists_edge_of_compStruct he.2 a σ he.1 ha'
    refine ⟨homMk b, ⟨isHomLift_homMk_iff.2 hb, homMk_comp_homMk τ⟩, fun c ⟨hc, hac⟩ ↦ ?_⟩
    obtain ⟨c, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom c
    obtain ⟨τ'⟩ := nonempty_compStruct_iff.2 hac
    obtain ⟨σ⟩ := nonempty_compStruct_id_of_isCocartesianEdge he.2 τ' τ
      ((he.1.app_simplex (isHomLift_homMk_iff.1 hc) τ').trans (he.1.app_simplex hb τ).symm)
    have h := homMk_comp_homMk σ
    rwa [HomotopyCategory.homMk_id, Category.comp_id] at h

/-- For a coCartesian fibration over the nerve of a category, the strongly coCartesian morphisms of
the homotopy category are the classes of coCartesian edges. -/
theorem isStronglyCocartesian_homMk_iff (hp : IsCocartesianFibration p) {x y : X _⦋0⦌}
    {e : Edge x y} {f : M ⟶ N} :
    (homotopyCategoryToBase p).IsStronglyCocartesian f (homMk e) ↔ IsCocartesianLift p e f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isStronglyCocartesian_homMk⟩
  have he : EdgeOver p e f := isHomLift_homMk_iff.1 h.toIsHomLift
  obtain ⟨z, d, hd, hdc⟩ := exists_cocartesian_edge hp (e.map p) (x := x) rfl
  have hd' : IsCocartesianLift p d f := ⟨hd.trans he, hdc⟩
  have := hd'.isStronglyCocartesian_homMk
  have ip := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  obtain ⟨φ, hφ⟩ : ∃ φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk y,
      IsIso φ ∧ homMk d ≫ φ = homMk e :=
    ⟨(Functor.IsCocartesian.codomainUniqueUpToIso (homotopyCategoryToBase p) f (homMk d)
      (homMk e)).hom, inferInstance,
      Functor.IsCocartesian.fac (homotopyCategoryToBase p) f (homMk d) (homMk e)⟩
  obtain ⟨k, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
  obtain ⟨τ⟩ := nonempty_compStruct_iff.2 hφ.2
  have : IsIso (homMk k) := hφ.1
  exact ⟨he, (isCocartesianEdge_iff_of_compStruct τ hdc).1 (isCocartesianEdge_of_isIso_homMk p k)⟩

end HigherAlgebra.Quasicategory
