module

public import HigherAlgebra.Stable.Pretriangulated
public import HigherAlgebra.Stable.TStructure
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.SuspensionUnit
import HigherAlgebra.Triangulated.TStructureOfPair
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-!
# The t-structure on the triangulated homotopy category

Let `C` be a stable quasicategory whose homotopy category has a triangulated structure that comes
from the cofiber sequences. We show that the distinguished triangles are the images of the fiber
sequences, and that the shift by one of an object is represented by its suspension. So every
t-structure on `C` gives a t-structure on the homotopy category, whose classes in degree `n` are the
classes of the t-structure on `C`, shifted by `-n`. We also show that such a triangulated structure
always exists.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory Opposite
open HigherToposTheory HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- The homotopy category of a stable quasicategory has a shift by the integers and a triangulated
structure whose triangles are the cofiber sequences. -/
theorem IsStable.exists_isSuspensionTriangulation_hasShift (hC : IsStable C) :
    ∃ (σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) (_ : Preadditive C.HomotopyCategory)
      (_ : HasZeroObject C.HomotopyCategory) (_ : HasShift C.HomotopyCategory ℤ)
      (e : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
        mapHomotopyCategory (suspension σ))
      (_ : ∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive)
      (_ : Pretriangulated C.HomotopyCategory),
      IsSuspensionSection σ ∧ IsTriangulated C.HomotopyCategory ∧
        IsSuspensionTriangulation σ e := by
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  have : HasZeroObject C.HomotopyCategory := hasZeroObject_of_hasTerminal_object
  have := hC.isEquivalence_mapHomotopyCategory_suspension hσ
  obtain ⟨_, ⟨e⟩⟩ := Triangulated.exists_hasShift_shiftFunctor_one_iso
    (mapHomotopyCategory (suspension σ))
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hC.exists_isSuspensionTriangulation hσ e
  exact ⟨σ, inferInstance, inferInstance, inferInstance, e, h₁, h₂, hσ, h₃, h₄⟩

variable [HasShift C.HomotopyCategory ℤ]
  {e : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}

/-- Let `e` be an isomorphism from the shift by one to the suspension functor. Then every suspension
of an object represents its shift by one. -/
theorem IsSuspension.nonempty_iso_shift (hC : IsStable C) (hσ : IsSuspensionSection σ)
    (e : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) {x y : C _⦋0⦌} (h : IsSuspension x y) :
    Nonempty (mk y ≅ (mk x)⟦(1 : ℤ)⟧) := by
  obtain ⟨h₀, h₁₀, h₀₀, h₁₁⟩ := isSuspensionSquare_iff.1 (hσ.isSuspensionSquare x)
  obtain ⟨ρ, hρ⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective (σ.app (op ⦋0⦌) x)
  rw [← hρ, evalAtVertex_app_functionSpaceVertexEquiv] at h₁₀ h₀₀
  rw [← hρ, Equiv.symm_apply_apply] at h₀
  have h' : IsSuspension x ((suspension σ).app (op ⦋0⦌) x) := ⟨ρ, h₀, h₁₀, h₀₀, by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, hρ]; rfl⟩
  exact (h.nonempty_iso_right hC h' (Iso.refl _)).map fun i ↦ i ≪≫ (e.app (mk x)).symm

variable [Preadditive C.HomotopyCategory] [HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] {P Q : ObjectProperty C.HomotopyCategory}

namespace IsSuspensionTriangulation

/-- Two morphisms are the first two maps of a distinguished triangle if and only if they are
represented by the edges of a fiber sequence. -/
theorem exists_distinguished_iff (H : IsSuspensionTriangulation σ e) (hC : IsStable C)
    (hσ : IsSuspensionSection σ) {x y z : C _⦋0⦌} (f : mk x ⟶ mk y) (g : mk y ⟶ mk z) :
    (∃ h, Triangle.mk f g h ∈ distTriang C.HomotopyCategory) ↔
      ∃ (a : Edge x y) (b : Edge y z), HasFiberSequence a b ∧ homMk a = f ∧ homMk b = g := by
  constructor
  · rintro ⟨h, hT⟩
    obtain ⟨A, hA, -⟩ := (H _ _ _ f g (h ≫ e.hom.app _)).2 (by
      rwa [Category.assoc, Iso.hom_inv_id_app, Category.comp_id])
    obtain ⟨a, b, ha, hb, hab⟩ := hA.exists_hasFiberSequence hC
    exact ⟨a, b, hab, ha, hb⟩
  · rintro ⟨a, b, ⟨A, _, p, q, hA, hs⟩, rfl, rfl⟩
    have hA' : RepresentsCofiberSequence A (homMk a) (homMk b) :=
      ⟨(hC.isFiberSequence_iff_isCofiberSequence A).1 hA, ⟨a, hs.left, rfl⟩, ⟨b, hs.bottom, rfl⟩⟩
    obtain ⟨h, hh, -⟩ := hA'.existsUnique_isBoundaryMap (hσ.isSuspensionSquare x).1
    exact ⟨_, (H (mk x) (mk y) (mk z) (homMk a) (homMk b) h).1 ⟨A, hA', hh⟩⟩

/-- A t-structure on a stable quasicategory gives a t-structure on its triangulated homotopy
category. The classes in degree `-n` are the shifts by `n` of the two classes. -/
theorem exists_tStructure (H : IsSuspensionTriangulation σ e) (hC : IsStable C)
    (hσ : IsSuspensionSection σ) (h : IsTStructure P Q) :
    ∃ t : Triangulated.TStructure C.HomotopyCategory, t.le 0 = P ∧ t.ge 0 = Q ∧
      ∀ n, t.le (-n) = shift P n ∧ t.ge (-n) = shift Q n := by
  have hS (x y : C _⦋0⦌) (h : IsSuspension x y) := h.nonempty_iso_shift hC hσ e
  have hT (x y z : C _⦋0⦌) (f : mk x ⟶ mk y) (g : mk y ⟶ mk z) :
      (∃ h, Triangle.mk f g h ∈ distTriang C.HomotopyCategory) ↔
        ∃ (A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (a : Edge x y) (b : Edge y z),
          IsFiberSequence A ∧ SSet.yonedaEquiv (squareTopEdge A) = a.edge ∧
            SSet.yonedaEquiv (squareRightEdge A) = b.edge ∧ homMk a = f ∧ homMk b = g := by
    refine (H.exists_distinguished_iff hC hσ f g).trans ⟨?_, ?_⟩
    · rintro ⟨a, b, ⟨A, _, p, q, hA, hs⟩, ha, hb⟩
      exact ⟨A, a, b, hA, ((Equiv.symm_apply_eq _).1 hs.left).symm,
        ((Equiv.symm_apply_eq _).1 hs.bottom).symm, ha, hb⟩
    · rintro ⟨A, a, b, hA, ha, hb, hf, hg⟩
      obtain ⟨a, b, ha, hb, hab⟩ := RepresentsCofiberSequence.exists_hasFiberSequence hC
        (A := A) ⟨(hC.isFiberSequence_iff_isCofiberSequence A).1 hA,
          ⟨a, (Equiv.symm_apply_eq _).2 ha.symm, hf⟩, ⟨b, (Equiv.symm_apply_eq _).2 hb.symm, hg⟩⟩
      exact ⟨a, b, hab, ha, hb⟩
  obtain ⟨t, rfl, rfl⟩ := (isTStructure_iff_exists_tStructure hC hS hT P Q).1 h
  exact ⟨t, rfl, rfl, fun n ↦ ⟨by
    rw [shift_eq_map hC hS inferInstance,
      Triangulated.map_shiftFunctor_le_zero t n (-n) (by lia)], by
    rw [shift_eq_map hC hS inferInstance,
      Triangulated.map_shiftFunctor_ge_zero t n (-n) (by lia)]⟩⟩

end IsSuspensionTriangulation

end HigherAlgebra.Stable
