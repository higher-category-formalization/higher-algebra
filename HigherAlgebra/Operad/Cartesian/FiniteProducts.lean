module

public import HigherAlgebra.Operad.Cartesian.CartesianMonoidal
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherAlgebra.Operad.Cartesian.CanonicalStructure
import HigherAlgebra.Operad.Cartesian.WeakCartesianHomotopyCategory
import HigherAlgebra.Operad.HomotopySymmetricMonoidal
import HigherAlgebra.Quasicategory.MappingSpaceComponents

/-!
# Finite products in a Cartesian symmetric monoidal ∞-category

The underlying ∞-category of a Cartesian symmetric monoidal ∞-category has finite products. The
product of a finite family of objects is the tensor product of the object with these components.
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (AdmitsFiniteProducts IsCocartesianFibration)
open SSet.HomotopyCategory (homMk mk objEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

/-- **The underlying ∞-category of a Cartesian symmetric monoidal ∞-category has finite products.**
-/
theorem IsCartesianMonoidal.admitsFiniteProducts (h : IsCartesianMonoidal p)
    (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) :
    AdmitsFiniteProducts (nerveFiber p (.obj 1)) := by
  obtain ⟨T, R, K, L, hT⟩ := (h.hasFinalUnit hp hop).exists_totalTensorProduct hp hop
  have hT' := hT.isWeakCartesianStructure h hp hop
  rw [isWeakCartesianStructure_iff_homotopyCategory hp hop,
    isOperadMonoid_iff_homotopyCategory hp] at hT'
  obtain ⟨θ⟩ := hT.nonempty_iso
  refine admitsFiniteProducts_of_exists fun J _ Z ↦ ?_
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin J
  let ε' : ULift.{u} (Fin n) ≃ J := Equiv.ulift.trans ε.symm
  have hz (z : (nerveFiber p (.obj 1)) _⦋0⦌) :
      p.app (op ⦋0⦌) ((nerveFiberι p _).app (op ⦋0⦌) z) = ComposableArrows.mk₀ (.obj 1) :=
    ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app pullback.condition (op ⦋0⦌)) z
  obtain ⟨y, e, hy, he⟩ := hop.2.2 (.obj n)
    (fun i ↦ (nerveFiberι p _).app (op ⦋0⦌) (objEquiv (Z (ε' i)))) fun i ↦ hz _
  have := hT'.1 (.obj n) (mk y) _ (fun i ↦ homMk (e i))
    ((homotopyCategoryToBase_obj y).trans (congrArg nerveEquiv hy))
    fun i ↦ (he i).isStronglyCocartesian_homMk
  have h' := this.of_iso (Iso.refl _) (fun i ↦ θ.app (Z (ε' i))) fun i ↦ rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : ∀ j, (mapHomotopyCategory T).obj (mk y) ⟶ Z j,
      (fun i ↦ φ (ε' i)) = fun i ↦ (Iso.refl _).hom ≫ (mapHomotopyCategory T).map (homMk (e i)) ≫
        (θ.app (Z (ε' i))).hom :=
    ⟨Equiv.piCongrLeft (fun j ↦ (mapHomotopyCategory T).obj (mk y) ⟶ Z j) ε' _,
      funext fun i ↦ Equiv.piCongrLeft_apply_apply _ ε' _ i⟩
  exact ⟨_, φ, (ExhibitsProduct.equiv_comp_iff ε').1 (hφ ▸ h')⟩

end HigherAlgebra.Operad
