module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.FiberSequences
import HigherAlgebra.Pointed.FiberUniqueness
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FullSubcategory
import HigherAlgebra.Stable.LocalizedCofibers
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.RepresentedConeLocality

/-!
# Exact functors on stable subcategories with localized cofibers

Let `C` be a stable quasicategory and let `P` be a class of objects such that the cofiber `w` of a
map between objects of `P` has a map `w ⟶ w'` with `w'` in `P` whose fiber `n` has contractible
mapping spaces to all objects of `P`. Then the cofiber in the full subcategory on `P` is `w'`.

Let `G : C ⟶ D` be an exact functor to a stable quasicategory with a class `P'` of the same kind. We
show that a functor from the full subcategory on `P` to that on `P'` is exact if it is the
restriction of `G` and if the mapping spaces from the objects `G n` to the objects of `P'` are
contractible. For the proof we apply `G` to the map from the cofiber sequence of `C` to that of the
subcategory. The maps to the objects of `P'` invert the components of the image of this map.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open HigherToposTheory.SliceClassification (areHomotopic_of_comp_fullSubcategory_ι)
open LeanFormalizations.Quasicategories (IsZero leftMappingSpace)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- **Restriction of an exact functor to subcategories with localized cofibers.** Let `G : C ⟶ D` be
an exact functor of stable quasicategories and let `G₀` be its restriction to stable full
subcategories on classes `P` and `P'`. Suppose that the cofiber `w` of each edge between objects of
`P` has a fiber sequence `n ⟶ w ⟶ w'` with `w'` in `P` and `n` in `N`. If the mapping spaces from
`n` to the objects of `P` and from `G n` to the objects of `P'` are contractible for all `n` in `N`,
then `G₀` is exact. -/
theorem IsExact.of_localizedCofibers (hC : IsStable C) (hD : IsStable D)
    {P N : ObjectProperty C.HomotopyCategory} {P' : ObjectProperty D.HomotopyCategory}
    (hP : IsStable (fullSubcategory C P : SSet.{u}))
    (hP' : IsStable (fullSubcategory D P' : SSet.{u})) (hz : ∀ z, IsZero C z → P (mk z))
    (hc : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberSequence σ →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
      P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      ∃ (n w : C _⦋0⦌) (k : Edge n (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))
        (g : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) w),
          HasFiberSequence k g ∧ N (mk n) ∧ P (mk w))
    (hN : ∀ n z, N (mk n) → P (mk z) → IsWeaklyContractible (leftMappingSpace n z))
    {G : C ⟶ D} (hG : IsExact G)
    (hN' : ∀ n z, N (mk n) → P' (mk z) →
      IsWeaklyContractible (leftMappingSpace (G.app (op ⦋0⦌) n) z))
    {G₀ : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory D P' : SSet.{u})}
    (h : G₀ ≫ (fullSubcategory D P').ι = (fullSubcategory C P).ι ≫ G) : IsExact G₀ := by
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory D P' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hG₀ (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
      (G₀.app (op ⦋0⦌) x).1 = G.app (op ⦋0⦌) x.1 := by
    have := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) x
    exact this
  have hz₀ (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌) (hx : IsZero _ x) :
      IsZero _ (G₀.app (op ⦋0⦌) x) := by
    obtain ⟨z, h₀⟩ := hC.1
    let z' : (fullSubcategory C P : SSet.{u}) _⦋0⦌ :=
      ⟨z, (mem_fullSubcategory_obj_zero _ _).2 (hz z h₀)⟩
    obtain ⟨i⟩ := nonempty_iso_of_isZero (isZero_of_isZero_fullSubcategory_ι (x := z') h₀) hx
    have hx' : IsZero C x.1 := isZero_of_nonempty_iso h₀
      ⟨(SSet.mapHomotopyCategory (fullSubcategory C P).ι).mapIso i⟩
    exact isZero_of_isZero_fullSubcategory_ι
      ((congrArg (IsZero D) (hG₀ x)).mpr (hG.isZero_app hx'))
  refine ⟨hz₀, fun σ hσ ↦ ?_⟩
  rw [hP'.isFiberSequence_iff_isCofiberSequence]
  rw [hP.isFiberSequence_iff_isCofiberSequence] at hσ
  -- The cofiber sequence `τ` in `C` and its localization `ρ` in the subcategory.
  obtain ⟨τ, hτ, e⟩ := hC.hasCofiber (squareTopEdge σ ≫ (fullSubcategory C P).ι)
  have hτP (i : Fin 2) : P (mk (τ.app (op ⦋0⦌) (squareShapeVertex i 0))) := by
    have := ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm i)
    exact this ▸ (mem_fullSubcategory_obj_zero _ _).1 (Subtype.prop _)
  obtain ⟨n, w', k, g, hkg, hn, hw'⟩ := hc τ hτ (hτP 0) (hτP 1)
  obtain ⟨w, ρ, hw₀, hw₁, hg, hw, -, -, hρ⟩ :=
    exists_cube_isPushoutSquare hC hz hτ hkg hτP hw' fun z ↦ hN n z hn
  -- The square `ρ` is equivalent to `σ`.
  have hσρ : AreHomotopic σ ρ := by
    have h₁ : AreHomotopic (squareTopEdge σ) (squareTopEdge ρ) := by
      refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
      have := areHomotopic_squareTopEdge w (hw 0 0 (by decide)) (hw 1 0 (by decide))
      rw [hw₀, hw₁] at this
      exact (congrArg (AreHomotopic · _) e).mp this
    have : Mono (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₀_fst _)
    obtain ⟨ρ', h₂, h₃⟩ := exists_areHomotopic_extension SSet.ι₀ ρ h₁.symm
    exact (hσ.areHomotopic ((isCofiberSequence_iff_of_areHomotopic h₃).1 hρ) h₂.symm).trans h₃.symm
  rw [isCofiberSequence_iff_of_areHomotopic (hσρ.comp_right G₀)]
  refine ⟨hz₀ _ hρ.1, ?_⟩
  refine isPushoutSquare_fullSubcategory_of_arrowsInvertedBy
    (hD.admitsFiniteColimits (Λ[2, 0] : SSet.{u})) (i := 1) (j := 0) (by decide) (w ≫ G) ?_ ?_
    fun x ↦ ?_
  · rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, hw₁]
  · rw [← Category.assoc, hw₀]
    exact ((hD.isFiberSequence_iff_isCofiberSequence _).1
      (hG.2 τ ((hC.isFiberSequence_iff_isCofiberSequence τ).2 hτ))).2
  · obtain ⟨u, v⟩ := x
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective u
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    by_cases hij : (i, j) = (1, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hij
      have h₁ := (HasFiberSequence.map hG hkg).mem_arrowsInvertedBy hD fun z ↦ hN' n z hn
      rw [yonedaEquiv_symm_edge_map, ← hg] at h₁
      exact h₁
    · have h₁ := congrArg (· ≫ G) (hw i j hij)
      dsimp only at h₁
      rw [Category.assoc, SSet.const_comp] at h₁
      exact h₁ ▸ fun z _ ↦ LocalEquivalences.representedEdge_of_equivalence z
        (isEquivalenceEdge_const _)

end HigherAlgebra.Stable
