module

public import HigherAlgebra.Limits.TruncatedEdgesAndColimits
public import HigherAlgebra.Stable.FiberSequences
public import HigherAlgebra.Stable.TStructure
import HigherAlgebra.Stable.HomExactness
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.HeartNerve
import HigherAlgebra.Stable.TruncationSequence
import HigherAlgebra.Pointed.ZeroMorphism
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter6.SlicePullbacks

/-!
# Colimits of objects in the left class of a t-structure

Let `C` be a stable ∞-category with a t-structure `(P, Q)`, and let `g` be a colimit cone with
values in `P` whose base has a vertex `k₀` to which each vertex has an edge. Then the fiber of the
edge from the value at `k₀` to the colimit lies in `P`. For the proof, take a map from the colimit
to an object of `Q` that is zero on the value at `k₀`. It is zero, because the space of lifts of a
map from an object of `P` along `0 ⟶ b` is empty or contractible for each object `b` of `Q`.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

private theorem IsTStructure.isTruncatedKanMap_edgePostcompose (hC : IsStable C)
    (h : IsTStructure P Q) {x o b : C _⦋0⦌} (hx : P (mk x)) (ho : IsZero C o) (hb : Q (mk b))
    (q : Edge o b) : IsTruncatedKanMap (-1) (edgePostcompose x q) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x o
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x b
  refine isTruncatedKanMap_neg_one_of_isHomotopyTruncated ?_ ?_ _
  · simpa only [IsHomotopyTruncated, le_refl, ite_eq_left] using
      (isWeaklyContractible_iff_shared _).2
        (isWeaklyContractible_rightMappingSpace_of_isFinal x ho.2)
  · exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x b).hom) 0).1
      ((isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber 0 _ _).2
        (h.isHomotopyTruncated_zero hC hx hb))

/-- Let `a ⟶ x ⟶ y` be a fiber sequence with `x` in the left class `P` of a t-structure. If a map
from `y` to an object of the right class `Q` is zero as soon as its composite with `x ⟶ y` is zero,
then `a` lies in `P`. -/
theorem IsTStructure.left_of_forall_eq_zero [Preadditive C.HomotopyCategory] (hC : IsStable C)
    (h : IsTStructure P Q) {a x y : C _⦋0⦌} {f : Edge a x} {p : Edge x y}
    (hf : HasFiberSequence f p) (hx : P (mk x)) (H : ∀ (b : C _⦋0⦌), Q (mk b) →
      ∀ φ : mk y ⟶ mk b, homMk p ≫ φ = 0 → φ = 0) : P (mk a) := by
  have hp := h.isTruncationPair_add_one hC 0
  rw [shift_zero hC h.2.1, zero_add] at hp
  obtain ⟨z, k, hk, hz⟩ := hf.exists_rotate hC
  obtain ⟨s, l, hl, hs⟩ := hk.exists_rotate hC
  refine (hz.shift_one_iff hC h.1).1 ((hp.left_iff hC).2 fun b hb ↦ ?_)
  have hsb : Subsingleton (mk s ⟶ mk b) :=
    hp.subsingleton_hom ((hs.shift_one_iff hC h.1).2 hx) hb
  refine subsingleton_of_forall_eq 0 fun φ ↦ ?_
  obtain ⟨χ, rfl⟩ := hl.exists_eq_comp hC (H b hb (homMk k ≫ φ) (by
    rw [← Category.assoc, hk.comp_eq_zero, zero_comp]))
  rw [Subsingleton.elim χ 0, comp_zero]

/-- The left class of a t-structure contains the fiber of an edge that has a section, if it contains
the source of the edge. -/
theorem IsTStructure.left_of_section [Preadditive C.HomotopyCategory] (hC : IsStable C)
    (h : IsTStructure P Q) {a x y : C _⦋0⦌} {f : Edge a x} {p : Edge x y}
    (hf : HasFiberSequence f p) (hx : P (mk x)) (s : mk y ⟶ mk x) (hs : s ≫ homMk p = 𝟙 _) :
    P (mk a) := by
  refine h.left_of_forall_eq_zero hC hf hx fun b _ φ hφ ↦ ?_
  rw [← Category.id_comp φ, ← hs, Category.assoc, hφ, comp_zero]

/-- Let `g` be a colimit cone with values in the left class `P` of a t-structure, and let `k₀` be a
vertex of the base to which each vertex has an edge. Then the fiber of the edge from the value at
`k₀` to the colimit lies in `P`. -/
theorem IsTStructure.left_of_isColimitDiagram [Preadditive C.HomotopyCategory] (hC : IsStable C)
    (h : IsTStructure P Q)
    {K : SSet.{u}} (g : simplicialRightCone K ⟶ C) (hg : IsColimitDiagram g) (k₀ : K _⦋0⦌)
    (hk₀ : ∀ k, Nonempty (Edge k k₀)) (hP : ∀ k, P (mk (coneValue g k)))
    (e : Edge ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k₀)
      (SSet.yonedaEquiv (simplicialJoinInr K Δ[0])))
    {F : C _⦋0⦌} {f : Edge F (coneValue g k₀)} (hf : HasFiberSequence f (e.map g)) :
    P (mk F) := by
  obtain ⟨o, ho⟩ := hC.1
  refine h.left_of_forall_eq_zero hC hf (hP k₀) fun b hb φ hφ ↦ ?_
  obtain ⟨φ, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨q⟩ := nonempty_edge_of_isZero_left ho b
  obtain ⟨m, hm⟩ := exists_comp_eq_of_coneValue g hg k₀ hk₀ q
    (fun k ↦ h.isTruncatedKanMap_edgePostcompose hC (hP k) ho hb q) e φ 0
      (zero_comp.trans hφ.symm)
  exact hm.symm.trans ((congrArg (· ≫ _) (hom_ext_of_isZero_right ho m 0)).trans zero_comp)

end HigherAlgebra.Stable
