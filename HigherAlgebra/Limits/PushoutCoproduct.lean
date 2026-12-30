module

public import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherAlgebra.Limits.SquareInvariance
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter6.PullbackSquareProducts
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Pushout squares under an initial object

A pushout square whose first vertex is initial is a coproduct in the homotopy category. The library
HigherToposTheory proves the dual statement for pullback squares over a final object. We apply it to
the opposite square and reverse the edges and the triangles.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet (Edge)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}}

/-- The sides of the opposite of a square are the reversed sides of the square. -/
private theorem isSquareWithSides_oppositeSquare {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides σ xa xb ac bc) :
    IsSquareWithSides (oppositeSquare σ) (opEdge ac) (opEdge bc) (opEdge xa) (opEdge xb) := by
  have key {e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]} {y z : C _⦋0⦌} {f : Edge y z}
      (hf : SSet.yonedaEquiv.symm f.edge = e ≫ σ) :
      SSet.yonedaEquiv.symm (opEdge f).edge = oppositeEdge (e ≫ σ) := by
    rw [← hf]
    exact SSet.yonedaEquiv.injective rfl
  exact ⟨(key h.bottom).trans (SSet.yonedaEquiv.injective rfl),
    (key h.right).trans (SSet.yonedaEquiv.injective rfl),
    (key h.left).trans (SSet.yonedaEquiv.injective rfl),
    (key h.top).trans (SSet.yonedaEquiv.injective rfl)⟩

/-- Every edge between two objects of the opposite is a reversed edge. -/
private theorem opEdge_surjective {y z : C _⦋0⦌} : Function.Surjective (opEdge (x := y) (y := z)) :=
  fun g => ⟨.mk (SSet.opObjEquiv g.edge) (by simp [SSet.δ_opObjEquiv, g.tgt_eq])
    (by simp [SSet.δ_opObjEquiv, g.src_eq]), Edge.ext (Equiv.symm_apply_apply _ _)⟩

/-- Reversal preserves and reflects composites in the homotopy category. -/
private theorem homMk_opEdge_comp_iff [C.Quasicategory] {a b c : C _⦋0⦌} {f : Edge a b}
    {g : Edge b c} {h : Edge a c} :
    homMk (opEdge g) ≫ homMk (opEdge f) = homMk (opEdge h) ↔ homMk f ≫ homMk g = homMk h := by
  have : C.op.Quasicategory := quasicategory_op
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨t⟩ := compStruct_of_homMk_comp_eq w
    refine homMk_comp_homMk (Edge.CompStruct.mk (SSet.opObjEquiv t.simplex) ?_ ?_ ?_) <;>
      rw [SSet.δ_opObjEquiv]
    · exact congrArg SSet.opObjEquiv t.d₀
    · exact congrArg SSet.opObjEquiv t.d₂
    · exact congrArg SSet.opObjEquiv t.d₁
  · obtain ⟨t⟩ := compStruct_of_homMk_comp_eq w
    refine homMk_comp_homMk (Edge.CompStruct.mk (SSet.opObjEquiv.symm t.simplex) ?_ ?_ ?_) <;>
      rw [SSet.op_δ, Equiv.apply_symm_apply]
    · exact congrArg SSet.opObjEquiv.symm t.d₀
    · exact congrArg SSet.opObjEquiv.symm t.d₂
    · exact congrArg SSet.opObjEquiv.symm t.d₁

/-- The pushout of two morphisms from an initial object is their coproduct in the homotopy
category. -/
theorem nonempty_isColimit_binaryCofan [C.Quasicategory] {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsPushoutSquare σ) {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c}
    {bc : Edge b c} (h : IsSquareWithSides σ xa xb ac bc) (hx : IsInitial C x) :
    Nonempty (IsColimit (BinaryCofan.mk (homMk ac) (homMk bc))) := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨l⟩ := ((isPullbackSquare_oppositeSquare_iff σ).2 hσ).nonempty_isLimit_binaryFan
    (isSquareWithSides_oppositeSquare h) hx
  have hd {t : C _⦋0⦌} (f : Edge a t) (g : Edge b t) :
      ∃ k : Edge c t, homMk ac ≫ homMk k = homMk f ∧ homMk bc ≫ homMk k = homMk g := by
    obtain ⟨k, hk₁, hk₂⟩ := BinaryFan.IsLimit.lift' l (homMk (opEdge f)) (homMk (opEdge g))
    obtain ⟨k', rfl⟩ := exists_edge_of_homotopyCategory_hom k
    obtain ⟨k', rfl⟩ := opEdge_surjective (y := c) (z := t) k'
    exact ⟨k', homMk_opEdge_comp_iff.1 hk₁, homMk_opEdge_comp_iff.1 hk₂⟩
  have hu {t : C _⦋0⦌} {k k' : Edge c t} (h₁ : homMk ac ≫ homMk k = homMk ac ≫ homMk k')
      (h₂ : homMk bc ≫ homMk k = homMk bc ≫ homMk k') : homMk k = homMk k' := by
    have hF {y : C _⦋0⦌} (e : Edge y c) (h : homMk e ≫ homMk k = homMk e ≫ homMk k') :
        homMk (opEdge k) ≫ homMk (opEdge e) = homMk (opEdge k') ≫ homMk (opEdge e) := by
      obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk k)
      exact (homMk_opEdge_comp_iff.2 hf.symm).trans (homMk_opEdge_comp_iff.2 (hf.trans h).symm).symm
    have hk := BinaryFan.IsLimit.hom_ext l (hF ac h₁) (hF bc h₂)
    have := (homMk_opEdge_comp_iff (f := Edge.id c) (g := k) (h := k')).1 ?_
    · rwa [SSet.HomotopyCategory.homMk_id, Category.id_comp] at this
    · refine (congrArg (· ≫ _) hk).trans (homMk_opEdge_comp_iff.2 ?_)
      rw [SSet.HomotopyCategory.homMk_id, Category.id_comp]
  have key (T : C.HomotopyCategory) (f : SSet.HomotopyCategory.mk a ⟶ T)
      (g : SSet.HomotopyCategory.mk b ⟶ T) : ∃ k : SSet.HomotopyCategory.mk c ⟶ T,
        (homMk ac ≫ k = f ∧ homMk bc ≫ k = g) ∧
          ∀ k', homMk ac ≫ k' = f → homMk bc ≫ k' = g → k' = k := by
    induction T using SSet.HomotopyCategory.rec with | _ t
    obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    obtain ⟨k, hk⟩ := hd f g
    refine ⟨homMk k, hk, fun k' h₁ h₂ => ?_⟩
    obtain ⟨k', rfl⟩ := exists_edge_of_homotopyCategory_hom k'
    exact hu (h₁.trans hk.1.symm) (h₂.trans hk.2.symm)
  choose d hd₁ hd₂ using
    fun s : BinaryCofan (SSet.HomotopyCategory.mk a) (SSet.HomotopyCategory.mk b) =>
      key s.pt s.inl s.inr
  exact ⟨BinaryCofan.isColimitMk d (fun s => (hd₁ s).1) (fun s => (hd₁ s).2) hd₂⟩

end HigherAlgebra.Limits
