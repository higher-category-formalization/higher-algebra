module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Quasicategories.Triangles
public import HigherToposTheory.Chapter4.NatSpineCofinality
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.SequentialDiagramComparison
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Colimits of interleaved sequences

Let `x_0 ⟶ x_1 ⟶ ⋯` be a sequence in a quasicategory, and suppose that every arrow
`x_n ⟶ x_{n+1}` factors through an object `y_n`. Then the objects `y_n` also form a sequence, and
both sequences are cofinal in the sequence `x_0 ⟶ y_0 ⟶ x_1 ⟶ y_1 ⟶ ⋯`. Hence they have equivalent
colimits.
-/

public section

open CategoryTheory Opposite SSet SSet.HomotopyCategory HigherToposTheory
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherAlgebra.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}} [C.Quasicategory]

/-- If the arrows of a sequence factor through objects `y n`, then the objects `y n` form a sequence
with an equivalent colimit. -/
theorem exists_isColimitDiagram_of_interleaving
    {c : simplicialRightCone (nerve (ULift.{u} ℕ)) ⟶ C} (hc : IsColimitDiagram c)
    (hC : HasColimitsOfShape (nerve (ULift.{u} ℕ)) C) {x y : ℕ → C _⦋0⦌}
    {f g : ℕ → ((Δ[1] : SSet.{u}) ⟶ C)} (hf : ∀ n, IsArrow (f n) (x n) (y n))
    (hg : ∀ n, IsArrow (g n) (y n) (x (n + 1)))
    (t : ∀ n, IsTriangle (f n) (g n)
      (SSet.yonedaEquiv.symm (natSuccEdge n) ≫
        simplicialRightConeDiagram.app (nerve (ULift.{u} ℕ)) ≫ c)) :
    ∃ q : simplicialRightCone (nerve (ULift.{u} ℕ)) ⟶ C, IsColimitDiagram q ∧
      (∀ n, (simplicialRightConeDiagram.app (nerve (ULift.{u} ℕ)) ≫ q).app (op ⦋0⦌)
        (nerveVertex (ULift.up n)) = y n) ∧
      ∃ e, IsEquivalenceEdge e ∧ IsArrow e (colimitConeApex c) (colimitConeApex q) := by
  choose f' hf' using fun n ↦ (hf n).exists_edge
  choose g' hg' using fun n ↦ (hg n).exists_edge
  choose s hs using fun n ↦ ((t n).isArrow_comp (hf n) (hg n)).exists_edge
  obtain ⟨Φ, d, d', hd, hd', h, -⟩ := exists_interleaving_diagram f' g'
  obtain ⟨Q, hQ, hQ'⟩ := hC Φ
  have hs' (n : ℕ) : homMk (s n) = homMk (d n) := by
    rw [← h, eq_comm, ← isTriangle_iff_homMk, hf', hg', hs]
    exact t n
  have h₀ : Monotone fun n : ℕ ↦ (ULift.up (2 * n) : ULift.{u} ℕ) :=
    fun a b h ↦ ULift.up_le.2 (Nat.mul_le_mul_left 2 h)
  have h₁ : Monotone fun n : ULift.{u} ℕ ↦ (ULift.up (2 * n.down + 1) : ULift.{u} ℕ) :=
    fun a b h ↦ ULift.up_le.2 (Nat.succ_le_succ (Nat.mul_le_mul_left 2 h))
  have hcof := isCofinal_nerveMap_of_isDirected h₁ fun b ↦
    ⟨b, ULift.up_le.2 (by lia)⟩
  have hs₁ (n : ℕ) : natSpineSucc n ≫ natSpine.{u}.ι ≫
      simplicialRightConeDiagram.app (nerve (ULift.{u} ℕ)) ≫ c =
        SSet.yonedaEquiv.symm (s n).edge := by
    rw [hs, ← Category.assoc]
    exact congrArg (· ≫ _) (SSet.yonedaEquiv_symm_comp _ _)
  have hd₁ (n : ℕ) : natSpineSucc n ≫ (natSpine.{u}.ι ≫ nerveMap (natSequenceFunctor h₀)) ≫
      simplicialRightConeDiagram.app (nerve (ULift.{u} ℕ)) ≫ Q =
        SSet.yonedaEquiv.symm (d n).edge := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [natSpineSucc_natSequenceFunctor, hd]
    exact (congrArg (_ ≫ ·) hQ).trans (SSet.yonedaEquiv_symm_comp _ _)
  obtain ⟨e⟩ := nonempty_iso_colimitConeApex_of_cofinal_natSpine isCofinal_natSpine_ι
    (isCofinal_natSpine_natSequenceFunctor h₀ fun b ↦ ⟨b.down, ULift.up_le.2 (by lia)⟩)
    hc hQ' x s d hs₁ hd₁ hs'
  obtain ⟨e', he'⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom e.hom
  let i := simplicialRightConeFunctor.map (nerveMap h₁.functor)
  have hi : simplicialRightConeDiagram.app (nerve (ULift.{u} ℕ)) ≫ i ≫ Q =
      nerveMap h₁.functor ≫ Φ := by
    rw [← hQ]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q)
      (simplicialRightConeDiagram.naturality _).symm).trans (Category.assoc _ _ _))
  have hi' : colimitConeApex (i ≫ Q) = colimitConeApex Q :=
    congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Q)
      ((simplicialRightConePoint.naturality _).symm.trans (Category.id_comp _))))
  refine ⟨i ≫ Q, (hcof.isColimitDiagram_reindex_iff Q).2 hQ', fun n ↦ ?_, _,
    (isEquivalenceEdge_edge_iff e').2 (he' ▸ e.isIso_hom),
    (isArrow_edge e').1, (isArrow_edge e').2.trans hi'.symm⟩
  rw [hi, ← (d' n).src_eq, hd']
  refine Eq.trans ?_ (Φ.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op _)
  exact congrArg (Φ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

end HigherAlgebra.Limits
