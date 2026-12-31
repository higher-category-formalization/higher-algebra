module

public import HigherAlgebra.Quasicategories.Triangles
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter5.WellOrderedDiagrams
import HigherAlgebra.Limits.SequentialDiagrams
import HigherAlgebra.Quasicategories.PrecompositionFamilies
import HigherAlgebra.Quasicategory.LocalizationHorns
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.RepresentedConeLocality
-- Reuse the private map `botHomotopy` that contracts the nerve of an order to its least element.
import all HigherToposTheory.Chapter5.ArrowsInvertedByObjects

/-!
# Inverted arrows and sequential colimits

An object `z` of a quasicategory inverts an arrow `f : x ⟶ y` if composition with `f` is an
equivalence on the mapping spaces into `z`. Suppose that `z` inverts the values of an arrow between
two colimit cones at all the objects of the base. Then it inverts the value at the cone point. Hence
if `z` inverts all the steps `x_n ⟶ x_{n+1}` of a sequence, then it inverts the arrow from `x_0` to
the colimit of the sequence.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategories
open HigherToposTheory.LocalEquivalences (representedEdge isLimitDiagram_representedCocone
  representedEquivalences_apex_of_endpointLimits)
open HigherToposTheory.SliceClassification (swapFamily swapFamily_evaluation)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {K C : SSet.{u}} [C.Quasicategory]

/-- If `z` inverts two sides of a triangle, then it inverts the composite. -/
theorem isEquivalenceEdge_representedEdge_of_isTriangle {f g h : (Δ[1] : SSet.{u}) ⟶ C}
    (t : IsTriangle f g h) {z : C _⦋0⦌} (hf : IsEquivalenceEdge (representedEdge z f))
    (hg : IsEquivalenceEdge (representedEdge z g)) : IsEquivalenceEdge (representedEdge z h) := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := t
  have key := (Quasicategory.arrowsInvertedBy_twoOfThree (fun x ↦ x = .mk z) σ).1
    (fun y hy ↦ by obtain rfl := congrArg SSet.HomotopyCategory.objEquiv hy; exact hf)
    (fun y hy ↦ by obtain rfl := congrArg SSet.HomotopyCategory.objEquiv hy; exact hg)
  exact key z rfl

/-- Let `f` be an arrow between two colimit cones. If `z` inverts the values of `f` at the objects
of the base, then it inverts the value of `f` at the cone point. -/
theorem isEquivalenceEdge_representedEdge_of_isColimitDiagram {p q : simplicialRightCone K ⟶ C}
    (hp : IsColimitDiagram p) (hq : IsColimitDiagram q)
    {f : (Δ[1] : SSet.{u}) ⟶ (ihom (simplicialRightCone K)).obj C}
    (h : IsArrow f (functionSpaceVertexEquiv _ C p) (functionSpaceVertexEquiv _ C q)) {z : C _⦋0⦌}
    (hf : ∀ k : K _⦋0⦌, IsEquivalenceEdge (representedEdge z
      (f ≫ evalAtVertex ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) C))) :
    IsEquivalenceEdge (representedEdge z
      (f ≫ evalAtVertex (simplicialRightConeVertex K) C)) := by
  have hv (x) : edgeOfArrowVertex ((swapFamily f).app (op ⦋0⦌) x) = f ≫ evalAtVertex x C := by
    unfold edgeOfArrowVertex
    rw [show SSet.yonedaEquiv.symm ((swapFamily f).app (op ⦋0⦌) x) = SSet.const x ≫ swapFamily f by
      rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero], swapFamily,
      uncurry_natural_left, uncurry_curry, ← Category.assoc,
      CartesianMonoidalCategory.lift_whiskerLeft, SSet.comp_const, ← Category.assoc,
      CartesianMonoidalCategory.lift_braiding_hom, comp_evalAtVertex]
  rw [← hv]
  refine representedEquivalences_apex_of_endpointLimits z (swapFamily f) (fun i ↦ ?_) fun k ↦ ?_
  · refine isLimitDiagram_representedCocone z ?_
    have h' : swapFamily f ≫ arrowEndpoint C i = (functionSpaceVertexEquiv _ C).symm
        (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
      rw [← swapFamily_evaluation]
      rfl
    rw [h']
    fin_cases i
    · exact (h.1.symm ▸ (Equiv.symm_apply_apply _ p).symm ▸ hp :)
    · exact (h.2.symm ▸ (Equiv.symm_apply_apply _ q).symm ▸ hq :)
  · exact (hv _).symm ▸ hf k

/-! ### Sequences -/

/-- For `a ≤ b` the arrow of the nerve goes from `a` to `b`. -/
theorem isArrow_nerveLEEdge {P : Type u} [PartialOrder P] {a b : P} (h : a ≤ b) :
    IsArrow (nerveLEEdge h) (nerveVertex a) (nerveVertex b) :=
  ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩

/-- For `a ≤ b ≤ c` the arrows of the nerve form a triangle. -/
private theorem isTriangle_nerveLEEdge {P : Type u} [PartialOrder P] {a b c : P} (hab : a ≤ b)
    (hbc : b ≤ c) :
    IsTriangle (nerveLEEdge hab) (nerveLEEdge hbc) (nerveLEEdge (hab.trans hbc)) := by
  refine ⟨nerveOrderHom ⟨![a, b, c], ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hab.trans hbc]
  all_goals
    refine nerve_hom_ext_of_vertices fun x ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i <;> rfl

/-- In a partially ordered set with a least element, the arrows `⊥ ⟶ x` form an arrow from the
constant map to the identity. -/
private theorem exists_isArrow_bot (P : Type u) [PartialOrder P] [OrderBot P] :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve P)).obj (nerve P),
      IsArrow f (functionSpaceVertexEquiv _ _ (SSet.const (nerveVertex ⊥)))
        (functionSpaceVertexEquiv _ _ (𝟙 _)) ∧
      ∀ x : P, f ≫ evalAtVertex (nerveVertex x) _ = nerveLEEdge (bot_le : ⊥ ≤ x) := by
  refine ⟨curry ((β_ _ _).hom ≫ botHomotopy), ?_, fun x ↦ ?_⟩
  · rw [isArrow_functionSpaceVertexEquiv_iff, uncurry_curry]
    exact ⟨nerve_hom_ext_of_vertices fun _ ↦ rfl, nerve_hom_ext_of_vertices fun _ ↦ rfl⟩
  · rw [comp_evalAtVertex, uncurry_curry]
    refine nerve_hom_ext_of_vertices fun x ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i <;> rfl

/-- The place of the number `n` in the sequence `0 ≤ 1 ≤ ⋯ ≤ ⊤`. -/
abbrev stage (n : ℕ) : WithTop (ULift.{u} ℕ) := WithTop.some (ULift.up n)

theorem stage_le_succ (n : ℕ) : stage.{u} n ≤ stage (n + 1) :=
  WithTop.coe_le_coe.2 (ULift.up_le.2 n.le_succ)

/-- The numbers in the base of the cone on the sequence `0 ≤ 1 ≤ ⋯`. -/
theorem nerveWithTopIso_app_diagram (n : ℕ) :
    (nerveWithTopIso (ULift.{u} ℕ)).hom.app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app (nerve (ULift.{u} ℕ))).app (op ⦋0⦌)
        (nerveVertex (ULift.up n))) = nerveVertex (stage n) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (inl_nerveWithTopIso (ULift.{u} ℕ)) (op ⦋0⦌)) (nerveVertex (ULift.up n))).trans
      (ComposableArrows.ext₀ rfl)

/-- The cone point of the cone on the sequence `0 ≤ 1 ≤ ⋯`. -/
theorem nerveWithTopIso_app_coneVertex :
    (nerveWithTopIso (ULift.{u} ℕ)).hom.app (op ⦋0⦌)
      (simplicialRightConeVertex (nerve (ULift.{u} ℕ))) = nerveVertex ⊤ := by
  have h := congrArg SSet.yonedaEquiv (inr_nerveWithTopIso (ULift.{u} ℕ))
  rw [SSet.yonedaEquiv_comp, nerveLEVertex_eq_const] at h
  exact h.trans (SSet.yonedaEquiv_const _)

/-- Let `X` be a sequence together with its colimit. If `z` inverts all the steps of the sequence,
then it inverts the arrow from the first object to the colimit. -/
theorem isEquivalenceEdge_representedEdge_nerveLEEdge_top
    {X : nerve (WithTop (ULift.{u} ℕ)) ⟶ C}
    (hX : IsColimitDiagram ((nerveWithTopIso (ULift.{u} ℕ)).hom ≫ X)) {z : C _⦋0⦌}
    (h : ∀ n, IsEquivalenceEdge (representedEdge z (nerveLEEdge (stage_le_succ n) ≫ X))) :
    IsEquivalenceEdge (representedEdge z
      (nerveLEEdge (le_top : stage 0 ≤ ⊤) ≫ X)) := by
  have hn (n : ℕ) : IsEquivalenceEdge (representedEdge z
      (nerveLEEdge (bot_le : ⊥ ≤ stage n) ≫ X)) := by
    induction n with
    | zero =>
      have h₀ : nerveLEEdge (bot_le : ⊥ ≤ stage.{u} 0) = SSet.const (nerveVertex ⊥) :=
        nerve_hom_ext_of_vertices fun x ↦ by
          obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
          fin_cases i <;> rfl
      rw [h₀, SSet.const_comp]
      exact Quasicategory.mem_arrowsInvertedBy_of_isEquivalenceEdge (fun x ↦ x = .mk z)
        (isEquivalenceEdge_const _) z rfl
    | succ n ih =>
      exact isEquivalenceEdge_representedEdge_of_isTriangle
        ((isTriangle_nerveLEEdge bot_le (stage_le_succ n)).map X) ih (h n)
  obtain ⟨f, hf, hf'⟩ := exists_isArrow_bot (WithTop (ULift.{u} ℕ))
  let i := (nerveWithTopIso (ULift.{u} ℕ)).hom
  have hf₂ := (hf.map ((ihom _).map X)).map ((pre i).app C)
  rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_pre,
    functionSpaceVertexEquiv_pre, Category.id_comp, SSet.const_comp, SSet.comp_const] at hf₂
  have hv (x) (y : WithTop (ULift.{u} ℕ)) (hy : i.app (op ⦋0⦌) x = nerveVertex y) :
      ((f ≫ (ihom _).map X) ≫ (pre i).app C) ≫ evalAtVertex x C =
        nerveLEEdge (bot_le : ⊥ ≤ y) ≫ X := by
    rw [Category.assoc, SliceClassification.pre_evaluation, hy, Category.assoc,
      ihom_map_comp_evalAtVertex, ← Category.assoc, hf']
  have hN : IsWeaklyContractible (nerve (ULift.{u} ℕ)) :=
    isWeaklyContractible_nerve_of_isFiltered
  have key := isEquivalenceEdge_representedEdge_of_isColimitDiagram (K := nerve (ULift.{u} ℕ))
    (isColimitDiagram_const_of_isWeaklyContractible hN _) hX hf₂ (z := z) fun k ↦ by
      obtain ⟨⟨n⟩, rfl⟩ := nerveVertex_surjective k
      exact (congrArg (fun g ↦ IsEquivalenceEdge (representedEdge z g))
        (hv _ (stage n) (nerveWithTopIso_app_diagram n))).mpr (hn n)
  exact (congrArg (fun g ↦ IsEquivalenceEdge (representedEdge z g))
    (hv _ ⊤ nerveWithTopIso_app_coneVertex)).mp key

end HigherAlgebra.Localization
