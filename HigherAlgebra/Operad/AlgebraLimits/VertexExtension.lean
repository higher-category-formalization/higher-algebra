module

public import HigherAlgebra.Operad.AlgebraLimits.Assembly
public import HigherAlgebra.Operad.AlgebraLimits.InertLift
import HigherAlgebra.Operad.InertLimit
-- Use the formula for the base vertices of the inert cone.
import all HigherAlgebra.Operad.InertCones

/-!
# Relative limit extensions at arbitrary arity

In HA 3.2.2.1, choose an inert decomposition of the object of interest.
The component limits lift to a family of relative limits over the
decomposition in the target, keeping the given family on the base. The
interchange of relative limits then supplies the desired cone.
-/

open CategoryTheory MonoidalCategory Opposite SSet
open HigherToposTheory (simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConeVertex
  leftConeBaseVertex)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherAlgebra.Quasicategory (discreteConeLeg)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (ρ comp_ρ_toFun_eq_some_iff)

variable {O C D K : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
  {sC : C ⟶ FinitePointed.nerve.{u}} {sD : D ⟶ FinitePointed.nerve.{u}} {p : C ⟶ D}

private noncomputable def along {B : SSet.{u}} (d : B ⟶ O) (f : K ⊗ O ⟶ C) : B ⊗ K ⟶ C :=
  (β_ B K).hom ≫ K ◁ d ≫ f

private theorem row {B : SSet.{u}} (d : B ⟶ O) (f : K ⊗ O ⟶ C) (k) :
    sliceLeft (along d f) k = d ≫ sliceRight f k := by
  rw [sliceLeft, along, sliceRight, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem column {B : SSet.{u}} (d : B ⟶ O) (f : K ⊗ O ⟶ C) (y) :
    sliceRight (along d f) y = sliceLeft f (d.app (op ⦋0⦌) y) := by
  rw [sliceRight, along, sliceLeft, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]

variable [O.Quasicategory] [C.Quasicategory] [D.Quasicategory]

/-- The pointwise existence step in HA 3.2.2.1 (p. 364). Relative limits at
objects of arity one suffice for a relative limit at any object, including
an object of arity zero. -/
public theorem IsOperadFibration.exists_isRelativeLimitDiagram_of_unary
    (hp : IsOperadFibration sC sD p) (hr : IsInfinityOperad r)
    (hc : IsInfinityOperad sC) (hd : IsInfinityOperad sD)
    (ext : AlgebraLimits.ExtendsLimitFamilies p)
    (f : K ⊗ O ⟶ C) (b : simplicialLeftCone K ⊗ O ⟶ D)
    (hf : ∀ k, IsOperadMap r sC (sliceRight f k))
    (hb : ∀ k, IsOperadMap r sD (sliceRight b k))
    (h : f ≫ p = (simplicialLeftConeDiagram.app K ▷ O) ≫ b)
    (h₁ : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c = sliceLeft f x ∧
        c ≫ p = sliceLeft b x ∧ IsRelativeLimitDiagram p c)
    (x : O _⦋0⦌) :
    ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c = sliceLeft f x ∧
      c ≫ p = sliceLeft b x ∧ IsRelativeLimitDiagram p c := by
  let N := (r.app (op ⦋0⦌) x).obj 0
  have hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ N := ComposableArrows.ext₀ rfl
  obtain ⟨d, hd₀, tip, legs⟩ := exists_inertDecomposition hr x N hx
  let J := nerve (Discrete (ULift.{u} (Fin N.arity)))
  have apex : d.app (op ⦋0⦌) (simplicialLeftConeVertex J) = x := by
    unfold simplicialLeftConeVertex
    rw [← SSet.yonedaEquiv_comp, tip, SSet.yonedaEquiv_const]
  rw [← apex, ← column, ← column]
  apply AlgebraLimits.assemble hp.2 ext (along d f) (along d b)
  · rw [along, along, Category.assoc, Category.assoc, h,
      BraidedCategory.braiding_naturality_right_assoc, whisker_exchange_assoc]
    rfl
  · intro k
    rw [row]
    let a := sliceRight f k
    have ha := hf k
    refine hp.isRelativeLimitDiagram_of_isInertEdge (g := ρ N) hc.1 hc.2.1 hd.1 hd.2.1
      (Equiv.sigmaUnique _ (fun _ ↦ ULift.{u} (Fin 1)))
      (fun s ↦ (comp_ρ_toFun_eq_some_iff (𝟙 N) s.1 s.2 _).2 rfl)
      (x := a.app _ x) ?_ ?_ ?_ ?_
    · exact (ConcreteCategory.congr_hom (congr_app ha.1 (op ⦋0⦌)) x).trans hx
    · rw [← Category.assoc, tip, SSet.const_comp]
    · intro i
      rw [← Category.assoc]
      exact ha.2 _ (legs i)
    · intro i
      rw [Category.assoc, Category.assoc, ha.1, hd₀, leg_inertCone]
  · intro k
    rw [row]
    intro z hz
    obtain ⟨c, hc₁, hc₂, hl, -⟩ := hp.exists_inertLimitLift hc hd N z
      (d ≫ sliceRight b k) (by rw [Category.assoc, (hb k).1, hd₀])
      (fun i ↦ by rw [← Category.assoc]; exact (hb k).2 _ (legs i)) hz
    exact ⟨c, hc₁, hc₂, hl⟩
  · intro y
    rw [column, column]
    apply h₁
    let i := (y.obj 0).as
    have hy : y = ComposableArrows.mk₀ (Discrete.mk i) := ComposableArrows.ext₀ rfl
    have hv := vertex_inertCone N i
    rw [← hd₀, ← Category.assoc] at hv
    have hu : Quasicategory.discreteVertex i = SSet.const y := by rw [hy]
    rw [hu, SSet.const_comp, SSet.const_comp] at hv
    exact ((SSet.yonedaEquiv_const _).symm.trans (congrArg SSet.yonedaEquiv hv)).trans
      (SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _)

end HigherAlgebra.Operad
