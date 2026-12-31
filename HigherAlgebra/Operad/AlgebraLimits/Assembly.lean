module

public import HigherAlgebra.Limits.ProductDiagrams
public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherAlgebra.Quasicategory.RelativeLimitProductCones

/-!
# Assembling a family of relative limits over a discrete cone

In HA 3.2.2.1 the discrete cone is a decomposition of an operation into
its colors. Extend the limits for the colors over the parameter cone, keeping
the given decompositions on its base. Interchange then gives the limit at
the source of the decomposition.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConeVertex
  leftConeBaseVertex)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherAlgebra.Quasicategory (isRelativeLimitDiagram_productLeftCones
  nonempty_isColimit_discreteVertex mono_simplicialLeftConeDiagram)
open HigherAlgebra.Limits (transpose transpose_bijective functionSpaceVertexEquiv_symm_transpose_app
  sliceRight_tensorHom_comp)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.AlgebraLimits

variable {C D : SSet.{u}}

/-- Extension property of relative limit cones used in the proof of HA 3.2.2.9.
A family of limit cones already chosen on a subcomplex can be kept fixed. -/
@[expose] public def ExtendsLimitFamilies (p : C ⟶ D) : Prop :=
  ∀ {E K A : SSet.{u}} (j : A ⟶ E) [Mono j] (f : K ⊗ E ⟶ C) (b : simplicialLeftCone K ⊗ E ⟶ D),
    f ≫ p = (simplicialLeftConeDiagram.app K ▷ E) ≫ b →
    (∀ e : E _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = sliceLeft f e ∧
      c ≫ p = sliceLeft b e ∧ IsRelativeLimitDiagram p c) →
    ∀ a : simplicialLeftCone K ⊗ A ⟶ C,
    simplicialLeftConeDiagram.app K ▷ A ≫ a = K ◁ j ≫ f →
    a ≫ p = simplicialLeftCone K ◁ j ≫ b →
    (∀ v : A _⦋0⦌, IsRelativeLimitDiagram p (sliceLeft a v)) →
    ∃ g : simplicialLeftCone K ⊗ E ⟶ C, simplicialLeftConeDiagram.app K ▷ E ≫ g = f ∧
      g ≫ p = b ∧ (∀ e : E _⦋0⦌, IsRelativeLimitDiagram p (sliceLeft g e)) ∧
      simplicialLeftCone K ◁ j ≫ g = a

variable {J : Type u} {K : SSet.{u}}

local notation "T" => nerve (Discrete J)
local notation "L" => simplicialLeftCone

private theorem combine (c : (T) _⦋0⦌ → (K ⟶ C)) :
    ∃! a : T ⊗ K ⟶ C, ∀ y, sliceRight a y = c y := by
  obtain ⟨t⟩ := nonempty_isColimit_discreteVertex J
  let z (i : J) : (T) _⦋0⦌ := ComposableArrows.mk₀ (Discrete.mk i)
  let d (i : J) : Δ[0] ⟶ (ihom K).obj C := SSet.const (functionSpaceVertexEquiv K C (c (z i)))
  obtain ⟨a, ha⟩ := transpose_bijective.surjective (Cofan.IsColimit.desc t d)
  have eq (g : T ⊗ K ⟶ C) (i : J) :
      Quasicategory.discreteVertex i ≫ transpose g = d i ↔ sliceRight g (z i) = c (z i) := by
    rw [← functionSpaceVertexEquiv_symm_transpose_app, Equiv.symm_apply_eq]
    change (SSet.const (z i) : Δ[0] ⟶ T) ≫ transpose g = d i ↔ _
    unfold d
    rw [SSet.const_comp]
    exact ⟨fun h ↦ by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h,
      fun h ↦ congrArg SSet.const h⟩
  refine ⟨a, ?_, fun g hg ↦ transpose_bijective.injective ?_⟩
  · intro y
    have hy : y = z (y.obj 0).as := ComposableArrows.ext₀ rfl
    rw [hy, ← eq, ha]
    exact Cofan.IsColimit.fac t d _
  · rw [ha]
    apply Cofan.IsColimit.hom_ext t
    intro i
    exact ((eq g i).mpr (hg _)).trans (Cofan.IsColimit.fac t d i).symm

private theorem component_ext {f g : T ⊗ K ⟶ C}
    (h : ∀ y, sliceRight f y = sliceRight g y) : f = g :=
  (combine (sliceRight g)).unique h (fun _ ↦ rfl)

private theorem restrict {A B : SSet.{u}} (f : A ⊗ B ⟶ C) (j : K ⟶ B) (a : A _⦋0⦌) :
    sliceRight (A ◁ j ≫ f) a = j ≫ sliceRight f a := by
  simpa only [id_tensorHom, NatTrans.id_app, ConcreteCategory.id_apply] using
    sliceRight_tensorHom_comp (𝟙 A) j f a

private theorem component (f : L T ⊗ K ⟶ C) (y : (T) _⦋0⦌) :
    sliceRight (simplicialLeftConeDiagram.app T ▷ K ≫ f) y = sliceRight f (leftConeBaseVertex y) := by
  change _ = sliceRight f ((simplicialLeftConeDiagram.app T).app (op ⦋0⦌) y)
  simpa only [tensorHom_id, Category.id_comp] using
    sliceRight_tensorHom_comp (simplicialLeftConeDiagram.app T) (𝟙 K) f y

/-- Assemble the limits over the objects of the discrete base and return the
cone at the common source. The hypothesis on rows supplies a relative limit
over each fixed decomposition in the target. -/
public theorem assemble [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
    (hp : HigherToposTheory.SimplicialMap.IsCategoricalFibration p) (ext : ExtendsLimitFamilies p)
    (f : L T ⊗ K ⟶ C) (b : L T ⊗ L K ⟶ D)
    (h : f ≫ p = L T ◁ simplicialLeftConeDiagram.app K ≫ b)
    (hf : ∀ x, IsRelativeLimitDiagram p (sliceLeft f x))
    (hb : ∀ x, ∀ z : T ⟶ C, z ≫ p = simplicialLeftConeDiagram.app T ≫ sliceLeft b x →
      ∃ c : L T ⟶ C, simplicialLeftConeDiagram.app T ≫ c = z ∧
        c ≫ p = sliceLeft b x ∧ IsRelativeLimitDiagram p c)
    (h₁ : ∀ y : (T) _⦋0⦌, ∃ c : L K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = sliceRight f (leftConeBaseVertex y) ∧
      c ≫ p = sliceRight b (leftConeBaseVertex y) ∧ IsRelativeLimitDiagram p c) :
    ∃ c : L K ⟶ C, simplicialLeftConeDiagram.app K ≫ c = sliceRight f (simplicialLeftConeVertex T) ∧
      c ≫ p = sliceRight b (simplicialLeftConeVertex T) ∧ IsRelativeLimitDiagram p c := by
  let i := simplicialLeftConeDiagram.app T
  let j := simplicialLeftConeDiagram.app K
  have : Mono j := mono_simplicialLeftConeDiagram K
  choose c hc hd hl using h₁
  obtain ⟨a, ha, -⟩ := combine c
  have ap : a ≫ p = i ▷ L K ≫ b := by
    apply component_ext
    intro y
    rw [component, show sliceRight (a ≫ p) y = sliceRight a y ≫ p from (Category.assoc ..).symm,
      ha, hd]
  have af : i ▷ K ≫ f = T ◁ j ≫ a := by
    apply component_ext
    intro y
    rw [component, restrict, ha, hc]
  have vertices (x) : ∃ r : L T ⟶ C, i ≫ r = sliceLeft a x ∧ r ≫ p = sliceLeft b x ∧
      IsRelativeLimitDiagram p r := by
    apply hb
    rw [sliceLeft, sliceLeft, Category.assoc, ap, ← Category.assoc, ← Category.assoc]
    congr 1
  obtain ⟨g, ga, gp, rows, gf⟩ := ext j a b ap vertices f af h hf
  let v := simplicialLeftConeVertex T
  refine ⟨sliceRight g v, ?_, ?_, ?_⟩
  · rw [← restrict, gf]
  · rw [sliceRight, Category.assoc, gp]
    rfl
  · have lim (y : (T) _⦋0⦌) : IsRelativeLimitDiagram p (sliceRight g (leftConeBaseVertex y)) := by
      rw [← component, ga, ha]
      exact hl y
    let G := (β_ (L K) (L T)).hom ≫ g
    apply isRelativeLimitDiagram_productLeftCones p hp G
    · exact rows
    · exact lim

end HigherAlgebra.Operad.AlgebraLimits
