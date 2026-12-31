module

public import HigherAlgebra.Operad.InertLimitInterchange
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Operad.AlgebraLimits.InertLift
import HigherAlgebra.Operad.AlgebraLimits.InertRecognition
-- Use the leg and vertex formulas for the fixed cone of projections.
import all HigherAlgebra.Operad.InertCones
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Pointwise relative limits of algebra diagrams

In HA 3.2.2.1 (pp. 363–364), restrict a family of functors to an inert
decomposition. Interchanging limits first recovers the cone at an arbitrary
object from the cones at the colors. Interchanging in the other direction
shows that the functor at the cone point preserves the decomposition.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherAlgebra.Quasicategory
open CartesianMonoidalCategory (lift lift_braiding_hom)
open HigherAlgebra.Limits (sliceLeft_tensorHom_comp sliceRight_tensorHom_comp)
open HigherToposTheory (leftConeBaseVertex nerveEdge simplicialLeftCone
  simplicialLeftConePoint simplicialLeftConeVertex)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (ρ isInert_ρ)

private abbrev Indices (N : FinitePointed.{u}) := ULift.{u} (Fin N.arity)
local notation "L(" N ")" => simplicialLeftCone (nerve (Discrete (Indices N)))

variable {O C D K : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
  {sC : C ⟶ FinitePointed.nerve.{u}} {sD : D ⟶ FinitePointed.nerve.{u}} {p : C ⟶ D}
  {N : FinitePointed.{u}}

/-- Complete a prescribed inert edge to a decomposition of its source. -/
private theorem exists_cone_with_leg (hr : HasInertLifts r) (i : Indices N)
    (e : (Δ[1] : SSet.{u}) ⟶ O) (he : e ≫ r = nerveEdge (ρ N i)) (hi : IsInertEdge r e) :
    ∃ c : L(N) ⟶ O, c ≫ r = inertCone N ∧
      (∀ j, IsInertEdge r (discreteConeLeg j ≫ c)) ∧ discreteConeLeg i ≫ c = e := by
  let a := stdSimplex.δ 1 ≫ e
  have ha : a ≫ r = SSet.const (ComposableArrows.mk₀ N) := by
    unfold a
    rw [Category.assoc, he, δ_one_nerveEdge]
  have liftLeg (j : Indices N) : ∃ f : Δ[1] ⟶ O, IsInertEdge r f ∧ stdSimplex.δ 1 ≫ f = a ∧
      f ≫ r = nerveEdge (ρ N j) ∧ (j = i → f = e) := by
    by_cases h : j = i
    · subst j
      exact ⟨e, hi, rfl, he, fun _ => rfl⟩
    obtain ⟨f, hf, h₁, h₂⟩ := (hasInertLifts_iff r).mp hr a (nerveEdge (ρ N j))
      ⟨_, _, _, rfl, isInert_ρ N j⟩ (by rw [ha, δ_one_nerveEdge])
    exact ⟨f, hf, h₁, h₂, fun h' => (h h').elim⟩
  choose f hf hs hb h using liftLeg
  obtain ⟨c, hc, hleg⟩ := (existsUnique_discreteCone _ f fun j => (hs j).trans (eq_const a)).exists
  refine ⟨c, cone_hom_ext ?_ (fun j => ?_), fun j => by rw [hleg]; exact hf j,
    (hleg i).trans (h i rfl)⟩
  · rw [← Category.assoc, hc, ← eq_const a, ha, point_inertCone]
  · rw [← Category.assoc, hleg, hb, leg_inertCone]

private def partition (N : FinitePointed.{u}) :
    (Σ _ : Indices N, Indices (FinitePointed.obj.{u} 1)) ≃ Indices N :=
  Equiv.sigmaUnique _ _

private theorem partition_apply (a : Σ _ : Indices N, Indices (FinitePointed.obj.{u} 1)) :
    (ρ N a.1).toFun (some (partition N a)) = some a.2 :=
  (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) a.1 a.2 _).2 rfl

private theorem mapped_cone {c : L(N) ⟶ O} (base : c ≫ r = inertCone N)
    (legs : ∀ i, IsInertEdge r (discreteConeLeg i ≫ c))
    {f : O ⟶ C} (hf : IsOperadMap r sC f) :
    ∃ a : C _⦋0⦌, sC.app (op ⦋0⦌) a = ComposableArrows.mk₀ N ∧
      simplicialLeftConePoint.app _ ≫ c ≫ f = SSet.const a ∧
      ∀ i, IsInertEdge sC (discreteConeLeg i ≫ c ≫ f) ∧
        (discreteConeLeg i ≫ c ≫ f) ≫ sC = nerveEdge (ρ N i) := by
  refine ⟨_, ?_, eq_const _, fun i => ⟨?_, ?_⟩⟩
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hf.1, base, point_inertCone]
    exact SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _
  · rw [← Category.assoc]
    exact hf.2 _ (legs i)
  · rw [Category.assoc, Category.assoc, hf.1, base, leg_inertCone]

variable [O.Quasicategory] [C.Quasicategory] [D.Quasicategory]

/-- For a cone of algebra maps, the relative limit condition at objects
of arity one implies it at every arity. -/
public theorem IsOperadFibration.isRelativeLimitDiagram_of_unary
    (hp : IsOperadFibration sC sD p) (hr : IsInfinityOperad r)
    (hc : IsInfinityOperad sC) (hd : IsInfinityOperad sD)
    (F : simplicialLeftCone K ⊗ O ⟶ C)
    (hf' : ∀ k, IsOperadMap r sC (sliceRight F k))
    (hl₁ : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsRelativeLimitDiagram p (sliceLeft F x))
    (x : O _⦋0⦌) : IsRelativeLimitDiagram p (sliceLeft F x) := by
  obtain ⟨N, hx⟩ := nerveEquiv.symm.surjective (r.app (op ⦋0⦌) x)
  obtain ⟨c, base, hpt, legs⟩ := exists_inertDecomposition hr x N hx.symm
  have point : c.app (op ⦋0⦌) (simplicialLeftConeVertex _) = x := by
    rw [simplicialLeftConeVertex, ← SSet.yonedaEquiv_comp, hpt, SSet.yonedaEquiv_const]
  let G := (𝟙 (simplicialLeftCone K) ⊗ₘ c) ≫ F
  have col (y) : sliceLeft G y = sliceLeft F (c.app _ y) := by
    unfold G
    rw [sliceLeft_tensorHom_comp, Category.id_comp]
  rw [← point, ← col]
  refine hp.isRelativeLimitDiagram_of_inertSlices hc.1 hc.2.1 hd.1 hd.2.1
    (g := ρ N) (partition N) partition_apply G ?_ ?_
  · intro k
    have row : sliceRight G k = c ≫ sliceRight F k :=
      sliceRight_tensorHom_comp _ _ _ _
    have m := mapped_cone base legs (hf' k)
    rw [← row] at m
    exact m
  · intro i
    change IsRelativeLimitDiagram p (sliceLeft G _)
    rw [col]
    apply hl₁
    apply const_vertex_injective
    have h' := vertex_inertCone N i
    erw [← base, ← Category.assoc, ← Category.assoc, discreteVertex, SSet.const_comp,
      SSet.const_comp, SSet.const_comp] at h'
    exact h'

/-- In a pointwise relative limit extending algebra maps, the functor at
the cone point is also an algebra map if its image in the base is one.
The tests are on the inert projections, as in HA 2.1.2.9. -/
public theorem IsOperadFibration.isOperadMap_of_pointwise
    (hp : IsOperadFibration sC sD p) (hr : IsInfinityOperad r)
    (hc : IsInfinityOperad sC) (hd : IsInfinityOperad sD)
    (F : simplicialLeftCone K ⊗ O ⟶ C)
    (hf : ∀ k : K _⦋0⦌, IsOperadMap r sC (sliceRight F (leftConeBaseVertex k)))
    (hb : ∀ k : (simplicialLeftCone K) _⦋0⦌, IsOperadMap r sD (sliceRight F k ≫ p))
    (hl : ∀ x, IsRelativeLimitDiagram p (sliceLeft F x)) :
    IsOperadMap r sC (sliceRight F (simplicialLeftConeVertex K)) := by
  let v := simplicialLeftConeVertex K
  have over : sliceRight F v ≫ sC = r := by
    rw [← hp.1.1, ← Category.assoc, (hb v).1]
  refine ⟨over, (forall_isInertEdge_iff_forall_ρ hr.1 hc.1 hc.2.1 over).mpr ?_⟩
  intro N i e he hi
  obtain ⟨c, base, legs, hi'⟩ := exists_cone_with_leg hr.1 i e he hi
  -- Read the same product in the other order, with the decomposition first.
  let G := (β_ L(N) (simplicialLeftCone K)).hom ≫ (𝟙 (simplicialLeftCone K) ⊗ₘ c) ≫ F
  have row (k) : lift (𝟙 L(N)) (SSet.const k) ≫ G = c ≫ sliceRight F k := by
    unfold G
    rw [← Category.assoc, lift_braiding_hom]
    exact sliceRight_tensorHom_comp _ _ _ _
  have lim : IsRelativeLimitDiagram p (c ≫ sliceRight F v) := by
    rw [← row]
    refine isRelativeLimitDiagram_productLeftCones p hp.2 G ?_ ?_
    · intro y
      unfold G
      rw [← Category.assoc, lift_braiding_hom]
      change IsRelativeLimitDiagram p
        (sliceLeft ((𝟙 (simplicialLeftCone K) ⊗ₘ c) ≫ F) y)
      rw [sliceLeft_tensorHom_comp, Category.id_comp]
      exact hl _
    · intro k
      rw [row]
      obtain ⟨x, hx, hpt, hleg⟩ := mapped_cone base legs (hf k)
      exact hp.isRelativeLimitDiagram_of_isInertEdge hc.1 hc.2.1 hd.1 hd.2.1
        (g := ρ N) (partition N) partition_apply hx hpt
        (fun j => (hleg j).1) (fun j => (hleg j).2)
  -- The base algebra gives the second limit needed for composition.
  have below : IsRelativeLimitDiagram sD ((c ≫ sliceRight F v) ≫ p) := by
    rw [Category.assoc]
    obtain ⟨x, hx, hpt, hleg⟩ := mapped_cone base legs (hb v)
    exact Operad.isRelativeLimitDiagram_of_isInertEdge hd.1 hd.2.1
      (g := ρ N) (partition N) partition_apply hx hpt
      (fun j => (hleg j).1) (fun j => (hleg j).2)
  have : InnerFibration p :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  have : InnerFibration sD :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory sD).mpr ‹_›
  have whole := (isRelativeLimitDiagram_iff_comp p sD below).mp lim
  rw [hp.1.1] at whole
  rw [← hi', Category.assoc]
  exact isInertEdge_of_isRelativeLimitDiagram (N := N) hc
    (by rw [Category.assoc, over, base]) whole i

end HigherAlgebra.Operad
