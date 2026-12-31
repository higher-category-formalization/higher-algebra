module

public import HigherAlgebra.Operad.TensorFunctor
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.TransportNaturality
import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
import HigherToposTheory.Chapter7.CoproductHomotopyDimension

/-!
# Monoidal functors and tensor functors

Let `r : O ⟶ N(Fin∗)` be an ∞-operad, let `p : X ⟶ O` and `q : Y ⟶ O` be coCartesian fibrations of
∞-operads, and let `F : Y ⟶ X` be a map over `O` that preserves coCartesian edges. On the fibers `F`
gives functors `F T`. We show that `F U` carries the values of a tensor functor of `q` to the values
of the tensor functor of `p` on the images under the functors `F (T' i)`, up to homotopy
(`IsTensorFunctor.areHomotopic_comp_baseChangeMap`). For the proof both sides are compared on the
fiber over the direct sum of the `T' i`. This fiber is equivalent to the product, and there the
statement says that `F` commutes with transports.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration baseChangeMap)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {O X Y : SSet.{u}} [O.Quasicategory] [Y.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O} {q : Y ⟶ O}

/-- A map over `O` that preserves coCartesian edges commutes with the tensor functors, up to
homotopy. -/
theorem IsTensorFunctor.areHomotopic_comp_baseChangeMap (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q) (hqr : IsInfinityOperad (q ≫ r))
    {F : Y ⟶ X} (h : F ≫ p = q)
    (hF : ∀ e : (Δ[1] : SSet.{u}) ⟶ Y, IsCocartesianEdge q e → IsCocartesianEdge p (e ≫ F))
    {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌}
    {g : ∀ i, Edge T (T' i)} (hT : IsDirectSum r T' T g) {f : Edge T U}
    {G' : (∏ᶜ fun i ↦ strictFiber q (T' i)) ⟶ strictFiber q U} (hG' : IsTensorFunctor q g f G')
    {G : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U} (hG : IsTensorFunctor p g f G) :
    AreHomotopic (G' ≫ baseChangeMap h (SSet.const U))
      (Limits.Pi.map (fun i ↦ baseChangeMap h (SSet.const (T' i))) ≫ G) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have qp := quasicategory_strictFiber (p := p)
  have qq := quasicategory_strictFiber (p := q)
  obtain ⟨E', L', hE', ⟨_, hL'⟩, e'⟩ := hG'
  obtain ⟨E, L, hE, ⟨_, hL⟩, e⟩ := hG
  -- Precomposition with the equivalence from the fiber over the direct sum to the product.
  refine ((HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
    _).2 (hr.categoricalEquivalences_lift hq hqr hT hE')).areHomotopic_of_comp ?_
  have h₁ : AreHomotopic (Pi.lift E' ≫ Limits.Pi.map fun i ↦ baseChangeMap h (SSet.const (T' i)))
      (baseChangeMap h (SSet.const T) ≫ Pi.lift E) := by
    refine (HigherToposTheory.areHomotopic_pi_iff fun _ ↦ inferInstance).2 fun i ↦ ?_
    have := (hE' i).choose_spec.areHomotopic_comp_baseChangeMap hp h hF (hE i).choose_spec
    simpa only [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π,
      Limits.Pi.lift_comp_π_assoc] using this
  have h₂ := (e'.comp_right (baseChangeMap h (SSet.const U))).trans
    (hL'.areHomotopic_comp_baseChangeMap hp h hF hL)
  have h₃ := h₁.comp_right G
  rw [Category.assoc] at h₂ h₃
  rw [Category.assoc] at h₃
  exact h₂.trans (h₃.trans (e.comp_left (baseChangeMap h (SSet.const T)))).symm

end HigherAlgebra.Operad
