module

public import HigherAlgebra.Operad.DirectSum
public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
import HigherToposTheory.Chapter5.AccessibleProducts

/-!
# Tensor functors of a coCartesian fibration of ∞-operads

Let `r : O ⟶ N(Fin∗)` be an ∞-operad and let `p : X ⟶ O` be a coCartesian fibration whose composite
with `r` is an ∞-operad. Let `T` be a direct sum of objects `T' i` of `O` with edges
`g i : T ⟶ T' i`. The fiber over `T` is equivalent to the product of the fibers over the `T' i`.
Hence an edge `f : T ⟶ U` gives a map from this product to the fiber over `U`. We call such a map a
tensor functor for `f` (`IsTensorFunctor`).

Every edge `f` has a tensor functor (`IsInfinityOperad.exists_isTensorFunctor`). It is unique up to
homotopy, and it does not depend on the choice of the direct sum
(`IsInfinityOperad.areHomotopic_of_isTensorFunctor`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (AreHomotopic IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {O X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}

/-- The map `G` from the product of the fibers over the objects `T' j` to the fiber over `U` is a
tensor functor for the edge `f : T ⟶ U` with respect to the edges `g j : T ⟶ T' j`: its composite
with the map given by transports along the `g j` is homotopic to a transport along `f`. -/
def IsTensorFunctor (p : X ⟶ O) {J : Type u} {T U : O _⦋0⦌} {T' : J → O _⦋0⦌}
    (g : ∀ j, Edge T (T' j)) (f : Edge T U)
    (G : (∏ᶜ fun j ↦ strictFiber p (T' j)) ⟶ strictFiber p U) : Prop :=
  ∃ (F : ∀ j, strictFiber p T ⟶ strictFiber p (T' j)) (L : strictFiber p T ⟶ strictFiber p U),
    (∀ j, ∃ H, IsEdgeTransport p (g j) (F j) H) ∧ (∃ H, IsEdgeTransport p f L H) ∧
      AreHomotopic (Pi.lift F ≫ G) L

/-- Maps into a product are homotopic if their components are homotopic. -/
private theorem areHomotopic_piLift {J : Type u} {A : SSet.{u}} {B : J → SSet.{u}}
    [∀ j, (B j).Quasicategory] {f g : ∀ j, A ⟶ B j} (h : ∀ j, AreHomotopic (f j) (g j)) :
    AreHomotopic (Pi.lift f) (Pi.lift g) := by
  have : (∏ᶜ B).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have := HigherToposTheory.coherentIso_kanComplex.{u}
  have key {Y : SSet.{u}} [Y.Quasicategory] (f g : A ⟶ Y) :=
    HigherToposTheory.areHomotopic_iff_exists_contractibleKanCylinder_hom
      HigherToposTheory.coherentIso_isWeaklyContractible HigherToposTheory.coherentIso_x₀_ne_x₁ f g
  choose H h₀ h₁ using fun j ↦ (key _ _).1 (h j)
  refine (key _ _).2 ⟨Pi.lift H, Pi.hom_ext _ _ fun j ↦ ?_, Pi.hom_ext _ _ fun j ↦ ?_⟩
  · rw [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π, h₀]
  · rw [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π, h₁]

variable [O.Quasicategory] [X.Quasicategory] {N : FinitePointed.{u}} {S T U : O _⦋0⦌}
  {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {g : ∀ i, Edge S (T' i)} {h : ∀ i, Edge T (T' i)}

/-- Let `T` be a direct sum of a family of objects. Every edge with source `T` has a tensor functor
with respect to the edges of the direct sum. -/
theorem IsInfinityOperad.exists_isTensorFunctor (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hpr : IsInfinityOperad (p ≫ r)) (hT : IsDirectSum r T' T h)
    (f : Edge T U) : ∃ G, IsTensorFunctor p h f G := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  have : (∏ᶜ fun i ↦ strictFiber p (T' i)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  choose F hF using fun i ↦ exists_isEdgeTransport hp (h i)
  obtain ⟨L, hL⟩ := exists_isEdgeTransport hp f
  obtain ⟨E, hE, -⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1
    (hr.categoricalEquivalences_lift hp hpr hT hF)
  refine ⟨E ≫ L, F, L, hF, hL, ?_⟩
  simpa only [Category.assoc, Category.id_comp] using
    ((HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hE).comp_right L

/-- Tensor functors are unique up to homotopy. More generally, let `S` and `T` be direct sums of the
same family and let `k : S ⟶ T` be an edge that is compatible with the edges to the family and with
edges `f : S ⟶ U` and `f' : T ⟶ U`. Then tensor functors for `f` and for `f'` are homotopic. -/
theorem IsInfinityOperad.areHomotopic_of_isTensorFunctor (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hpr : IsInfinityOperad (p ≫ r)) (hS : IsDirectSum r T' S g)
    {f : Edge S U} {f' : Edge T U} {k : Edge S T} (τ : ∀ i, Edge.CompStruct k (h i) (g i))
    (σ : Edge.CompStruct k f' f) {G G' : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U}
    (hG : IsTensorFunctor p g f G) (hG' : IsTensorFunctor p h f' G') : AreHomotopic G G' := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨F, L, hF, ⟨_, hL⟩, e⟩ := hG
  obtain ⟨F', L', hF', ⟨_, hL'⟩, e'⟩ := hG'
  obtain ⟨K, _, hK⟩ := exists_isEdgeTransport hp k
  -- the transports with source `S` are the composites of `K` with the transports with source `T`
  have e₁ : AreHomotopic (Pi.lift F) (K ≫ Pi.lift F') := by
    rw [show K ≫ Pi.lift F' = Pi.lift fun i ↦ K ≫ F' i from Pi.hom_ext _ _ fun i ↦ by
      rw [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π]]
    refine areHomotopic_piLift fun i ↦ ?_
    obtain ⟨_, hi⟩ := hK.exists_comp (τ i) (hF' i).choose_spec
    exact (hF i).choose_spec.areHomotopic hp hi
  have e₂ : AreHomotopic L (K ≫ L') := by
    obtain ⟨_, hi⟩ := hK.exists_comp σ hL'
    exact hL.areHomotopic hp hi
  have hE := (HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
    _).2 (hr.categoricalEquivalences_lift hp hpr hS hF)
  refine hE.areHomotopic_of_comp (e.trans (e₂.trans ?_))
  have e₃ := e₁.symm.comp_right G'
  rw [Category.assoc] at e₃
  exact (e'.comp_left K).symm.trans e₃

end HigherAlgebra.Operad
