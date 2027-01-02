module

public import HigherAlgebra.Fibrations.Pushforwards
public import HigherAlgebra.Operad.TensorFunctor
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.SimplicialSet.ProductSplitting
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Tensor functors and splittings of direct sums

Tensor functors of a coCartesian fibration of ∞-operads compute pushforwards along an edge from the
pushforwards to the summands (`areHomotopic_of_isTensorFunctor`).

Let `T` be a direct sum of objects `T' i`, and let `T ⟶ U` be an edge to the direct sum of all
`T' i` except one. The transports identify the fiber over `T` with the product of the fibers over
`U` and over the remaining object (`IsInfinityOperad.categoricalEquivalences_lift_of_split`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits MonoidalCategory
open Opposite SSet
open HigherAlgebra.Fibrations (IsPushforward)
open HigherToposTheory (AreHomotopic IsCocartesianFibration)
open HigherAlgebra.SimplicialSet (isIso_lift_of_bijective)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

section TensorFunctor

variable {X S A : SSet.{u}} [S.Quasicategory] {p : X ⟶ S} {s t : S _⦋0⦌} {e : Edge s t}
  {F : A ⟶ strictFiber p s} {G : A ⟶ strictFiber p t}

/-- A tensor functor for `e` sends pushforwards along the edges `g j` to a pushforward along `e`. -/
theorem areHomotopic_of_isTensorFunctor (hp : IsCocartesianFibration p) {J : Type u}
    {t' : J → S _⦋0⦌} {g : ∀ j, Edge s (t' j)}
    {P : (∏ᶜ fun j ↦ strictFiber p (t' j)) ⟶ strictFiber p t}
    (hP : IsTensorFunctor p g e P) {L : ∀ j, A ⟶ strictFiber p (t' j)}
    (hL : ∀ j, IsPushforward p (g j) F (L j)) (h : IsPushforward p e F G) :
    AreHomotopic (Limits.Pi.lift L ≫ P) G := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  obtain ⟨T, T', hT, ⟨_, hT'⟩, H⟩ := hP
  have : AreHomotopic (Limits.Pi.lift L) (F ≫ Limits.Pi.lift T) :=
    (HigherToposTheory.areHomotopic_pi_iff fun _ ↦ quasicategory_strictFiber _).2 fun j ↦ by
      rw [Limits.Pi.lift_comp_π, Category.assoc, Limits.Pi.lift_comp_π]
      exact ((hL j).areHomotopic_comp hp (hT j).choose_spec).symm
  refine (this.comp_right P).trans ?_
  rw [Category.assoc]
  exact (H.comp_left F).trans (h.areHomotopic_comp hp hT')

/-- Let the object `s` be a direct sum of `s' 0` and `s' 1`. Then a tensor functor for the edge `e`
computes pushforwards along `e` from pushforwards to the two summands. -/
theorem areHomotopic_lift_comp_of_isTensorFunctor (hp : IsCocartesianFibration p)
    {t' : ULift.{u} (Fin 2) → S _⦋0⦌} {g : ∀ j, Edge s (t' j)}
    {P : (∏ᶜ fun j ↦ strictFiber p (t' j)) ⟶ strictFiber p t} (hP : IsTensorFunctor p g e P)
    {Q : strictFiber p (t' ⟨0⟩) ⊗ strictFiber p (t' ⟨1⟩) ⟶ ∏ᶜ fun j ↦ strictFiber p (t' j)}
    (h : Q ≫ Limits.Pi.π _ ⟨0⟩ = fst _ _) (h' : Q ≫ Limits.Pi.π _ ⟨1⟩ = snd _ _) {G₀ G₁}
    (h₀ : IsPushforward p (g ⟨0⟩) F G₀) (h₁ : IsPushforward p (g ⟨1⟩) F G₁)
    (hG : IsPushforward p e F G) : AreHomotopic G (lift G₀ G₁ ≫ Q ≫ P) := by
  have e₀ : lift G₀ G₁ ≫ Q ≫ Limits.Pi.π _ ⟨0⟩ = G₀ := by rw [h, lift_fst]
  have e₁ : lift G₀ G₁ ≫ Q ≫ Limits.Pi.π _ ⟨1⟩ = G₁ := by rw [h', lift_snd]
  have H := (areHomotopic_of_isTensorFunctor hp hP
    (L := fun j ↦ lift G₀ G₁ ≫ Q ≫ Limits.Pi.π _ j) (fun ⟨j⟩ ↦ ?_) hG).symm
  · convert H using 1
    rw [← Category.assoc]
    refine congrArg (· ≫ P) (Limits.Pi.hom_ext _ _ fun j ↦ ?_)
    rw [Limits.Pi.lift_comp_π, Category.assoc]
  · fin_cases j
    exacts [(congrArg (IsPushforward p _ F) e₀).mpr h₀, (congrArg (IsPushforward p _ F) e₁).mpr h₁]

end TensorFunctor

/-! ### Splitting a direct sum -/

/-- Let `T` be a direct sum of objects `T' k` and `U` a direct sum of the `T' k` with `k ≠ i`.
Then the transports along `T ⟶ T' i` and along a compatible edge `T ⟶ U` identify the fiber over `T`
with the product of the fibers over `T' i` and `U`. -/
theorem IsInfinityOperad.categoricalEquivalences_lift_of_split {O X : SSet.{u}}
    [O.Quasicategory] [X.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}
    (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p) (hpr : IsInfinityOperad (p ≫ r))
    {N N' : FinitePointed.{u}} {T U : O _⦋0⦌} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌}
    {g : ∀ k, Edge T (T' k)} (hT : IsDirectSum r T' T g) {i : ULift.{u} (Fin N.arity)}
    {σ : ULift.{u} (Fin N'.arity) → ULift.{u} (Fin N.arity)}
    (hσ : Function.Bijective fun j : Option _ ↦ j.elim i σ) {g' : ∀ j, Edge U (T' (σ j))}
    (hU : IsDirectSum r (fun j ↦ T' (σ j)) U g') {e : Edge T U}
    (τ : ∀ j, Edge.CompStruct e (g' j) (g (σ j))) {F G H H'}
    (hF : IsEdgeTransport p (g i) F H) (hG : IsEdgeTransport p e G H') :
    categoricalEquivalences (lift F G) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  have (Z : ULift.{u} (Fin N'.arity) → SSet.{u}) [∀ j, (Z j).Quasicategory] :
      (∏ᶜ Z).Quasicategory := HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  choose K _ hK using fun k ↦ exists_isEdgeTransport hp (g k)
  choose K' _ hK' using fun j ↦ exists_isEdgeTransport hp (g' j)
  have e₁ := hr.categoricalEquivalences_lift hp hpr hT fun k ↦ ⟨_, hK k⟩
  have e₂ := hr.categoricalEquivalences_lift hp hpr hU fun j ↦ ⟨_, hK' j⟩
  have e₃ : categoricalEquivalences _ := @MorphismProperty.of_isIso _ _ _ _ _ _ _ _
    (isIso_lift_of_bijective (fun k ↦ strictFiber p (T' k)) hσ)
  have : (strictFiber p (T' i) ⊗ ∏ᶜ fun j ↦ strictFiber p (T' (σ j))).Quasicategory :=
    quasicategory_of_innerFibration (snd _ _)
  refine categoricalEquivalences.of_postcomp _ (_ ◁ Limits.Pi.lift K') (e₂.whiskerLeft _) ?_
  refine (HigherToposTheory.categoricalEquivalences_iff_of_areHomotopic ?_).1
    (categoricalEquivalences.comp_mem _ _ e₁ e₃)
  rw [lift_whiskerLeft, comp_lift, Limits.Pi.lift_comp_π]
  refine ((hK i).areHomotopic hp hF).lift
    ((HigherToposTheory.areHomotopic_pi_iff fun _ ↦ inferInstance).2 fun j ↦ ?_)
  simp only [Category.assoc, Limits.Pi.lift_comp_π]
  obtain ⟨_, h⟩ := hG.exists_comp (τ j) (hK' j)
  exact (hK (σ j)).areHomotopic hp h

end HigherAlgebra.Operad
