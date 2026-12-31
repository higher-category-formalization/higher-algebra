module

public import HigherAlgebra.Limits.OppositeSquares
public import HigherAlgebra.Pointed.FiberSequences
public import HigherAlgebra.Pointed.SuspensionFunctor
import HigherAlgebra.Pointed.ZeroObjects
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Loop functors

A loop square of `X` is a pullback square with `X` at the vertex 11 and with zero objects at the
vertices 10 and 01. Loop squares are the opposites of suspension squares. This file transfers the
results on suspension squares: in a pointed quasicategory with fibers, a family of loop squares over
a simplicial subset extends to any larger family of objects. A functorial choice `τ` of loop squares
gives a loop functor `loopFunctor τ : C ⟶ C`.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits
open LeanFormalizations.Quasicategories (IsZero IsPointed)
open SSet (opFunctor opObjEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}}

/-- The square `q` is a pullback square with `L` at 00, `X` at 11 and zero objects at 10 and 01. -/
structure IsLoopSquare (L X : C _⦋0⦌) (q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) :
    Prop extends IsZeroSquare L X q where
  isPullbackSquare : IsPullbackSquare ((SSet.functionSpaceVertexEquiv _ C).symm q)

private theorem evalAtVertex_squaresOpIso (i j : Fin 2)
    (q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) :
    (evalAtVertex (squareShapeVertex i j) C.op).app _
        ((squaresOpIso C).hom.app _ (opObjEquiv.symm q)) =
      opObjEquiv.symm ((evalAtVertex (squareShapeVertex j.rev i.rev) C).app _ q) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (squaresOpIso_hom_comp_evalAtVertex i j) (op ⦋0⦌))
    (opObjEquiv.symm q)

/-- The opposite of a square with zero objects at 10 and 01 is such a square, with the vertices 00
and 11 exchanged. -/
theorem isZeroSquare_squaresOpIso_iff [C.Quasicategory] {X Y : C _⦋0⦌}
    {q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} :
    IsZeroSquare (C := C.op) (opObjEquiv.symm Y) (opObjEquiv.symm X)
      ((squaresOpIso C).hom.app _ (opObjEquiv.symm q)) ↔ IsZeroSquare X Y q := by
  have v (i j : Fin 2) (Z : C _⦋0⦌) : (evalAtVertex (squareShapeVertex i j) C.op).app _
      ((squaresOpIso C).hom.app _ (opObjEquiv.symm q)) = opObjEquiv.symm Z ↔
        (evalAtVertex (squareShapeVertex j.rev i.rev) C).app _ q = Z := by
    rw [evalAtVertex_squaresOpIso, opObjEquiv.symm.apply_eq_iff_eq]
  have z (i j : Fin 2) : IsZero C.op ((evalAtVertex (squareShapeVertex i j) C.op).app _
      ((squaresOpIso C).hom.app _ (opObjEquiv.symm q))) ↔
        IsZero C ((evalAtVertex (squareShapeVertex j.rev i.rev) C).app _ q) := by
    rw [evalAtVertex_squaresOpIso, isZero_op_iff]
  exact ⟨fun k => ⟨(v 1 1 X).1 k.one_one, (v 0 0 Y).1 k.zero_zero, (z 1 0).1 k.one_zero,
    (z 0 1).1 k.zero_one⟩, fun k => ⟨(v 0 0 Y).2 k.one_one, (v 1 1 X).2 k.zero_zero,
      (z 1 0).2 k.one_zero, (z 0 1).2 k.zero_one⟩⟩

/-- The opposite of a loop square is a suspension square. -/
theorem isSuspensionSquare_squaresOpIso_iff [C.Quasicategory] {L X : C _⦋0⦌}
    {q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} :
    IsSuspensionSquare (C := C.op) (opObjEquiv.symm X) (opObjEquiv.symm L)
      ((squaresOpIso C).hom.app _ (opObjEquiv.symm q)) ↔ IsLoopSquare L X q := by
  have h : IsPushoutSquare ((SSet.functionSpaceVertexEquiv _ C.op).symm
      ((squaresOpIso C).hom.app _ (opObjEquiv.symm q))) ↔
        IsPullbackSquare ((SSet.functionSpaceVertexEquiv _ C).symm q) := by
    obtain ⟨σ, rfl⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective q
    rw [squaresOpIso_hom_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      isPushoutSquare_oppositeSquare_iff]
  exact ⟨fun k => ⟨isZeroSquare_squaresOpIso_iff.1 k.toIsZeroSquare, h.1 k.isPushoutSquare⟩,
    fun k => ⟨isZeroSquare_squaresOpIso_iff.2 k.toIsZeroSquare, h.2 k.isPullbackSquare⟩⟩

/-- Let `C` be a pointed quasicategory in which every arrow has a cofiber. A family of suspension
squares over a simplicial subset extends to a larger family with given vertices at 00. -/
theorem exists_extension_isSuspensionSquare [C.Quasicategory] (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (a : A ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (ha : ∀ x : A _⦋0⦌, ∃ X S, IsSuspensionSquare X S (a.app _ x)) (b : B ⟶ C)
    (w : a ≫ evalAtVertex (squareShapeVertex 0 0) C = i ≫ b) :
    ∃ c : B ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C,
      (∀ x : B _⦋0⦌, ∃ X S, IsSuspensionSquare X S (c.app _ x)) ∧ i ≫ c = a ∧
        c ≫ evalAtVertex (squareShapeVertex 0 0) C = b := by
  have ht := trivialKanFibrations_suspensionSquares hC h
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms] at ht
  have hi : MorphismProperty.monomorphisms _ i := ‹Mono i›
  let a' := SSet.Subcomplex.lift a (range_le_suspensionSquares a ha)
  have ha' : a' ≫ (suspensionSquares C).ι = a := SSet.Subcomplex.lift_ι _ _
  have sq : CommSq a' i ((suspensionSquares C).ι ≫ evalAtVertex (squareShapeVertex 0 0) C) b :=
    ⟨by rw [← Category.assoc, ha', w]⟩
  obtain ⟨l, hl, hl'⟩ := ((ht i hi).sq_hasLift sq).exists_lift
  exact ⟨l ≫ (suspensionSquares C).ι, fun x => ⟨_, _, isSuspensionSquare_of_mem (l.app _ x)⟩,
    by rw [← Category.assoc, hl, ha'], by rw [Category.assoc, hl']⟩

/-- Let `C` be a pointed quasicategory in which every arrow has a fiber. A family of loop squares
over a simplicial subset extends to a larger family with given vertices at 11. -/
theorem exists_extension_isLoopSquare [C.Quasicategory] (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasFiber f) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (a : A ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (ha : ∀ x : A _⦋0⦌, ∃ L X, IsLoopSquare L X (a.app _ x)) (b : B ⟶ C)
    (w : a ≫ evalAtVertex (squareShapeVertex 1 1) C = i ≫ b) :
    ∃ c : B ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C,
      (∀ x : B _⦋0⦌, ∃ L X, IsLoopSquare L X (c.app _ x)) ∧ i ≫ c = a ∧
        c ≫ evalAtVertex (squareShapeVertex 1 1) C = b := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  obtain ⟨z, hz⟩ := hC
  obtain ⟨c, hc, h₁, h₂⟩ := exists_extension_isSuspensionSquare
    ⟨_, (isZero_op_iff z).2 hz⟩ (fun g => by
      obtain ⟨f, rfl⟩ := oppositeEdge_surjective g
      obtain ⟨σ, hσ, e⟩ := h f
      exact ⟨oppositeSquare σ, (isCofiberSequence_oppositeSquare_iff σ).2 hσ,
        (squareTopEdge_oppositeSquare σ).trans (congrArg oppositeEdge e)⟩)
    (opFunctor.map i) (opFunctor.map a ≫ (squaresOpIso C).hom) (fun x => by
      obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
      obtain ⟨L, X, hx⟩ := ha x
      exact ⟨_, _, isSuspensionSquare_squaresOpIso_iff.2 hx⟩)
    (opFunctor.map b) (by
      rw [Category.assoc, squaresOpIso_hom_comp_evalAtVertex, ← Functor.map_comp]
      exact (congrArg opFunctor.map w).trans (Functor.map_comp _ _ _))
  obtain ⟨d, hd⟩ := opFunctor.map_surjective (c ≫ (squaresOpIso C).inv)
  have hd' : opFunctor.map d ≫ (squaresOpIso C).hom = c := by rw [hd]; simp
  refine ⟨d, fun x => ?_, opFunctor.map_injective ?_, opFunctor.map_injective ?_⟩
  · obtain ⟨X, L, hx⟩ := hc (opObjEquiv.symm x)
    obtain ⟨X, rfl⟩ := opObjEquiv.symm.surjective X
    obtain ⟨L, rfl⟩ := opObjEquiv.symm.surjective L
    rw [← hd'] at hx
    exact ⟨L, X, isSuspensionSquare_squaresOpIso_iff.1 hx⟩
  · rw [Functor.map_comp, ← cancel_mono (squaresOpIso C).hom, Category.assoc, hd', h₁]
  · rw [Functor.map_comp, ← h₂, ← hd', Category.assoc, squaresOpIso_hom_comp_evalAtVertex]
    rfl

/-- A functorial choice of loop squares: the square of `x` is a loop square with `x` at the vertex
11. -/
structure IsLoopSection (τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) : Prop where
  comp_evalAtVertex_one_one : τ ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C
  isLoopSquare (x : C _⦋0⦌) :
    IsLoopSquare ((τ ≫ evalAtVertex (squareShapeVertex 0 0) C).app _ x) x (τ.app _ x)

/-- The definition of a functorial choice in terms of the squares as maps to `C`. -/
theorem isLoopSection_iff {τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} :
    IsLoopSection τ ↔ τ ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, let σ := (SSet.functionSpaceVertexEquiv _ C).symm (τ.app (op ⦋0⦌) x)
        IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
          IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPullbackSquare σ := by
  have ev (x : C _⦋0⦌) (v) : ((SSet.functionSpaceVertexEquiv _ C).symm (τ.app (op ⦋0⦌) x)).app
      (op ⦋0⦌) v = (evalAtVertex v C).app _ (τ.app _ x) := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  simp only [ev]
  exact ⟨fun h => ⟨h.1, fun x => ⟨(h.2 x).one_zero, (h.2 x).zero_one, (h.2 x).isPullbackSquare⟩⟩,
    fun h => ⟨h.1, fun x => ⟨⟨rfl, ConcreteCategory.congr_hom (NatTrans.congr_app h.1 (op ⦋0⦌)) x,
      (h.2 x).1, (h.2 x).2.1⟩, (h.2 x).2.2⟩⟩⟩

/-- In a pointed quasicategory where every arrow has a fiber, loop squares can be chosen
functorially. -/
theorem exists_isLoopSection [C.Quasicategory] (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasFiber f) :
    ∃ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C, IsLoopSection τ := by
  obtain ⟨τ, hτ, -, h₁⟩ := exists_extension_isLoopSquare hC h (⊥ : C.Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to _) (fun x => x.2.elim) (𝟙 C)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨τ, h₁, fun x => ?_⟩
  obtain ⟨L, X, hx⟩ := hτ x
  have h₀ := hx.zero_zero
  subst h₀
  obtain rfl : X = x := hx.one_one.symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) x)
  exact hx

/-- The loop functor of a functorial choice of loop squares: the vertex 00. -/
@[expose] noncomputable def loopFunctor (τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) : C ⟶ C :=
  τ ≫ evalAtVertex (squareShapeVertex 0 0) C

/-- The family of opposite squares in the opposite simplicial set. -/
@[expose] noncomputable def oppositeSection
    (τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) :
    C.op ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C.op :=
  opFunctor.map τ ≫ (squaresOpIso C).hom

/-- The vertices of the family of opposite squares. -/
theorem oppositeSection_comp_evalAtVertex (τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (i j : Fin 2) : oppositeSection τ ≫ evalAtVertex (squareShapeVertex i j) C.op =
      opFunctor.map (τ ≫ evalAtVertex (squareShapeVertex j.rev i.rev) C) := by
  rw [oppositeSection, Category.assoc, squaresOpIso_hom_comp_evalAtVertex, Functor.map_comp]

/-- The suspension functor of the opposite squares is the opposite of the loop functor. -/
theorem suspension_oppositeSection (τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) :
    suspension (oppositeSection τ) = opFunctor.map (loopFunctor τ) :=
  oppositeSection_comp_evalAtVertex τ 1 1

/-- The opposite of a functorial choice of loop squares is a functorial choice of suspension squares
in the opposite quasicategory. -/
theorem IsLoopSection.isSuspensionSection_oppositeSection [C.Quasicategory]
    {τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (h : IsLoopSection τ) :
    IsSuspensionSection (oppositeSection τ) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [oppositeSection_comp_evalAtVertex]
    exact (congrArg opFunctor.map h.1).trans (opFunctor.map_id C)
  · obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
    rw [oppositeSection_comp_evalAtVertex]
    exact isSuspensionSquare_squaresOpIso_iff.2 (h.2 x)

end HigherAlgebra.Pointed
