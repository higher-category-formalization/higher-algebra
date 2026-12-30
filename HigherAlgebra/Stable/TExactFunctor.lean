module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherToposTheory.Chapter1.FullSubcategory
import HigherAlgebra.Limits.PullbackCancellation

/-!
# Exact functors and degree bounds

Restriction to a full subcategory can be tested on objects. An exact functor
between stable quasicategories sends suspension squares to suspension squares.
This propagates preservation of a bound at zero to all integer degrees.
-/

public section

open CategoryTheory HigherToposTheory MonoidalCategory Opposite
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk objEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} {F : C ⟶ D}

/-- A simplicial map restricts to a map of full subcategories precisely when
it sends the objects of the first class into the second. -/
theorem restrictsTo_iff_map_objects (F : C ⟶ D) (P : ObjectProperty C.HomotopyCategory)
    (R : ObjectProperty D.HomotopyCategory) :
    (∃ G : (fullSubcategory C P : SSet.{u}) ⟶ fullSubcategory D R,
      G ≫ (fullSubcategory D R).ι = (fullSubcategory C P).ι ≫ F) ↔
      ∀ X, P X → R ((SSet.mapHomotopyCategory F).obj X) := by
  constructor
  · rintro ⟨G, hG⟩ X hX
    induction X using SSet.HomotopyCategory.rec with
    | mk x =>
      let a : (fullSubcategory C P : SSet.{u}) _⦋0⦌ :=
        ⟨x, (mem_fullSubcategory_obj_zero P x).mpr hX⟩
      have ha : (G.app (op ⦋0⦌) a).val = F.app (op ⦋0⦌) x :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋0⦌)) a :)
      change R (mk (F.app (op ⦋0⦌) x))
      rw [← ha]
      exact (mem_fullSubcategory_obj_zero R _).mp (G.app _ a).property
  · intro h
    let f := (fullSubcategory C P).ι ≫ F
    have hf := range_le_fullSubcategory_of_vertices R f fun a =>
      h _ ((mem_fullSubcategory_obj_zero P _).mp a.property)
    exact ⟨SSet.Subcomplex.lift f hf, SSet.Subcomplex.lift_ι _ _⟩

private abbrev step (x y : C _⦋0⦌) : Prop :=
  ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, Pointed.IsCofiberSequence σ ∧
    IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
    σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = x ∧ σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = y

private theorem next (hC : IsStable C) (x : C _⦋0⦌) : ∃ y, step x y := by
  obtain ⟨z, hz⟩ := hC.1
  obtain ⟨e, hx, he⟩ := LeanFormalizations.Quasicategories.IsFinal.exists_hom hz.2 x
  obtain ⟨σ, hσ, h⟩ := hC.hasCofiber (SSet.yonedaEquiv.symm e)
  obtain ⟨a, _, _, _, hs⟩ := HigherAlgebra.Limits.exists_isSquareWithSides σ
  have ha : a.edge = e := SSet.yonedaEquiv.symm.injective (hs.left.trans h)
  refine ⟨_, σ, hσ, ?_, ?_, rfl⟩
  · rw [← a.tgt_eq, ha, he]
    exact hz
  · exact a.src_eq.symm.trans ((congrArg _ ha).trans hx)

private theorem previous (hC : IsStable C) (y : C _⦋0⦌) : ∃ x, step x y := by
  obtain ⟨z, hz⟩ := hC.1
  obtain ⟨e, he, hy⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hz.1 y
  obtain ⟨σ, hσ, h⟩ := hC.hasFiber (SSet.yonedaEquiv.symm e)
  obtain ⟨_, _, a, _, hs⟩ := HigherAlgebra.Limits.exists_isSquareWithSides σ
  have ha : a.edge = e := SSet.yonedaEquiv.symm.injective (hs.bottom.trans h)
  refine ⟨_, σ, (hC.isFiberSequence_iff_isCofiberSequence _).mp hσ, ?_, rfl, ?_⟩
  · rw [← a.src_eq, ha, he]
    exact hz
  · exact a.tgt_eq.symm.trans ((congrArg _ ha).trans hy)

private theorem step_map (hC : IsStable C) (hD : IsStable D) (hF : IsExact F)
    {x y : C _⦋0⦌} (h : step x y) : step (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) := by
  obtain ⟨σ, hσ, hz, rfl, rfl⟩ := h
  exact ⟨σ ≫ F, hF.isCofiberSequence_comp hC hD hσ, hF.isZero_app hz, rfl, rfl⟩

private theorem sequenceThrough (hC : IsStable C) (x : C _⦋0⦌) :
    ∃ s : ℤ → C _⦋0⦌, (∀ k, step (s k) (s (k + 1))) ∧ s 0 = x := by
  choose f hf using next hC
  choose g hg using previous hC
  let s : ℤ → C _⦋0⦌ := fun k =>
    Int.casesOn (motive := fun _ => C _⦋0⦌) k (fun n => f^[n] x) (fun n => g^[n + 1] x)
  refine ⟨s, ?_, rfl⟩
  rintro (n | n)
  · change step (f^[n] x) (f^[n + 1] x)
    rw [Function.iterate_succ_apply']
    exact hf _
  · cases n with
    | zero => exact hg x
    | succ n =>
      change step (g^[n + 1 + 1] x) (g^[n + 1] x)
      rw [Function.iterate_succ_apply']
      exact hg _

/-- For an exact functor, the restriction test for a pair of full subcategories
is equivalent to the test for all their shifts, defined by suspension sequences. -/
theorem restrictsTo_suspension_shifts_iff (hC : IsStable C) (hD : IsStable D) (hF : IsExact F)
    (P : ObjectProperty C.HomotopyCategory) (R : ObjectProperty D.HomotopyCategory) :
    let shift {E : SSet.{u}} (A : ObjectProperty E.HomotopyCategory) (n : ℤ) :
        ObjectProperty E.HomotopyCategory := fun X =>
      ∃ s : ℤ → E _⦋0⦌, (∀ k, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E,
        Pointed.IsCofiberSequence σ ∧ IsZero E (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = s k ∧
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = s (k + 1)) ∧
        A (mk (s 0)) ∧ mk (s n) = X
    (∀ X, P X → R ((SSet.mapHomotopyCategory F).obj X)) ↔
      ∀ n : ℤ, ∃ G : (fullSubcategory C (shift P n) : SSet.{u}) ⟶ fullSubcategory D (shift R n),
        G ≫ (fullSubcategory D (shift R n)).ι = (fullSubcategory C (shift P n)).ι ≫ F := by
  intro shift
  constructor
  · intro h n
    apply (restrictsTo_iff_map_objects F (shift P n) (shift R n)).mpr
    rintro _ ⟨s, hs, hx, rfl⟩
    exact ⟨fun k => F.app (op ⦋0⦌) (s k), fun k => step_map hC hD hF (hs k), h _ hx, rfl⟩
  · intro h X hX
    induction X using SSet.HomotopyCategory.rec with
    | mk x =>
      obtain ⟨s, hs, e⟩ := sequenceThrough hC x
      have hx : shift P 0 (mk x) := ⟨s, hs, e.symm ▸ hX, congrArg mk e⟩
      obtain ⟨t, _, ht, eq⟩ :=
        (restrictsTo_iff_map_objects F (shift P 0) (shift R 0)).mp (h 0) _ hx
      exact eq ▸ ht

/-- Suppose two families of degree bounds satisfy the suspension rule:
the bound at degree n + 1 on an object is the bound at degree n on its
suspension. An exact functor preserving degree zero preserves every degree. -/
theorem IsExact.maps_degree_bounds (hF : IsExact F) (hC : IsStable C) (hD : IsStable D)
    (P : ℤ → ObjectProperty C.HomotopyCategory) (R : ℤ → ObjectProperty D.HomotopyCategory)
    (hP : ∀ (n : ℤ) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), Pointed.IsCofiberSequence σ →
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) →
      (P (n + 1) (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) ↔
        P n (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))))
    (hR : ∀ (n : ℤ) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D), Pointed.IsCofiberSequence σ →
      IsZero D (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) →
      (R (n + 1) (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) ↔
        R n (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))))
    (h : ∀ X, P 0 X → R 0 ((SSet.mapHomotopyCategory F).obj X)) :
    ∀ n X, P n X → R n ((SSet.mapHomotopyCategory F).obj X) := by
  have move (n : ℤ) {x y : C _⦋0⦌} (s : step x y) :
      (P (n + 1) (mk x) ↔ P n (mk y)) ∧
      (R (n + 1) (mk (F.app (op ⦋0⦌) x)) ↔ R n (mk (F.app (op ⦋0⦌) y))) := by
    obtain ⟨σ, hσ, hz, rfl, rfl⟩ := s
    exact ⟨hP n σ hσ hz, hR n (σ ≫ F) (hF.isCofiberSequence_comp hC hD hσ) (hF.isZero_app hz)⟩
  intro n
  induction n using Int.induction_on with
  | zero => exact h
  | succ n ih =>
    intro X
    induction X using SSet.HomotopyCategory.rec with
    | mk x =>
      obtain ⟨y, s⟩ := next hC x
      obtain ⟨a, b⟩ := move n s
      exact fun hx => b.mpr (ih _ (a.mp hx))
  | pred n ih =>
    intro Y
    induction Y using SSet.HomotopyCategory.rec with
    | mk y =>
      obtain ⟨x, s⟩ := previous hC y
      obtain ⟨a, b⟩ := move (-(n : ℤ) - 1) s
      rw [sub_add_cancel] at a b
      exact fun hy => b.mp (ih _ (a.mpr hy))

end HigherAlgebra.Stable
