module

public import HigherAlgebra.Operad.InfinityOperad

/-!
# Inert morphisms as projections

Number the ordinary inputs with non-basepoint image by their outputs.
The remaining ordinary inputs form the discarded block of the projection.
-/

public section

open CategoryTheory

universe u

namespace HigherAlgebra.FinitePointed

variable {X Y : FinitePointed.{u}}

/-- The restriction to the inputs with ordinary image is a bijection onto the outputs. -/
private theorem ordinary_bijection (f : X ⟶ Y) (hf : IsInert f) :
    ∃ e : Fin Y.arity ≃ {x : ULift.{u} (Fin X.arity) // f.toFun (some x) ≠ none},
      ∀ i, f.toFun (some (e i).val) = some ⟨i⟩ := by
  let A := {x : ULift.{u} (Fin X.arity) // f.toFun (some x) ≠ none}
  let g (x : A) := ((f.toFun (some x.val)).get (Option.isSome_iff_ne_none.mpr x.property)).down
  have hg (x : A) : f.toFun (some x.val) = some ⟨g x⟩ := (Option.some_get _).symm
  have bij : Function.Bijective g := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply Option.some.inj
      exact (hf ⟨g x⟩).unique (hg x) (h.symm ▸ hg y)
    · intro i
      obtain ⟨x, hx, _⟩ := hf ⟨i⟩
      cases x with
      | none => exact absurd (f.map_point.symm.trans hx) (Option.some_ne_none _).symm
      | some x =>
        let a : A := ⟨x, hx ▸ Option.some_ne_none _⟩
        exact ⟨a, congrArg ULift.down (Option.some.inj ((hg a).symm.trans hx))⟩
  let e := Equiv.ofBijective g bij
  refine ⟨e.symm, fun i => (hg (e.symm i)).trans ?_⟩
  exact congrArg (fun j => some (ULift.up j)) (e.apply_symm_apply i)

/-- A pointed map is inert precisely when reordering its inputs turns it into
the projection keeping the initial block and discarding the final block. -/
theorem isInert_iff_projection (X Y : FinitePointed.{u}) (f : X ⟶ Y) :
    IsInert f ↔ ∃ (k : ℕ) (e : FinitePointed.obj (Y.arity + k) ≅ X),
      ∀ j : ULift.{u} (Fin (Y.arity + k)), (e.hom ≫ f).toFun (some j) =
        if h : j.down.val < Y.arity then some ⟨⟨j.down.val, h⟩⟩ else none := by
  classical
  constructor
  · intro hf
    obtain ⟨a, ha⟩ := ordinary_bijection f hf
    let p (x : ULift.{u} (Fin X.arity)) := f.toFun (some x) ≠ none
    let b := (Fintype.equivFin {x // ¬p x}).symm
    let k := Fintype.card {x // ¬p x}
    let d : ULift.{u} (Fin (Y.arity + k)) ≃ ULift.{u} (Fin X.arity) :=
      Equiv.ulift.trans (finSumFinEquiv.symm.trans
        ((Equiv.sumCongr a b).trans (Equiv.sumCompl p)))
    let e := typeToPointed.mapIso d.toIso
    refine ⟨k, ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩, ?_⟩
    rintro ⟨j⟩
    change f.toFun (some (d ⟨j⟩)) =
      if h : j.val < Y.arity then some ⟨⟨j.val, h⟩⟩ else none
    induction j using Fin.addCases with
    | left i =>
      simp only [d, Equiv.trans_apply, Equiv.ulift_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, Fin.val_castAdd,
        dite_eq_left i.isLt]
      exact ha i
    | right i =>
      simp only [d, Equiv.trans_apply, Equiv.ulift_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, Fin.val_natAdd,
        dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
      exact not_not.mp (b i).property
  · rintro ⟨k, e, he⟩ i
    let j : ULift.{u} (Fin (Y.arity + k)) := ⟨Fin.castAdd k i.down⟩
    refine ⟨e.hom.toFun (some j), (he j).trans (dite_eq_left i.down.isLt), ?_⟩
    intro x hx
    have h : e.hom.toFun (e.inv.toFun x) = x :=
      congrArg (fun g : X ⟶ X => g.toFun x) e.inv_hom_id
    rw [← h] at hx ⊢
    apply congrArg e.hom.toFun
    cases hy : e.inv.toFun x with
    | none =>
      rw [hy] at hx
      exact absurd ((e.hom ≫ f).map_point.symm.trans hx) (Option.some_ne_none _).symm
    | some y =>
      rw [hy] at hx
      have eq := (he y).symm.trans hx
      split at eq
      · exact congrArg some (ULift.down_injective
          (Fin.ext (congrArg (fun z => z.down.val) (Option.some.inj eq))))
      · contradiction

end HigherAlgebra.FinitePointed
