module

public import HigherAlgebra.ColoredOperad.Basic
public import Mathlib.Order.Sigma

/-!
# The associative colored operad

An operation orders its inputs. Substitution orders the blocks first, then the inputs in
each block. The equivalence presenting the fibers transports this order to the input type.
-/

@[expose] public section

universe w

namespace HigherAlgebra.ColoredOperad

variable {I J : Type w} {F : J → Type w}

/-- Order the inputs lexicographically by block and then by position within the block. -/
@[instance_reducible]
noncomputable def substitutionOrder (e : (Σ j, F j) ≃ I) (φ : ∀ j, LinearOrder (F j))
    (ψ : LinearOrder J) : LinearOrder I :=
  let _ : LinearOrder J := ψ
  let : ∀ j, LinearOrder (F j) := φ
  LinearOrder.lift' (fun i ↦ toLex (e.symm i)) (toLex.injective.comp e.symm.injective)

/-- The comparison of two inputs in the order obtained by substitution. -/
theorem substitutionOrder_lt_iff (e : (Σ j, F j) ≃ I) (φ : ∀ j, LinearOrder (F j))
    (ψ : LinearOrder J) (j k : J) (a : F j) (b : F k) :
    (substitutionOrder e φ ψ).lt (e ⟨j, a⟩) (e ⟨k, b⟩) ↔
      ψ.lt j k ∨ ∃ h : j = k, (φ k).lt (h ▸ a) b := by
  let _ : LinearOrder J := ψ
  let : ∀ j, LinearOrder (F j) := φ
  change toLex (e.symm (e ⟨j, a⟩)) < toLex (e.symm (e ⟨k, b⟩)) ↔ _
  rw [e.symm_apply_apply, e.symm_apply_apply, Sigma.Lex.lt_def]
  rfl

/-- The associative operad has one color and a linear order of the inputs for each operation. -/
noncomputable def associative : ColoredOperad.{0, w, w} PUnit (fun I _ _ _ ↦ LinearOrder I) where
  one _ := inferInstance
  comp := by
    intro I J _ _ F _ e X W Y Z h φ ψ
    exact substitutionOrder e φ ψ
  comp_one := by
    intro I _ X Y φ
    apply LinearOrder.ext_lt
    intro a b
    let _ := φ
    refine (substitutionOrder_lt_iff (Equiv.uniqueSigma fun _ : PUnit ↦ I)
      (fun _ ↦ φ) inferInstance PUnit.unit PUnit.unit a b).trans ?_
    simp
  one_comp := by
    intro I _ X Y φ
    apply LinearOrder.ext_lt
    intro a b
    let _ := φ
    refine (substitutionOrder_lt_iff (Equiv.sigmaPUnit I)
      (fun _ ↦ inferInstance) φ a b PUnit.unit PUnit.unit).trans ?_
    simp
  assoc := by
    intro I J K _ _ _ G F H _ _ _ g f h r hr W X Y Z φ ψ χ
    apply LinearOrder.ext_lt
    intro i i'
    obtain ⟨⟨j, x⟩, rfl⟩ := g.surjective i
    obtain ⟨⟨j', y⟩, rfl⟩ := g.surjective i'
    obtain ⟨⟨k, a⟩, rfl⟩ := f.surjective j
    obtain ⟨⟨l, b⟩, rfl⟩ := f.surjective j'
    rw [substitutionOrder_lt_iff g, substitutionOrder_lt_iff f, hr, hr,
      substitutionOrder_lt_iff h]
    -- Both comparisons first examine the outer block. Within a block they compare
    -- the middle indices, and only within a single middle fiber do they use φ.
    by_cases hk : k = l
    · subst l
      have hlt : ¬ χ.lt k k := @lt_irrefl _ χ.toPreorder k
      simp only [hlt, false_or]
      rw [substitutionOrder_lt_iff (r k)]
      by_cases ha : a = b
      · subst b
        simp
      · simp [ha, f.injective.eq_iff]
    · simp [hk, f.injective.eq_iff]

/-- Relabelling an operation pulls its order back along the given equivalence. -/
theorem associative_relabel [Finite I] [Finite J] (σ : I ≃ J) (φ : LinearOrder J) :
    associative.relabel σ (X := fun _ ↦ PUnit.unit) (X' := fun _ ↦ PUnit.unit)
      (Y := PUnit.unit) (fun _ ↦ rfl) φ = LinearOrder.lift' σ σ.injective := by
  let := φ
  apply LinearOrder.ext_lt
  intro a b
  change toLex (⟨σ a, PUnit.unit⟩ : Σ _ : J, PUnit.{w + 1}) <
    toLex (⟨σ b, PUnit.unit⟩ : Σ _ : J, PUnit.{w + 1}) ↔ σ a < σ b
  simp [Sigma.Lex.lt_def]
  rfl

end HigherAlgebra.ColoredOperad
