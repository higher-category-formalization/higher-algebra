module

public import HigherAlgebra.FinitePointed.ChosenSubset
public import HigherAlgebra.Operad.InfinityOperad

/-!
# Projections to chosen subsets

A chosen subset `S` of a finite pointed set `M` gives an inert map from `M` to the pointed set with
ordinary elements `S`, which sends all elements outside `S` to the basepoint. In the category of
finite pointed sets with a chosen subset, this map is a reflection of `(M, S)` in the full
subcategory of the objects with all elements chosen.

## Main results

* `exists_isInert_inverseImage`: every chosen subset is the inverse image of all ordinary elements
  under an inert map.
* `existsUnique_lift_comp`: the inert map is a reflection.
-/

public section

open CategoryTheory HigherAlgebra.Operad

universe u

namespace HigherAlgebra.FinitePointed.ChosenSubset

variable {M N L : FinitePointed.{u}}

/-- Every chosen subset is the inverse image of all ordinary elements under an inert map. -/
theorem exists_isInert_inverseImage (A : ChosenSubset.{u}) :
    ∃ (N : FinitePointed.{u}) (α : A.1 ⟶ N), IsInert α ∧
      inverseImage (allInputs.obj N) α = A := by
  classical
  obtain ⟨M, S⟩ := A
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin S
  let α : M ⟶ FinitePointed.obj n :=
    ⟨fun x ↦ x.elim none fun x ↦ if h : x ∈ S then some ⟨ε ⟨x, h⟩⟩ else none, rfl⟩
  have hα (x : ULift.{u} (Fin M.arity)) (y) : α.toFun (some x) = some y ↔
      ∃ h : x ∈ S, ε ⟨x, h⟩ = y.down := by
    change (if h : x ∈ S then some (ULift.up.{u} (ε ⟨x, h⟩)) else none) = some y ↔ _
    split_ifs with h
    · simp only [Option.some.injEq, h, exists_true_left]
      exact ⟨fun h ↦ congrArg ULift.down h, fun h ↦ ULift.down_injective h⟩
    · simp [h]
  refine ⟨_, α, fun y ↦ ⟨some (ε.symm y.down).1, (hα _ _).2 ⟨(ε.symm y.down).2, by simp⟩, ?_⟩, ?_⟩
  · rintro (_ | x) hx
    · cases hx
    · obtain ⟨h, h'⟩ := (hα x y).1 hx
      rw [← h', ε.symm_apply_apply]
  · refine congrArg (Sigma.mk M) (Set.ext fun x ↦ ?_)
    constructor
    · rintro ⟨y, -, hy⟩
      exact ((hα x y).1 hy).1
    · exact fun h ↦ ⟨⟨ε ⟨x, h⟩⟩, Set.mem_univ _, (hα x _).2 ⟨h, rfl⟩⟩

/-- Every map from the inverse image under an inert map `α` to an object with all elements chosen
factors in exactly one way through `α`. -/
theorem existsUnique_lift_comp {α : M ⟶ N} (hα : IsInert α)
    (g : inverseImage (allInputs.obj N) α ⟶ allInputs.obj L) :
    ∃! β : N ⟶ L, lift (allInputs.obj N) α ≫ allInputs.map β = g := by
  choose σ hσ hσ' using hα
  have hs (y) : ∃ x, σ y = some x := by
    cases h : σ y with
    | none =>
      have := hσ y
      rw [h, show α.toFun none = none from α.map_point] at this
      cases this
    | some x => exact ⟨x, rfl⟩
  let β : N ⟶ L := ⟨fun y ↦ y.elim none fun y ↦ g.1.toFun (σ y), rfl⟩
  have hβ : lift (allInputs.obj N) α ≫ allInputs.map β = g := by
    refine Subtype.ext (Pointed.Hom.ext (funext fun x ↦ ?_))
    change β.toFun (α.toFun x) = g.1.toFun x
    rcases x with _ | x
    · exact (congrArg β.toFun α.map_point).trans (β.map_point.trans g.1.map_point.symm)
    · cases h : α.toFun (some x) with
      | some y =>
        exact (congrArg β.toFun h).trans (congrArg g.1.toFun (hσ' y _ h).symm)
      | none =>
        refine (congrArg β.toFun h).trans (β.map_point.trans ?_)
        cases h' : g.1.toFun (some x) with
        | none => rfl
        | some z =>
          obtain ⟨y, -, hy⟩ := g.2 x z h' (Set.mem_univ _)
          rw [h] at hy
          cases hy
  refine ⟨β, hβ, fun γ hγ ↦ Pointed.Hom.ext (funext fun y ↦ ?_)⟩
  rcases y with _ | y
  · exact γ.map_point.trans β.map_point.symm
  · have h := congrArg (fun f ↦ f.1.toFun (σ y)) (hγ.trans hβ.symm)
    change γ.toFun (α.toFun (σ y)) = β.toFun (α.toFun (σ y)) at h
    rwa [hσ y] at h

/-- Every pointed map gives a map between the objects with all elements chosen. -/
instance : allInputs.{u}.Full := ⟨fun f ↦ ⟨f.1, rfl⟩⟩

/-- A map between objects with all elements chosen is determined by its pointed map. -/
instance : allInputs.{u}.Faithful := ⟨fun h ↦ congrArg Subtype.val h⟩

/-- A finite pointed set is determined by the object with all its elements chosen. -/
theorem allInputs_obj_injective : Function.Injective allInputs.{u}.obj := fun _ _ h ↦
  congrArg Sigma.fst h

end HigherAlgebra.FinitePointed.ChosenSubset
