module

public import HigherAlgebra.FinitePointed.Defs
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The smash product of finite pointed sets

The ordinary elements of the smash product of ⟨m⟩ and ⟨n⟩ form an m by n grid in row-major
order. A pair survives the smash of two maps precisely when both images are ordinary elements.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HigherAlgebra.FinitePointed

/-- Number the pair `(i, j)` by `j + n * i` in zero-based coordinates. -/
def smashPair {m n : ℕ} :
    ULift.{u} (Fin m) × ULift.{u} (Fin n) ≃ ULift.{u} (Fin (m * n)) :=
  (Equiv.prodCongr Equiv.ulift Equiv.ulift).trans (finProdFinEquiv.trans Equiv.ulift.symm)

/-- The smash bifunctor of finite pointed sets with lexicographic numbering. -/
def smashFunctor : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u} := by
  let smashMap {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N') :
      obj (M.arity * N.arity) ⟶ obj (M'.arity * N'.arity) :=
    ⟨fun x ↦ x.bind fun k ↦
      let ij := smashPair.symm k
      (f.toFun (some ij.1)).bind fun i ↦
        (g.toFun (some ij.2)).map fun j ↦ smashPair (i, j), rfl⟩

  exact {
    obj X := obj (X.1.arity * X.2.arity)
    map h := smashMap h.1 h.2
    map_id X := by
      apply Pointed.Hom.ext
      funext x
      cases x with
      | none => rfl
      | some k =>
        obtain ⟨⟨i, j⟩, rfl⟩ := smashPair.surjective k
        simp only [smashMap, Option.bind_some, Equiv.symm_apply_apply]
        rfl
    map_comp {X Y Z} f g := by
      apply Pointed.Hom.ext
      funext x
      cases x with
      | none => rfl
      | some k =>
        obtain ⟨⟨i, j⟩, rfl⟩ := smashPair.surjective k
        change _ = (smashMap g.1 g.2).toFun
          ((smashMap f.1 f.2).toFun (some (smashPair (i, j))))
        simp only [smashMap, Option.bind_some, Equiv.symm_apply_apply]
        change ((g.1.toFun (f.1.toFun (some i))).bind fun a ↦
          (g.2.toFun (f.2.toFun (some j))).map fun b ↦ smashPair (a, b)) = _
        cases f.1.toFun (some i) with
        | none => rw [g.1.map_point]; rfl
        | some a =>
          cases f.2.toFun (some j) with
          | none =>
            rw [g.2.map_point]
            simp
          | some b => simp only [Option.bind_some, Option.map_some, Equiv.symm_apply_apply]
  }

variable {M M' N N' : FinitePointed.{u}}

/-- A pair maps to the basepoint when either image is the basepoint. Otherwise use the
second target arity to number the pair of images. -/
theorem smashFunctor_map_pair (f : M ⟶ M') (g : N ⟶ N')
    (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity)) :
    (smashFunctor.map (CategoryTheory.Prod.mkHom f g)).toFun (some (smashPair (i, j))) =
      ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map fun b ↦ smashPair (a, b)) := by
  simp only [smashFunctor, Option.bind_some, Equiv.symm_apply_apply]

end HigherAlgebra.FinitePointed
