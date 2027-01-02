module

public import HigherAlgebra.FinitePointed.SubsetLevels
public import HigherToposTheory.Chapter5.FactorizationSystems
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Chosen subsets along a simplex

Let `x` be a simplex of the nerve of the category of finite pointed sets. The base change of the
category of finite pointed sets with a chosen subset along `x` is the nerve of the partially ordered
set of chosen subsets along the chain given by `x`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (nerveEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.FinitePointed.SubsetLevel

noncomputable section

variable {m : ℕ} (γ : ComposableArrows FinitePointed.{u} m)

/-- The map from the nerve of the chosen subsets along a chain to the simplex of its indices. -/
def levelMap : CategoryTheory.nerve (SubsetLevel γ) ⟶ Δ[m] where
  app _ := ↾fun F ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k ↦ (F.obj k).level, fun _ _ h ↦ (leOfHom (F.map (homOfLE h))).1⟩)
  naturality _ _ _ := rfl

/-- A functor to the finite pointed sets with a chosen subset is given by its underlying functor
and a compatible family of subsets. -/
private theorem exists_family {J : Type*} [Category J] (t : J ⥤ ChosenSubset.{u})
    (P : J ⥤ FinitePointed.{u}) (h : t ⋙ ChosenSubset.projection = P) :
    ∃ (T : ∀ k, Set (ULift.{u} (Fin (P.obj k).arity)))
      (hT : ∀ {k l} (f : k ⟶ l) (x y), (P.map f).toFun (some x) = some y → y ∈ T l → x ∈ T k),
      t = { obj := fun k ↦ ChosenSubset.mk (P.obj k) (T k)
            map := fun f ↦ ⟨P.map f, hT f⟩
            map_id := fun k ↦ Subtype.ext (P.map_id k)
            map_comp := fun f g ↦ Subtype.ext (P.map_comp f g) } := by
  subst h
  exact ⟨fun k ↦ (t.obj k).2, fun f ↦ (t.map f).2, rfl⟩

/-- The chosen subsets along a chain are the base change of the finite pointed sets with a chosen
subset along the simplex given by the chain. -/
theorem isPullback_levelMap :
    IsPullback (nerveMap (chosenSubsetFunctor γ)) (levelMap γ) (nerveMap ChosenSubset.projection)
      (SSet.yonedaEquiv.symm γ : Δ[m] ⟶ CategoryTheory.nerve FinitePointed.{u}) := by
  refine .of_forall_isPullback_app fun n ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext F
    rfl
  · rintro F F' ⟨h₁, h₂⟩
    have hl (k) : (F.obj k).level = (F'.obj k).level :=
      congrArg (fun s : (Δ[m] : SSet.{u}).obj n ↦ (stdSimplex.objEquiv s).toOrderHom k) h₂
    have hs (k) : (F.obj k).toChosenSubset = (F'.obj k).toChosenSubset :=
      congrArg (fun G : ComposableArrows ChosenSubset.{u} _ ↦ G.obj k) h₁
    have ho (k) : F.obj k = F'.obj k := by
      have h₁ := hl k
      have h₂ := hs k
      revert h₁ h₂
      generalize F.obj k = a
      generalize F'.obj k = b
      obtain ⟨l, S⟩ := a
      obtain ⟨l', S'⟩ := b
      rintro (rfl : l = l') h
      exact congrArg (SubsetLevel.mk l) (eq_of_heq (Sigma.mk.inj h).2)
    exact CategoryTheory.Functor.ext ho fun _ _ _ ↦ Subsingleton.elim _ _
  · intro t s h
    let σ := (stdSimplex.objEquiv s).toOrderHom
    let P : Fin (n.unop.len + 1) ⥤ FinitePointed.{u} := σ.monotone.functor ⋙ γ
    have h' : t ⋙ ChosenSubset.projection = P := h
    obtain ⟨T, hT, ht⟩ := exists_family t P h'
    refine ⟨Monotone.functor (f := fun k ↦ (⟨σ k, T k⟩ : SubsetLevel γ)) fun k l hkl ↦
      ⟨σ.monotone hkl, hT (homOfLE hkl)⟩, ?_, ?_⟩
    · exact ht.symm
    · exact (Equiv.symm_apply_eq _).2 (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ rfl))

/-- An edge between two chosen subsets at the same index is constant in the simplex of indices. -/
theorem exists_nerveEdge_levelMap {γ : ComposableArrows FinitePointed.{u} m}
    {a b : SubsetLevel γ} (hab : a ≤ b) (h : a.level = b.level) :
    ∃ y, nerveEdge (homOfLE hab) ≫ levelMap γ = SSet.const y := by
  refine ⟨stdSimplex.obj₀Equiv.symm a.level, SSet.yonedaEquiv.injective ?_⟩
  refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun k ↦ ?_)))
  have e : SSet.yonedaEquiv (nerveEdge (homOfLE hab) ≫ levelMap γ) =
      (levelMap γ).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE hab)) := by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg _ (Equiv.apply_symm_apply _ _)
  rw [e]
  fin_cases k
  · rfl
  · exact h.symm

end

end HigherAlgebra.FinitePointed.SubsetLevel
