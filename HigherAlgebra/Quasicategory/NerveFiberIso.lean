module

public import HigherAlgebra.Quasicategory.NerveFiber
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Fibers of nerves

Let `F : E ⥤ C` be a functor of ordinary categories and `M` an object of `C`. The strict fiber over
`M` of the nerve of `F` is the nerve of the category `F.Fiber M` of objects over `M` and morphisms
over the identity of `M`. We prove this for every category `D` with a functor to `F.Fiber M` that is
fully faithful and bijective on objects (`exists_iso_nerveFiber`). The category `D` may have its
objects and morphisms in different universes.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe v u

namespace HigherAlgebra.Quasicategory

variable {D : Type u} [Category.{v} D] {E C : Type (max u v)} [SmallCategory E] [SmallCategory C]
  {F : E ⥤ C} {M : C}

/-- A diagram in `E` over the constant diagram at `M` comes from a diagram in `D`, if `D` is
isomorphic to the category of objects over `M`. -/
private theorem exists_comp_eq (G : D ⥤ F.Fiber M) [G.Full] [G.Faithful]
    (hG : Function.Surjective G.obj) {J : Type*} [Category* J] (s : J ⥤ E)
    (hs : s ⋙ F = (Functor.const J).obj M) :
    ∃ t : J ⥤ D, t ⋙ G ⋙ Functor.Fiber.fiberInclusion = s := by
  let s' : J ⥤ F.Fiber M := Functor.Fiber.inducedFunctor hs
  choose X hX using fun j ↦ hG (s'.obj j)
  let t : J ⥤ D :=
    { obj := X
      map := fun f ↦ G.preimage (eqToHom (hX _) ≫ s'.map f ≫ eqToHom (hX _).symm)
      map_id := fun j ↦ G.map_injective (by simp)
      map_comp := fun f g ↦ G.map_injective (by simp) }
  have ht : t ⋙ G = s' := CategoryTheory.Functor.ext hX fun i j f ↦ by simp [t]
  exact ⟨t, by rw [← Functor.assoc, ht]; rfl⟩

/-- Let `G : D ⥤ F.Fiber M` be fully faithful and bijective on objects. Then the nerve of `D` is
isomorphic to the strict fiber over `M` of the nerve of `F`. -/
theorem exists_iso_nerveFiber (G : D ⥤ F.Fiber M) [G.Full] [G.Faithful]
    (hG : Function.Bijective G.obj) :
    ∃ e : (nerve D : SSet.{max u v}) ≅ nerveFiber (nerveMap.{max u v, max u v} F) M,
      ∀ (n : SimplexCategoryᵒᵖ) (s : (nerve D).obj n),
        (e.hom ≫ nerveFiberι _ M).app n s = s ⋙ G ⋙ Functor.Fiber.fiberInclusion := by
  let I : D ⥤ E := G ⋙ Functor.Fiber.fiberInclusion
  let g : (nerve D : SSet.{max u v}) ⟶ nerve E :=
    { app n := ↾fun s : ComposableArrows D _ ↦ (s ⋙ I : ComposableArrows E _) }
  have hI : Function.Injective I.obj := Functor.Fiber.fiberInclusion_obj_inj.comp hG.1
  have sq : IsPullback g (stdSimplex.isTerminalObj₀.from _) (nerveMap.{max u v, max u v} F)
      (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{max u v}) ⟶ nerve C) := by
    refine IsPullback.of_forall_isPullback_app fun n ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
    · ext s
      exact congrArg (s ⋙ G ⋙ ·) Functor.Fiber.fiberInclusion_comp_eq_const
    · rintro s t ⟨h, -⟩
      refine CategoryTheory.Functor.ext (fun i ↦ hI (Functor.congr_obj h i)) fun i j f ↦
        I.map_injective ?_
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact Functor.congr_hom h f
    · intro s x hx
      obtain ⟨t, ht⟩ := exists_comp_eq G hG.2 (J := Fin (n.unop.len + 1)) s hx
      exact ⟨t, ht, SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  exact ⟨sq.isoPullback, fun n s ↦
    ConcreteCategory.congr_hom (congr_app sq.isoPullback_hom_fst n) s⟩

end HigherAlgebra.Quasicategory
