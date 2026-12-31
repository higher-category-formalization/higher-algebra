module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Yoneda
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Corepresentable functors to abelian groups

A natural bijection from a corepresentable functor to the underlying sets of a functor to
abelian groups respects addition. Indeed, the functor preserves finite products, so it is
additive, and the bijection evaluates morphisms at the universal element.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HigherAlgebra.Additive

/-- On a preadditive category with finite products, a natural isomorphism of the underlying
sets of two functors to abelian groups lifts to the groups if the first underlying functor
is corepresentable. -/
theorem exists_iso_of_corepresentable {D : Type u} [Category.{w} D] [Preadditive D]
    [HasFiniteProducts D] {F G : D ⥤ AddCommGrpCat.{v}} {S : D}
    (h : (F ⋙ forget AddCommGrpCat).CorepresentableBy S)
    (e : F ⋙ forget AddCommGrpCat ≅ G ⋙ forget AddCommGrpCat) :
    ∃ i : F ≅ G, Functor.isoWhiskerRight i (forget AddCommGrpCat) = e := by
  have : HasFiniteBiproducts D := HasFiniteBiproducts.of_hasFiniteProducts
  have add {H : D ⥤ AddCommGrpCat.{v}} (a : (H ⋙ forget AddCommGrpCat).CorepresentableBy S)
      {X : D} (f g : S ⟶ X) : a.homEquiv (f + g) = a.homEquiv f + a.homEquiv g := by
    have := a.isCorepresentable
    have := preservesFiniteLimits_of_reflects_of_preserves H (forget AddCommGrpCat)
    have := Functor.additive_of_preserves_binary_products H
    rw [a.homEquiv_eq (f + g), a.homEquiv_eq f, a.homEquiv_eq g, Functor.comp_map, H.map_add]
    rfl
  let E (X : D) : F.obj X ≃+ G.obj X :=
    { (e.app X).toEquiv with
      map_add' := by
        intro x y
        obtain ⟨f, rfl⟩ := h.homEquiv.surjective x
        obtain ⟨g, rfl⟩ := h.homEquiv.surjective y
        exact (congrArg (e.app X).toEquiv (add h f g).symm).trans (add (h.ofIso e) f g) }
  refine ⟨NatIso.ofComponents (fun X ↦ (E X).toAddCommGrpIso) ?_, ?_⟩
  · intro X Y f
    exact AddCommGrpCat.ext fun x ↦ e.hom.naturality_apply f x
  · exact Iso.ext (NatTrans.ext (funext fun X ↦ rfl))

end HigherAlgebra.Additive
