module

public import HigherAlgebra.DGCategory.Nerve.Functor

import HigherAlgebra.DGCategory.Colimits
import HigherAlgebra.DGCategory.Presentation
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda

/-!
# The left adjoint of the differential graded nerve

The coherent families of dimension `n` in a small differential graded category `E` correspond to the
differential graded functors to `E` from a category given by generators and relations. The category
of small differential graded categories has colimits, so the differential graded nerve has a left
adjoint.
-/

public section

open CategoryTheory Limits Opposite Finset
open scoped Simplicial

universe u

namespace HigherAlgebra.DGCat

open DGCategory DGNerve

variable {k : Type u} [CommRing k]

/-- The labels of the elements of a family. -/
private abbrev FamilyGen (n : ℕ) (a b : ULift.{u} (Fin (n + 1))) (m : ℤ) : Type u :=
  ULift.{u} {I : Finset (Fin (n + 1)) // HasEnds I a.1 b.1 m}

/-- The labelling of a differential graded category by the elements of a family. -/
private def familyLabelling {E : DGCat.{u, u} k} {n : ℕ} (x : E.str.Family n) :
    Labelling (FamilyGen.{u} n) E :=
  ⟨fun a => x.1 a.1, fun I => x.2 I.1.1 I.1.2⟩

private theorem familyLabelling_injective {E : DGCat.{u, u} k} {n : ℕ} :
    Function.Injective (familyLabelling (E := E) (n := n)) := by
  intro x y h
  refine family_ext (funext fun a => congrArg (fun φ => φ.obj ⟨a⟩) h) fun I a b m s => ?_
  exact congr_arg_heq (fun φ => φ.hom (a := ⟨a⟩) (b := ⟨b⟩) ⟨⟨I, s⟩⟩) h

/-- The functor of simplices of dimension `n` of the nerve is corepresentable. -/
instance isCorepresentable_nerveFunctor_evaluation (Δ : SimplexCategoryᵒᵖ) :
    (nerveFunctor.{u, u} k ⋙ (evaluation _ _).obj Δ).IsCorepresentable := by
  refine isCorepresentable_of_labelling _
    (fun E (x : E.str.CoherentFamily Δ.unop.len) => familyLabelling x.1)
    (fun E x y h => Subtype.ext (familyLabelling_injective h)) (fun F x => rfl) fun E φ h => ?_
  let x : E.str.Family Δ.unop.len := ⟨fun a => φ.obj ⟨a⟩, fun I {a b _} s =>
    φ.hom (a := ⟨a⟩) (b := ⟨b⟩) ⟨⟨I, s⟩⟩⟩
  refine ⟨⟨x, (isCoherent_iff x).2 fun I a b m s => Arrow.mk_injective (h (m - 1)
    ⟨x.1 a, x.1 b, _⟩ ⟨x.1 a, x.1 b, _⟩ fun E' F t ht => ?_)⟩, rfl⟩
  have hx : DGFunctor.mapFamily F x = t.1 := (familyLabelling_injective ht).symm
  have ht' := (isCoherent_iff _).1 t.2 I a b m s
  rw [← hx, ← DGFunctor.mapHom_boundary, DGFunctor.coeff_mapFamily] at ht'
  exact congrArg (Arrow.mk _ _) ((DGFunctor.mapHom_d F _ _).trans ht')

/-- The differential graded nerve has a left adjoint. -/
instance isRightAdjoint_nerveFunctor : (nerveFunctor.{u, u} k).IsRightAdjoint := by
  refine Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top ?_
  ext X
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have := hasColimitsOfSizeShrink.{0, u, u, u} (DGCat.{u, u} k)
  refine Functor.leftAdjointObjIsDefined_of_isColimit (denseAtUliftYoneda.{u} X)
    fun j => ?_
  exact corepresentable_of_natIso (nerveFunctor.{u, u} k ⋙ (evaluation _ _).obj (op j.left))
    (NatIso.ofComponents
      (fun D => (uliftYonedaEquiv.{u, 0, 0} (F := (nerveFunctor k).obj D)).symm.toIso)
      fun F => ConcreteCategory.hom_ext _ _ fun x =>
        (uliftYonedaEquiv_symm_comp.{u, 0, 0} (X := op j.left) x ((nerveFunctor k).map F)).symm)

end HigherAlgebra.DGCat
