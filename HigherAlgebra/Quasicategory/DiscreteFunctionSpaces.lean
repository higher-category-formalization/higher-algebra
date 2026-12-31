module

public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.Idempotents

/-!
# Diagrams on a discrete category

A diagram on the nerve of the discrete category on `J` is a family of objects indexed by `J`. We
show this for simplicial sets of diagrams: evaluation at the elements of `J` is an isomorphism to
the product (`isIso_piLift_evalAtVertex_discrete`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (evalAtVertex comp_evalAtVertex nerveVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {J : Type u} {D : SSet.{u}}

private theorem eq_const {n : ℕ} (s : (nerve (Discrete J)) _⦋n⦌) :
    s = (nerve (Discrete J)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
      (ComposableArrows.mk₀ (s.obj 0)) :=
  ComposableArrows.ext (fun i ↦ (Discrete.ext (Discrete.eq_of_hom (s.map' 0 i))).symm)
    fun _ _ ↦ Subsingleton.elim _ _

/-- **A diagram on a discrete category is a family of objects.** -/
theorem isIso_piLift_evalAtVertex_discrete :
    IsIso (Pi.lift fun j : J ↦ evalAtVertex (nerveVertex (Discrete.mk j)) D) := by
  apply isIso_of_yoneda_map_bijective
  intro Y
  have value (g : Y ⟶ (ihom (nerve (Discrete J))).obj D) (j : J) :
      (g ≫ Pi.lift fun j : J ↦ evalAtVertex (nerveVertex (Discrete.mk j)) D) ≫ Pi.π _ j =
        lift (SSet.const (nerveVertex (Discrete.mk j))) (𝟙 Y) ≫ uncurry g := by
    rw [Category.assoc, Limits.Pi.lift_comp_π]
    exact comp_evalAtVertex _ _
  constructor
  · intro g g' hg
    apply uncurry_injective
    ext ⟨n⟩ x
    obtain ⟨s, y⟩ := x
    have h (j : J) := (value g j).symm.trans ((congrArg (· ≫ Pi.π _ j) hg).trans (value g' j))
    have h' := ConcreteCategory.congr_hom (C := Type u)
      (NatTrans.congr_app (h (s.obj 0).as) (op n)) y
    rw [eq_const s]
    exact h'
  · intro t
    let G : nerve (Discrete J) ⊗ Y ⟶ D :=
      { app := fun n ↦ TypeCat.ofHom fun x ↦ (t ≫ Pi.π _ (x.1.obj 0).as).app n x.2
        naturality := fun m n f ↦ by
          ext x
          obtain ⟨s, y⟩ := x
          have hs : (s.obj (f.unop.toOrderHom 0)).as = (s.obj 0).as :=
            (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le _)))).symm
          change (t ≫ Pi.π _ (s.obj (f.unop.toOrderHom 0)).as).app n (Y.map f y) = _
          rw [hs]
          exact ConcreteCategory.congr_hom (C := Type u)
            ((t ≫ Pi.π _ (s.obj 0).as).naturality f) y }
    refine ⟨curry G, Pi.hom_ext _ _ fun j ↦ ?_⟩
    dsimp only
    rw [value, uncurry_curry]
    rfl

end HigherAlgebra.Quasicategory
