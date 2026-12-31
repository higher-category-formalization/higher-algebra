module

public import HigherAlgebra.FinitePointed.Defs
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits

@[expose] public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra

universe u

namespace HASpec

/-- Higher Algebra, Construction 2.4.3.1 (p. 297). The projection from Γ∗ forgets
a chosen non-basepoint, which morphisms must preserve. For any simplicial set
of values, the canonical bijection is natural in the parameter over the base
and in the values. -/
def coproductDiagramConstruction : Prop :=
  let Γ : Type u := Σ X : FinitePointed.{u}, ULift.{u} (Fin X.arity)
  letI : SmallCategory Γ :=
    { Hom := fun A B ↦ {f : A.1 ⟶ B.1 // f.toFun (some A.2) = some B.2}
      id := fun A ↦ ⟨𝟙 A.1, rfl⟩
      comp := fun f g ↦ ⟨f.1 ≫ g.1, by
        change g.1.toFun (f.1.toFun (some _)) = some _
        rw [f.2, g.2]⟩
      id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
      comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let πΓ : Γ ⥤ FinitePointed.{u} := { obj := fun A ↦ A.1, map := fun f ↦ f.1 }
  ∃ (family : SSet.{u} → Over FinitePointed.nerve.{u})
    (map : ∀ {C D : SSet.{u}}, (C ⟶ D) → (family C ⟶ family D))
    (e : ∀ (C : SSet.{u}) (K : Over FinitePointed.nerve.{u}),
      (K ⟶ family C) ≃ (pullback K.hom (nerveMap πΓ) ⟶ C)),
    (∀ (C : SSet.{u}) {K L : Over FinitePointed.nerve.{u}} (i : K ⟶ L) (F : L ⟶ family C),
      e C K (i ≫ F) =
        pullback.lift (pullback.fst _ _ ≫ i.left) (pullback.snd _ _)
          (by rw [Category.assoc, i.w, pullback.condition]) ≫ e C L F) ∧
    (∀ {C D : SSet.{u}} (K : Over FinitePointed.nerve.{u}) (F : K ⟶ family C) (q : C ⟶ D),
      e D K (F ≫ map q) = e C K F ≫ q)

end HASpec
