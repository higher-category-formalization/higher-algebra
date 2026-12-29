module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.NerveCartesianFibrations

@[expose] public section

open CategoryTheory HigherAlgebra HigherToposTheory

universe u

namespace HASpec

/-- Higher Algebra, Notation 2.4.1.2, pp. 283–284. An object of Γ× is a finite pointed set
with a subset of its ordinary elements. An arrow is a pointed map for which the inverse image
of the target subset lies in the source subset. Composition is composition of pointed maps.

The projection to finite pointed sets is a Grothendieck fibration, and its nerve is a Cartesian
fibration. The first clause specifies the lifts used to check the ordinary assertion. Take the
inverse image of the target subset, including all its preimages and omitting the basepoint.
Strong Cartesianness tests factorizations over arbitrary composable base maps. -/
def pointedSubsetFibration : Prop :=
  let Γ := Σ X : FinitePointed.{u}, Set (ULift.{u} (Fin X.arity))
  letI : SmallCategory Γ :=
    { Hom := fun A B ↦ {f : A.1 ⟶ B.1 // ∀ x y, f.toFun (some x) = some y → y ∈ B.2 → x ∈ A.2}
      id := fun A ↦ ⟨𝟙 A.1, fun _ _ h hy ↦ (Option.some.inj h).symm ▸ hy⟩
      comp := fun f g ↦ ⟨f.1 ≫ g.1, by
        intro x z h hz
        change g.1.toFun (f.1.toFun (some x)) = some z at h
        cases he : f.1.toFun (some x) with
        | none =>
          rw [he, show g.1.toFun none = none from g.1.map_point] at h
          contradiction
        | some y =>
          rw [he] at h
          exact f.2 x y he (g.2 y z h hz)⟩
      id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
      comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let p : Γ ⥤ FinitePointed.{u} := { obj := fun A ↦ A.1, map := fun f ↦ f.1 }
  (∀ (B : Γ) (X : FinitePointed.{u}) (f : X ⟶ B.1),
    let S : Set (ULift.{u} (Fin X.arity)) :=
      {x | ∃ y ∈ B.2, f.toFun (some x) = some y}
    ∃ φ : (⟨X, S⟩ : Γ) ⟶ B, p.map φ = f ∧ p.IsStronglyCartesian f φ) ∧
    p.IsFibered ∧ IsCartesianFibration (nerveMap p)

end HASpec
