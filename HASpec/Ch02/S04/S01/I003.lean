module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.NerveCartesianFibrations

@[expose] public section

open CategoryTheory HigherAlgebra HigherToposTheory

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.4.1.3, p. 284. The forgetful functor from Γ× of Notation 2.4.1.2
has a section that selects every ordinary element, also in arity zero. It acts by the given
pointed map on arrows since the projection is faithful and its composite with the section is
the identity. The final equation gives the section of nerves used in Proposition 2.4.1.5. -/
def pointedSubsetSection : Prop :=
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
  ∃ s : FinitePointed.{u} ⥤ Γ, (∀ X, s.obj X = ⟨X, Set.univ⟩) ∧
    s ⋙ p = 𝟭 _ ∧ nerveMap s ≫ nerveMap p = 𝟙 FinitePointed.nerve.{u}

end HASpec
